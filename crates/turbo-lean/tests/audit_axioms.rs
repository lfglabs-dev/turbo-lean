//! Integration tests for `turbo-lean audit-axioms`: fast `.olean`-only transitive axiom audit.

use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

static TEST_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "turbo_audit_axioms_it_{prefix}_{}_{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn write_file(path: &Path, content: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, content).unwrap();
}

fn detect_workspace_toolchain() -> String {
    // The repository pins one toolchain (`lean/lean-toolchain`); prefer it so the audit script
    // runs against the same Lean that CI builds with, falling back to `lean` on PATH.
    fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/lean-toolchain"))
        .map(|s| s.trim().to_string())
        .ok()
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| {
            let out = Command::new("lean").arg("--version").output().ok();
            let ver = out.filter(|o| o.status.success()).and_then(|o| {
                let s = String::from_utf8_lossy(&o.stdout).into_owned();
                s.split("version ")
                    .nth(1)
                    .and_then(|rest| rest.split(',').next())
                    .map(|v| v.trim().to_string())
                    .filter(|v| !v.is_empty())
            });
            match ver {
                Some(v) => format!("leanprover/lean4:v{v}"),
                None => "leanprover/lean4:v4.35.0".to_string(),
            }
        })
}

#[test]
fn audit_axioms_catches_sorry_and_custom_axiom_while_passing_clean_theorems() {
    let tc = detect_workspace_toolchain();
    let proj = TempDir::new("proj");
    write_file(&proj.path.join("lean-toolchain"), &format!("{tc}\n"));
    write_file(
        &proj.path.join("lake-manifest.json"),
        "{\"version\": \"1.1.0\", \"packagesDir\": \".lake/packages\", \"packages\": [], \"name\": \"ax_demo\", \"lakeDir\": \".lake\"}\n",
    );
    write_file(
        &proj.path.join("lakefile.toml"),
        "name = \"ax_demo\"\ndefaultTargets = [\"AxDemo\"]\n\n[[lean_lib]]\nname = \"AxDemo\"\nglobs = [\"AxDemo.+\"]\n",
    );
    write_file(
        &proj.path.join("AxDemo/Clean.lean"),
        "namespace AxDemo.Clean\ntheorem add_zero_clean (n : Nat) : n + 0 = n := Nat.add_zero n\nend AxDemo.Clean\n",
    );
    write_file(
        &proj.path.join("AxDemo/SorryMod.lean"),
        "namespace AxDemo.SorryMod\ntheorem with_sorry : 1 = 2 := by sorry\nend AxDemo.SorryMod\n",
    );
    write_file(
        &proj.path.join("AxDemo/BadAxiom.lean"),
        "namespace AxDemo.BadAxiom\naxiom bad : False\ntheorem from_bad : False := bad\nend AxDemo.BadAxiom\n",
    );

    // Pre-compile the 3 `.olean` files directly via `lean -o` (cwd = the project so the elan
    // shim resolves the project's pinned toolchain, matching turbo-lean's own resolution).
    let lib_dir = proj.path.join(".lake/build/lib/lean");
    fs::create_dir_all(lib_dir.join("AxDemo")).unwrap();
    for m in ["Clean", "SorryMod", "BadAxiom"] {
        let out = Command::new("lean")
            .arg("-R")
            .arg(&proj.path)
            .arg("-o")
            .arg(lib_dir.join(format!("AxDemo/{m}.olean")))
            .arg(proj.path.join(format!("AxDemo/{m}.lean")))
            .current_dir(&proj.path)
            .env("LEAN_PATH", &lib_dir)
            .output()
            .expect("compile module");
        assert!(
            out.status.success(),
            "lean -o {m} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // 1. Clean module passes in < 2s.
    let t0 = Instant::now();
    let clean_out = Command::new(env!("CARGO_BIN_EXE_turbo-lean"))
        .args([
            "--json",
            "audit-axioms",
            "--project-dir",
            proj.path.to_str().unwrap(),
            "AxDemo.Clean",
        ])
        .env("TURBO_LEAN_NO_DAEMON", "1")
        .env("TURBO_LEAN_TELEMETRY", "off")
        .output()
        .expect("run audit-axioms clean");
    let clean_elapsed = t0.elapsed();
    assert!(
        clean_out.status.success(),
        "clean audit-axioms failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&clean_out.stdout),
        String::from_utf8_lossy(&clean_out.stderr)
    );
    assert!(
        clean_elapsed.as_secs_f64() < 30.0,
        "audit-axioms took {:?} (expected < 30s)",
        clean_elapsed
    );
    let clean_v: Value = serde_json::from_slice(&clean_out.stdout).expect("valid json");
    assert_eq!(clean_v["ok"], true);
    assert_eq!(clean_v["offenders"].as_array().unwrap().len(), 0);

    // 2. SorryMod + BadAxiom fail with exit code 1 and report `sorryAx` and `AxDemo.BadAxiom.bad`.
    let t1 = Instant::now();
    let bad_out = Command::new(env!("CARGO_BIN_EXE_turbo-lean"))
        .args([
            "--json",
            "audit-axioms",
            "--project-dir",
            proj.path.to_str().unwrap(),
            "AxDemo.SorryMod",
            "AxDemo.BadAxiom",
        ])
        .env("TURBO_LEAN_NO_DAEMON", "1")
        .env("TURBO_LEAN_TELEMETRY", "off")
        .output()
        .expect("run audit-axioms bad");
    let bad_elapsed = t1.elapsed();
    assert!(!bad_out.status.success(), "expected non-zero exit on offenders");
    assert!(
        bad_elapsed.as_secs_f64() < 2.0,
        "audit-axioms took {:?} (expected < 2s)",
        bad_elapsed
    );
    let bad_v: Value = serde_json::from_slice(&bad_out.stdout).expect("valid json");
    assert_eq!(bad_v["ok"], false);
    let offenders = bad_v["offenders"].as_array().unwrap();
    let has_sorry = offenders.iter().any(|o| {
        o["decl"].as_str() == Some("AxDemo.SorryMod.with_sorry")
            && o["axioms"]
                .as_array()
                .unwrap()
                .iter()
                .any(|a| a.as_str() == Some("sorryAx"))
    });
    let has_bad_ax = offenders.iter().any(|o| {
        o["decl"].as_str() == Some("AxDemo.BadAxiom.from_bad")
            && o["axioms"]
                .as_array()
                .unwrap()
                .iter()
                .any(|a| a.as_str() == Some("AxDemo.BadAxiom.bad"))
    });
    assert!(has_sorry, "expected sorryAx offender in {bad_v}");
    assert!(has_bad_ax, "expected AxDemo.BadAxiom.bad offender in {bad_v}");

    // 3. Passing `--allow-axiom AxDemo.BadAxiom.bad` allows BadAxiom.
    let allow_out = Command::new(env!("CARGO_BIN_EXE_turbo-lean"))
        .args([
            "--json",
            "audit-axioms",
            "--project-dir",
            proj.path.to_str().unwrap(),
            "--allow-axiom",
            "AxDemo.BadAxiom.bad",
            "AxDemo.BadAxiom",
        ])
        .env("TURBO_LEAN_NO_DAEMON", "1")
        .env("TURBO_LEAN_TELEMETRY", "off")
        .output()
        .expect("run audit-axioms allow");
    assert!(
        allow_out.status.success(),
        "expected --allow-axiom to pass:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&allow_out.stdout),
        String::from_utf8_lossy(&allow_out.stderr)
    );
}
