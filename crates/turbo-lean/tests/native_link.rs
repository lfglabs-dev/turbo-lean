//! End-to-end test for zero-Lake native `lean_exe` linking (`TURBO_LEAN_NATIVE_LINK=1` / `--native-link`)
//! across a 2-package workspace (dependency package + root `lean_exe`), proving zero `lake` subprocess
//! is invoked and that the linked binary executes and prints expected stdout.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static TEST_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "turbo_native_link_it_{prefix}_{}_{seq}",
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
    // The repository pins one toolchain (`lean/lean-toolchain`); prefer it so `leanir`/`leanc`
    // features match what CI builds against, falling back to the default `lean` on PATH.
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

#[cfg(unix)]
fn make_executable(path: &Path) {
    use std::os::unix::fs::PermissionsExt;
    let mut perms = fs::metadata(path).unwrap().permissions();
    perms.set_mode(0o755);
    fs::set_permissions(path, perms).unwrap();
}

#[test]
fn native_link_two_package_exe_invokes_zero_lake_and_runs_binary() {
    let tc = detect_workspace_toolchain();
    let root = TempDir::new("ws");
    let cache = TempDir::new("cache");
    let home = TempDir::new("home");
    let fake_bin = TempDir::new("fakebin");

    // Create a fake `lake` binary on PATH that fails loudly if invoked.
    let fake_lake = fake_bin.path.join("lake");
    write_file(&fake_lake, "#!/bin/sh\necho FAKE_LAKE_INVOKED >&2\nexit 99\n");
    #[cfg(unix)]
    make_executable(&fake_lake);

    // Create a 2-package workspace: `dep_pkg` (DepLib) + `app_pkg` (AppExe importing DepLib).
    let dep_dir = root.path.join(".lake/packages/dep_pkg");
    write_file(&dep_dir.join("lean-toolchain"), &format!("{tc}\n"));
    write_file(
        &dep_dir.join("lakefile.toml"),
        "name = \"dep_pkg\"\ndefaultTargets = [\"DepLib\"]\n\n[[lean_lib]]\nname = \"DepLib\"\n",
    );
    write_file(
        &dep_dir.join("DepLib.lean"),
        "namespace DepLib\ndef greeting (x : Nat) : String := s!\"hello-from-dep-{x + 7}\"\nend DepLib\n",
    );

    write_file(&root.path.join("lean-toolchain"), &format!("{tc}\n"));
    write_file(
        &root.path.join("lake-manifest.json"),
        r#"{
  "version": "1.1.0",
  "packagesDir": ".lake/packages",
  "packages": [
    {
      "type": "path",
      "name": "dep_pkg",
      "dir": ".lake/packages/dep_pkg",
      "inherited": false,
      "configFile": "lakefile.toml"
    }
  ],
  "name": "app_pkg",
  "lakeDir": ".lake"
}
"#,
    );
    write_file(
        &root.path.join("lakefile.toml"),
        r#"name = "app_pkg"
defaultTargets = ["app_exe"]

[[require]]
name = "dep_pkg"
path = ".lake/packages/dep_pkg"

[[lean_exe]]
name = "app_exe"
root = "Main"
"#,
    );
    write_file(
        &root.path.join("Main.lean"),
        "import DepLib\ndef main : IO Unit := IO.println (DepLib.greeting 35)\n",
    );

    // Pre-build only DepLib's `.olean` (NO `.c` and NO `.c.o`!) so native-link must provision
    // the C input itself (turbo-lean's DAG build will elaborate the dep module and emit `.c`).
    let dep_lib_dir = dep_dir.join(".lake/build/lib/lean");
    fs::create_dir_all(&dep_lib_dir).unwrap();
    let dep_comp = Command::new("lean")
        .arg("-R")
        .arg(&dep_dir)
        .arg("-o")
        .arg(dep_lib_dir.join("DepLib.olean"))
        .arg(dep_dir.join("DepLib.lean"))
        .output()
        .expect("compile DepLib");
    assert!(
        dep_comp.status.success(),
        "DepLib compile failed: {}",
        String::from_utf8_lossy(&dep_comp.stderr)
    );
    assert!(dep_lib_dir.join("DepLib.olean").is_file());
    assert!(!dep_dir.join(".lake/build/ir/DepLib.c").exists());

    let orig_path = std::env::var("PATH").unwrap_or_default();
    let poisoned_path = format!("{}:{orig_path}", fake_bin.path.display());

    // Run `TURBO_LEAN_NATIVE_LINK=1 turbo-lean build app_exe` with fake `lake` first on PATH.
    let build_out = Command::new(env!("CARGO_BIN_EXE_turbo-lean"))
        .arg("--cache-dir")
        .arg(&cache.path)
        .arg("--json")
        .arg("build")
        .arg("--project-dir")
        .arg(&root.path)
        .arg("app_exe")
        .env("PATH", &poisoned_path)
        .env("TURBO_LEAN_HOME", &home.path)
        .env("TURBO_LEAN_NATIVE_LINK", "1")
        .env("TURBO_LEAN_NO_DAEMON", "1")
        .env("TURBO_LEAN_NO_REMOTE_TELEMETRY", "1")
        .env("TURBO_LEAN_TELEMETRY", "off")
        .output()
        .expect("run turbo-lean build");
    assert!(
        build_out.status.success(),
        "turbo-lean native-link build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&build_out.stdout),
        String::from_utf8_lossy(&build_out.stderr)
    );
    assert!(
        !String::from_utf8_lossy(&build_out.stderr).contains("FAKE_LAKE_INVOKED"),
        "fake lake was unexpectedly invoked!"
    );

    let exe_path = root.path.join(".lake/build/bin/app_exe");
    assert!(exe_path.is_file(), "expected linked binary at {}", exe_path.display());
    let run_out = Command::new(&exe_path).output().expect("run linked app_exe");
    assert!(
        run_out.status.success(),
        "app_exe failed: {}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run_out.stdout).trim(),
        "hello-from-dep-42"
    );

    // Verify a cached `libdepcone_dep_pkg_*.a` archive was created under $TURBO_LEAN_HOME/cone-native.
    let cone_dir = home.path.join("cone-native");
    let archives: Vec<_> = fs::read_dir(&cone_dir)
        .unwrap()
        .flatten()
        .filter(|e| e.file_name().to_string_lossy().starts_with("libdepcone_dep_pkg_"))
        .collect();
    assert!(
        !archives.is_empty(),
        "expected cached dep cone archive in {}",
        cone_dir.display()
    );
}
