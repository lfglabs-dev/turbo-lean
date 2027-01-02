use serde_json::Value;
use std::{env, fs, path::{Path, PathBuf}, process::{Command, Output}, time::SystemTime};

struct Tmp(PathBuf);
impl Tmp {
    fn new(tag: &str) -> Self {
        let ns = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).unwrap().as_nanos();
        let p = env::temp_dir().join(format!("tl-ingest-{tag}-{}-{ns}", std::process::id()));
        let _ = fs::remove_dir_all(&p); fs::create_dir_all(&p).unwrap(); Self(p)
    }
}
impl Drop for Tmp { fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); } }

const PROBE: &[(&str, &str)] = &[("Probe/Basic.lean", "def magicVal : Nat := 42\n"), ("Probe.lean", "import Probe.Basic\ntheorem magic_eq : magicVal = 42 := rfl\n")];
fn path_env() -> String { format!("{}/.elan/bin:{}", env::var("HOME").unwrap_or_default(), env::var("PATH").unwrap_or_default()) }
fn mk_proj(dir: &Path, name: &str, files: &[(&str, &str)]) {
    let tc = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean/lean-toolchain");
    fs::create_dir_all(dir).unwrap();
    fs::write(dir.join("lean-toolchain"), fs::read_to_string(tc).unwrap()).unwrap();
    fs::write(dir.join("lakefile.toml"), format!("name = \"{name}\"\ndefaultTargets = [\"{name}\"]\n\n[[lean_lib]]\nname = \"{name}\"\n")).unwrap();
    for (rel, body) in files { let f = dir.join(rel); fs::create_dir_all(f.parent().unwrap()).unwrap(); fs::write(f, body).unwrap(); }
}
fn lake(dir: &Path, lcache: &Path, args: &[&str]) {
    let o = Command::new("lake").current_dir(dir).args(args).env("PATH", path_env()).env("LAKE_ARTIFACT_CACHE", "true").env("LAKE_CACHE_DIR", lcache).output().expect("lake");
    assert!(o.status.success(), "lake {args:?}: {}", String::from_utf8_lossy(&o.stderr));
}
fn tl(cache: &Path, home: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_turbo-lean")).arg("--cache-dir").arg(cache).args(args).env("PATH", path_env())
        .env("TURBO_LEAN_HOME", home).env("TURBO_LEAN_NO_DAEMON", "1").env("TURBO_LEAN_NO_REMOTE_TELEMETRY", "1").env("TURBO_LEAN_TELEMETRY", "off").output().expect("turbo-lean")
}
fn tl_json(cache: &Path, home: &Path, args: &[&str]) -> Value {
    let o = tl(cache, home, &[&["--json"], args].concat());
    assert!(o.status.success(), "turbo-lean {args:?}:\n{}\n{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
    serde_json::from_slice(&o.stdout).expect("json stdout")
}
fn ustar(name: &str, typeflag: u8) -> Vec<u8> {
    let mut b = vec![0u8; 1536];
    b[..name.len()].copy_from_slice(name.as_bytes());
    for (o, v) in [(100, b"0000644\0".as_slice()), (108, b"0000000\0"), (116, b"0000000\0"), (124, b"00000000000\0"), (136, b"00000000000\0"), (148, b"        "), (257, b"ustar\0"), (263, b"00")] { b[o..o + v.len()].copy_from_slice(v); }
    b[156] = typeflag; if typeflag == b'2' { b[157..168].copy_from_slice(b"/etc/passwd"); }
    let sum: u32 = b[..512].iter().map(|&x| x as u32).sum();
    b[148..156].copy_from_slice(format!("{sum:06o}\0 ").as_bytes()); b
}
#[test]
fn ingest_lake_cache_and_archive_to_tlpack_zero_compile() {
    let t = Tmp::new("modes");
    let (proj, lcache, staged, map, tgz) = (t.0.join("proj"), t.0.join("lcache"), t.0.join("staged"), t.0.join("outputs.jsonl"), t.0.join("packed.tgz"));
    let (b1, b2, b3, p) = (t.0.join("b1.tlpack"), t.0.join("b2.tlpack"), t.0.join("b3.tlpack"), proj.to_str().unwrap());
    mk_proj(&proj, "Probe", PROBE); lake(&proj, &lcache, &["build"]);
    lake(&proj, &lcache, &["build", "--no-build", "-o", map.to_str().unwrap()]);
    lake(&proj, &lcache, &["cache", "stage", map.to_str().unwrap(), staged.to_str().unwrap()]);
    let bin = proj.join(".lake/build/bin");
    fs::create_dir_all(&bin).unwrap();
    fs::write(bin.join("probe-tool"), b"unrelated executable output").unwrap();
    lake(&proj, &lcache, &["pack", tgz.to_str().unwrap()]);
    for (tag, flag, src, pack) in [("m1", "--lake-cache", &staged, &b1), ("m2", "--lake-cache", &lcache, &b2), ("m3", "--lake-archive", &tgz, &b3)] {
        let _ = fs::remove_dir_all(proj.join(".lake/build"));
        let v = tl_json(&t.0.join(format!("c-{tag}")), &t.0.join(format!("h-{tag}")), &["ingest", "-p", p, flag, src.to_str().unwrap(), "-o", pack.to_str().unwrap()]);
        assert!(!bin.join("probe-tool").exists(), "unexpected executable restored for {tag}");
        assert_eq!((v["modules_compiled"].as_u64(), v["modules_replayed"].as_u64()), (Some(0), Some(2)), "{tag}: {v}");
        assert!(v["exported_actions"].as_u64().unwrap_or(0) >= 2 && fs::metadata(pack).unwrap().len() > 0, "{tag}: {v}");
    }
    let _ = fs::remove_dir_all(proj.join(".lake/build"));
    let repeat = tl_json(&t.0.join("c-m3"), &t.0.join("h-m3"), &["ingest", "-p", p, "--lake-archive", tgz.to_str().unwrap()]);
    assert_eq!(repeat["modules_total"], 2, "{repeat}");
    assert_eq!(repeat["modules_compiled"], 0, "{repeat}");
    assert!(!bin.join("probe-tool").exists());
    let _ = fs::remove_dir_all(proj.join(".lake/build"));
    let (cn, hn) = (t.0.join("c-new"), t.0.join("h-new"));
    tl_json(&cn, &hn, &["import", b1.to_str().unwrap(), "--allow-unattested-trusted"]);
    let b = tl_json(&cn, &hn, &["build", "--audit", "--project-dir", p]);
    assert!(b["modules_compiled"].as_u64() == Some(0) || b["status"].as_str() == Some("cache_hit"), "{b}");
}
#[test]
fn ingest_fail_closed_no_compile_sorry_and_bad_tar() {
    let t = Tmp::new("fail");
    let (proj, sorry_proj, bad_pack, c4, h4) = (t.0.join("proj"), t.0.join("sorry"), t.0.join("bad.tlpack"), t.0.join("c4"), t.0.join("h4"));
    let p = proj.to_str().unwrap(); mk_proj(&proj, "Probe", PROBE);
    let miss = tl(&c4, &h4, &["ingest", "-p", p]); let err = String::from_utf8_lossy(&miss.stderr);
    assert!(!miss.status.success() && err.contains("--no-compile") && err.contains("Probe"), "{err}");
    assert!(tl(&c4, &h4, &["ingest", "-p", p, "--allow-compile"]).status.success());
    let _ = fs::remove_dir_all(proj.join(".lake/build"));
    for (name, flag, file) in [("lib/lean/Bad.olean", b'2', "sym.tar"), ("../escape.olean", b'0', "trav.tar")] {
        let tar = t.0.join(file); fs::write(&tar, ustar(name, flag)).unwrap();
        assert!(!tl(&c4, &h4, &["ingest", "-p", p, "--lake-archive", tar.to_str().unwrap()]).status.success(), "{file}");
    }
    mk_proj(&sorry_proj, "SorryPkg", &[("SorryPkg.lean", "theorem bad : False := by sorry\n")]);
    lake(&sorry_proj, &t.0.join("slcache"), &["build"]);
    let sr = tl(&t.0.join("c5"), &t.0.join("h5"), &["ingest", "-p", sorry_proj.to_str().unwrap(), "-o", bad_pack.to_str().unwrap()]);
    assert!(!sr.status.success() && !bad_pack.exists());
}
