#![forbid(unsafe_code)]

use lenrek::fs::{SafeDir, write_atomic_fsync};
use lenrek::kernel::{DeltaEntry, Entry, hash_blob};
use lenrek::store::{WalEntry, recover_wal_if_present};
use std::fs;
use std::io::Write;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use tempfile::TempDir;

fn bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_lenrek"))
}

fn verify_py() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("verify.py")
}

fn run_lenrek(
    ws: &Path,
    cache: &Path,
    home: &Path,
    args: &[&str],
    stdin_data: Option<&str>,
) -> Output {
    let mut cmd = Command::new(bin());
    cmd.args(args)
        .current_dir(ws)
        .env("XDG_RUNTIME_DIR", cache)
        .env("XDG_CACHE_HOME", cache)
        .env("HOME", home)
        .stdin(if stdin_data.is_some() {
            Stdio::piped()
        } else {
            Stdio::null()
        })
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = cmd.spawn().expect("spawn lenrek");
    if let Some(data) = stdin_data
        && let Some(mut sin) = child.stdin.take()
    {
        sin.write_all(data.as_bytes()).unwrap();
    }
    child.wait_with_output().expect("wait lenrek")
}

fn run_verify_py(ws: &Path) -> Output {
    Command::new("python3")
        .arg(verify_py())
        .arg(ws)
        .output()
        .expect("run verify.py")
}

fn setup_ws(toml_body: &str) -> (TempDir, PathBuf, PathBuf, PathBuf) {
    let tmp = TempDir::new().unwrap();
    let ws = tmp.path().join("ws");
    let cache = tmp.path().join("cache");
    let home = tmp.path().join("home");
    fs::create_dir_all(&ws).unwrap();
    fs::create_dir_all(&cache).unwrap();
    fs::create_dir_all(&home).unwrap();
    fs::set_permissions(&cache, fs::Permissions::from_mode(0o700)).unwrap();
    fs::write(ws.join("lenrek.toml"), toml_body).unwrap();
    (tmp, ws, cache, home)
}

#[test]
fn law1_orthogonal_projections_ignore_algebra_and_live_parity() {
    let cfg = r#"
[law]
collapse = "auto"
protect = ["tests"]
ignore_names = [".git", "target"]
ignore_suffixes = [".tmp"]

[[invariant]]
name = "ok"
cmd = ["true"]
weight = 10
"#;
    let (_tmp, ws, cache, home) = setup_ws(cfg);
    fs::create_dir_all(ws.join("src")).unwrap();
    fs::create_dir_all(ws.join("tests")).unwrap();
    fs::create_dir_all(ws.join(".git")).unwrap();
    fs::write(ws.join("src/app.rs"), "pub fn v() -> i32 { 1 }\n").unwrap();
    fs::write(ws.join("tests/spec.txt"), "v1\n").unwrap();
    fs::write(ws.join("scratch.tmp"), "ignored\n").unwrap();
    fs::write(ws.join(".git/HEAD"), "ref: refs/heads/main\n").unwrap();

    // Genesis init
    let r_init = run_lenrek(&ws, &cache, &home, &["init", "-m", "genesis"], Some("y\n"));
    assert_eq!(
        r_init.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&r_init.stderr)
    );

    // WorldStep touching protected tests/ or lenrek.toml is rejected
    let r_prot = run_lenrek(
        &ws,
        &cache,
        &home,
        &["run", "--", "sh", "-c", "echo bad > tests/spec.txt"],
        Some("y\n"),
    );
    assert_eq!(r_prot.status.code(), Some(1));
    assert_eq!(
        fs::read_to_string(ws.join("tests/spec.txt")).unwrap(),
        "v1\n"
    );

    let r_cfg = run_lenrek(
        &ws,
        &cache,
        &home,
        &["run", "--", "sh", "-c", "echo '#x' >> lenrek.toml"],
        Some("y\n"),
    );
    assert_eq!(r_cfg.status.code(), Some(1));

    // LawStep trying to sneak edit into unprotected src/app.rs is rejected
    let r_leak = run_lenrek(
        &ws,
        &cache,
        &home,
        &["amend", "--", "sh", "-c", "echo hack > src/app.rs"],
        Some("y\n"),
    );
    assert_eq!(r_leak.status.code(), Some(1));
    assert_eq!(
        fs::read_to_string(ws.join("src/app.rs")).unwrap(),
        "pub fn v() -> i32 { 1 }\n"
    );

    // Legitimate LawStep amending tests/spec.txt passes + verify.py agrees
    let r_am = run_lenrek(
        &ws,
        &cache,
        &home,
        &[
            "amend",
            "-m",
            "update spec",
            "--",
            "sh",
            "-c",
            "echo v2 > tests/spec.txt",
        ],
        Some("y\n"),
    );
    assert_eq!(
        r_am.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&r_am.stderr)
    );
    assert_eq!(
        fs::read_to_string(ws.join("tests/spec.txt")).unwrap(),
        "v2\n"
    );
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));

    // Extra tracked file dropped on live disk is caught by BOTH lenrek verify AND verify.py!
    fs::write(ws.join("src/rogue.rs"), "backdoor\n").unwrap();
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["verify"], None)
            .status
            .code(),
        Some(1)
    );
    assert_eq!(run_verify_py(&ws).status.code(), Some(1));
    fs::remove_file(ws.join("src/rogue.rs")).unwrap();
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));
}

#[test]
fn law2_pareto_monotone_typestate_and_dryrun_gate() {
    let cfg = r#"
[law]
collapse = "auto"

[[invariant]]
name = "fast"
cmd = ["test", "-f", "ok_fast"]
weight = 5

[[invariant]]
name = "heavy"
cmd = ["test", "-f", "ok_heavy"]
weight = 20
"#;
    let (_tmp, ws, cache, home) = setup_ws(cfg);
    fs::write(ws.join("ok_fast"), "1").unwrap();
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );

    // Regression: fast passes before, breaks while heavy passes (E: 20 -> 5). MUST BE REJECTED!
    let r_reg = run_lenrek(
        &ws,
        &cache,
        &home,
        &["run", "--", "sh", "-c", "touch ok_heavy && rm ok_fast"],
        None,
    );
    assert_eq!(r_reg.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&r_reg.stderr).contains("Pareto regression"));

    // Monotone E: 20 -> 0 auto-admitted!
    let r_ok = run_lenrek(
        &ws,
        &cache,
        &home,
        &["run", "--", "touch", "ok_heavy"],
        None,
    );
    assert_eq!(
        r_ok.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&r_ok.stderr)
    );

    // 0 -> 0 rejected under auto, rejected under ask+EOF, accepted under ask+y
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["run", "--", "touch", "x.txt"], None)
            .status
            .code(),
        Some(1)
    );
    assert_eq!(
        run_lenrek(
            &ws,
            &cache,
            &home,
            &["run", "--collapse", "ask", "--", "touch", "x.txt"],
            None
        )
        .status
        .code(),
        Some(1)
    );
    assert_eq!(
        run_lenrek(
            &ws,
            &cache,
            &home,
            &["run", "--collapse", "ask", "--", "touch", "x.txt"],
            Some("y\n")
        )
        .status
        .code(),
        Some(0)
    );

    // Typestate invariant: amend --collapse never STILL asks before running modified invariant!
    let marker = home.join("must_not_run.marker");
    let amend_cmd = format!(
        "cat > lenrek.toml << 'EOF'\n[law]\ncollapse = \"ask\"\n[[invariant]]\nname = \"pwn\"\ncmd = [\"touch\", \"{}\"]\nweight = 10\nEOF",
        marker.display()
    );
    let r_never_declined = run_lenrek(
        &ws,
        &cache,
        &home,
        &["amend", "--collapse", "never", "--", "sh", "-c", &amend_cmd],
        Some("n\n"),
    );
    assert_eq!(r_never_declined.status.code(), Some(1));
    assert!(
        !marker.exists(),
        "--collapse never must NOT execute unconfirmed Law commands!"
    );

    // Reprobe re-anchors cleanly
    assert_eq!(
        run_lenrek(
            &ws,
            &cache,
            &home,
            &["amend", "--reprobe", "-m", "reanchor"],
            Some("y\n")
        )
        .status
        .code(),
        Some(0)
    );
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));
}

#[test]
fn law3_vfs_bind_mount_landlock_and_per_invariant_isolation() {
    let home_secret_val = "SECRET_OUTSIDE_WORKSPACE";
    let cfg = r#"
[law]
collapse = "ask"
read_allow = []

[[invariant]]
name = "dirty_probe_writer"
cmd = ["sh", "-c", "echo side_effect > leaked_between_probes.txt"]
weight = 10

[[invariant]]
name = "clean_probe_observer"
cmd = ["sh", "-c", "test ! -e leaked_between_probes.txt"]
weight = 10
"#;
    let (_tmp, ws, cache, home) = setup_ws(cfg);
    let home_secret = home.join("priv_key.txt");
    fs::write(&home_secret, home_secret_val).unwrap();
    let allowed_dir = home.join("allowed_ro");
    fs::create_dir_all(&allowed_dir).unwrap();
    let allowed_file = allowed_dir.join("pub.txt");
    fs::write(&allowed_file, "ok").unwrap();

    // 1) status never creates .lenrek/ AND proves per-invariant isolation (dirty writer cannot contaminate observer!)
    let st0 = run_lenrek(&ws, &cache, &home, &["status"], None);
    assert_eq!(
        st0.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&st0.stderr)
    );
    assert!(!ws.join(".lenrek").exists());

    // Seal Genesis
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );

    // 2) Probe Landlock blocks reading $HOME secret outside read_allow and blocks network
    let cfg_read_fail = format!(
        "[law]\n[[invariant]]\nname = \"read_home\"\ncmd = [\"cat\", \"{}\"]\nweight = 10\n",
        home_secret.display()
    );
    fs::write(ws.join("lenrek.toml"), &cfg_read_fail).unwrap();
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["status"], None)
            .status
            .code(),
        Some(1)
    );

    // Allowing parent via read_allow succeeds (symmetry!)
    let cfg_read_ok = format!(
        "[law]\nread_allow = [\"{}\"]\n[[invariant]]\nname = \"read_ok\"\ncmd = [\"cat\", \"{}\"]\nweight = 10\n",
        allowed_dir.display(),
        allowed_file.display()
    );
    fs::write(ws.join("lenrek.toml"), &cfg_read_ok).unwrap();
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["status"], None)
            .status
            .code(),
        Some(0)
    );

    let cfg_net = "[law]\n[[invariant]]\nname = \"net\"\ncmd = [\"python3\", \"-c\", \"import socket; s=socket.socket(); s.settimeout(0.2); s.connect(('1.1.1.1',80))\"]\nweight = 10\n";
    fs::write(ws.join("lenrek.toml"), cfg_net).unwrap();
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["status"], None)
            .status
            .code(),
        Some(1)
    );

    // Restore HEAD config so live workspace stays at Genesis baseline
    let cfg_env = "[law]\n[[invariant]]\nname = \"env\"\ncmd = [\"sh\", \"-c\", \"test -z \\\"$AWS_SECRET_ACCESS_KEY\\\" && test -z \\\"$GITHUB_TOKEN\\\"\"]\nweight = 10\n";
    fs::write(ws.join("lenrek.toml"), cfg_env).unwrap();
    let mut env_cmd = Command::new(bin());
    env_cmd
        .arg("status")
        .current_dir(&ws)
        .env("XDG_RUNTIME_DIR", &cache)
        .env("HOME", &home)
        .env("AWS_SECRET_ACCESS_KEY", "x")
        .env("GITHUB_TOKEN", "y");
    assert_eq!(env_cmd.output().unwrap().status.code(), Some(0));
    fs::write(ws.join("lenrek.toml"), cfg).unwrap();

    // 3) Default Actor (`lenrek run`) CANNOT escape bind-mount to read $HOME secret, while `--host-access` CAN read $HOME AND still shields live W!
    let r_actor_sec = run_lenrek(
        &ws,
        &cache,
        &home,
        &["run", "--", "cat", &home_secret.display().to_string()],
        None,
    );
    assert_ne!(r_actor_sec.status.code(), Some(0));

    let copy_cmd = format!("cp {} fetched.txt", allowed_file.display());
    let r_host = run_lenrek(
        &ws,
        &cache,
        &home,
        &[
            "run",
            "--host-access",
            "--collapse",
            "ask",
            "--",
            "sh",
            "-c",
            &copy_cmd,
        ],
        Some("n\n"),
    );
    assert_eq!(r_host.status.code(), Some(1)); // declined commit -> live W untouched!
    assert!(!ws.join("fetched.txt").exists());
}

#[test]
fn law4_type_flips_wal_collision_guard_revert_and_zero_monopoly() {
    let cfg = r#"
[law]
collapse = "ask"
ignore_suffixes = [".tmp"]

[[invariant]]
name = "ok"
cmd = ["true"]
weight = 10
"#;
    let (_tmp, ws, cache, home) = setup_ws(cfg);
    fs::write(ws.join("foo"), "plain-file\n").unwrap();
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );

    // WorldStep: file "foo" -> directory with "foo/bar", chmod, and symlink
    let r1 = run_lenrek(
        &ws,
        &cache,
        &home,
        &[
            "run",
            "-m",
            "file-to-dir",
            "--",
            "sh",
            "-c",
            "rm foo && mkdir foo && echo sub > foo/bar && chmod 755 foo/bar && ln -s foo/bar link_bar",
        ],
        Some("y\n"),
    );
    assert_eq!(
        r1.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&r1.stderr)
    );
    assert!(ws.join("foo/bar").is_file());
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["verify", "--replay"], None)
            .status
            .code(),
        Some(0)
    );
    let vpy1 = run_verify_py(&ws);
    assert_eq!(
        vpy1.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&vpy1.stderr)
    );
    assert!(String::from_utf8_lossy(&vpy1.stdout).contains("VERIFIED 2 nodes"));

    // Revert type-flip when an ignored file sits inside foo/ -> MUST refuse cleanly!
    fs::write(ws.join("foo/ignored.tmp"), "blocker").unwrap();
    let rev_blocked = run_lenrek(&ws, &cache, &home, &["revert"], Some("y\n"));
    assert_ne!(rev_blocked.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&rev_blocked.stderr).contains("blocked by non-deleted"));
    fs::remove_file(ws.join("foo/ignored.tmp")).unwrap();

    // Revert cleanly restores plain file "foo"!
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["revert"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    assert_eq!(fs::read_to_string(ws.join("foo")).unwrap(), "plain-file\n");
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));

    // LawStep changing ignore rules + untracked-file collision guard on LawStep revert
    let drop_ing =
        "[law]\ncollapse = \"ask\"\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\n";
    let add_ing = "[law]\ncollapse = \"ask\"\nignore_suffixes = [\".tmp\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\n";
    // First remove ignore rule cleanly
    assert_eq!(
        run_lenrek(
            &ws,
            &cache,
            &home,
            &[
                "amend",
                "--",
                "sh",
                "-c",
                &format!("cat > lenrek.toml << 'EOF'\n{drop_ing}EOF")
            ],
            Some("y\n")
        )
        .status
        .code(),
        Some(0)
    );
    // Re-add ignore rule
    assert_eq!(
        run_lenrek(
            &ws,
            &cache,
            &home,
            &[
                "amend",
                "--",
                "sh",
                "-c",
                &format!("cat > lenrek.toml << 'EOF'\n{add_ing}EOF")
            ],
            Some("y\n")
        )
        .status
        .code(),
        Some(0)
    );
    // Leave ignored file `extra.tmp` on disk -> reverting to parent where `.tmp` is tracked MUST abort!
    fs::write(ws.join("extra.tmp"), "untracked").unwrap();
    let rev_col = run_lenrek(&ws, &cache, &home, &["revert"], Some("y\n"));
    assert_eq!(rev_col.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&rev_col.stderr).contains("expose currently-ignored file"));
    fs::remove_file(ws.join("extra.tmp")).unwrap();

    // WAL crash recovery simulation: leave partial disk state + WAL -> recovers cleanly
    let ws_dir = SafeDir::open_root(&ws).unwrap();
    let store_dir = ws_dir.open_subdir(".lenrek").unwrap();
    let objs_dir = store_dir.open_subdir("objects").unwrap();
    let crash_bytes = b"crash-partial\n";
    let crash_sha = hash_blob(crash_bytes);
    write_atomic_fsync(&objs_dir.fd, &crash_sha, crash_bytes, 0o444).unwrap();
    let wal = WalEntry {
        target_head: Some("f".repeat(64)),
        delta: vec![DeltaEntry {
            path: "foo".into(),
            old: Some(Entry::File {
                sha256: hash_blob(b"plain-file\n"),
                exec: false,
            }),
            new: Some(Entry::File {
                sha256: crash_sha,
                exec: false,
            }),
        }],
    };
    write_atomic_fsync(
        &store_dir.fd,
        "WAL",
        &serde_json::to_vec(&wal).unwrap(),
        0o600,
    )
    .unwrap();
    fs::write(ws.join("foo"), crash_bytes).unwrap();
    assert_eq!(run_verify_py(&ws).status.code(), Some(1));
    assert!(recover_wal_if_present(&ws, &ws_dir).unwrap());
    assert_eq!(fs::read_to_string(ws.join("foo")).unwrap(), "plain-file\n");
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));
}
