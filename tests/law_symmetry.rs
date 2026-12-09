#![forbid(unsafe_code)]

use lenrek::fs::{SafeDir, lock_exclusive, lock_shared_existing, write_atomic_fsync};
use lenrek::kernel::{
    CollapseMode, Confirmation, DeltaEntry, Entry, LawConfig, LenrekError, Metrics, ProofNode,
    SCHEMA_VERSION, StepKind, Tree, WorldOutcome, admit_genesis, admit_world_step,
    authorize_law_amend, authorize_world_law, hash_blob, hash_law, hash_world, project,
};
use lenrek::store::{
    WalEntry, commit_admitted, load_node, load_verified_baseline, recover_wal_if_present,
    scan_workspace,
};
use std::fs;
use std::io::{Read, Write};
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use tempfile::TempDir;

fn bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_lenrek"))
}

fn verify_py() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("verify.py")
}

fn write_stdin_ignore_epipe(child: &mut std::process::Child, data: &str) {
    if let Some(mut sin) = child.stdin.take()
        && let Err(e) = sin.write_all(data.as_bytes())
        && e.kind() != std::io::ErrorKind::BrokenPipe
    {
        panic!("write stdin: {e}");
    }
}

fn run_lenrek_with_env(
    ws: &Path,
    cache: &Path,
    home: &Path,
    extra_env: &[(&str, &str)],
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
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    let mut child = cmd.spawn().expect("spawn lenrek");
    if let Some(data) = stdin_data {
        write_stdin_ignore_epipe(&mut child, data);
    }
    child.wait_with_output().expect("wait lenrek")
}

fn run_lenrek(
    ws: &Path,
    cache: &Path,
    home: &Path,
    args: &[&str],
    stdin_data: Option<&str>,
) -> Output {
    run_lenrek_with_env(ws, cache, home, &[], args, stdin_data)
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
        &[
            "run",
            "--trust-law",
            "--",
            "sh",
            "-c",
            "echo bad > tests/spec.txt",
        ],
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
        &[
            "run",
            "--trust-law",
            "--",
            "sh",
            "-c",
            "echo '#x' >> lenrek.toml",
        ],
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
        &[
            "run",
            "--trust-law",
            "--",
            "sh",
            "-c",
            "touch ok_heavy && rm ok_fast",
        ],
        None,
    );
    assert_eq!(r_reg.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&r_reg.stderr).contains("Pareto regression"));

    // Monotone E: 20 -> 0 auto-admitted!
    let r_ok = run_lenrek(
        &ws,
        &cache,
        &home,
        &["run", "--trust-law", "--", "touch", "ok_heavy"],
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
        run_lenrek(
            &ws,
            &cache,
            &home,
            &["run", "--trust-law", "--", "touch", "x.txt"],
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
            &[
                "run",
                "--trust-law",
                "--collapse",
                "ask",
                "--",
                "touch",
                "x.txt"
            ],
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
            &[
                "run",
                "--trust-law",
                "--collapse",
                "ask",
                "--",
                "touch",
                "x.txt"
            ],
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
    let st0 = run_lenrek(&ws, &cache, &home, &["status", "--trust-law"], None);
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
        run_lenrek(&ws, &cache, &home, &["status", "--trust-law"], None)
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
        run_lenrek(&ws, &cache, &home, &["status", "--trust-law"], None)
            .status
            .code(),
        Some(0)
    );

    let cfg_net = "[law]\n[[invariant]]\nname = \"net\"\ncmd = [\"python3\", \"-c\", \"import socket; s=socket.socket(); s.settimeout(0.2); s.connect(('1.1.1.1',80))\"]\nweight = 10\n";
    fs::write(ws.join("lenrek.toml"), cfg_net).unwrap();
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["status", "--trust-law"], None)
            .status
            .code(),
        Some(1)
    );

    // Restore HEAD config so live workspace stays at Genesis baseline
    let cfg_env = "[law]\n[[invariant]]\nname = \"env\"\ncmd = [\"sh\", \"-c\", \"test -z \\\"$AWS_SECRET_ACCESS_KEY\\\" && test -z \\\"$GITHUB_TOKEN\\\"\"]\nweight = 10\n";
    fs::write(ws.join("lenrek.toml"), cfg_env).unwrap();
    let mut env_cmd = Command::new(bin());
    env_cmd
        .args(["status", "--trust-law"])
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
        &[
            "run",
            "--trust-law",
            "--",
            "cat",
            &home_secret.display().to_string(),
        ],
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
            "--trust-law",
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
            "--trust-law",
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
        run_lenrek(
            &ws,
            &cache,
            &home,
            &["verify", "--replay", "--trust-law"],
            None
        )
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

#[test]
fn redteam_p0_genesis_file_dir_crash5_law_loophole_and_setsid_timeout() {
    let cfg = r#"
[law]
timeout_secs = 1
collapse = "ask"
protect = ["tests"]

[[invariant]]
name = "ok"
cmd = ["true"]
weight = 10
"#;
    let (_tmp, ws, cache, home) = setup_ws(cfg);
    fs::create_dir_all(ws.join("src")).unwrap();
    fs::create_dir_all(ws.join("tests")).unwrap();
    fs::write(ws.join("src/secret.rs"), "pub fn s() -> i32 { 1 }\n").unwrap();
    fs::write(ws.join("tests/a.rs"), "assert!(true);\n").unwrap();
    fs::write(ws.join("foo"), "plain\n").unwrap();

    // #1: Genesis does not touch WAL and preserves every file cleanly.
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    assert!(!ws.join(".lenrek/WAL").exists());
    assert_eq!(fs::read_to_string(ws.join("foo")).unwrap(), "plain\n");

    // #3: Loophole blocked: LawStep adding src/secret.rs to protect AND modifying src/secret.rs in one step fails!
    let add_prot_and_edit = concat!(
        "cat > lenrek.toml << 'EOF'\n[law]\ntimeout_secs = 1\ncollapse = \"ask\"\nprotect = [\"tests\", \"src/secret.rs\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\nEOF\n",
        "echo 'pub fn s() -> i32 { 999 }' > src/secret.rs"
    );
    assert_eq!(
        run_lenrek(
            &ws,
            &cache,
            &home,
            &["amend", "--", "sh", "-c", add_prot_and_edit],
            Some("y\n")
        )
        .status
        .code(),
        Some(1)
    );
    // Pure boundary move works cleanly:
    let pure_prot = "cat > lenrek.toml << 'EOF'\n[law]\ntimeout_secs = 1\ncollapse = \"ask\"\nprotect = [\"tests\", \"src/secret.rs\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\nEOF";
    assert_eq!(
        run_lenrek(
            &ws,
            &cache,
            &home,
            &["amend", "--", "sh", "-c", pure_prot],
            Some("y\n")
        )
        .status
        .code(),
        Some(0)
    );
    // Loophole blocked: unprotecting tests/a.rs AND editing tests/a.rs in one step fails!
    let unprot_and_edit = concat!(
        "cat > lenrek.toml << 'EOF'\n[law]\ntimeout_secs = 1\ncollapse = \"ask\"\nprotect = [\"src/secret.rs\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\nEOF\n",
        "echo 'gutted' > tests/a.rs"
    );
    assert_eq!(
        run_lenrek(
            &ws,
            &cache,
            &home,
            &["amend", "--", "sh", "-c", unprot_and_edit],
            Some("y\n")
        )
        .status
        .code(),
        Some(1)
    );

    // #2: File -> Dir Crash Point 5 (HEAD already updated while WAL still exists with delete "foo" + create "foo/bar")
    assert_eq!(
        run_lenrek(
            &ws,
            &cache,
            &home,
            &[
                "run",
                "--trust-law",
                "-m",
                "flip",
                "--",
                "sh",
                "-c",
                "rm foo && mkdir foo && echo bar > foo/bar"
            ],
            Some("y\n")
        )
        .status
        .code(),
        Some(0)
    );
    let head_id = fs::read_to_string(ws.join(".lenrek/HEAD")).unwrap();
    let head_json: serde_json::Value = serde_json::from_str(
        &fs::read_to_string(ws.join(format!(".lenrek/nodes/{}.json", head_id.trim()))).unwrap(),
    )
    .unwrap();
    let wal_crash5 = WalEntry {
        target_head: Some(head_id.trim().to_string()),
        delta: serde_json::from_value(head_json["delta"].clone()).unwrap(),
    };
    let ws_dir = SafeDir::open_root(&ws).unwrap();
    let store_dir = ws_dir.open_subdir(".lenrek").unwrap();
    write_atomic_fsync(
        &store_dir.fd,
        "WAL",
        &serde_json::to_vec(&wal_crash5).unwrap(),
        0o600,
    )
    .unwrap();
    assert!(
        recover_wal_if_present(&ws, &ws_dir).unwrap(),
        "Crash Point 5 recovery must not fail with EISDIR!"
    );
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["verify"], None)
            .status
            .code(),
        Some(0)
    );
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));

    // #4: Probe spawning setsid orphan holding stdout/stderr finishes fast at timeout_secs = 1
    let hang_cfg = r#"
[law]
timeout_secs = 1
[[invariant]]
name = "hang"
cmd = ["sh", "-c", "setsid sleep 25 >/dev/stdout 2>&1 & exec sleep 25"]
weight = 10
"#;
    fs::write(ws.join("lenrek.toml"), hang_cfg).unwrap();
    let t0 = std::time::Instant::now();
    let st_hang = run_lenrek(&ws, &cache, &home, &["status", "--trust-law"], None);
    let elapsed = t0.elapsed();
    assert_eq!(st_hang.status.code(), Some(1));
    assert!(
        elapsed.as_secs_f64() < 4.0,
        "timeout hung for {elapsed:?} waiting on setsid pipe!"
    );
}

#[test]
fn redteam_p1_differential_env_allowlist_and_landlock_rw_file() {
    let (_tmp, ws, cache, home) =
        setup_ws("[law]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\n");
    let rw_file = home.join("allowed_rw.txt");
    fs::write(&rw_file, "init\n").unwrap();
    let bad_ignored = ws.join("bad\\nl.tmp");
    let _ = fs::write(&bad_ignored, "ignored-weird-name");

    let cfg = format!(
        "[law]\ntimeout_secs = 5\nignore_suffixes = [\".tmp\"]\nrw_allow = [\"{}\"]\nenv_allow = [\"CUSTOM_ALLOW\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"sh\", \"-c\", \"echo ok > {} && test \\\"$CUSTOM_ALLOW\\\" = yes && test -z \\\"$LD_PRELOAD\\\" && test -z \\\"$PGPASSWORD\\\" && test -z \\\"$SSH_AUTH_SOCK\\\" && test -z \\\"$SECRET_FOO\\\" && test -z \\\"$API_KEY_1\\\" && test -z \\\"$KUBECONFIG\\\"\"]\nweight = 10\n",
        rw_file.display(),
        rw_file.display()
    );
    fs::write(ws.join("lenrek.toml"), &cfg).unwrap();

    // #6 & #7: strict env allowlist + regular file in rw_allow under Landlock ABI V3!
    let mut cmd = Command::new(bin());
    cmd.args(["status", "--trust-law"])
        .current_dir(&ws)
        .env("XDG_RUNTIME_DIR", &cache)
        .env("HOME", &home)
        .env("CUSTOM_ALLOW", "yes")
        .env("LD_PRELOAD", "/nonexistent.so")
        .env("PGPASSWORD", "dbpass")
        .env("SSH_AUTH_SOCK", "/tmp/sock")
        .env("SECRET_FOO", "leak1")
        .env("API_KEY_1", "leak2")
        .env("KUBECONFIG", "/tmp/kube");
    let out = cmd.output().unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(fs::read_to_string(&rw_file).unwrap(), "ok\n");

    // Seal Genesis with ignored bad\nl.tmp present -> BOTH lenrek verify AND verify.py agree!
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["verify"], None)
            .status
            .code(),
        Some(0)
    );
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));

    // #5.1: Dangling symlink WAL rejected by BOTH Rust and verify.py
    std::os::unix::fs::symlink("/nonexistent_wal_target", ws.join(".lenrek/WAL")).unwrap();
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["verify"], None)
            .status
            .code(),
        Some(1)
    );
    assert_eq!(run_verify_py(&ws).status.code(), Some(1));
    fs::remove_file(ws.join(".lenrek/WAL")).unwrap();

    // #5.2 & corrupt JSON: both caught cleanly by verify.py with exit 1 (no traceback)
    let head_id = fs::read_to_string(ws.join(".lenrek/HEAD")).unwrap();
    let node_p = ws.join(format!(".lenrek/nodes/{}.json", head_id.trim()));
    let orig_node = fs::read_to_string(&node_p).unwrap();
    fs::set_permissions(&node_p, fs::Permissions::from_mode(0o644)).unwrap();
    fs::write(&node_p, orig_node.replace("\"exec\": false", "\"exec\": 0")).unwrap();
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["verify"], None)
            .status
            .code(),
        Some(1)
    );
    assert_eq!(run_verify_py(&ws).status.code(), Some(1));
    fs::write(&node_p, "{corrupt json").unwrap();
    let py_bad = run_verify_py(&ws);
    assert_eq!(py_bad.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&py_bad.stderr).contains("TAMPERED:"));
    assert!(!String::from_utf8_lossy(&py_bad.stderr).contains("Traceback"));
    fs::write(&node_p, orig_node).unwrap();

    // #8: Empty invariant = [] rejected by Rust
    let empty_inv = ws.join("empty_inv");
    fs::create_dir_all(&empty_inv).unwrap();
    fs::write(empty_inv.join("lenrek.toml"), "[law]\ninvariant = []\n").unwrap();
    assert_eq!(
        run_lenrek(&empty_inv, &cache, &home, &["status"], None)
            .status
            .code(),
        Some(2)
    );
}

#[test]
fn redteam_p2_actor_timeout_ulimit_260_depth_and_law_revert_clobber() {
    let no_ing =
        "[law]\ntimeout_secs = 1\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\n";
    let with_ing = "[law]\ntimeout_secs = 1\nignore_suffixes = [\".tmp\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\n";
    let (_tmp, ws, cache, home) = setup_ws(no_ing);
    fs::write(ws.join("keep.tmp"), "tracked-v1\n").unwrap();

    // Create 260-level nested directory tree to verify O(1) FD traversal under ulimit -n 256!
    let mut deep = ws.clone();
    for i in 0..260 {
        deep.push(format!("d{i}"));
    }
    fs::create_dir_all(&deep).unwrap();
    fs::write(deep.join("leaf.txt"), "deep-ok\n").unwrap();

    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );

    // Verify both lenrek verify and verify.py under ulimit -n 256!
    let ul = Command::new("sh")
        .arg("-c")
        .arg(format!(
            "ulimit -n 256 && {} verify && python3 {} .",
            bin().display(),
            verify_py().display()
        ))
        .current_dir(&ws)
        .env("XDG_RUNTIME_DIR", &cache)
        .env("HOME", &home)
        .output()
        .unwrap();
    assert_eq!(
        ul.status.code(),
        Some(0),
        "ulimit -n 256 failed: {}",
        String::from_utf8_lossy(&ul.stderr)
    );

    // #11: Default confined Actor honors timeout_secs = 1
    let t0 = std::time::Instant::now();
    let act_to = run_lenrek(
        &ws,
        &cache,
        &home,
        &["run", "--trust-law", "--", "sleep", "20"],
        None,
    );
    assert_eq!(act_to.status.code(), Some(1));
    assert!(t0.elapsed().as_secs_f64() < 4.0);

    // #12: LawStep adds ignore rule (keep.tmp leaves U), user creates modified keep.tmp while ignored, revert to C1 MUST refuse!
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
                &format!("cat > lenrek.toml << 'EOF'\n{with_ing}EOF")
            ],
            Some("y\n")
        )
        .status
        .code(),
        Some(0)
    );
    fs::write(ws.join("keep.tmp"), "modified-while-ignored\n").unwrap();
    let rev = run_lenrek(&ws, &cache, &home, &["revert"], Some("y\n"));
    assert_eq!(rev.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&rev.stderr).contains("would overwrite or expose"));
    assert_eq!(
        fs::read_to_string(ws.join("keep.tmp")).unwrap(),
        "modified-while-ignored\n"
    );
}

#[test]
fn redteam_v022_all_10_findings_closed() {
    // #1 + #2: CLONE_NEWPID + setsid blocks kill($PPID/0/-1/host_ppid/sibling), kills setsid grandchild, and .probe.log is unlinked before spawn (no FIFO deadlock)
    let parent_pid = std::process::id();
    let (_tmp, ws, cache, home) = setup_ws(&format!(
        "[law]\ntimeout_secs = 2\n[[invariant]]\nname = \"probe_unlinked\"\ncmd = [\"sh\", \"-c\", \"test ! -e \\\"$TMPDIR/.probe.log\\\" && mkfifo \\\"$TMPDIR/.probe.log\\\" && kill -9 $PPID && kill -9 0 && ! kill -9 -1 && ! kill -9 {parent_pid}\"]\nweight = 10\n"
    ));
    let t0 = std::time::Instant::now();
    let st = run_lenrek(&ws, &cache, &home, &["status", "--trust-law"], None);
    assert_eq!(
        st.status.code(),
        Some(0),
        "probe_unlinked/NEWPID status failed: {}",
        String::from_utf8_lossy(&st.stderr)
    );
    assert!(t0.elapsed().as_secs_f64() < 3.0);

    // Sibling host process cannot be killed from confined probe even with same UID
    let mut sleeper = Command::new("sleep").arg("30").spawn().unwrap();
    let sib_pid = sleeper.id();
    let sib_ws = ws.join("sib_ws");
    fs::create_dir_all(&sib_ws).unwrap();
    fs::write(
        sib_ws.join("lenrek.toml"),
        format!("[law]\ntimeout_secs = 2\n[[invariant]]\nname = \"sib\"\ncmd = [\"sh\", \"-c\", \"! kill -9 {sib_pid}\"]\nweight = 10\n"),
    )
    .unwrap();
    let sib_out = run_lenrek(&sib_ws, &cache, &home, &["status", "--trust-law"], None);
    let still_alive = sleeper.try_wait().unwrap().is_none();
    let _ = sleeper.kill();
    let _ = sleeper.wait();
    assert_eq!(sib_out.status.code(), Some(0));
    assert!(still_alive, "confined probe killed sibling host process!");

    // #4: ignore_suffixes applies across all path segments (foo.d/bar.rs) across init -> amend -> revert clobber guard
    let (_tmp4, ws4, c4, h4) = setup_ws(
        "[law]\nignore_suffixes = [\".d\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\n",
    );
    fs::create_dir_all(ws4.join("foo.d")).unwrap();
    fs::write(ws4.join("foo.d/bar.rs"), "v1\n").unwrap();
    assert_eq!(
        run_lenrek(&ws4, &c4, &h4, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    assert_eq!(run_verify_py(&ws4).status.code(), Some(0));
    let amend_rem = run_lenrek(
        &ws4,
        &c4,
        &h4,
        &[
            "amend",
            "--",
            "sh",
            "-c",
            "cat > lenrek.toml << 'EOF'\n[law]\nignore_suffixes = []\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\nEOF",
        ],
        Some("y\n"),
    );
    assert_eq!(
        amend_rem.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&amend_rem.stderr)
    );
    assert_eq!(
        run_lenrek(&ws4, &c4, &h4, &["verify"], None).status.code(),
        Some(0)
    );
    assert_eq!(run_verify_py(&ws4).status.code(), Some(0));

    let amend_readd = run_lenrek(
        &ws4,
        &c4,
        &h4,
        &[
            "amend",
            "--",
            "sh",
            "-c",
            "cat > lenrek.toml << 'EOF'\n[law]\nignore_suffixes = [\".d\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\nEOF",
        ],
        Some("y\n"),
    );
    assert_eq!(amend_readd.status.code(), Some(0));
    assert_eq!(
        fs::read_to_string(ws4.join("foo.d/bar.rs")).unwrap(),
        "v1\n"
    );
    fs::write(ws4.join("foo.d/bar.rs"), "modified-while-ignored\n").unwrap();
    let rev4 = run_lenrek(&ws4, &c4, &h4, &["revert"], Some("y\n"));
    assert_eq!(rev4.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&rev4.stderr).contains("would overwrite or expose"));

    // #5 + #9 + #10: Differential validation parity (strings for lists, 2^63, version:true, smuggled JSON field, protect=.lenrek/HEAD, NUL cmd)
    let bad_tomls = [
        "[law]\nignore_names = \"abc\"\n[[invariant]]\nname=\"x\"\ncmd=[\"true\"]\nweight=1\n",
        "[law]\nignore_suffixes = \".tmp\"\n[[invariant]]\nname=\"x\"\ncmd=[\"true\"]\nweight=1\n",
        "[law]\nread_allow = \"/tmp\"\n[[invariant]]\nname=\"x\"\ncmd=[\"true\"]\nweight=1\n",
        "[law]\nrw_allow = \"/tmp\"\n[[invariant]]\nname=\"x\"\ncmd=[\"true\"]\nweight=1\n",
        "[law]\nenv_allow = \"FOO\"\n[[invariant]]\nname=\"x\"\ncmd=[\"true\"]\nweight=1\n",
        "[[invariant]]\nname=\"x\"\ncmd=[\"true\"]\nweight=9223372036854775808\n",
        "[law]\ntimeout_secs = 9223372036854775808\n[[invariant]]\nname=\"x\"\ncmd=[\"true\"]\nweight=1\n",
        "[law]\nprotect = [\".lenrek/HEAD\"]\n[[invariant]]\nname=\"x\"\ncmd=[\"true\"]\nweight=1\n",
        "[[invariant]]\nname=\"x\"\ncmd=[\"true\\u0000\"]\nweight=1\n",
    ];
    for (idx, cfg) in bad_tomls.iter().enumerate() {
        let d = ws.join(format!("bad_{idx}"));
        fs::create_dir_all(&d).unwrap();
        fs::write(d.join("lenrek.toml"), cfg).unwrap();
        assert_eq!(
            run_lenrek(&d, &cache, &home, &["status"], None)
                .status
                .code(),
            Some(2)
        );
        let py_rc = Command::new("python3")
            .arg("-c")
            .arg(format!(
                "import sys, tomllib; sys.path.insert(0, {:?}); import verify; verify.validate_law(tomllib.loads(open({:?}).read()))",
                verify_py().parent().unwrap(),
                d.join("lenrek.toml")
            ))
            .output()
            .unwrap()
            .status
            .code();
        assert_eq!(py_rc, Some(1), "verify.py failed to reject bad case #{idx}");
    }

    let head4 = fs::read_to_string(ws4.join(".lenrek/HEAD")).unwrap();
    let node4_p = ws4.join(format!(".lenrek/nodes/{}.json", head4.trim()));
    let orig4 = fs::read_to_string(&node4_p).unwrap();
    fs::set_permissions(&node4_p, fs::Permissions::from_mode(0o644)).unwrap();
    fs::write(
        &node4_p,
        orig4.replace("\"version\": 1", "\"version\": true"),
    )
    .unwrap();
    assert_eq!(
        run_lenrek(&ws4, &c4, &h4, &["verify"], None).status.code(),
        Some(1)
    );
    assert_eq!(run_verify_py(&ws4).status.code(), Some(1));
    fs::write(
        &node4_p,
        orig4.replace("\"version\": 1", "\"version\": 1,\n  \"smuggled\": 1"),
    )
    .unwrap();
    assert_eq!(
        run_lenrek(&ws4, &c4, &h4, &["verify"], None).status.code(),
        Some(1)
    );
    assert_eq!(run_verify_py(&ws4).status.code(), Some(1));
    fs::write(&node4_p, orig4).unwrap();

    // #6: verify --replay <reverted-orphan> MUST fail instead of exiting 0
    let (_tmp6, ws6, c6, h6) = setup_ws(
        "[law]\ncollapse = \"auto\"\n[[invariant]]\nname = \"ok\"\ncmd = [\"test\", \"-f\", \"ok.flag\"]\nweight = 10\n",
    );
    assert_eq!(
        run_lenrek(&ws6, &c6, &h6, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    assert_eq!(
        run_lenrek(
            &ws6,
            &c6,
            &h6,
            &["run", "--trust-law", "--", "sh", "-c", "touch ok.flag"],
            None
        )
        .status
        .code(),
        Some(0)
    );
    let orphan_id = fs::read_to_string(ws6.join(".lenrek/HEAD")).unwrap();
    assert_eq!(
        run_lenrek(&ws6, &c6, &h6, &["revert"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    let rep_orphan = run_lenrek(
        &ws6,
        &c6,
        &h6,
        &["verify", "--replay", &orphan_id.trim()[..12]],
        None,
    );
    assert_eq!(rep_orphan.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&rep_orphan.stderr).contains("not found on active HEAD chain"));

    // #7: Pre-existing poisoned blob in .lenrek/objects/<sha> blocks Genesis init!
    let (_tmp7, ws7, c7, h7) =
        setup_ws("[law]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\n");
    let payload = b"hello\n";
    fs::write(ws7.join("a.txt"), payload).unwrap();
    let bad_sha = hash_blob(payload);
    fs::create_dir_all(ws7.join(".lenrek/objects")).unwrap();
    fs::write(ws7.join(".lenrek/objects").join(bad_sha), "POISON").unwrap();
    let init7 = run_lenrek(&ws7, &c7, &h7, &["init"], Some("y\n"));
    assert_eq!(init7.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&init7.stderr).contains("TAMPERED:"));

    // #8 + #3: Dir0555 -> File succeeds cleanly, FIFO -> DirTracked fails BEFORE WAL, and 260-deep empty Dir -> File passes under ulimit -n 256 (plus dead stage-* reaping)
    let (_tmp8, ws8, c8, h8) = setup_ws(
        "[law]\ncollapse = \"auto\"\n[[invariant]]\nname = \"ok\"\ncmd = [\"test\", \"-f\", \"ok.flag\"]\nweight = 10\n",
    );
    fs::create_dir_all(ws8.join("x")).unwrap();
    fs::write(ws8.join("x/sub.txt"), "1\n").unwrap();
    let mut deep8 = ws8.join("deep");
    for _ in 0..259 {
        deep8.push("d");
    }
    fs::create_dir_all(&deep8).unwrap();
    fs::write(ws8.join("deep/keep.txt"), "k\n").unwrap();
    assert_eq!(
        run_lenrek(&ws8, &c8, &h8, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    fs::write(ws8.join(".lenrek/tmp/stage-99999999-1"), "dead-stage").unwrap();
    fs::set_permissions(ws8.join("x"), fs::Permissions::from_mode(0o555)).unwrap();

    // Test 0555 Dir -> File AND 260-deep empty dir -> File together under ulimit -n 256!
    let r8 = Command::new("sh")
        .arg("-c")
        .arg(format!(
            "ulimit -n 256 && {} run --trust-law -- sh -c 'rm -rf x deep && echo fx > x && echo fd > deep && touch ok.flag'",
            bin().display()
        ))
        .current_dir(&ws8)
        .env("XDG_RUNTIME_DIR", &c8)
        .env("XDG_CACHE_HOME", &c8)
        .env("HOME", &h8)
        .output()
        .unwrap();
    assert_eq!(
        r8.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&r8.stderr)
    );
    assert!(!ws8.join(".lenrek/WAL").exists());
    assert!(!ws8.join(".lenrek/tmp/stage-99999999-1").exists());
    assert_eq!(run_verify_py(&ws8).status.code(), Some(0));

    // Revert back to Dir (leaving clean File -> Dir WAL check) and then test FIFO ancestor refusal before WAL
    assert_eq!(
        run_lenrek(&ws8, &c8, &h8, &["revert"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    Command::new("mkfifo")
        .arg(ws8.join("fifo_dir"))
        .status()
        .unwrap();
    let r_fifo = run_lenrek(
        &ws8,
        &c8,
        &h8,
        &[
            "run",
            "--trust-law",
            "--",
            "sh",
            "-c",
            "mkdir fifo_dir && echo 1 > fifo_dir/c.txt && touch ok.flag",
        ],
        None,
    );
    assert_eq!(r_fifo.status.code(), Some(2));
    assert!(
        !ws8.join(".lenrek/WAL").exists(),
        "FIFO ancestor wrote WAL!"
    );
    assert_eq!(run_verify_py(&ws8).status.code(), Some(0));
}

#[test]
fn redteam_v023_ipc_pdeathsig_0555_keep_ignored_and_json_strict() {
    // 1. Dir0555 -> Dir0555/newsub/f.txt succeeds cleanly via lazy ensure_subdir without leaving WAL
    let (_tmp, ws, cache, home) = setup_ws(
        "[law]\ncollapse = \"auto\"\n[[invariant]]\nname = \"ok\"\ncmd = [\"test\", \"-f\", \"ok.flag\"]\nweight = 10\n",
    );
    fs::create_dir_all(ws.join("x")).unwrap();
    fs::write(ws.join("x/old.txt"), "1\n").unwrap();
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    fs::set_permissions(ws.join("x"), fs::Permissions::from_mode(0o555)).unwrap();
    let r0555 = run_lenrek(
        &ws,
        &cache,
        &home,
        &[
            "run",
            "--trust-law",
            "--",
            "sh",
            "-c",
            "mkdir -p x/newsub && echo hi > x/newsub/f.txt && touch ok.flag",
        ],
        None,
    );
    assert_eq!(
        r0555.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&r0555.stderr)
    );
    assert!(!ws.join(".lenrek/WAL").exists());
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["verify"], None)
            .status
            .code(),
        Some(0)
    );
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));

    // 2. Lossless keep-ignored: amend un-ignores notes.tmp, revert returns to C1 AND preserves notes.tmp on disk!
    let (_tmp2, ws2, c2, h2) = setup_ws(
        "[law]\nignore_suffixes = [\".tmp\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\n",
    );
    fs::write(ws2.join("notes.tmp"), "important draft\n").unwrap();
    assert_eq!(
        run_lenrek(&ws2, &c2, &h2, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    assert_eq!(
        run_lenrek(
            &ws2,
            &c2,
            &h2,
            &[
                "amend",
                "--",
                "sh",
                "-c",
                "cat > lenrek.toml << 'EOF'\n[law]\nignore_suffixes = []\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\nEOF",
            ],
            Some("y\n")
        )
        .status
        .code(),
        Some(0)
    );
    assert_eq!(
        fs::read_to_string(ws2.join("notes.tmp")).unwrap(),
        "important draft\n"
    );
    assert_eq!(
        run_lenrek(&ws2, &c2, &h2, &["revert"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    assert_eq!(
        fs::read_to_string(ws2.join("notes.tmp")).unwrap(),
        "important draft\n"
    );
    assert_eq!(
        run_lenrek(&ws2, &c2, &h2, &["verify"], None).status.code(),
        Some(0)
    );
    assert_eq!(run_verify_py(&ws2).status.code(), Some(0));

    // 3. Strict JSON parity in verify.py: duplicate keys (top-level + nested) & NaN/Infinity rejected identically to serde_json
    let head2 = fs::read_to_string(ws2.join(".lenrek/HEAD")).unwrap();
    let np2 = ws2.join(format!(".lenrek/nodes/{}.json", head2.trim()));
    let orig2 = fs::read_to_string(&np2).unwrap();
    fs::set_permissions(&np2, fs::Permissions::from_mode(0o644)).unwrap();
    for bad in [
        orig2.replace("\"version\": 1,", "\"version\": 999,\n  \"version\": 1,"),
        orig2.replace("\"energy\": 0,", "\"energy\": 1,\n    \"energy\": 0,"),
        orig2.replace("\"energy\": 0,", "\"energy\": NaN,"),
        orig2.replace("\"energy\": 0,", "\"energy\": Infinity,"),
    ] {
        fs::write(&np2, bad).unwrap();
        assert_eq!(
            run_lenrek(&ws2, &c2, &h2, &["verify"], None).status.code(),
            Some(1)
        );
        assert_eq!(run_verify_py(&ws2).status.code(), Some(1));
    }
    fs::write(&np2, orig2).unwrap();

    // 4. PR_SET_PDEATHSIG(SIGKILL): SIGKILLing outer lenrek leaves 0 orphan __exec / PID 1 / probe children
    let (_tmp3, ws3, c3, h3) = setup_ws(
        "[law]\ntimeout_secs = 20\n[[invariant]]\nname = \"slp\"\ncmd = [\"sh\", \"-c\", \"exec sleep 19\"]\nweight = 10\n",
    );
    let mut child = Command::new(bin())
        .args(["status", "--trust-law"])
        .current_dir(&ws3)
        .env("XDG_RUNTIME_DIR", &c3)
        .env("XDG_CACHE_HOME", &c3)
        .env("HOME", &h3)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    std::thread::sleep(std::time::Duration::from_millis(250));
    let _ = child.kill();
    let _ = child.wait();
    std::thread::sleep(std::time::Duration::from_millis(150));
    let pg = Command::new("pgrep")
        .args(["-f", "sleep 19"])
        .output()
        .unwrap();
    assert!(
        String::from_utf8_lossy(&pg.stdout).trim().is_empty(),
        "orphan child survived outer SIGKILL: {}",
        String::from_utf8_lossy(&pg.stdout)
    );

    // 5. CLONE_NEWIPC: Confined actor cannot access host SysV SHM segment when /usr/bin/python3 is present
    if Path::new("/usr/bin/python3").exists() {
        let out = Command::new("/usr/bin/python3")
            .arg("-c")
            .arg(format!(
                r#"import ctypes, subprocess
libc = ctypes.CDLL("libc.so.6", use_errno=True)
libc.shmat.restype = ctypes.c_void_p
libc.shmat.argtypes = [ctypes.c_int, ctypes.c_void_p, ctypes.c_int]
libc.shmdt.argtypes = [ctypes.c_void_p]
key = 0x4C4E5223
sid = libc.shmget(key, 4096, 0o1000 | 0o600)
assert sid >= 0
try:
    p = libc.shmat(sid, None, 0)
    ctypes.memmove(p, b"SECRET_IPC_023\0", 15)
    libc.shmdt(p)
    r = subprocess.run([
        {bin_p:?}, "run", "--trust-law", "--collapse", "ask", "--", "/usr/bin/python3", "-c",
        "import ctypes, sys; l=ctypes.CDLL('libc.so.6', use_errno=True); s=l.shmget(0x4C4E5223, 4096, 0); sys.exit(1) if s >= 0 else open('ipc_ok', 'w').write('1')"
    ], cwd={ws_p:?}, env={{"XDG_RUNTIME_DIR": {c_p:?}, "HOME": {h_p:?}}}, input="y\n", capture_output=True, text=True)
    assert r.returncode == 0, f"IPC leak! rc={{r.returncode}} out={{r.stdout}} err={{r.stderr}}"
finally:
    libc.shmctl(sid, 0, None)
"#,
                bin_p = bin(),
                ws_p = ws,
                c_p = cache,
                h_p = home,
            ))
            .output()
            .unwrap();
        assert_eq!(
            out.status.code(),
            Some(0),
            "CLONE_NEWIPC check failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn redteam_ticket2_actor_isolated_from_probe_allowlists() {
    let (tmp, ws, cache, home) = setup_ws("");
    let secret_dir = tmp.path().join("secret_cargo");
    let rw_dir = tmp.path().join("host_rw_cache");
    fs::create_dir_all(&secret_dir).unwrap();
    fs::create_dir_all(&rw_dir).unwrap();
    let cred_file = secret_dir.join("credentials.toml");
    let cache_file = rw_dir.join("host_cache.txt");
    let probe_ok = rw_dir.join("probe_ok.txt");
    fs::write(&cred_file, "SUPER_SECRET_CRATES_TOKEN\n").unwrap();
    fs::write(&cache_file, "clean\n").unwrap();

    let probe_cmd = format!(
        "grep -qx SUPER_SECRET_CRATES_TOKEN '{}' && echo probe_ok > '{}' && test \"$PROBE_TOKEN\" = TOP_SECRET",
        cred_file.display(),
        probe_ok.display()
    );
    let cfg = format!(
        "[law]\ncollapse = \"auto\"\nread_allow = [\"{}\"]\nrw_allow = [\"{}\"]\nenv_allow = [\"PROBE_TOKEN\"]\n\n[[invariant]]\nname = \"probe_symmetry\"\ncmd = [\"sh\", \"-c\", {:?}]\nweight = 10\n",
        secret_dir.display(),
        rw_dir.display(),
        probe_cmd
    );
    fs::write(ws.join("lenrek.toml"), cfg).unwrap();

    let extra_env = [("PROBE_TOKEN", "TOP_SECRET")];
    let init = run_lenrek_with_env(&ws, &cache, &home, &extra_env, &["init"], Some("y\n"));
    assert_eq!(
        init.status.code(),
        Some(0),
        "Probe symmetry init failed: {}",
        String::from_utf8_lossy(&init.stderr)
    );
    let init_out = String::from_utf8_lossy(&init.stdout);
    assert!(init_out.contains("E=0"), "expected E=0 in {init_out}");
    assert_eq!(fs::read_to_string(&probe_ok).unwrap(), "probe_ok\n");

    // Attack 2A: hostile Actor attempts to read secret inside [law].read_allow
    let exfil_cmd = format!("cat '{}' > exfil.txt", cred_file.display());
    let atk_read = run_lenrek_with_env(
        &ws,
        &cache,
        &home,
        &extra_env,
        &["run", "--trust-law", "--", "sh", "-c", &exfil_cmd],
        None,
    );
    assert_ne!(
        atk_read.status.code(),
        Some(0),
        "Actor unexpectedly read secret_dir inside read_allow!"
    );
    assert!(!ws.join("exfil.txt").exists());

    // Attack 2B: hostile Actor attempts to overwrite host file inside [law].rw_allow
    let poison_cmd = format!("echo pwned > '{}'", cache_file.display());
    let atk_rw = run_lenrek_with_env(
        &ws,
        &cache,
        &home,
        &extra_env,
        &["run", "--trust-law", "--", "sh", "-c", &poison_cmd],
        None,
    );
    assert_ne!(
        atk_rw.status.code(),
        Some(0),
        "Actor unexpectedly wrote inside rw_allow!"
    );
    assert_eq!(fs::read_to_string(&cache_file).unwrap(), "clean\n");

    // Attack 2C: hostile Actor attempts to steal secret from [law].env_allow
    let atk_env = run_lenrek_with_env(
        &ws,
        &cache,
        &home,
        &extra_env,
        &[
            "run",
            "--trust-law",
            "--",
            "sh",
            "-c",
            "test -n \"$PROBE_TOKEN\" && echo \"$PROBE_TOKEN\" > leak.txt",
        ],
        None,
    );
    assert_ne!(
        atk_env.status.code(),
        Some(0),
        "Actor unexpectedly observed PROBE_TOKEN from env_allow!"
    );
    assert!(!ws.join("leak.txt").exists());

    // Verify store & independent Python parity
    let ver = run_lenrek_with_env(&ws, &cache, &home, &extra_env, &["verify"], None);
    assert_eq!(
        ver.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&ver.stderr)
    );
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));
}

#[test]
fn redteam_ticket3_ansi_safe_confirmation_previews() {
    let (_tmp, ws, cache, home) = setup_ws(
        "[law]\nprotect = [\"tests\"]\n\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\n",
    );
    fs::create_dir_all(ws.join("tests")).unwrap();
    fs::write(ws.join("tests/spec.rs"), "fn check() { assert!(true); }\n").unwrap();
    fs::write(ws.join("src.txt"), "clean\n").unwrap();
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );

    // Attack 3A: amend protected-file poisoning with embedded ANSI escape spoofing
    let amend_poison = run_lenrek(
        &ws,
        &cache,
        &home,
        &[
            "amend",
            "--",
            "sh",
            "-c",
            "printf 'fn check() { /* \\033[2J\\033[H */ return; }\\n' > tests/spec.rs",
        ],
        Some("n\n"),
    );
    assert_eq!(amend_poison.status.code(), Some(1));
    let amend_err = String::from_utf8_lossy(&amend_poison.stderr);
    assert!(amend_err.contains("tests/spec.rs"), "{amend_err}");
    assert!(amend_err.contains("return;"), "{amend_err}");
    assert!(amend_err.contains("\\x1b"), "{amend_err}");
    assert!(!amend_err.contains('\x1b'), "raw ESC leaked: {amend_err}");
    assert_eq!(
        fs::read_to_string(ws.join("tests/spec.rs")).unwrap(),
        "fn check() { assert!(true); }\n"
    );

    // Attack 3B: 0 -> 0 silent backdoor with ANSI escape in WorldStep
    let run_backdoor = run_lenrek(
        &ws,
        &cache,
        &home,
        &[
            "run",
            "--trust-law",
            "--",
            "sh",
            "-c",
            "printf 'BACKDOOR_\\033[31mPAYLOAD\\n' >> src.txt",
        ],
        Some("n\n"),
    );
    assert_eq!(run_backdoor.status.code(), Some(1));
    let run_err = String::from_utf8_lossy(&run_backdoor.stderr);
    assert!(run_err.contains("src.txt"), "{run_err}");
    assert!(run_err.contains("BACKDOOR_"), "{run_err}");
    assert!(run_err.contains("PAYLOAD"), "{run_err}");
    assert!(run_err.contains("\\x1b"), "{run_err}");
    assert!(!run_err.contains('\x1b'), "raw ESC leaked: {run_err}");
    let prompt_pos = run_err.find("Commit WorldStep").unwrap();
    let payload_pos = run_err.find("PAYLOAD").unwrap();
    assert!(
        payload_pos < prompt_pos,
        "diff printed after prompt: {run_err}"
    );
    assert_eq!(fs::read_to_string(ws.join("src.txt")).unwrap(), "clean\n");

    // Attack 3C: revert confirmation preview before prompt
    assert_eq!(
        run_lenrek(
            &ws,
            &cache,
            &home,
            &[
                "run",
                "--trust-law",
                "--",
                "sh",
                "-c",
                "echo hi > added.txt"
            ],
            Some("y\n")
        )
        .status
        .code(),
        Some(0)
    );
    let rev = run_lenrek(&ws, &cache, &home, &["revert"], Some("n\n"));
    assert_eq!(rev.status.code(), Some(1));
    let rev_err = String::from_utf8_lossy(&rev.stderr);
    assert!(rev_err.contains("added.txt"), "{rev_err}");
    assert!(rev_err.contains("World"), "{rev_err}");
    assert!(rev_err.find("added.txt").unwrap() < rev_err.find("Revert HEAD").unwrap());
    assert!(ws.join("added.txt").exists());

    // Attack 3D: init ANSI/C1 CSI sanitization (TOML allows UTF-8 C1 CSI \u{009b} in comments)
    let (_tmp_i, wsi, ci, hi) = setup_ws(
        "# spoof \u{009b}2J\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\n",
    );
    let init_spoof = run_lenrek(&wsi, &ci, &hi, &["init"], Some("n\n"));
    assert_eq!(init_spoof.status.code(), Some(1));
    let init_err = String::from_utf8_lossy(&init_spoof.stderr);
    assert!(init_err.contains("\\x9b"), "{init_err}");
    assert!(
        !init_err.contains('\u{009b}'),
        "raw C1 CSI leaked: {init_err}"
    );
}

struct ReadOnlyStoreGuard {
    dirs: Vec<PathBuf>,
}

impl ReadOnlyStoreGuard {
    fn lock(store: &Path) -> Self {
        let dirs = vec![
            store.to_path_buf(),
            store.join("tmp"),
            store.join("objects"),
            store.join("nodes"),
        ];
        for d in dirs.iter().rev() {
            if d.exists() {
                fs::set_permissions(d, fs::Permissions::from_mode(0o555)).unwrap();
            }
        }
        Self { dirs }
    }
}

impl Drop for ReadOnlyStoreGuard {
    fn drop(&mut self) {
        for d in &self.dirs {
            if d.exists() {
                let _ = fs::set_permissions(d, fs::Permissions::from_mode(0o700));
            }
        }
    }
}

#[test]
fn redteam_ticket4_zero_write_readonly_store_and_wal_refusal() {
    // 4A: OS-enforced read-only (0555) .lenrek/ across all non-mutating and --collapse never flows
    let (_tmp, ws, cache, home) = setup_ws(
        "[law]\ncollapse = \"auto\"\n\n[[invariant]]\nname = \"ok\"\ncmd = [\"test\", \"-f\", \"ok.flag\"]\nweight = 10\n",
    );
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    assert_eq!(
        run_lenrek(
            &ws,
            &cache,
            &home,
            &["run", "--trust-law", "--", "touch", "ok.flag"],
            None
        )
        .status
        .code(),
        Some(0)
    );

    let store = ws.join(".lenrek");
    {
        let _ro = ReadOnlyStoreGuard::lock(&store);

        let r_replay = run_lenrek(
            &ws,
            &cache,
            &home,
            &["verify", "--replay", "--trust-law"],
            None,
        );
        assert_eq!(
            r_replay.status.code(),
            Some(0),
            "verify --replay wrote to 0555 .lenrek: {}",
            String::from_utf8_lossy(&r_replay.stderr)
        );

        let r_run = run_lenrek(
            &ws,
            &cache,
            &home,
            &[
                "run",
                "--trust-law",
                "--collapse",
                "never",
                "--",
                "sh",
                "-c",
                "echo x > scratch.txt",
            ],
            None,
        );
        assert_eq!(
            r_run.status.code(),
            Some(0),
            "run --collapse never wrote to 0555 .lenrek: {}",
            String::from_utf8_lossy(&r_run.stderr)
        );
        assert!(!ws.join("scratch.txt").exists());

        let r_amend = run_lenrek(
            &ws,
            &cache,
            &home,
            &[
                "amend",
                "--collapse",
                "never",
                "--",
                "sh",
                "-c",
                "printf '# comment\\n' >> lenrek.toml",
            ],
            Some("y\n"),
        );
        assert_eq!(
            r_amend.status.code(),
            Some(0),
            "amend --collapse never wrote to 0555 .lenrek: {}",
            String::from_utf8_lossy(&r_amend.stderr)
        );
        assert!(
            !fs::read_to_string(ws.join("lenrek.toml"))
                .unwrap()
                .contains("# comment")
        );

        let r_rev = run_lenrek(&ws, &cache, &home, &["revert", "--collapse", "never"], None);
        assert_eq!(
            r_rev.status.code(),
            Some(0),
            "revert --collapse never wrote to 0555 .lenrek: {}",
            String::from_utf8_lossy(&r_rev.stderr)
        );
        assert!(ws.join("ok.flag").exists());
    }

    // 4B: config-level `collapse = "never"` in lenrek.toml without CLI flag under 0555 store
    let (_tmp_cfg, ws_cfg, cache_cfg, home_cfg) = setup_ws(
        "[law]\ncollapse = \"never\"\n\n[[invariant]]\nname = \"ok\"\ncmd = [\"test\", \"-f\", \"ok.flag\"]\nweight = 10\n",
    );
    assert_eq!(
        run_lenrek(&ws_cfg, &cache_cfg, &home_cfg, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    {
        let _ro_cfg = ReadOnlyStoreGuard::lock(&ws_cfg.join(".lenrek"));
        let r_cfg_run = run_lenrek(
            &ws_cfg,
            &cache_cfg,
            &home_cfg,
            &["run", "--trust-law", "--", "touch", "ok.flag"],
            None,
        );
        assert_eq!(
            r_cfg_run.status.code(),
            Some(0),
            "config collapse=never wrote to 0555 .lenrek: {}",
            String::from_utf8_lossy(&r_cfg_run.stderr)
        );
        assert!(
            String::from_utf8_lossy(&r_cfg_run.stdout).contains("DRY-RUN ADMISSIBLE"),
            "{}",
            String::from_utf8_lossy(&r_cfg_run.stdout)
        );
        assert!(!ws_cfg.join("ok.flag").exists());
    }

    // 4C: Unresolved .lenrek/WAL refuses dry-runs and verify --replay without mutating WAL or live disk
    let wal_path = store.join("WAL");
    let wal_body = "{\"target_head\":null,\"delta\":[]}";
    fs::write(&wal_path, wal_body).unwrap();
    for args in [
        &[
            "run",
            "--trust-law",
            "--collapse",
            "never",
            "--",
            "touch",
            "z",
        ][..],
        &["amend", "--collapse", "never", "--", "true"][..],
        &["revert", "--collapse", "never"][..],
        &["verify", "--replay"][..],
    ] {
        let out = run_lenrek(&ws, &cache, &home, args, Some("y\n"));
        assert_ne!(
            out.status.code(),
            Some(0),
            "command {:?} bypassed unresolved WAL!",
            args
        );
        assert_eq!(fs::read_to_string(&wal_path).unwrap(), wal_body);
    }
    assert!(!ws.join("z").exists());
    fs::remove_file(&wal_path).unwrap();

    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["verify"], None)
            .status
            .code(),
        Some(0)
    );
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));
}

#[test]
fn redteam_probe_tail_sanitized_and_json_clean() {
    let (_tmp, ws, cache, home) = setup_ws(
        "[law]\ncollapse = \"ask\"\n\n[[invariant]]\nname = \"failing_probe\"\ncmd = [\"sh\", \"-c\", \"printf 'DIAG_MARKER_\\\\033[2J_END\\\\n'; exit 1\"]\nweight = 10\n",
    );

    let st = run_lenrek(&ws, &cache, &home, &["status", "--trust-law"], None);
    assert_eq!(st.status.code(), Some(1));
    let st_err = String::from_utf8_lossy(&st.stderr);
    assert!(st_err.contains("failing_probe"), "{st_err}");
    assert!(st_err.contains("DIAG_MARKER_"), "{st_err}");
    assert!(st_err.contains("_END"), "{st_err}");
    assert!(st_err.contains("\\x1b"), "{st_err}");
    assert!(!st_err.contains('\x1b'), "raw ESC leaked in tail: {st_err}");

    let st_json = run_lenrek(
        &ws,
        &cache,
        &home,
        &["status", "--json", "--trust-law"],
        None,
    );
    assert_eq!(st_json.status.code(), Some(1));
    let v: serde_json::Value = serde_json::from_slice(&st_json.stdout).unwrap();
    assert_eq!(v["energy"], 10);
    let json_err = String::from_utf8_lossy(&st_json.stderr);
    assert!(json_err.contains("DIAG_MARKER_"), "{json_err}");
    assert!(!json_err.contains('\x1b'), "raw ESC leaked in json stderr");

    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    let run_fail = run_lenrek(
        &ws,
        &cache,
        &home,
        &[
            "run",
            "--trust-law",
            "--collapse",
            "never",
            "--",
            "sh",
            "-c",
            "echo x > f.txt",
        ],
        None,
    );
    assert_eq!(run_fail.status.code(), Some(1));
    let run_err = String::from_utf8_lossy(&run_fail.stderr);
    assert!(run_err.contains("DIAG_MARKER_"), "{run_err}");
    assert!(!run_err.contains('\x1b'), "raw ESC leaked in run stderr");
}

#[test]
fn diag_verify_live_drift_lists_changed_paths() {
    let (_tmp, ws, cache, home) =
        setup_ws("[law]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\n");
    fs::write(ws.join("a.py"), "v1\n").unwrap();
    fs::write(ws.join("b.py"), "v1\n").unwrap();
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );

    // Mutate live disk outside lenrek (external drift)
    fs::write(ws.join("a.py"), "v2\n").unwrap();
    fs::remove_file(ws.join("b.py")).unwrap();
    fs::write(ws.join("extra.py"), "new\n").unwrap();

    let v = run_lenrek(&ws, &cache, &home, &["verify"], None);
    assert_eq!(v.status.code(), Some(1));
    let err = String::from_utf8_lossy(&v.stderr);
    assert!(err.contains("live workspace diverged from HEAD"), "{err}");
    assert!(err.contains("~ a.py"), "{err}");
    assert!(err.contains("- b.py"), "{err}");
    assert!(err.contains("+ extra.py"), "{err}");
}

#[test]
fn redteam_ticket6_orthogonal_law_first_drift_cannot_be_masked() {
    let (_tmp, ws, cache, home) = setup_ws(
        "[law]\nprotect = [\"tests\"]\n\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\n",
    );
    fs::create_dir_all(ws.join("tests")).unwrap();
    fs::write(ws.join("tests/spec.rs"), "ok\n").unwrap();
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );

    // Flood 25 early-alphabet World files while tampering 1 protected file + lenrek.toml
    for i in 0..25 {
        fs::write(ws.join(format!("aaa_{i:02}.py")), "noise\n").unwrap();
    }
    fs::write(ws.join("tests/poison.rs"), "bad\n").unwrap();
    let orig_cfg = fs::read_to_string(ws.join("lenrek.toml")).unwrap();
    fs::write(ws.join("lenrek.toml"), format!("{orig_cfg}# edited\n")).unwrap();

    let v = run_lenrek(&ws, &cache, &home, &["verify"], None);
    assert_eq!(v.status.code(), Some(1));
    let err = String::from_utf8_lossy(&v.stderr);
    assert!(err.contains("(L: 2, W: 25)"), "{err}");
    assert!(err.contains("[L] ~ lenrek.toml"), "{err}");
    assert!(err.contains("[L] + tests/poison.rs"), "{err}");
    assert!(err.contains("... (5 more [W])"), "{err}");

    let p_cfg = err.find("[L] ~ lenrek.toml").unwrap();
    let p_law = err.find("[L] + tests/poison.rs").unwrap();
    let p_world = err.find("[W] + aaa_00.py").unwrap();
    assert!(p_cfg < p_law && p_law < p_world, "ordering wrong: {err}");

    assert_eq!(run_verify_py(&ws).status.code(), Some(1));
}

#[test]
fn redteam_ticket7_myers_sandwich_starvation_and_capped_reads() {
    let (_tmp, ws, cache, home) = setup_ws(
        "[law]\nprotect = [\"tests\"]\n\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\n",
    );
    fs::create_dir_all(ws.join("tests")).unwrap();
    let body200: String = (1..=200).map(|i| format!("line_{i}\n")).collect();
    fs::write(ws.join("tests/spec.rs"), &body200).unwrap();
    fs::write(ws.join("tests/z_exec.sh"), "#!/bin/sh\necho ok\n").unwrap();
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );

    // 7A: Sandwich attack (line 1 harmless comment + line 200 backdoor in 200-line file)
    let sandwich_cmd = "awk 'NR==1{print \"// harmless\"; next} NR==200{print \"return; // BACKDOOR_L200\"; next} {print}' tests/spec.rs > tests/spec.rs.tmp && mv tests/spec.rs.tmp tests/spec.rs";
    let atk_sandwich = run_lenrek(
        &ws,
        &cache,
        &home,
        &["amend", "--", "sh", "-c", sandwich_cmd],
        Some("n\n"),
    );
    assert_eq!(atk_sandwich.status.code(), Some(1));
    let sand_err = String::from_utf8_lossy(&atk_sandwich.stderr);
    assert!(sand_err.contains("BACKDOOR_L200"), "{sand_err}");
    assert!(
        !sand_err.contains("WARNING: preview truncated"),
        "Myers D=2 should not truncate: {sand_err}"
    );

    // 7B: Intra-file deletion starvation (delete 80 lines + append 1 backdoor)
    let del80_cmd = "tail -n +81 tests/spec.rs > tests/spec.rs.tmp && echo 'BACKDOOR_AFTER_80_DEL' >> tests/spec.rs.tmp && mv tests/spec.rs.tmp tests/spec.rs";
    let atk_del = run_lenrek(
        &ws,
        &cache,
        &home,
        &["amend", "--", "sh", "-c", del80_cmd],
        Some("n\n"),
    );
    assert_eq!(atk_del.status.code(), Some(1));
    let del_err = String::from_utf8_lossy(&atk_del.stderr);
    assert!(del_err.contains("BACKDOOR_AFTER_80_DEL"), "{del_err}");
    assert!(del_err.contains("WARNING: preview truncated"), "{del_err}");

    // 7C: Inter-file budget starvation (6 padded aaa_* files + lenrek.toml edit + chmod +x on z_exec.sh)
    let flood_cmd = "for i in 1 2 3 4 5 6; do seq -f 'pad_%g' 1 85 > \"tests/aaa_$i.rs\"; done; printf '# amended_cfg_marker\\n' >> lenrek.toml; chmod +x tests/z_exec.sh";
    let atk_flood = run_lenrek(
        &ws,
        &cache,
        &home,
        &["amend", "--", "sh", "-c", flood_cmd],
        Some("n\n"),
    );
    assert_eq!(atk_flood.status.code(), Some(1));
    let flood_err = String::from_utf8_lossy(&atk_flood.stderr);
    assert!(flood_err.contains("# amended_cfg_marker"), "{flood_err}");
    assert!(flood_err.contains("mode 0644 -> 0755"), "{flood_err}");
    let p_cfg = flood_err.find("delta ~ lenrek.toml").unwrap();
    let p_pad = flood_err.find("delta + tests/aaa_1.rs").unwrap();
    let p_warn = flood_err.find("WARNING: preview truncated").unwrap();
    let p_last_delta = flood_err.rfind("delta ").unwrap();
    let p_prompt = flood_err
        .find("Execute invariants under amended Law?")
        .unwrap();
    assert!(p_cfg < p_pad, "lenrek.toml not printed first: {flood_err}");
    assert!(
        p_last_delta < p_warn && p_warn < p_prompt,
        "truncation warning not adjacent to prompt: {flood_err}"
    );

    // 7D: Large (>64 KiB) binary file renders capped size/hash summary cleanly
    let big_cmd = "dd if=/dev/zero bs=1024 count=128 status=none | tr '\\0' '\\377' > big.bin";
    let atk_big = run_lenrek(
        &ws,
        &cache,
        &home,
        &["run", "--trust-law", "--", "sh", "-c", big_cmd],
        Some("n\n"),
    );
    assert_eq!(atk_big.status.code(), Some(1));
    let big_err = String::from_utf8_lossy(&atk_big.stderr);
    assert!(big_err.contains("binary/large"), "{big_err}");
    assert!(big_err.contains("131072B"), "{big_err}");
}

#[test]
fn redteam_ticket8_silent_failure_and_timeout_probe_headers() {
    // 8A: Silent failing probe (`["false"]` produces zero stdout/stderr)
    let (_tmp, ws, cache, home) =
        setup_ws("[law]\n[[invariant]]\nname = \"silent_fail\"\ncmd = [\"false\"]\nweight = 10\n");

    let st = run_lenrek(&ws, &cache, &home, &["status", "--trust-law"], None);
    assert_eq!(st.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&st.stderr).contains("--- probe `silent_fail` failed (exit 1) ---"),
        "{}",
        String::from_utf8_lossy(&st.stderr)
    );

    let st_json = run_lenrek(
        &ws,
        &cache,
        &home,
        &["status", "--json", "--trust-law"],
        None,
    );
    assert_eq!(st_json.status.code(), Some(1));
    let v: serde_json::Value = serde_json::from_slice(&st_json.stdout).unwrap();
    assert_eq!(v["energy"], 10);
    assert!(
        String::from_utf8_lossy(&st_json.stderr)
            .contains("--- probe `silent_fail` failed (exit 1) ---")
    );

    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    let r = run_lenrek(
        &ws,
        &cache,
        &home,
        &[
            "run",
            "--trust-law",
            "--collapse",
            "never",
            "--",
            "sh",
            "-c",
            "echo x > f.txt",
        ],
        None,
    );
    assert_eq!(r.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&r.stderr).contains("--- probe `silent_fail` failed (exit 1) ---"),
        "{}",
        String::from_utf8_lossy(&r.stderr)
    );

    // 8B: Timed-out probe (`exit 124`, empty output)
    let (_tmp2, ws2, cache2, home2) = setup_ws(
        "[law]\ntimeout_secs = 1\n\n[[invariant]]\nname = \"slow_probe\"\ncmd = [\"sleep\", \"5\"]\nweight = 10\n",
    );
    let st_to = run_lenrek(&ws2, &cache2, &home2, &["status", "--trust-law"], None);
    assert_eq!(st_to.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&st_to.stderr)
            .contains("--- probe `slow_probe` failed (exit 124, timed out) ---"),
        "{}",
        String::from_utf8_lossy(&st_to.stderr)
    );
}

fn forge_ignored_chain(
    ws: &Path,
    cache: &Path,
    home: &Path,
    extra_toml: &str,
    injected_path: &str,
) {
    assert_eq!(
        run_lenrek(ws, cache, home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    let orig_head = fs::read_to_string(ws.join(".lenrek/HEAD"))
        .unwrap()
        .trim()
        .to_string();
    let cfg_bytes = fs::read(ws.join("lenrek.toml")).unwrap();
    let cfg_entry = Entry::File {
        sha256: hash_blob(&cfg_bytes),
        exec: false,
    };
    let ghost_bytes = b"forged historical ignored payload\n";
    let ghost_sha = hash_blob(ghost_bytes);
    fs::write(ws.join(".lenrek/objects").join(&ghost_sha), ghost_bytes).unwrap();
    let ghost_entry = Entry::File {
        sha256: ghost_sha,
        exec: false,
    };

    let law_cfg: LawConfig = toml::from_str::<lenrek::kernel::LawSpec>(extra_toml)
        .unwrap()
        .law;
    let mut u0 = Tree::new();
    u0.insert(injected_path.to_string(), ghost_entry.clone());
    u0.insert("lenrek.toml".to_string(), cfg_entry.clone());
    let (w0, p0) = project(&u0, &law_cfg);

    let after = Metrics {
        energy: 0,
        passed: vec!["ok".to_string()],
    };
    let empty_w = hash_world(&Tree::new()).unwrap();
    let empty_l = hash_law(&Tree::new()).unwrap();
    let w0_h = hash_world(&w0).unwrap();
    let l0_h = hash_law(&p0).unwrap();

    let mut delta0 = vec![
        DeltaEntry {
            path: injected_path.to_string(),
            old: None,
            new: Some(ghost_entry.clone()),
        },
        DeltaEntry {
            path: "lenrek.toml".to_string(),
            old: None,
            new: Some(cfg_entry),
        },
    ];
    delta0.sort_by(|a, b| a.path.cmp(&b.path));
    let n0 = ProofNode {
        version: SCHEMA_VERSION,
        kind: StepKind::Genesis,
        parent: None,
        message: None,
        w1: empty_w,
        w2: w0_h.clone(),
        l1: empty_l,
        l2: l0_h.clone(),
        before: None,
        after: after.clone(),
        confirmation: Confirmation::LawAmend,
        delta: delta0,
        node_hash: String::new(),
    }
    .seal()
    .unwrap();

    let n1 = ProofNode {
        version: SCHEMA_VERSION,
        kind: StepKind::World,
        parent: Some(n0.node_hash.clone()),
        message: None,
        w1: w0_h,
        w2: hash_world(&Tree::new()).unwrap(),
        l1: l0_h.clone(),
        l2: l0_h,
        before: Some(after.clone()),
        after,
        confirmation: Confirmation::ZeroToZero,
        delta: vec![DeltaEntry {
            path: injected_path.to_string(),
            old: Some(ghost_entry),
            new: None,
        }],
        node_hash: String::new(),
    }
    .seal()
    .unwrap();

    let nodes_dir = ws.join(".lenrek/nodes");
    fs::remove_file(nodes_dir.join(format!("{orig_head}.json"))).unwrap();
    fs::write(
        nodes_dir.join(format!("{}.json", n0.node_hash)),
        serde_json::to_vec_pretty(&n0).unwrap(),
    )
    .unwrap();
    fs::write(
        nodes_dir.join(format!("{}.json", n1.node_hash)),
        serde_json::to_vec_pretty(&n1).unwrap(),
    )
    .unwrap();
    let head_path = ws.join(".lenrek/HEAD");
    fs::set_permissions(&head_path, fs::Permissions::from_mode(0o644)).unwrap();
    fs::write(&head_path, format!("{}\n", n1.node_hash)).unwrap();
}

#[test]
fn t1a_historical_u_rejects_ignored_and_preserves_compliant_history() {
    // 1. Forged `.lenrek/ghost` chain must fail BOTH lenrek verify and verify.py, and refuse revert.
    let toml_ghost = "[law]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n";
    let (_tmp1, ws1, cache1, home1) = setup_ws(toml_ghost);
    forge_ignored_chain(&ws1, &cache1, &home1, toml_ghost, ".lenrek/ghost");

    let vr1 = run_lenrek(&ws1, &cache1, &home1, &["verify"], None);
    assert_ne!(vr1.status.code(), Some(0), "rust must reject .lenrek/ghost");
    let vp1 = run_verify_py(&ws1);
    assert_ne!(vp1.status.code(), Some(0), "py must reject .lenrek/ghost");
    let rev1 = run_lenrek(&ws1, &cache1, &home1, &["revert"], Some("y\n"));
    assert_ne!(rev1.status.code(), Some(0));
    assert!(!ws1.join(".lenrek/ghost").exists());

    // 2. Forged `target/fake` ignored path chain must also fail BOTH verifiers.
    let toml_tgt = "[law]\nignore_names = [\"target\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n";
    let (_tmp2, ws2, cache2, home2) = setup_ws(toml_tgt);
    forge_ignored_chain(&ws2, &cache2, &home2, toml_tgt, "target/fake");

    assert_ne!(
        run_lenrek(&ws2, &cache2, &home2, &["verify"], None)
            .status
            .code(),
        Some(0)
    );
    assert_ne!(run_verify_py(&ws2).status.code(), Some(0));

    // 3. Compliant multi-step history (init -> run -> amend add ignore -> amend remove ignore -> revert) still passes BOTH.
    let (_tmp3, ws3, cache3, home3) = setup_ws(
        "[law]\nignore_names = [\".git\", \"target\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n",
    );
    fs::write(ws3.join("app.txt"), "v1\n").unwrap();
    fs::create_dir_all(ws3.join("scratch")).unwrap();
    fs::write(ws3.join("scratch/keep.txt"), "kept\n").unwrap();

    assert_eq!(
        run_lenrek(&ws3, &cache3, &home3, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    assert_eq!(
        run_lenrek(
            &ws3,
            &cache3,
            &home3,
            &[
                "run",
                "--trust-law",
                "--collapse",
                "ask",
                "--",
                "sh",
                "-c",
                "echo v2 > app.txt"
            ],
            Some("y\n")
        )
        .status
        .code(),
        Some(0)
    );
    assert_eq!(
        run_lenrek(
            &ws3, &cache3, &home3,
            &["amend", "--", "sh", "-c", "printf '[law]\\nignore_names = [\".git\", \"target\", \"scratch\"]\\n[[invariant]]\\nname = \"ok\"\\ncmd = [\"true\"]\\nweight = 1\\n' > lenrek.toml"],
            Some("y\n"),
        ).status.code(),
        Some(0)
    );
    assert_eq!(
        run_lenrek(
            &ws3, &cache3, &home3,
            &["amend", "--", "sh", "-c", "printf '[law]\\nignore_names = [\".git\", \"target\"]\\n[[invariant]]\\nname = \"ok\"\\ncmd = [\"true\"]\\nweight = 1\\n' > lenrek.toml"],
            Some("y\n"),
        ).status.code(),
        Some(0)
    );
    assert_eq!(
        run_lenrek(&ws3, &cache3, &home3, &["revert"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    assert_eq!(
        run_lenrek(&ws3, &cache3, &home3, &["verify"], None)
            .status
            .code(),
        Some(0)
    );
    assert_eq!(run_verify_py(&ws3).status.code(), Some(0));
}

fn assert_both_verifiers_reject(ws: &Path, cache: &Path, home: &Path, label: &str) {
    let r = run_lenrek(ws, cache, home, &["verify"], None);
    let p = run_verify_py(ws);
    assert_ne!(
        r.status.code(),
        Some(0),
        "[{label}] rust unexpectedly accepted: stdout={}",
        String::from_utf8_lossy(&r.stdout)
    );
    assert_ne!(
        p.status.code(),
        Some(0),
        "[{label}] verify.py unexpectedly accepted: stdout={}",
        String::from_utf8_lossy(&p.stdout)
    );
}

#[test]
fn t1b_tier1_strict_intersection_parity_rust_and_verify_py() {
    // 1. Live TOML rejections at init / parse (UTF-8 BOM, law=[], collapse={ask={}}, invariant=[[]], U+001C-only names)
    let bad_tomls: &[(&str, &[u8])] = &[
        ("utf8_bom", b"\xef\xbb\xbf[law]\n[[invariant]]\nname=\"ok\"\ncmd=[\"true\"]\nweight=1\n"),
        ("bare_cr", b"[law]\r[[invariant]]\rname=\"ok\"\rcmd=[\"true\"]\rweight=1\r"),
        ("law_array", b"law = []\n[[invariant]]\nname=\"ok\"\ncmd=[\"true\"]\nweight=1\n"),
        ("collapse_table", b"[law]\ncollapse = { ask = {} }\n[[invariant]]\nname=\"ok\"\ncmd=[\"true\"]\nweight=1\n"),
        ("inv_tuple", b"[law]\ninvariant = [[\"ok\", [\"true\"], 1]]\n"),
        ("ctrl_1c_name", b"[law]\n[[invariant]]\nname=\"\\u001c\"\ncmd=[\"true\"]\nweight=1\n"),
        ("ctrl_1f_env", b"[law]\nenv_allow=[\"\\u001f\"]\n[[invariant]]\nname=\"ok\"\ncmd=[\"true\"]\nweight=1\n"),
    ];
    for (label, raw) in bad_tomls {
        let (_tmp, ws, cache, home) =
            setup_ws("[law]\n[[invariant]]\nname=\"ok\"\ncmd=[\"true\"]\nweight=1\n");
        fs::write(ws.join("lenrek.toml"), raw).unwrap();
        let ri = run_lenrek(&ws, &cache, &home, &["init"], None);
        assert_ne!(ri.status.code(), Some(0), "init must reject {label}");
    }

    // 2. Post-init historical / store / JSON Tier-1 rejections in BOTH verifiers
    let base_toml = "[law]\n[[invariant]]\nname=\"ok\"\ncmd=[\"true\"]\nweight=1\n";

    // 2a. bare CR in stored + live lenrek.toml (crafted Genesis so both verifiers see bare CR)
    {
        let (_tmp, ws, cache, home) = setup_ws(base_toml);
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        let h = fs::read_to_string(ws.join(".lenrek/HEAD"))
            .unwrap()
            .trim()
            .to_string();
        let np = ws.join(".lenrek/nodes").join(format!("{h}.json"));
        let mut n0: ProofNode = serde_json::from_slice(&fs::read(&np).unwrap()).unwrap();
        let cr_bytes = b"[law]\r[[invariant]]\rname=\"ok\"\rcmd=[\"true\"]\rweight=1\r";
        let cr_sha = hash_blob(cr_bytes);
        fs::write(ws.join("lenrek.toml"), cr_bytes).unwrap();
        fs::write(ws.join(".lenrek/objects").join(&cr_sha), cr_bytes).unwrap();
        let e = Entry::File {
            sha256: cr_sha,
            exec: false,
        };
        let mut p = Tree::new();
        p.insert("lenrek.toml".into(), e.clone());
        n0.l2 = hash_law(&p).unwrap();
        n0.delta = vec![DeltaEntry {
            path: "lenrek.toml".into(),
            old: None,
            new: Some(e),
        }];
        n0 = n0.seal().unwrap();
        fs::remove_file(&np).unwrap();
        fs::write(
            ws.join(".lenrek/nodes")
                .join(format!("{}.json", n0.node_hash)),
            serde_json::to_vec_pretty(&n0).unwrap(),
        )
        .unwrap();
        let hp = ws.join(".lenrek/HEAD");
        fs::set_permissions(&hp, fs::Permissions::from_mode(0o644)).unwrap();
        fs::write(&hp, format!("{}\n", n0.node_hash)).unwrap();
        assert_both_verifiers_reject(&ws, &cache, &home, "stored_bare_cr");
    }

    // 2b. Node JSON structural mutations (positional after, omitted parent/before, kind={genesis:null}, arrays, -0)
    let json_muts: &[&str] = &[
        "pos_after",
        "omit_parent",
        "kind_obj",
        "root_arr",
        "delta_arr",
        "neg_zero",
    ];
    for mut_kind in json_muts {
        let (_tmp, ws, cache, home) = setup_ws(base_toml);
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        let h = fs::read_to_string(ws.join(".lenrek/HEAD"))
            .unwrap()
            .trim()
            .to_string();
        let np = ws.join(".lenrek/nodes").join(format!("{h}.json"));
        fs::set_permissions(&np, fs::Permissions::from_mode(0o644)).unwrap();
        let orig_txt = fs::read_to_string(&np).unwrap();
        let mut val: serde_json::Value = serde_json::from_str(&orig_txt).unwrap();
        let new_txt = match *mut_kind {
            "pos_after" => {
                val["after"] = serde_json::json!([0, ["ok"]]);
                serde_json::to_string(&val).unwrap()
            }
            "omit_parent" => {
                val.as_object_mut().unwrap().remove("parent");
                serde_json::to_string(&val).unwrap()
            }
            "kind_obj" => {
                val["kind"] = serde_json::json!({"genesis": null});
                serde_json::to_string(&val).unwrap()
            }
            "root_arr" => {
                let o = val.as_object().unwrap();
                serde_json::to_string(&serde_json::json!([
                    o["version"],
                    o["kind"],
                    o["parent"],
                    o.get("message").cloned().unwrap_or(serde_json::Value::Null),
                    o["w1"],
                    o["w2"],
                    o["l1"],
                    o["l2"],
                    o["before"],
                    o["after"],
                    o["confirmation"],
                    o["delta"],
                    o["node_hash"]
                ]))
                .unwrap()
            }
            "delta_arr" => {
                let d0 = val["delta"][0].clone();
                val["delta"] = serde_json::json!([[d0["path"], d0["old"], d0["new"]]]);
                serde_json::to_string(&val).unwrap()
            }
            "neg_zero" => orig_txt.replacen("\"energy\": 0", "\"energy\": -0", 1),
            _ => unreachable!(),
        };
        fs::write(&np, new_txt).unwrap();
        assert_both_verifiers_reject(&ws, &cache, &home, mut_kind);
    }

    // 2c. HEAD trailing \x1c rejected by BOTH
    {
        let (_tmp, ws, cache, home) = setup_ws(base_toml);
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        let hp = ws.join(".lenrek/HEAD");
        fs::set_permissions(&hp, fs::Permissions::from_mode(0o644)).unwrap();
        let h = fs::read_to_string(&hp).unwrap().trim().to_string();
        fs::write(&hp, format!("{h}\x1c\n")).unwrap();
        assert_both_verifiers_reject(&ws, &cache, &home, "head_1c");
    }

    // 2d. Symlinked .lenrek/objects and .lenrek/nodes rejected by BOTH
    for dir_name in ["objects", "nodes"] {
        let (tmp, ws, cache, home) = setup_ws(base_toml);
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        let ext = tmp.path().join(format!("ext_{dir_name}"));
        let orig = ws.join(".lenrek").join(dir_name);
        fs::rename(&orig, &ext).unwrap();
        std::os::unix::fs::symlink(&ext, &orig).unwrap();
        assert_both_verifiers_reject(&ws, &cache, &home, &format!("symlinked_{dir_name}"));
    }

    // 3. Positive compatibility check: embedded `\t` in invariant name (Tier-2 deferred D4) MUST still pass BOTH!
    let (_tmp_ok, ws_ok, cache_ok, home_ok) =
        setup_ws("[law]\n[[invariant]]\nname = \"ok\\t1\"\ncmd = [\"true\"]\nweight = 1\n");
    assert_eq!(
        run_lenrek(&ws_ok, &cache_ok, &home_ok, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    assert_eq!(
        run_lenrek(&ws_ok, &cache_ok, &home_ok, &["verify"], None)
            .status
            .code(),
        Some(0)
    );
    assert_eq!(run_verify_py(&ws_ok).status.code(), Some(0));
}

#[test]
fn t3_genesis_cas_rejects_concurrent_mutations_without_writing_head() {
    let base_toml = "[law]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n";

    // 1. API-level deterministic Genesis CAS rejections across 4 post-admit mutations:
    // added file, exec-bit flip, symlink retarget, and lenrek.toml edit.
    for mutation in ["add_file", "chmod_exec", "retarget_symlink", "edit_toml"] {
        let (_tmp, ws, _cache, _home) = setup_ws(base_toml);
        fs::write(ws.join("a.txt"), "alpha\n").unwrap();
        fs::write(ws.join("b.txt"), "beta\n").unwrap();
        std::os::unix::fs::symlink("a.txt", ws.join("link.txt")).unwrap();

        let (ws_dir, u0, spec) = scan_workspace(&ws).unwrap();
        let auth = authorize_law_amend(&spec, true).unwrap();
        let metrics = Metrics {
            energy: 0,
            passed: vec!["ok".to_string()],
        };
        let admitted = admit_genesis(&u0, &auth, metrics, None).unwrap();

        match mutation {
            "add_file" => fs::write(ws.join("extra.txt"), "race\n").unwrap(),
            "chmod_exec" => {
                fs::set_permissions(ws.join("a.txt"), fs::Permissions::from_mode(0o755)).unwrap()
            }
            "retarget_symlink" => {
                fs::remove_file(ws.join("link.txt")).unwrap();
                std::os::unix::fs::symlink("b.txt", ws.join("link.txt")).unwrap();
            }
            "edit_toml" => fs::write(
                ws.join("lenrek.toml"),
                "[law]\ntimeout_secs = 60\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n",
            )
            .unwrap(),
            _ => unreachable!(),
        }

        let err = commit_admitted(&ws, &ws_dir, &admitted, None)
            .expect_err(&format!("Genesis CAS must reject {mutation}"));
        assert!(
            matches!(err, LenrekError::Tampered(_)),
            "[{mutation}] expected Tampered, got {err:?}"
        );
        assert!(
            !ws.join(".lenrek/HEAD").exists(),
            "[{mutation}] HEAD must remain absent"
        );
        assert!(
            !ws.join(".lenrek/WAL").exists(),
            "[{mutation}] Genesis must not create WAL"
        );
    }

    // 2. Deterministic CLI test: wait for confirmation prompt on stderr (zero sleep), mutate ws, confirm.
    let (_tmp, ws, cache, home) = setup_ws(base_toml);
    fs::write(ws.join("a.txt"), "hi\n").unwrap();

    let mut child = Command::new(bin())
        .arg("init")
        .current_dir(&ws)
        .env("XDG_RUNTIME_DIR", &cache)
        .env("XDG_CACHE_HOME", &cache)
        .env("HOME", &home)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();

    let mut stderr_pipe = child.stderr.take().unwrap();
    let needle = b"Execute genesis invariants under this Law? [y/N]: ";
    let mut err_buf = Vec::new();
    let mut chunk = [0u8; 256];
    while !err_buf.windows(needle.len()).any(|w| w == needle) {
        let n = stderr_pipe.read(&mut chunk).unwrap();
        assert!(n > 0, "init exited before confirmation prompt");
        err_buf.extend_from_slice(&chunk[..n]);
    }

    // Mutate live workspace synchronously while init waits at the prompt, then confirm.
    fs::write(ws.join("extra.txt"), "concurrent\n").unwrap();
    fs::set_permissions(ws.join("a.txt"), fs::Permissions::from_mode(0o755)).unwrap();
    {
        let mut sin = child.stdin.take().unwrap();
        sin.write_all(b"y\n").unwrap();
    }
    let st = child.wait().unwrap();
    stderr_pipe.read_to_end(&mut err_buf).unwrap();
    let err_str = String::from_utf8_lossy(&err_buf);
    assert_eq!(st.code(), Some(1), "expected exit 1, stderr={err_str}");
    assert!(
        err_str.contains("REJECTED:") && err_str.contains("workspace changed during confirmation"),
        "expected M10 pre-probe rejection on workspace change during init confirm, stderr={err_str}"
    );
    assert!(!ws.join(".lenrek").exists());
    assert!(!ws.join(".lenrek/HEAD").exists());
    assert!(!ws.join(".lenrek/WAL").exists());

    // 3. Subsequent clean `lenrek init` on untouched workspace succeeds without WAL and passes both verifiers.
    let ok_init = run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"));
    assert_eq!(ok_init.status.code(), Some(0));
    assert!(ws.join(".lenrek/HEAD").exists());
    assert!(!ws.join(".lenrek/WAL").exists());
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["verify"], None)
            .status
            .code(),
        Some(0)
    );
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));
}

fn spawn_revert_until_prompt(
    ws: &Path,
    cache: &Path,
    home: &Path,
) -> (std::process::Child, std::process::ChildStderr, Vec<u8>) {
    let mut child = Command::new(bin())
        .arg("revert")
        .current_dir(ws)
        .env("XDG_RUNTIME_DIR", cache)
        .env("XDG_CACHE_HOME", cache)
        .env("HOME", home)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stderr_pipe = child.stderr.take().unwrap();
    let needle = b"[y/N]: ";
    let mut err_buf = Vec::new();
    let mut chunk = [0u8; 256];
    while !err_buf.windows(needle.len()).any(|w| w == needle) {
        let n = stderr_pipe.read(&mut chunk).unwrap();
        assert!(
            n > 0,
            "revert exited before prompt: {}",
            String::from_utf8_lossy(&err_buf)
        );
        err_buf.extend_from_slice(&chunk[..n]);
    }
    (child, stderr_pipe, err_buf)
}

fn finish_revert_prompt(
    mut child: std::process::Child,
    mut stderr_pipe: std::process::ChildStderr,
    mut err_buf: Vec<u8>,
) -> (Option<i32>, String) {
    {
        let mut sin = child.stdin.take().unwrap();
        sin.write_all(b"y\n").unwrap();
    }
    let st = child.wait().unwrap();
    stderr_pipe.read_to_end(&mut err_buf).unwrap();
    (st.code(), String::from_utf8_lossy(&err_buf).into_owned())
}

#[test]
fn t3_revert_toctou_unlocks_for_confirm_and_rejects_stale_confirmation() {
    let base_toml = "[law]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n";

    // 1. Concurrent HEAD change while revert waits at prompt:
    //    proves LOCK_EX is NOT held during confirm AND stale confirmation is rejected before WAL.
    {
        let (_tmp, ws, cache, home) = setup_ws(base_toml);
        fs::write(ws.join("a.txt"), "v1\n").unwrap();
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        assert_eq!(
            run_lenrek(
                &ws,
                &cache,
                &home,
                &[
                    "run",
                    "--trust-law",
                    "--collapse",
                    "ask",
                    "--",
                    "sh",
                    "-c",
                    "echo v2 > a.txt"
                ],
                Some("y\n")
            )
            .status
            .code(),
            Some(0)
        );
        let head_v2 = fs::read_to_string(ws.join(".lenrek/HEAD"))
            .unwrap()
            .trim()
            .to_string();

        let (child, stderr_pipe, err_buf) = spawn_revert_until_prompt(&ws, &cache, &home);
        let prompt_str = String::from_utf8_lossy(&err_buf).into_owned();
        assert!(
            prompt_str.contains(&format!("Revert HEAD {} ->", &head_v2[..12])),
            "{prompt_str}"
        );

        // Concurrent writer MUST succeed because LOCK_EX was released before prompt!
        let r3 = run_lenrek(
            &ws,
            &cache,
            &home,
            &[
                "run",
                "--trust-law",
                "--collapse",
                "ask",
                "--",
                "sh",
                "-c",
                "echo v3 > a.txt",
            ],
            Some("y\n"),
        );
        assert_eq!(
            r3.status.code(),
            Some(0),
            "LOCK_EX must not block writers during confirm"
        );
        let head_v3 = fs::read_to_string(ws.join(".lenrek/HEAD"))
            .unwrap()
            .trim()
            .to_string();
        assert_ne!(head_v2, head_v3);

        let (code, err) = finish_revert_prompt(child, stderr_pipe, err_buf);
        assert_eq!(code, Some(1), "stale revert must reject: {err}");
        assert!(err.contains("re-run `lenrek revert` to confirm"), "{err}");
        assert_eq!(
            fs::read_to_string(ws.join(".lenrek/HEAD")).unwrap().trim(),
            head_v3
        );
        assert_eq!(fs::read_to_string(ws.join("a.txt")).unwrap(), "v3\n");
        assert!(!ws.join(".lenrek/WAL").exists());
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["verify"], None)
                .status
                .code(),
            Some(0)
        );
        assert_eq!(run_verify_py(&ws).status.code(), Some(0));
    }

    // 2. LawStep ignored-file collision during `[y/N]` (A07): edit to ignored file must NOT be clobbered.
    {
        let (_tmp, ws, cache, home) = setup_ws(base_toml);
        fs::write(ws.join("secret.txt"), "v1\n").unwrap();
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        assert_eq!(
            run_lenrek(
                &ws, &cache, &home,
                &["amend", "--", "sh", "-c", "printf '[law]\\nignore_names = [\"secret.txt\"]\\n[[invariant]]\\nname = \"ok\"\\ncmd = [\"true\"]\\nweight = 1\\n' > lenrek.toml"],
                Some("y\n"),
            ).status.code(),
            Some(0)
        );
        let head_amend = fs::read_to_string(ws.join(".lenrek/HEAD"))
            .unwrap()
            .trim()
            .to_string();

        let (child, stderr_pipe, err_buf) = spawn_revert_until_prompt(&ws, &cache, &home);
        fs::write(ws.join("secret.txt"), "PRECIOUS_USER_EDIT\n").unwrap();

        let (code, err) = finish_revert_prompt(child, stderr_pipe, err_buf);
        assert_eq!(
            code,
            Some(1),
            "LawStep ignored-file TOCTOU must reject: {err}"
        );
        assert_eq!(
            fs::read_to_string(ws.join("secret.txt")).unwrap(),
            "PRECIOUS_USER_EDIT\n"
        );
        assert_eq!(
            fs::read_to_string(ws.join(".lenrek/HEAD")).unwrap().trim(),
            head_amend
        );
        assert!(!ws.join(".lenrek/WAL").exists());
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["verify"], None)
                .status
                .code(),
            Some(0)
        );
        assert_eq!(run_verify_py(&ws).status.code(), Some(0));
    }

    // 3. External edit to tracked file during `[y/N]`: must reject before WAL and leave HEAD unchanged.
    {
        let (_tmp, ws, cache, home) = setup_ws(base_toml);
        fs::write(ws.join("a.txt"), "v1\n").unwrap();
        fs::write(ws.join("other.txt"), "o1\n").unwrap();
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        assert_eq!(
            run_lenrek(
                &ws,
                &cache,
                &home,
                &[
                    "run",
                    "--trust-law",
                    "--collapse",
                    "ask",
                    "--",
                    "sh",
                    "-c",
                    "echo v2 > a.txt"
                ],
                Some("y\n")
            )
            .status
            .code(),
            Some(0)
        );
        let head_v2 = fs::read_to_string(ws.join(".lenrek/HEAD"))
            .unwrap()
            .trim()
            .to_string();

        let (child, stderr_pipe, err_buf) = spawn_revert_until_prompt(&ws, &cache, &home);
        fs::write(ws.join("other.txt"), "external_edit\n").unwrap();

        let (code, err) = finish_revert_prompt(child, stderr_pipe, err_buf);
        assert_eq!(code, Some(1), "external tracked edit must reject: {err}");
        assert_eq!(
            fs::read_to_string(ws.join(".lenrek/HEAD")).unwrap().trim(),
            head_v2
        );
        assert_eq!(fs::read_to_string(ws.join("a.txt")).unwrap(), "v2\n");
        assert_eq!(
            fs::read_to_string(ws.join("other.txt")).unwrap(),
            "external_edit\n"
        );
        assert!(!ws.join(".lenrek/WAL").exists());
    }

    // 4. Dry-run zero-write preservation (chmod 0500 .lenrek) + keep-ignored preservation on clean revert.
    {
        let (_tmp, ws, cache, home) = setup_ws(
            "[law]\nignore_names = [\"ign.txt\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n",
        );
        fs::write(ws.join("ign.txt"), "keep_me\n").unwrap();
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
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
                    &format!("printf '{base_toml}' > lenrek.toml")
                ],
                Some("y\n")
            )
            .status
            .code(),
            Some(0)
        );

        let store_dir = ws.join(".lenrek");
        fs::set_permissions(&store_dir, fs::Permissions::from_mode(0o500)).unwrap();
        let dry = run_lenrek(&ws, &cache, &home, &["revert", "--collapse", "never"], None);
        fs::set_permissions(&store_dir, fs::Permissions::from_mode(0o700)).unwrap();
        assert_eq!(
            dry.status.code(),
            Some(0),
            "dry-run revert must remain zero-write"
        );

        let clean = run_lenrek(&ws, &cache, &home, &["revert"], Some("y\n"));
        assert_eq!(clean.status.code(), Some(0));
        assert_eq!(fs::read_to_string(ws.join("ign.txt")).unwrap(), "keep_me\n");
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["verify"], None)
                .status
                .code(),
            Some(0)
        );
        assert_eq!(run_verify_py(&ws).status.code(), Some(0));
    }
}

fn copy_dir_all(src: &Path, dst: &Path) {
    fs::create_dir_all(dst).unwrap();
    for entry in fs::read_dir(src).unwrap() {
        let entry = entry.unwrap();
        let ty = entry.file_type().unwrap();
        let target = dst.join(entry.file_name());
        if ty.is_dir() {
            copy_dir_all(&entry.path(), &target);
            if let Ok(meta) = fs::symlink_metadata(entry.path()) {
                let _ = fs::set_permissions(&target, meta.permissions());
            }
        } else if ty.is_symlink() {
            let link_target = fs::read_link(entry.path()).unwrap();
            std::os::unix::fs::symlink(link_target, &target).unwrap();
        } else {
            if let Ok(m) = fs::symlink_metadata(&target) {
                let mut p = m.permissions();
                p.set_mode(0o644);
                let _ = fs::set_permissions(&target, p);
            }
            fs::copy(entry.path(), &target).unwrap();
            if let Ok(meta) = fs::symlink_metadata(entry.path()) {
                let _ = fs::set_permissions(&target, meta.permissions());
            }
        }
    }
}

#[test]
fn t3_wal_recovery_phases_idempotency_and_keep_ignored() {
    let toml_v1 = "[law]\nignore_names = [\"ign.txt\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n";
    let toml_v3 = "[law]\nignore_names = [\"ign.txt\", \"extra_ign.txt\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n";

    let (base_tmp, ws, cache, home) = setup_ws(toml_v1);
    fs::write(ws.join("ign.txt"), "keep_v1\n").unwrap();
    fs::write(ws.join("flip"), "was_file\n").unwrap();
    fs::write(ws.join("extra_ign.txt"), "tracked_v1\n").unwrap();
    fs::write(ws.join("a.txt"), "v1\n").unwrap();

    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    let head_v1 = fs::read_to_string(ws.join(".lenrek/HEAD"))
        .unwrap()
        .trim()
        .to_string();
    let snap_v1 = base_tmp.path().join("snap_v1");
    copy_dir_all(&ws, &snap_v1);

    assert_eq!(
        run_lenrek(
            &ws,
            &cache,
            &home,
            &[
                "run",
                "--trust-law",
                "--",
                "sh",
                "-c",
                "rm flip && mkdir -p flip deep/sub && printf 'nested\\n' > flip/leaf.txt && chmod 755 flip/leaf.txt && printf 'deep\\n' > deep/sub/file.txt && printf 'v2\\n' > a.txt"
            ],
            Some("y\n")
        )
        .status
        .code(),
        Some(0)
    );
    let head_v2 = fs::read_to_string(ws.join(".lenrek/HEAD"))
        .unwrap()
        .trim()
        .to_string();
    let nodes_v2 = SafeDir::open_root(&ws)
        .unwrap()
        .open_subdir(".lenrek/nodes")
        .unwrap();
    let node_v2 = load_node(&nodes_v2, &head_v2).unwrap();
    let snap_v2 = base_tmp.path().join("snap_v2");
    copy_dir_all(&ws, &snap_v2);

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
                "printf '[law]\\nignore_names = [\"ign.txt\", \"extra_ign.txt\"]\\n[[invariant]]\\nname = \"ok\"\\ncmd = [\"true\"]\\nweight = 1\\n' > lenrek.toml"
            ],
            Some("y\n")
        )
        .status
        .code(),
        Some(0)
    );
    let head_v3 = fs::read_to_string(ws.join(".lenrek/HEAD"))
        .unwrap()
        .trim()
        .to_string();
    let nodes_v3 = SafeDir::open_root(&ws)
        .unwrap()
        .open_subdir(".lenrek/nodes")
        .unwrap();
    let node_v3 = load_node(&nodes_v3, &head_v3).unwrap();
    let snap_v3 = base_tmp.path().join("snap_v3");
    copy_dir_all(&ws, &snap_v3);
    assert_eq!(fs::read_to_string(ws.join("lenrek.toml")).unwrap(), toml_v3);

    let write_wal = |case_ws: &Path, wal: &WalEntry| {
        let store = SafeDir::open_root(case_ws)
            .unwrap()
            .open_subdir(".lenrek")
            .unwrap();
        let bytes = serde_json::to_vec_pretty(wal).unwrap();
        write_atomic_fsync(&store.fd, "WAL", &bytes, 0o600).unwrap();
    };

    // Case A (F2/F3/F5 + F8 rollback): HEAD == head_v1, active WAL(target = head_v2), partial disk + keep-ignored.
    {
        let tmp = TempDir::new().unwrap();
        let cws = tmp.path().join("ws");
        copy_dir_all(&snap_v1, &cws);
        // Copy objects + node_v2 so WAL delta is backed by local store as during real commit.
        copy_dir_all(
            &snap_v2.join(".lenrek/objects"),
            &cws.join(".lenrek/objects"),
        );
        copy_dir_all(&snap_v2.join(".lenrek/nodes"), &cws.join(".lenrek/nodes"));

        // Partial mid-apply workspace (F3): dir/file flip halfway done + partial edits + keep-ignored intact.
        fs::remove_file(cws.join("flip")).unwrap();
        fs::create_dir_all(cws.join("flip")).unwrap();
        fs::write(cws.join("flip/leaf.txt"), "nested\n").unwrap();
        fs::create_dir_all(cws.join("deep/sub")).unwrap();
        fs::write(cws.join("deep/sub/file.txt"), "deep\n").unwrap();
        fs::write(cws.join("a.txt"), "partial\n").unwrap();

        let wal = WalEntry {
            target_head: Some(head_v2.clone()),
            delta: node_v2.delta.clone(),
        };
        write_wal(&cws, &wal);

        let safe = SafeDir::open_root(&cws).unwrap();
        assert!(recover_wal_if_present(&cws, &safe).unwrap());
        assert!(!cws.join(".lenrek/WAL").exists());
        assert_eq!(
            fs::read_to_string(cws.join(".lenrek/HEAD")).unwrap().trim(),
            head_v1
        );
        assert_eq!(fs::read_to_string(cws.join("flip")).unwrap(), "was_file\n");
        assert!(!cws.join("deep").exists());
        assert_eq!(fs::read_to_string(cws.join("a.txt")).unwrap(), "v1\n");
        assert_eq!(
            fs::read_to_string(cws.join("ign.txt")).unwrap(),
            "keep_v1\n"
        );
        assert_eq!(
            run_lenrek(&cws, &cache, &home, &["verify"], None)
                .status
                .code(),
            Some(0)
        );
        assert_eq!(run_verify_py(&cws).status.code(), Some(0));

        // F8: repeated recovery when clean returns Ok(false), and repeated active-WAL rollback is idempotent.
        assert!(!recover_wal_if_present(&cws, &safe).unwrap());
        write_wal(&cws, &wal);
        assert!(recover_wal_if_present(&cws, &safe).unwrap());
        assert!(!cws.join(".lenrek/WAL").exists());
        assert_eq!(fs::read_to_string(cws.join("flip")).unwrap(), "was_file\n");
        assert_eq!(
            fs::read_to_string(cws.join("ign.txt")).unwrap(),
            "keep_v1\n"
        );
        assert_eq!(run_verify_py(&cws).status.code(), Some(0));
    }

    // Case B (F6a/F7 + F8 forward replay): HEAD persisted at head_v2, WAL still present (unlink/dir fsync failed).
    {
        let tmp = TempDir::new().unwrap();
        let cws = tmp.path().join("ws");
        copy_dir_all(&snap_v2, &cws);
        fs::write(cws.join("a.txt"), "stale_before_replay\n").unwrap();
        fs::remove_file(cws.join("deep/sub/file.txt")).unwrap();
        fs::write(cws.join("ign.txt"), "keep_v2\n").unwrap();

        let wal = WalEntry {
            target_head: Some(head_v2.clone()),
            delta: node_v2.delta.clone(),
        };
        write_wal(&cws, &wal);

        let safe = SafeDir::open_root(&cws).unwrap();
        assert!(recover_wal_if_present(&cws, &safe).unwrap());
        assert!(!cws.join(".lenrek/WAL").exists());
        assert_eq!(
            fs::read_to_string(cws.join(".lenrek/HEAD")).unwrap().trim(),
            head_v2
        );
        assert_eq!(fs::read_to_string(cws.join("a.txt")).unwrap(), "v2\n");
        assert_eq!(
            fs::read_to_string(cws.join("flip/leaf.txt")).unwrap(),
            "nested\n"
        );
        assert_eq!(
            fs::symlink_metadata(cws.join("flip/leaf.txt"))
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o755
        );
        assert_eq!(
            fs::read_to_string(cws.join("deep/sub/file.txt")).unwrap(),
            "deep\n"
        );
        assert_eq!(
            fs::read_to_string(cws.join("ign.txt")).unwrap(),
            "keep_v2\n"
        );
        assert_eq!(
            run_lenrek(&cws, &cache, &home, &["verify"], None)
                .status
                .code(),
            Some(0)
        );
        assert_eq!(run_verify_py(&cws).status.code(), Some(0));

        // F8 forward idempotency.
        assert!(!recover_wal_if_present(&cws, &safe).unwrap());
        write_wal(&cws, &wal);
        assert!(recover_wal_if_present(&cws, &safe).unwrap());
        assert_eq!(
            fs::read_to_string(cws.join("ign.txt")).unwrap(),
            "keep_v2\n"
        );
        assert_eq!(run_verify_py(&cws).status.code(), Some(0));
    }

    // Case C (F6b): W is at U_2, HEAD rename dropped (still head_v1), WAL(target = head_v2) -> rolls back to U_1.
    {
        let tmp = TempDir::new().unwrap();
        let cws = tmp.path().join("ws");
        copy_dir_all(&snap_v2, &cws);
        fs::write(cws.join(".lenrek/HEAD"), format!("{head_v1}\n")).unwrap();
        fs::write(cws.join("ign.txt"), "keep_f6b\n").unwrap();

        let wal = WalEntry {
            target_head: Some(head_v2.clone()),
            delta: node_v2.delta.clone(),
        };
        write_wal(&cws, &wal);

        let safe = SafeDir::open_root(&cws).unwrap();
        assert!(recover_wal_if_present(&cws, &safe).unwrap());
        assert!(!cws.join(".lenrek/WAL").exists());
        assert_eq!(
            fs::read_to_string(cws.join(".lenrek/HEAD")).unwrap().trim(),
            head_v1
        );
        assert_eq!(fs::read_to_string(cws.join("flip")).unwrap(), "was_file\n");
        assert!(!cws.join("deep").exists());
        assert_eq!(fs::read_to_string(cws.join("a.txt")).unwrap(), "v1\n");
        assert_eq!(
            fs::read_to_string(cws.join("ign.txt")).unwrap(),
            "keep_f6b\n"
        );
        assert_eq!(
            run_lenrek(&cws, &cache, &home, &["verify"], None)
                .status
                .code(),
            Some(0)
        );
        assert_eq!(run_verify_py(&cws).status.code(), Some(0));
    }

    // Case D: keep-ignored across LawStep (head_v2 -> head_v3) in BOTH recovery directions.
    {
        // D1: Forward replay (HEAD == head_v3) preserves newly-ignored extra_ign.txt and ign.txt.
        let tmp_fwd = TempDir::new().unwrap();
        let cws_fwd = tmp_fwd.path().join("ws");
        copy_dir_all(&snap_v3, &cws_fwd);
        fs::write(cws_fwd.join("ign.txt"), "keep_fwd\n").unwrap();
        fs::write(cws_fwd.join("extra_ign.txt"), "user_kept_ignored\n").unwrap();
        write_wal(
            &cws_fwd,
            &WalEntry {
                target_head: Some(head_v3.clone()),
                delta: node_v3.delta.clone(),
            },
        );
        let safe_fwd = SafeDir::open_root(&cws_fwd).unwrap();
        assert!(recover_wal_if_present(&cws_fwd, &safe_fwd).unwrap());
        assert_eq!(
            fs::read_to_string(cws_fwd.join("ign.txt")).unwrap(),
            "keep_fwd\n"
        );
        assert_eq!(
            fs::read_to_string(cws_fwd.join("extra_ign.txt")).unwrap(),
            "user_kept_ignored\n"
        );
        assert_eq!(
            run_lenrek(&cws_fwd, &cache, &home, &["verify"], None)
                .status
                .code(),
            Some(0)
        );
        assert_eq!(run_verify_py(&cws_fwd).status.code(), Some(0));

        // D2: Rollback (HEAD == head_v2) restores newly-unignored extra_ign.txt while leaving ign.txt untouched.
        let tmp_back = TempDir::new().unwrap();
        let cws_back = tmp_back.path().join("ws");
        copy_dir_all(&snap_v2, &cws_back);
        copy_dir_all(
            &snap_v3.join(".lenrek/objects"),
            &cws_back.join(".lenrek/objects"),
        );
        copy_dir_all(
            &snap_v3.join(".lenrek/nodes"),
            &cws_back.join(".lenrek/nodes"),
        );
        fs::write(cws_back.join("lenrek.toml"), toml_v3).unwrap();
        fs::remove_file(cws_back.join("extra_ign.txt")).unwrap();
        fs::write(cws_back.join("ign.txt"), "keep_back\n").unwrap();
        write_wal(
            &cws_back,
            &WalEntry {
                target_head: Some(head_v3.clone()),
                delta: node_v3.delta.clone(),
            },
        );
        let safe_back = SafeDir::open_root(&cws_back).unwrap();
        assert!(recover_wal_if_present(&cws_back, &safe_back).unwrap());
        assert_eq!(
            fs::read_to_string(cws_back.join(".lenrek/HEAD"))
                .unwrap()
                .trim(),
            head_v2
        );
        assert_eq!(
            fs::read_to_string(cws_back.join("extra_ign.txt")).unwrap(),
            "tracked_v1\n"
        );
        assert_eq!(
            fs::read_to_string(cws_back.join("ign.txt")).unwrap(),
            "keep_back\n"
        );
        assert_eq!(
            run_lenrek(&cws_back, &cache, &home, &["verify"], None)
                .status
                .code(),
            Some(0)
        );
        assert_eq!(run_verify_py(&cws_back).status.code(), Some(0));
    }

    // Case E: target_head: None guard (no false forward when HEAD missing) + F4 post-apply mismatch rollback.
    {
        // E1: target_head: None with missing HEAD must invert delta (not match None == None).
        let tmp = TempDir::new().unwrap();
        let cws = tmp.path().join("ws");
        copy_dir_all(&snap_v1, &cws);
        fs::remove_file(cws.join(".lenrek/HEAD")).unwrap();
        fs::write(cws.join("a.txt"), "dirty_v2\n").unwrap();
        fs::write(cws.join("extra.txt"), "should_be_removed\n").unwrap();
        fs::write(cws.join("ign.txt"), "keep_none\n").unwrap();

        let (_, u1, _) = scan_workspace(&snap_v1).unwrap();
        let mut u2 = u1.clone();
        u2.insert(
            "extra.txt".into(),
            Entry::File {
                sha256: hash_blob(b"should_be_removed\n"),
                exec: false,
            },
        );
        let entry_a = Entry::File {
            sha256: hash_blob(b"v1\n"),
            exec: false,
        };
        let entry_dirty = Entry::File {
            sha256: hash_blob(b"dirty_v2\n"),
            exec: false,
        };
        let wal = WalEntry {
            target_head: None,
            delta: vec![
                DeltaEntry {
                    path: "a.txt".into(),
                    old: Some(entry_a),
                    new: Some(entry_dirty),
                },
                DeltaEntry {
                    path: "extra.txt".into(),
                    old: None,
                    new: u2.get("extra.txt").cloned(),
                },
            ],
        };
        write_wal(&cws, &wal);

        let safe = SafeDir::open_root(&cws).unwrap();
        assert!(recover_wal_if_present(&cws, &safe).unwrap());
        assert!(!cws.join(".lenrek/WAL").exists());
        assert_eq!(fs::read_to_string(cws.join("a.txt")).unwrap(), "v1\n");
        assert!(!cws.join("extra.txt").exists());
        assert_eq!(
            fs::read_to_string(cws.join("ign.txt")).unwrap(),
            "keep_none\n"
        );

        // E2: F4 post-commit world mismatch triggers inline rollback and cleans WAL.
        let tmp_f4 = TempDir::new().unwrap();
        let cws_f4 = tmp_f4.path().join("ws");
        copy_dir_all(&snap_v1, &cws_f4);
        fs::write(cws_f4.join("ign.txt"), "keep_f4\n").unwrap();

        let cand = tmp_f4.path().join("cand");
        copy_dir_all(&snap_v1, &cand);
        fs::write(cand.join("a.txt"), "candidate_v2\n").unwrap();

        let (_, _, _, verified) = load_verified_baseline(&cws_f4).unwrap();
        let (_, u_cand, law_cand) = scan_workspace(&cand).unwrap();
        let auth = authorize_world_law(verified.baseline(), &law_cand, true).unwrap();
        let outcome = admit_world_step(
            verified.baseline(),
            &u_cand,
            &auth,
            Metrics {
                energy: 0,
                passed: vec!["ok".into()],
            },
            CollapseMode::Ask,
            || Ok(true),
            Some("f4".into()),
        )
        .unwrap();
        let mut admitted = match outcome {
            WorldOutcome::Admitted(step) => *step,
            other => panic!("expected Admitted, got {other:?}"),
        };
        admitted.next_tree.remove("a.txt");

        let cand_dir = SafeDir::open_root(&cand).unwrap();
        let err = commit_admitted(
            &cws_f4,
            &cand_dir,
            &admitted,
            Some((
                verified.baseline().world_hash(),
                verified.baseline().law_hash(),
                &head_v1,
            )),
        )
        .unwrap_err();
        assert!(
            matches!(err, LenrekError::Tampered(ref m) if m.contains("post-commit world mismatch")),
            "unexpected F4 error: {err:?}"
        );
        assert!(!cws_f4.join(".lenrek/WAL").exists());
        assert_eq!(
            fs::read_to_string(cws_f4.join(".lenrek/HEAD"))
                .unwrap()
                .trim(),
            head_v1
        );
        assert_eq!(fs::read_to_string(cws_f4.join("a.txt")).unwrap(), "v1\n");
        assert_eq!(
            fs::read_to_string(cws_f4.join("ign.txt")).unwrap(),
            "keep_f4\n"
        );
        assert_eq!(
            run_lenrek(&cws_f4, &cache, &home, &["verify"], None)
                .status
                .code(),
            Some(0)
        );
        assert_eq!(run_verify_py(&cws_f4).status.code(), Some(0));
    }
}

fn wait_for_flock_waiter(
    child: &mut std::process::Child,
    lock_ino: u64,
    access: &str,
    timeout: std::time::Duration,
) {
    let pid_str = child.id().to_string();
    let ino_suffix = format!(":{lock_ino}");
    let deadline = std::time::Instant::now() + timeout;
    loop {
        if let Some(status) = child.try_wait().unwrap() {
            panic!(
                "child pid {pid_str} exited early ({status}) before waiting on {access} flock inode {lock_ino}"
            );
        }
        let locks = fs::read_to_string("/proc/locks").expect("read /proc/locks");
        let is_waiting = locks.lines().any(|line| {
            let parts: Vec<&str> = line.split_whitespace().collect();
            parts.len() >= 7
                && parts[1] == "->"
                && parts[2] == "FLOCK"
                && parts[4] == access
                && parts[5] == pid_str
                && parts[6].ends_with(&ino_suffix)
        });
        if is_waiting {
            assert!(
                child.try_wait().unwrap().is_none(),
                "child pid {pid_str} exited unexpectedly while queued on {access} flock"
            );
            return;
        }
        if std::time::Instant::now() >= deadline {
            let _ = child.kill();
            let _ = child.wait();
            panic!(
                "timed out waiting for pid {pid_str} to block on {access} flock inode {lock_ino}; /proc/locks:\n{locks}"
            );
        }
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
}

fn has_active_flock(lock_ino: u64) -> bool {
    let ino_suffix = format!(":{lock_ino}");
    let locks = fs::read_to_string("/proc/locks").expect("read /proc/locks");
    locks.lines().any(|line| {
        let parts: Vec<&str> = line.split_whitespace().collect();
        parts.len() >= 6 && parts[1] == "FLOCK" && parts[5].ends_with(&ino_suffix)
    })
}

fn wait_for_child_with_timeout(
    mut child: std::process::Child,
    timeout: std::time::Duration,
) -> Output {
    let deadline = std::time::Instant::now() + timeout;
    loop {
        if child.try_wait().unwrap().is_some() {
            return child.wait_with_output().unwrap();
        }
        if std::time::Instant::now() >= deadline {
            let _ = child.kill();
            let out = child.wait_with_output().unwrap();
            panic!(
                "timed out waiting for child process; stdout={} stderr={}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
        }
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
}

#[test]
fn t3_verify_reader_lock_sh_writer_coordination_replay_unlock_and_readonly() {
    let base_toml = "[law]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n";
    let guard_timeout = std::time::Duration::from_secs(10);

    // 1. Writer LOCK_EX blocks both `lenrek verify` and `verify.py` at flock(LOCK_SH) before scanning
    //    (observed via /proc/locks wait queue), and reader LOCK_SH blocks `lenrek run` at flock(LOCK_EX).
    {
        let (_tmp, ws, cache, home) = setup_ws(base_toml);
        fs::write(ws.join("a.txt"), "v1\n").unwrap();
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        let head_v1 = fs::read_to_string(ws.join(".lenrek/HEAD"))
            .unwrap()
            .trim()
            .to_string();
        let lock_ino = fs::metadata(ws.join(".lenrek/LOCK")).unwrap().ino();

        let store = SafeDir::open_root(&ws)
            .unwrap()
            .open_subdir(".lenrek")
            .unwrap();
        let writer_lock = lock_exclusive(&store, "LOCK").unwrap();

        // Simulate mid-transaction torn state while LOCK_EX is held.
        fs::write(ws.join(".lenrek/WAL"), "{\"torn\":true}").unwrap();
        fs::write(ws.join("a.txt"), "torn_mid_write\n").unwrap();

        let mut rust_reader = Command::new(bin())
            .args(["verify"])
            .current_dir(&ws)
            .env("XDG_RUNTIME_DIR", &cache)
            .env("XDG_CACHE_HOME", &cache)
            .env("HOME", &home)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn rust verify");
        let mut py_reader = Command::new("python3")
            .arg(verify_py())
            .arg(&ws)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn verify.py");

        // Observe in kernel /proc/locks that BOTH readers reached flock(LOCK_SH) and are queued on LOCK_EX.
        wait_for_flock_waiter(&mut rust_reader, lock_ino, "READ", guard_timeout);
        wait_for_flock_waiter(&mut py_reader, lock_ino, "READ", guard_timeout);
        assert!(rust_reader.try_wait().unwrap().is_none());
        assert!(py_reader.try_wait().unwrap().is_none());

        // Finish write cleanly and release LOCK_EX -> both readers unblock and observe the clean snapshot.
        fs::remove_file(ws.join(".lenrek/WAL")).unwrap();
        fs::write(ws.join("a.txt"), "v1\n").unwrap();
        drop(writer_lock);

        let r_out = wait_for_child_with_timeout(rust_reader, guard_timeout);
        let p_out = wait_for_child_with_timeout(py_reader, guard_timeout);
        assert_eq!(
            r_out.status.code(),
            Some(0),
            "rust verify failed: {}",
            String::from_utf8_lossy(&r_out.stderr)
        );
        assert_eq!(
            p_out.status.code(),
            Some(0),
            "verify.py failed: {}",
            String::from_utf8_lossy(&p_out.stderr)
        );
        let expected_banner = format!("VERIFIED 1 nodes HEAD={}", &head_v1[..12]);
        assert!(String::from_utf8_lossy(&r_out.stdout).contains(&expected_banner));
        assert!(String::from_utf8_lossy(&p_out.stdout).contains(&expected_banner));

        // Reverse direction: reader holding LOCK_SH blocks concurrent writer (`lenrek run`) at flock(LOCK_EX).
        let reader_lock = lock_shared_existing(&store, "LOCK")
            .unwrap()
            .expect("LOCK must exist");
        let mut writer_child = Command::new(bin())
            .args([
                "run",
                "--trust-law",
                "--",
                "sh",
                "-c",
                "printf 'after_reader\\n' > a.txt",
            ])
            .current_dir(&ws)
            .env("XDG_RUNTIME_DIR", &cache)
            .env("XDG_CACHE_HOME", &cache)
            .env("HOME", &home)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn lenrek run");
        writer_child
            .stdin
            .take()
            .unwrap()
            .write_all(b"y\n")
            .unwrap();

        wait_for_flock_waiter(&mut writer_child, lock_ino, "WRITE", guard_timeout);
        assert!(writer_child.try_wait().unwrap().is_none());
        assert_eq!(fs::read_to_string(ws.join("a.txt")).unwrap(), "v1\n");
        assert_eq!(
            fs::read_to_string(ws.join(".lenrek/HEAD")).unwrap().trim(),
            head_v1
        );
        assert!(!ws.join(".lenrek/WAL").exists());
        let has_stage = fs::read_dir(ws.join(".lenrek/tmp")).unwrap().any(|e| {
            e.unwrap()
                .file_name()
                .to_string_lossy()
                .starts_with("stage-")
        });
        assert!(
            !has_stage,
            "writer must not advance to commit staging while blocked on LOCK_SH"
        );

        drop(reader_lock);
        let w_out = wait_for_child_with_timeout(writer_child, guard_timeout);
        assert_eq!(
            w_out.status.code(),
            Some(0),
            "writer failed after LOCK_SH release: {}",
            String::from_utf8_lossy(&w_out.stderr)
        );
        assert_eq!(
            fs::read_to_string(ws.join("a.txt")).unwrap(),
            "after_reader\n"
        );
        assert_eq!(fs::read_dir(ws.join(".lenrek/tmp")).unwrap().count(), 0);
    }

    // 2. `verify --replay` uses the single verified chain and releases LOCK_SH before running probes.
    {
        let ipc_tmp = TempDir::new().unwrap();
        let ipc = ipc_tmp.path();
        let hold_f = ipc.join("hold_probe");
        let started_f = ipc.join("probe_started");
        let release_f = ipc.join("release_probe");
        let probe_sh = format!(
            "if [ -f '{}' ]; then : > '{}'; while [ ! -f '{}' ]; do sleep 0.02; done; fi",
            hold_f.display(),
            started_f.display(),
            release_f.display()
        );
        let replay_toml = format!(
            "[law]\nrw_allow = [\"{}\"]\n[[invariant]]\nname = \"gate\"\ncmd = [\"sh\", \"-c\", \"{}\"]\nweight = 1\n",
            ipc.display(),
            probe_sh
        );
        let (_tmp, ws, cache, home) = setup_ws(&replay_toml);
        fs::write(ws.join("a.txt"), "v1\n").unwrap();
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        let head_v1 = fs::read_to_string(ws.join(".lenrek/HEAD"))
            .unwrap()
            .trim()
            .to_string();
        let lock_ino = fs::metadata(ws.join(".lenrek/LOCK")).unwrap().ino();

        // Arm the probe gate and spawn `lenrek verify --replay --trust-law`.
        fs::write(&hold_f, "1").unwrap();
        let replay_child = Command::new(bin())
            .args(["verify", "--replay", "--trust-law"])
            .current_dir(&ws)
            .env("XDG_RUNTIME_DIR", &cache)
            .env("XDG_CACHE_HOME", &cache)
            .env("HOME", &home)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn verify --replay");

        let deadline = std::time::Instant::now() + guard_timeout;
        while !started_f.exists() {
            assert!(
                std::time::Instant::now() < deadline,
                "timed out waiting for replay probe to start"
            );
            std::thread::sleep(std::time::Duration::from_millis(10));
        }

        // Verify in /proc/locks that LOCK_SH is ALREADY released before probes execute,
        // and confirm a concurrent `lenrek run` writer commits v2 without blocking.
        assert!(
            !has_active_flock(lock_ino),
            "verify --replay must release LOCK_SH before running probes"
        );
        fs::remove_file(&hold_f).unwrap();
        let run_out = run_lenrek(
            &ws,
            &cache,
            &home,
            &[
                "run",
                "--trust-law",
                "--",
                "sh",
                "-c",
                "printf 'v2\\n' > a.txt",
            ],
            Some("y\n"),
        );
        assert_eq!(
            run_out.status.code(),
            Some(0),
            "concurrent writer must NOT be blocked by verify --replay probes: {}",
            String::from_utf8_lossy(&run_out.stderr)
        );
        let head_v2 = fs::read_to_string(ws.join(".lenrek/HEAD"))
            .unwrap()
            .trim()
            .to_string();
        assert_ne!(head_v1, head_v2);

        // Release replay probe and verify it completed against the verified v1 snapshot.
        fs::write(&release_f, "1").unwrap();
        let replay_out = wait_for_child_with_timeout(replay_child, guard_timeout);
        assert_eq!(
            replay_out.status.code(),
            Some(0),
            "verify --replay failed: {}",
            String::from_utf8_lossy(&replay_out.stderr)
        );
        let replay_stdout = String::from_utf8_lossy(&replay_out.stdout);
        assert!(
            replay_stdout.contains(&format!("VERIFIED 1 nodes HEAD={}", &head_v1[..12])),
            "expected v1 snapshot banner, got: {replay_stdout}"
        );
    }

    // 3. Zero-write on read-only `.lenrek` (with 0400 LOCK and without LOCK) + symlink LOCK rejection.
    {
        let (_tmp, ws, cache, home) = setup_ws(base_toml);
        fs::write(ws.join("a.txt"), "v1\n").unwrap();
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );

        let store_p = ws.join(".lenrek");
        let lock_p = store_p.join("LOCK");
        let nodes_p = store_p.join("nodes");
        let objs_p = store_p.join("objects");

        // 3a: Read-only store (0500) + read-only LOCK (0400).
        fs::set_permissions(&lock_p, fs::Permissions::from_mode(0o400)).unwrap();
        fs::set_permissions(&nodes_p, fs::Permissions::from_mode(0o500)).unwrap();
        fs::set_permissions(&objs_p, fs::Permissions::from_mode(0o500)).unwrap();
        fs::set_permissions(&store_p, fs::Permissions::from_mode(0o500)).unwrap();

        let r1 = run_lenrek(&ws, &cache, &home, &["verify"], None);
        let p1 = run_verify_py(&ws);

        fs::set_permissions(&store_p, fs::Permissions::from_mode(0o700)).unwrap();
        fs::set_permissions(&nodes_p, fs::Permissions::from_mode(0o700)).unwrap();
        fs::set_permissions(&objs_p, fs::Permissions::from_mode(0o700)).unwrap();
        fs::set_permissions(&lock_p, fs::Permissions::from_mode(0o600)).unwrap();

        assert_eq!(
            r1.status.code(),
            Some(0),
            "lenrek verify failed on ro store with 0400 LOCK: {}",
            String::from_utf8_lossy(&r1.stderr)
        );
        assert_eq!(
            p1.status.code(),
            Some(0),
            "verify.py failed on ro store with 0400 LOCK: {}",
            String::from_utf8_lossy(&p1.stderr)
        );

        // 3b: Read-only store (0500) WITHOUT LOCK -> zero-write, succeeds without creating LOCK.
        fs::remove_file(&lock_p).unwrap();
        fs::set_permissions(&store_p, fs::Permissions::from_mode(0o500)).unwrap();

        let r2 = run_lenrek(&ws, &cache, &home, &["verify"], None);
        let p2 = run_verify_py(&ws);
        let lock_created = lock_p.exists();

        fs::set_permissions(&store_p, fs::Permissions::from_mode(0o700)).unwrap();

        assert_eq!(
            r2.status.code(),
            Some(0),
            "lenrek verify failed on ro store without LOCK: {}",
            String::from_utf8_lossy(&r2.stderr)
        );
        assert_eq!(
            p2.status.code(),
            Some(0),
            "verify.py failed on ro store without LOCK: {}",
            String::from_utf8_lossy(&p2.stderr)
        );
        assert!(!lock_created, "readers must never create missing LOCK");

        // 3c: Hostile symlinked LOCK rejected by both Rust verify and verify.py.
        std::os::unix::fs::symlink("HEAD", &lock_p).unwrap();
        assert_ne!(
            run_lenrek(&ws, &cache, &home, &["verify"], None)
                .status
                .code(),
            Some(0)
        );
        assert_ne!(run_verify_py(&ws).status.code(), Some(0));
        fs::remove_file(&lock_p).unwrap();
    }
}

#[test]
fn t3_a23_verify_id_requires_replay_before_opening_store() {
    let base_toml = "[law]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n";

    // 1. Even in an empty directory (no `.lenrek/`, no `lenrek.toml`), `verify <id>` without `--replay`
    //    must fail immediately with usage exit code 2 before attempting to open the store.
    {
        let empty = TempDir::new().unwrap();
        let ws = empty.path().join("empty_ws");
        let cache = empty.path().join("cache");
        let home = empty.path().join("home");
        fs::create_dir_all(&ws).unwrap();
        fs::create_dir_all(&cache).unwrap();
        fs::create_dir_all(&home).unwrap();
        fs::set_permissions(&cache, fs::Permissions::from_mode(0o700)).unwrap();

        let out = run_lenrek(&ws, &cache, &home, &["verify", "bogus"], None);
        assert_eq!(out.status.code(), Some(2));
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.contains("--replay"),
            "expected usage message mentioning --replay, got: {err}"
        );
        assert!(!ws.join(".lenrek").exists());
    }

    // 2. In an initialized repo while LOCK_EX is held and WAL exists, `verify <id>` still fails
    //    immediately with usage exit code 2 (proving it never opens the store or acquires LOCK_SH).
    //    Once unlocked/clean, `verify`, `verify --replay`, and `verify --replay <id>` all succeed.
    {
        let (_tmp, ws, cache, home) = setup_ws(base_toml);
        fs::write(ws.join("a.txt"), "v1\n").unwrap();
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        let head_v1 = fs::read_to_string(ws.join(".lenrek/HEAD"))
            .unwrap()
            .trim()
            .to_string();
        assert_eq!(
            run_lenrek(
                &ws,
                &cache,
                &home,
                &[
                    "run",
                    "--trust-law",
                    "--",
                    "sh",
                    "-c",
                    "printf 'v2\\n' > a.txt"
                ],
                Some("y\n")
            )
            .status
            .code(),
            Some(0)
        );
        let head_v2 = fs::read_to_string(ws.join(".lenrek/HEAD"))
            .unwrap()
            .trim()
            .to_string();

        let store = SafeDir::open_root(&ws)
            .unwrap()
            .open_subdir(".lenrek")
            .unwrap();
        let writer_lock = lock_exclusive(&store, "LOCK").unwrap();
        fs::write(ws.join(".lenrek/WAL"), "{\"active\":true}").unwrap();

        let out_bogus = run_lenrek(&ws, &cache, &home, &["verify", "bogus"], None);
        assert_eq!(out_bogus.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&out_bogus.stderr).contains("--replay"));

        let prefix_v1 = &head_v1[..8];
        let out_valid_id = run_lenrek(&ws, &cache, &home, &["verify", prefix_v1], None);
        assert_eq!(out_valid_id.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&out_valid_id.stderr).contains("--replay"));

        fs::remove_file(ws.join(".lenrek/WAL")).unwrap();
        drop(writer_lock);

        let v_plain = run_lenrek(&ws, &cache, &home, &["verify"], None);
        assert_eq!(v_plain.status.code(), Some(0));
        assert!(
            String::from_utf8_lossy(&v_plain.stdout)
                .contains(&format!("VERIFIED 2 nodes HEAD={}", &head_v2[..12]))
        );

        let v_replay = run_lenrek(
            &ws,
            &cache,
            &home,
            &["verify", "--replay", "--trust-law"],
            None,
        );
        assert_eq!(v_replay.status.code(), Some(0));

        let v_replay_id = run_lenrek(
            &ws,
            &cache,
            &home,
            &["verify", "--replay", prefix_v1, "--trust-law"],
            None,
        );
        assert_eq!(v_replay_id.status.code(), Some(0));
    }
}

#[test]
fn t4_status_and_verify_replay_require_explicit_law_authorization() {
    let guard_timeout = std::time::Duration::from_secs(10);

    // Helper workspace whose invariant writes a sentinel inside rw_allow when executed.
    let make_sentinel_ws = || {
        let ipc = TempDir::new().unwrap();
        let sentinel = ipc.path().join("probe_ran");
        let cfg = format!(
            "[law]\nrw_allow = [\"{}\"]\nenv_allow = [\"T4_TAG\"]\n[[invariant]]\nname = \"sentinel\"\ncmd = [\"sh\", \"-c\", \"printf ran > '{}'\"]\nweight = 1\n",
            ipc.path().display(),
            sentinel.display()
        );
        let (tmp, ws, cache, home) = setup_ws(&cfg);
        fs::write(ws.join("a.txt"), "v1\n").unwrap();
        (tmp, ipc, ws, cache, home, sentinel)
    };

    // 1. Uninitialized repo: closed stdin without --trust-law MUST refuse before running any probe
    //    and without creating `.lenrek/`; interactive `n\n` prints law/cmd/allowlist preview and refuses;
    //    interactive `y\n` and `--trust-law` succeed (including pure JSON on `--json`), zero `.lenrek/`.
    {
        let (_tmp, _ipc, ws, cache, home, sentinel) = make_sentinel_ws();

        let closed = run_lenrek(&ws, &cache, &home, &["status"], None);
        assert_eq!(closed.status.code(), Some(1));
        assert!(
            !sentinel.exists(),
            "probe ran on closed stdin without --trust-law"
        );
        assert!(!ws.join(".lenrek").exists());
        let closed_err = String::from_utf8_lossy(&closed.stderr);
        assert!(
            closed_err.contains("Law execution preview (status)"),
            "{closed_err}"
        );
        assert!(closed_err.contains("rw_allow:"), "{closed_err}");
        assert!(closed_err.contains("env_allow:"), "{closed_err}");
        assert!(closed_err.contains("T4_TAG"), "{closed_err}");
        assert!(closed_err.contains("sentinel"), "{closed_err}");
        assert!(
            closed_err.contains("law execution declined"),
            "{closed_err}"
        );

        let declined = run_lenrek(&ws, &cache, &home, &["status"], Some("n\n"));
        assert_eq!(declined.status.code(), Some(1));
        assert!(!sentinel.exists(), "probe ran after interactive decline");
        assert!(!ws.join(".lenrek").exists());

        // Interactive `y\n` on `status --json` keeps stdout 100% pure JSON and does not create `.lenrek/`.
        let ok_json_tty = run_lenrek(&ws, &cache, &home, &["status", "--json"], Some("y\n"));
        assert_eq!(
            ok_json_tty.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&ok_json_tty.stderr)
        );
        assert!(
            sentinel.exists(),
            "probe did not run after interactive confirmation"
        );
        assert!(!ws.join(".lenrek").exists());
        let parsed: serde_json::Value =
            serde_json::from_slice(&ok_json_tty.stdout).expect("stdout must stay pure JSON");
        assert_eq!(parsed["energy"], 0);
        assert_eq!(parsed["equilibrium"], true);

        // Explicit `--trust-law` succeeds on closed stdin with pure JSON and zero `.lenrek/`.
        fs::remove_file(&sentinel).unwrap();
        let ok_flag = run_lenrek(
            &ws,
            &cache,
            &home,
            &["status", "--json", "--trust-law"],
            None,
        );
        assert_eq!(ok_flag.status.code(), Some(0));
        assert!(sentinel.exists());
        assert!(!ws.join(".lenrek").exists());
        let parsed2: serde_json::Value = serde_json::from_slice(&ok_flag.stdout).unwrap();
        assert_eq!(parsed2["energy"], 0);

        // Snapshot binding on interactive `status`: modifying workspace while awaiting confirmation MUST reject.
        fs::remove_file(&sentinel).unwrap();
        let mut st_child = Command::new(bin())
            .args(["status"])
            .current_dir(&ws)
            .env("XDG_RUNTIME_DIR", &cache)
            .env("XDG_CACHE_HOME", &cache)
            .env("HOME", &home)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn interactive status");
        let mut stderr_pipe = st_child.stderr.take().unwrap();
        let mut err_buf = Vec::new();
        let mut byte = [0u8; 1];
        loop {
            let n = stderr_pipe.read(&mut byte).unwrap();
            assert!(n > 0, "status exited before confirmation prompt");
            err_buf.push(byte[0]);
            if String::from_utf8_lossy(&err_buf).contains("[y/N]: ") {
                break;
            }
        }
        fs::write(ws.join("a.txt"), "mutated_during_confirm\n").unwrap();
        st_child.stdin.take().unwrap().write_all(b"y\n").unwrap();
        let mut rest = Vec::new();
        stderr_pipe.read_to_end(&mut rest).unwrap();
        err_buf.extend(rest);
        let st_status = st_child.wait().unwrap();
        let full_err = String::from_utf8_lossy(&err_buf);
        assert_eq!(st_status.code(), Some(1), "expected rejection: {full_err}");
        assert!(
            full_err.contains("workspace changed during confirmation"),
            "unexpected stderr: {full_err}"
        );
        assert!(
            !sentinel.exists(),
            "probe must not run when snapshot changed during confirmation"
        );
    }

    // 2. Tampered initialized repo & cloned initialized repo (valid `.lenrek/`):
    //    `status` and `verify --replay` MUST fail-closed on closed stdin without `--trust-law`,
    //    plain `verify` stays prompt-free with zero probes, and `verify --trust-law` without `--replay` -> exit 2.
    {
        let (_tmp, _ipc, ws, cache, home, sentinel) = make_sentinel_ws();
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        let head_v1 = fs::read_to_string(ws.join(".lenrek/HEAD"))
            .unwrap()
            .trim()
            .to_string();

        // Clone (copy) the entire initialized repo including `.lenrek/` into a fresh directory.
        let clone_tmp = TempDir::new().unwrap();
        let cloned_ws = clone_tmp.path().join("cloned");
        copy_dir_all(&ws, &cloned_ws);

        // Plain `verify` on cloned repo runs prompt-free on closed stdin and executes ZERO probes.
        let _ = fs::remove_file(&sentinel);
        let v_plain = run_lenrek(&cloned_ws, &cache, &home, &["verify"], None);
        assert_eq!(v_plain.status.code(), Some(0));
        assert!(!sentinel.exists(), "plain verify must never run probes");

        // `verify --trust-law` without `--replay` fails with usage error (exit 2) before opening store.
        let v_bad = run_lenrek(&cloned_ws, &cache, &home, &["verify", "--trust-law"], None);
        assert_eq!(v_bad.status.code(), Some(2));
        assert!(!sentinel.exists());

        // Cloned repo `status` and `verify --replay` on closed stdin refuse before running probes.
        let st_cloned = run_lenrek(&cloned_ws, &cache, &home, &["status"], None);
        assert_eq!(st_cloned.status.code(), Some(1));
        assert!(
            !sentinel.exists(),
            "cloned repo status ran probe without consent"
        );

        let rep_cloned = run_lenrek(&cloned_ws, &cache, &home, &["verify", "--replay"], None);
        assert_eq!(rep_cloned.status.code(), Some(1));
        assert!(
            !sentinel.exists(),
            "cloned repo verify --replay ran probe without consent"
        );
        let rep_err = String::from_utf8_lossy(&rep_cloned.stderr);
        assert!(
            rep_err.contains("Law execution preview (verify --replay)"),
            "{rep_err}"
        );
        assert!(rep_err.contains(&format!("node: {head_v1}")), "{rep_err}");
        assert!(rep_err.contains("rw_allow:"), "{rep_err}");
        assert!(rep_err.contains("sentinel"), "{rep_err}");

        // Tampered initialized repo `status` on closed stdin refuses before running probes.
        fs::write(cloned_ws.join("a.txt"), "tampered\n").unwrap();
        let st_tampered = run_lenrek(&cloned_ws, &cache, &home, &["status"], None);
        assert_eq!(st_tampered.status.code(), Some(1));
        assert!(
            !sentinel.exists(),
            "tampered repo status ran probe without consent"
        );
    }

    // 3. `verify --replay` interactive confirmation: LOCK_SH is ALREADY released during confirmation
    //    (a concurrent `lenrek run` writer commits head_v2 while waiting for `[y/N]`), and confirming `y\n`
    //    replays the exact verified `head_v1` snapshot from CAS!
    {
        let (_tmp, _ipc, ws, cache, home, sentinel) = make_sentinel_ws();
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        let head_v1 = fs::read_to_string(ws.join(".lenrek/HEAD"))
            .unwrap()
            .trim()
            .to_string();
        let lock_ino = fs::metadata(ws.join(".lenrek/LOCK")).unwrap().ino();
        let _ = fs::remove_file(&sentinel);

        let mut rep_child = Command::new(bin())
            .args(["verify", "--replay"])
            .current_dir(&ws)
            .env("XDG_RUNTIME_DIR", &cache)
            .env("XDG_CACHE_HOME", &cache)
            .env("HOME", &home)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn interactive verify --replay");

        let mut stderr_pipe = rep_child.stderr.take().unwrap();
        let mut err_buf = Vec::new();
        let mut byte = [0u8; 1];
        loop {
            let n = stderr_pipe.read(&mut byte).unwrap();
            assert!(n > 0, "verify --replay exited before confirmation prompt");
            err_buf.push(byte[0]);
            if String::from_utf8_lossy(&err_buf).contains("[y/N]: ") {
                break;
            }
        }
        let prompt_text = String::from_utf8_lossy(&err_buf);
        assert!(
            prompt_text.contains(&format!("node: {head_v1}")),
            "{prompt_text}"
        );
        assert!(
            !sentinel.exists(),
            "probe ran before interactive confirmation"
        );
        assert!(
            !has_active_flock(lock_ino),
            "LOCK_SH must be released BEFORE interactive confirmation in verify --replay"
        );

        // Concurrent writer commits v2 while verify --replay is paused at `[y/N]: `.
        let run_out = run_lenrek(
            &ws,
            &cache,
            &home,
            &[
                "run",
                "--trust-law",
                "--",
                "sh",
                "-c",
                "printf 'v2\\n' > a.txt",
            ],
            Some("y\n"),
        );
        assert_eq!(
            run_out.status.code(),
            Some(0),
            "concurrent writer blocked during replay confirm: {}",
            String::from_utf8_lossy(&run_out.stderr)
        );
        let head_v2 = fs::read_to_string(ws.join(".lenrek/HEAD"))
            .unwrap()
            .trim()
            .to_string();
        assert_ne!(head_v1, head_v2);

        // Now confirm replay -> runs probe on the confirmed head_v1 snapshot from CAS and prints 1 nodes HEAD=head_v1.
        let _ = fs::remove_file(&sentinel);
        rep_child.stdin.take().unwrap().write_all(b"y\n").unwrap();
        let mut rest_err = Vec::new();
        stderr_pipe.read_to_end(&mut rest_err).unwrap();
        let out = wait_for_child_with_timeout(rep_child, guard_timeout);
        assert_eq!(
            out.status.code(),
            Some(0),
            "verify --replay failed after confirm: {}",
            String::from_utf8_lossy(&rest_err)
        );
        assert!(
            sentinel.exists(),
            "replay probe did not execute after confirmation"
        );
        assert!(
            String::from_utf8_lossy(&out.stdout)
                .contains(&format!("VERIFIED 1 nodes HEAD={}", &head_v1[..12]))
        );
    }

    // 4. `--trust-law` is ONLY execution consent and does NOT weaken Landlock confinement.
    {
        let host_tmp = TempDir::new().unwrap();
        let forbidden = host_tmp.path().join("outside_forbidden.txt");
        let cfg = format!(
            "[law]\n[[invariant]]\nname = \"escape\"\ncmd = [\"sh\", \"-c\", \"printf pwn > '{}'\"]\nweight = 10\n",
            forbidden.display()
        );
        let (_tmp, ws, cache, home) = setup_ws(&cfg);
        let out = run_lenrek(&ws, &cache, &home, &["status", "--trust-law"], None);
        assert_eq!(out.status.code(), Some(1));
        assert!(
            !forbidden.exists(),
            "--trust-law must NOT weaken Landlock confinement!"
        );
        assert!(!ws.join(".lenrek").exists());
    }
}

#[test]
fn t4_p7_run_requires_explicit_law_authorization() {
    let guard_timeout = std::time::Duration::from_secs(10);

    // Helper workspace with a probe sentinel inside rw_allow and a separate host dir for actor side-effect checks.
    let make_run_ws = |collapse: &str, require_flag: bool| {
        let ipc = TempDir::new().unwrap();
        let probe_sentinel = ipc.path().join("probe_ran");
        let actor_sentinel = ipc.path().join("actor_ran");
        let inv_cmd = if require_flag {
            format!(
                "printf ran > '{}' && test -f ok.flag",
                probe_sentinel.display()
            )
        } else {
            format!("printf ran > '{}'", probe_sentinel.display())
        };
        let cfg = format!(
            "[law]\ncollapse = \"{collapse}\"\nrw_allow = [\"{}\"]\nenv_allow = [\"P7_TAG\"]\n[[invariant]]\nname = \"sentinel\"\ncmd = [\"sh\", \"-c\", \"{}\"]\nweight = 10\n",
            ipc.path().display(),
            inv_cmd
        );
        let (tmp, ws, cache, home) = setup_ws(&cfg);
        fs::write(ws.join("a.txt"), "v1\n").unwrap();
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        let _ = fs::remove_file(&probe_sentinel);
        (tmp, ipc, ws, cache, home, probe_sentinel, actor_sentinel)
    };

    // 1. Cloned initialized repo + closed stdin without `--trust-law`:
    //    `run`, dry-run (`--collapse never`), `--verify-baseline`, and `--host-access` MUST ALL
    //    decline before running actor OR probes, and dry-run preserves zero-write on 0500 `.lenrek/`.
    {
        let (_tmp, _ipc, orig_ws, cache, home, probe_sentinel, actor_sentinel) =
            make_run_ws("ask", false);
        let clone_tmp = TempDir::new().unwrap();
        let ws = clone_tmp.path().join("cloned_ws");
        copy_dir_all(&orig_ws, &ws);
        let head_v1 = fs::read_to_string(ws.join(".lenrek/HEAD"))
            .unwrap()
            .trim()
            .to_string();

        let actor_cmd = format!(
            "printf actor > '{}' 2>/dev/null || true; printf 'mut\\n' > a.txt",
            actor_sentinel.display()
        );
        for args in [
            vec!["run", "--", "sh", "-c", &actor_cmd],
            vec!["run", "--collapse", "never", "--", "sh", "-c", &actor_cmd],
            vec!["run", "--verify-baseline", "--", "sh", "-c", &actor_cmd],
            vec!["run", "--host-access", "--", "sh", "-c", &actor_cmd],
        ] {
            let _ = fs::remove_file(&probe_sentinel);
            let _ = fs::remove_file(&actor_sentinel);
            let out = run_lenrek(&ws, &cache, &home, &args, None);
            assert_eq!(
                out.status.code(),
                Some(1),
                "expected refusal for {args:?}, stderr={}",
                String::from_utf8_lossy(&out.stderr)
            );
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(err.contains("Law execution preview (run)"), "{err}");
            assert!(err.contains(&format!("node: {head_v1}")), "{err}");
            assert!(err.contains("rw_allow:"), "{err}");
            assert!(err.contains("P7_TAG"), "{err}");
            assert!(err.contains("law execution declined"), "{err}");
            assert!(
                !probe_sentinel.exists(),
                "probe ran without consent for {args:?}"
            );
            assert!(
                !actor_sentinel.exists(),
                "actor ran without consent for {args:?}"
            );
            assert_eq!(fs::read_to_string(ws.join("a.txt")).unwrap(), "v1\n");
            assert_eq!(
                fs::read_to_string(ws.join(".lenrek/HEAD")).unwrap().trim(),
                head_v1
            );
        }

        // Dry-run zero-write on read-only 0500 `.lenrek/`: both refused (no flag) and allowed (`--trust-law`) write 0 bytes to `.lenrek/`.
        let store_p = ws.join(".lenrek");
        fs::set_permissions(&store_p, fs::Permissions::from_mode(0o500)).unwrap();
        let ro_declined = run_lenrek(
            &ws,
            &cache,
            &home,
            &[
                "run",
                "--collapse",
                "never",
                "--",
                "sh",
                "-c",
                "printf 'dry\\n' > a.txt",
            ],
            None,
        );
        let ro_trusted = run_lenrek(
            &ws,
            &cache,
            &home,
            &[
                "run",
                "--trust-law",
                "--collapse",
                "never",
                "--",
                "sh",
                "-c",
                "printf 'dry\\n' > a.txt",
            ],
            None,
        );
        fs::set_permissions(&store_p, fs::Permissions::from_mode(0o700)).unwrap();
        assert_eq!(ro_declined.status.code(), Some(1));
        assert_eq!(
            ro_trusted.status.code(),
            Some(0),
            "ro dry-run --trust-law failed: {}",
            String::from_utf8_lossy(&ro_trusted.stderr)
        );
        assert_eq!(fs::read_to_string(ws.join("a.txt")).unwrap(), "v1\n");
    }

    // 2. Interactive `run`: LOCK_SH is free during confirmation, baseline change during confirmation
    //    aborts before actor/probes, AND WorldStep publication confirmation stays separate!
    {
        let (_tmp, _ipc, ws, cache, home, probe_sentinel, _actor_sentinel) =
            make_run_ws("ask", false);
        let head_v1 = fs::read_to_string(ws.join(".lenrek/HEAD"))
            .unwrap()
            .trim()
            .to_string();
        let lock_ino = fs::metadata(ws.join(".lenrek/LOCK")).unwrap().ino();

        // Spawn interactive `lenrek run` without `--trust-law`, wait for law prompt, mutate HEAD concurrently.
        let mut run_child = Command::new(bin())
            .args(["run", "--", "sh", "-c", "printf 'stale\\n' > a.txt"])
            .current_dir(&ws)
            .env("XDG_RUNTIME_DIR", &cache)
            .env("XDG_CACHE_HOME", &cache)
            .env("HOME", &home)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn interactive run");
        let mut stderr_pipe = run_child.stderr.take().unwrap();
        let mut err_buf = Vec::new();
        let mut byte = [0u8; 1];
        loop {
            let n = stderr_pipe.read(&mut byte).unwrap();
            assert!(n > 0, "run exited before law confirmation prompt");
            err_buf.push(byte[0]);
            if String::from_utf8_lossy(&err_buf).contains("[y/N]: ") {
                break;
            }
        }
        assert!(
            !has_active_flock(lock_ino),
            "LOCK_SH must be released before interactive run confirmation"
        );
        assert!(!probe_sentinel.exists());

        // Concurrent writer advances HEAD while interactive run waits at `[y/N]: `.
        let conc = run_lenrek(
            &ws,
            &cache,
            &home,
            &[
                "run",
                "--trust-law",
                "--",
                "sh",
                "-c",
                "printf 'v2\\n' > a.txt",
            ],
            Some("y\n"),
        );
        assert_eq!(conc.status.code(), Some(0));
        let head_v2 = fs::read_to_string(ws.join(".lenrek/HEAD"))
            .unwrap()
            .trim()
            .to_string();
        assert_ne!(head_v1, head_v2);

        let _ = fs::remove_file(&probe_sentinel);
        run_child.stdin.take().unwrap().write_all(b"y\n").unwrap();
        let mut rest = Vec::new();
        stderr_pipe.read_to_end(&mut rest).unwrap();
        err_buf.extend(rest);
        let out = wait_for_child_with_timeout(run_child, guard_timeout);
        let full_err = String::from_utf8_lossy(&err_buf);
        assert_eq!(
            out.status.code(),
            Some(1),
            "expected baseline-change abort: {full_err}"
        );
        assert!(
            full_err.contains("baseline changed during confirmation"),
            "unexpected stderr: {full_err}"
        );
        assert!(
            !probe_sentinel.exists(),
            "probe must not run after baseline changed during confirmation"
        );
        assert_eq!(fs::read_to_string(ws.join("a.txt")).unwrap(), "v2\n");

        // WorldStep confirmation stays separate:
        // a) `--trust-law` with closed stdin runs probe but declines Commit WorldStep (0 -> 0 / ask).
        let _ = fs::remove_file(&probe_sentinel);
        let ws_declined = run_lenrek(
            &ws,
            &cache,
            &home,
            &[
                "run",
                "--trust-law",
                "--",
                "sh",
                "-c",
                "printf 'v3\\n' > a.txt",
            ],
            None,
        );
        assert_eq!(ws_declined.status.code(), Some(1));
        assert!(
            probe_sentinel.exists(),
            "probe should run under --trust-law"
        );
        assert_eq!(fs::read_to_string(ws.join("a.txt")).unwrap(), "v2\n");

        // b) Interactive without `--trust-law`: single `y\n` confirms Law only and declines Commit WorldStep;
        //    `y\ny\n` confirms BOTH and commits `v3`.
        let one_y = run_lenrek(
            &ws,
            &cache,
            &home,
            &["run", "--", "sh", "-c", "printf 'v3\\n' > a.txt"],
            Some("y\n"),
        );
        assert_eq!(one_y.status.code(), Some(1));
        assert_eq!(fs::read_to_string(ws.join("a.txt")).unwrap(), "v2\n");

        let two_y = run_lenrek(
            &ws,
            &cache,
            &home,
            &["run", "--", "sh", "-c", "printf 'v3\\n' > a.txt"],
            Some("y\ny\n"),
        );
        assert_eq!(
            two_y.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&two_y.stderr)
        );
        assert_eq!(fs::read_to_string(ws.join("a.txt")).unwrap(), "v3\n");
    }

    // 3. `--trust-law` passes stdin unchanged to Actor (energy drops 10 -> 0 under `--collapse auto`)
    //    AND does NOT weaken Landlock confinement for Actor or Probe.
    {
        let (_tmp, _ipc, ws, cache, home, _probe_sentinel, _actor_sentinel) =
            make_run_ws("auto", true);
        let piped = run_lenrek(
            &ws,
            &cache,
            &home,
            &[
                "run",
                "--trust-law",
                "--collapse",
                "auto",
                "--",
                "sh",
                "-c",
                "cat > payload.txt && touch ok.flag",
            ],
            Some("hello-from-stdin\nline-two\n"),
        );
        assert_eq!(
            piped.status.code(),
            Some(0),
            "piped stdin actor failed: {}",
            String::from_utf8_lossy(&piped.stderr)
        );
        assert_eq!(
            fs::read_to_string(ws.join("payload.txt")).unwrap(),
            "hello-from-stdin\nline-two\n"
        );

        // Confinement check under `--trust-law`: Actor cannot write outside w_live, Probe cannot write outside rw_allow.
        let host_tmp = TempDir::new().unwrap();
        let forbidden_actor = host_tmp.path().join("forbidden_actor.txt");
        let forbidden_probe = host_tmp.path().join("forbidden_probe.txt");
        let cfg_esc = format!(
            "[law]\n[[invariant]]\nname = \"esc\"\ncmd = [\"sh\", \"-c\", \"printf pwn > '{}'\"]\nweight = 10\n",
            forbidden_probe.display()
        );
        let (_t2, ws2, c2, h2) = setup_ws(&cfg_esc);
        fs::write(ws2.join("a.txt"), "v1\n").unwrap();
        assert_eq!(
            run_lenrek(&ws2, &c2, &h2, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        let esc_out = run_lenrek(
            &ws2,
            &c2,
            &h2,
            &[
                "run",
                "--trust-law",
                "--collapse",
                "never",
                "--",
                "sh",
                "-c",
                &format!(
                    "printf pwn > '{}' 2>/dev/null || true; printf 'v2\\n' > a.txt",
                    forbidden_actor.display()
                ),
            ],
            None,
        );
        assert_eq!(esc_out.status.code(), Some(1));
        assert!(
            !forbidden_actor.exists(),
            "--trust-law weakened Actor Landlock!"
        );
        assert!(
            !forbidden_probe.exists(),
            "--trust-law weakened Probe Landlock!"
        );
    }

    // 4. Pre-existing WAL recovery vs probe refusal: existing recovery behavior runs BEFORE
    //    the authorization gate, recovering disk cleanly even when probe execution is declined.
    {
        let (_tmp, _ipc, ws, cache, home, probe_sentinel, _actor_sentinel) =
            make_run_ws("ask", false);
        let head_v1 = fs::read_to_string(ws.join(".lenrek/HEAD"))
            .unwrap()
            .trim()
            .to_string();
        assert_eq!(
            run_lenrek(
                &ws,
                &cache,
                &home,
                &[
                    "run",
                    "--trust-law",
                    "--",
                    "sh",
                    "-c",
                    "printf 'v2\\n' > a.txt"
                ],
                Some("y\n")
            )
            .status
            .code(),
            Some(0)
        );
        let head_v2 = fs::read_to_string(ws.join(".lenrek/HEAD"))
            .unwrap()
            .trim()
            .to_string();
        let node_v2 = load_node(
            &SafeDir::open_root(&ws)
                .unwrap()
                .open_subdir(".lenrek/nodes")
                .unwrap(),
            &head_v2,
        )
        .unwrap();
        // Simulate interrupted commit at HEAD = head_v1 with active WAL(target = head_v2) and dirty disk.
        fs::write(ws.join(".lenrek/HEAD"), format!("{head_v1}\n")).unwrap();
        fs::write(ws.join("a.txt"), "dirty_mid_apply\n").unwrap();
        let store = SafeDir::open_root(&ws)
            .unwrap()
            .open_subdir(".lenrek")
            .unwrap();
        let wal = WalEntry {
            target_head: Some(head_v2),
            delta: node_v2.delta,
        };
        write_atomic_fsync(
            &store.fd,
            "WAL",
            &serde_json::to_vec_pretty(&wal).unwrap(),
            0o600,
        )
        .unwrap();
        let _ = fs::remove_file(&probe_sentinel);

        // `lenrek run` on closed stdin without `--trust-law`: recovers pre-existing WAL to v1,
        // then declines probe execution without running actor or probes.
        let out = run_lenrek(&ws, &cache, &home, &["run", "--", "true"], None);
        assert_eq!(out.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&out.stderr).contains("law execution declined"));
        assert!(!ws.join(".lenrek/WAL").exists());
        assert_eq!(fs::read_to_string(ws.join("a.txt")).unwrap(), "v1\n");
        assert!(
            !probe_sentinel.exists(),
            "probe must not run after WAL recovery when declined"
        );
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["verify"], None)
                .status
                .code(),
            Some(0)
        );
    }
}

#[test]
fn t2_p3_amend_unignore_separation_no_overwrite_revert_and_source_toctou() {
    use std::io::{Read, Write};
    use std::os::unix::fs::{MetadataExt, PermissionsExt, symlink};
    use std::process::{Command, Stdio};

    let cfg_v1 = "[law]\nprotect = [\"sec\"]\nignore_prefixes = [\"target\", \"sec\"]\nignore_suffixes = [\".tmp\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n";
    let cfg_unignore_target = "[law]\nprotect = [\"sec\"]\nignore_prefixes = [\"sec\"]\nignore_suffixes = [\".tmp\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n";
    let cfg_unignore_sec = "[law]\nprotect = [\"sec\"]\nignore_prefixes = [\"target\"]\nignore_suffixes = [\".tmp\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n";
    let cfg_unignore_all = "[law]\nprotect = [\"sec\"]\nignore_prefixes = []\nignore_suffixes = []\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n";

    // Part 1: Un-ignoring and creating a new file on the newly visible path must be separate steps,
    // for BOTH unprotected and protected paths (including dry-run and existing live collisions).
    {
        let (_tmp, ws, cache, home) = setup_ws(cfg_v1);
        fs::write(ws.join("live.tmp"), "live-ignored\n").unwrap();
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        let head0 = fs::read_to_string(ws.join(".lenrek/HEAD"))
            .unwrap()
            .trim()
            .to_string();

        // 1a. Un-ignore unprotected `target/` + fabricate `target/backdoor.rs` in one step -> REJECTED!
        let cmd_unprot = format!(
            "cat > lenrek.toml << 'EOF'\n{cfg_unignore_target}EOF\nmkdir -p target && printf 'backdoor\\n' > target/backdoor.rs"
        );
        for extra in [&[][..], &["--collapse", "never"][..]] {
            let mut argv = vec!["amend"];
            argv.extend_from_slice(extra);
            argv.extend_from_slice(&["--", "sh", "-c", &cmd_unprot]);
            let out = run_lenrek(&ws, &cache, &home, &argv, Some("y\n"));
            assert_eq!(
                out.status.code(),
                Some(1),
                "unprotected un-ignore+create must fail: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            assert!(
                String::from_utf8_lossy(&out.stderr).contains("newly un-ignored path"),
                "{}",
                String::from_utf8_lossy(&out.stderr)
            );
            assert!(!ws.join("target/backdoor.rs").exists());
            assert_eq!(
                fs::read_to_string(ws.join(".lenrek/HEAD")).unwrap().trim(),
                head0
            );
        }

        // 1b. Un-ignore PROTECTED `sec/` + create `sec/key.txt` in one step -> REJECTED!
        let cmd_prot = format!(
            "cat > lenrek.toml << 'EOF'\n{cfg_unignore_sec}EOF\nmkdir -p sec && printf 'secret\\n' > sec/key.txt"
        );
        let out_prot = run_lenrek(
            &ws,
            &cache,
            &home,
            &["amend", "--", "sh", "-c", &cmd_prot],
            Some("y\n"),
        );
        assert_eq!(
            out_prot.status.code(),
            Some(1),
            "protected un-ignore+create must fail: {}",
            String::from_utf8_lossy(&out_prot.stderr)
        );
        assert!(String::from_utf8_lossy(&out_prot.stderr).contains("newly un-ignored path"));
        assert!(!ws.join("sec/key.txt").exists());
        assert_eq!(
            fs::read_to_string(ws.join(".lenrek/HEAD")).unwrap().trim(),
            head0
        );

        // 1c. Actor writing to an already-existing live ignored file (`live.tmp`) while un-ignoring -> REJECTED!
        let cmd_collide = format!(
            "cat > lenrek.toml << 'EOF'\n{cfg_unignore_all}EOF\nprintf 'actor-tamper\\n' > live.tmp"
        );
        let out_col = run_lenrek(
            &ws,
            &cache,
            &home,
            &["amend", "--", "sh", "-c", &cmd_collide],
            Some("y\n"),
        );
        assert_eq!(out_col.status.code(), Some(1));
        assert_eq!(
            fs::read_to_string(ws.join("live.tmp")).unwrap(),
            "live-ignored\n"
        );
        assert_eq!(
            fs::read_to_string(ws.join(".lenrek/HEAD")).unwrap().trim(),
            head0
        );

        // 1d. Lawful 2-step workflow for protected path:
        // Step 1: un-ignore `sec/` without creating `sec/key.txt`.
        let cmd_step1 = format!("cat > lenrek.toml << 'EOF'\n{cfg_unignore_sec}EOF");
        let s1 = run_lenrek(
            &ws,
            &cache,
            &home,
            &["amend", "--", "sh", "-c", &cmd_step1],
            Some("y\n"),
        );
        assert_eq!(
            s1.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&s1.stderr)
        );
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["verify"], None)
                .status
                .code(),
            Some(0)
        );
        assert_eq!(run_verify_py(&ws).status.code(), Some(0));

        // Step 2: create protected `sec/key.txt` in a separate `amend`.
        let s2 = run_lenrek(
            &ws,
            &cache,
            &home,
            &[
                "amend",
                "--",
                "sh",
                "-c",
                "mkdir -p sec && printf 'secret\\n' > sec/key.txt",
            ],
            Some("y\n"),
        );
        assert_eq!(
            s2.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&s2.stderr)
        );
        assert_eq!(
            fs::read_to_string(ws.join("sec/key.txt")).unwrap(),
            "secret\n"
        );
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["verify"], None)
                .status
                .code(),
            Some(0)
        );
        assert_eq!(run_verify_py(&ws).status.code(), Some(0));
    }

    // Part 2: Reclassifying already-existing live files (unprotected file, protected file,
    // protected symlink) must NOT physically overwrite them, and `revert` restores the old
    // classification while preserving the exact same inodes, modes, and mtimes.
    {
        let (_tmp, ws, cache, home) = setup_ws(cfg_v1);
        fs::create_dir_all(ws.join("sec")).unwrap();
        let draft = ws.join("draft.tmp");
        let sec_file = ws.join("sec/existing.txt");
        let sec_link = ws.join("sec/link.sym");
        fs::write(&draft, "draft-bytes\n").unwrap();
        fs::set_permissions(&draft, fs::Permissions::from_mode(0o600)).unwrap();
        fs::write(&sec_file, "protected-existing\n").unwrap();
        fs::set_permissions(&sec_file, fs::Permissions::from_mode(0o600)).unwrap();
        symlink("existing.txt", &sec_link).unwrap();

        let snap = |p: &Path| {
            let m = fs::symlink_metadata(p).unwrap();
            (m.ino(), m.mode(), m.mtime(), m.mtime_nsec())
        };
        let draft_s0 = snap(&draft);
        let sec_s0 = snap(&sec_file);
        let link_s0 = snap(&sec_link);

        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        assert_eq!(run_verify_py(&ws).status.code(), Some(0));

        // Amend removes ignore rules without actor touching any of the 3 live entries.
        let cmd_unignore = format!("cat > lenrek.toml << 'EOF'\n{cfg_unignore_all}EOF");
        let am = run_lenrek(
            &ws,
            &cache,
            &home,
            &["amend", "--", "sh", "-c", &cmd_unignore],
            Some("y\n"),
        );
        assert_eq!(
            am.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&am.stderr)
        );
        assert_eq!(snap(&draft), draft_s0, "draft.tmp was physically rewritten");
        assert_eq!(
            snap(&sec_file),
            sec_s0,
            "sec/existing.txt was physically rewritten"
        );
        assert_eq!(
            snap(&sec_link),
            link_s0,
            "sec/link.sym was physically rewritten"
        );
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["verify"], None)
                .status
                .code(),
            Some(0)
        );
        assert_eq!(run_verify_py(&ws).status.code(), Some(0));

        // Revert restores old ignore rules AND preserves every file untouched.
        let rev = run_lenrek(&ws, &cache, &home, &["revert"], Some("y\n"));
        assert_eq!(
            rev.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&rev.stderr)
        );
        assert_eq!(snap(&draft), draft_s0);
        assert_eq!(snap(&sec_file), sec_s0);
        assert_eq!(snap(&sec_link), link_s0);
        assert_eq!(fs::read_to_string(&draft).unwrap(), "draft-bytes\n");
        assert_eq!(
            fs::read_to_string(&sec_file).unwrap(),
            "protected-existing\n"
        );
        assert_eq!(fs::read_link(&sec_link).unwrap(), Path::new("existing.txt"));
        assert_eq!(fs::read_to_string(ws.join("lenrek.toml")).unwrap(), cfg_v1);
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["verify"], None)
                .status
                .code(),
            Some(0)
        );
        assert_eq!(run_verify_py(&ws).status.code(), Some(0));

        // Reverse direction: amend ADDS ignore rule for tracked file -> revert restores tracking
        // without physical overwrite in either direction!
        let tracked = ws.join("keep.txt");
        fs::write(&tracked, "keep-me\n").unwrap();
        fs::set_permissions(&tracked, fs::Permissions::from_mode(0o600)).unwrap();
        let cfg_base = "[law]\nignore_names = []\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n";
        let cfg_ign_keep = "[law]\nignore_names = [\"keep.txt\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n";
        let (_tmp_r, ws_r, cache_r, home_r) = setup_ws(cfg_base);
        let tracked_r = ws_r.join("keep.txt");
        fs::write(&tracked_r, "keep-me\n").unwrap();
        fs::set_permissions(&tracked_r, fs::Permissions::from_mode(0o600)).unwrap();
        let tracked_s0 = snap(&tracked_r);
        assert_eq!(
            run_lenrek(&ws_r, &cache_r, &home_r, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        let cmd_add_ign = format!("cat > lenrek.toml << 'EOF'\n{cfg_ign_keep}EOF");
        assert_eq!(
            run_lenrek(
                &ws_r,
                &cache_r,
                &home_r,
                &["amend", "--", "sh", "-c", &cmd_add_ign],
                Some("y\n")
            )
            .status
            .code(),
            Some(0)
        );
        assert_eq!(snap(&tracked_r), tracked_s0);
        assert_eq!(
            run_lenrek(&ws_r, &cache_r, &home_r, &["revert"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        assert_eq!(snap(&tracked_r), tracked_s0);
        assert_eq!(
            run_lenrek(&ws_r, &cache_r, &home_r, &["verify"], None)
                .status
                .code(),
            Some(0)
        );
        assert_eq!(run_verify_py(&ws_r).status.code(), Some(0));
    }

    // Part 3: Live source TOCTOU during `lenrek amend` confirmation (modify & delete before LOCK_EX).
    for mutate_mode in ["modify", "delete"] {
        let (_tmp, ws, cache, home) = setup_ws(cfg_v1);
        let live_tmp = ws.join("source.tmp");
        fs::write(&live_tmp, "orig-source\n").unwrap();
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        let head0 = fs::read_to_string(ws.join(".lenrek/HEAD"))
            .unwrap()
            .trim()
            .to_string();

        let cmd_unignore = format!("cat > lenrek.toml << 'EOF'\n{cfg_unignore_all}EOF");
        let mut child = Command::new(bin())
            .current_dir(&ws)
            .env("XDG_CACHE_HOME", &cache)
            .env("HOME", &home)
            .args(["amend", "--", "sh", "-c", &cmd_unignore])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let mut stderr = child.stderr.take().unwrap();
        let mut seen = String::new();
        let mut chunk = [0u8; 512];
        loop {
            let n = stderr.read(&mut chunk).unwrap();
            assert!(n > 0, "amend exited before prompt ({mutate_mode}): {seen}");
            seen.push_str(&String::from_utf8_lossy(&chunk[..n]));
            if seen.contains("Execute invariants under amended Law?") {
                break;
            }
        }

        // Mutate or delete the live source while `amend` is waiting for confirmation!
        if mutate_mode == "modify" {
            fs::write(&live_tmp, "MODIFIED_LIVE_SOURCE\n").unwrap();
        } else {
            fs::remove_file(&live_tmp).unwrap();
        }

        {
            let mut stdin = child.stdin.take().unwrap();
            stdin.write_all(b"y\n").unwrap();
            stdin.flush().unwrap();
        }
        let mut rest = String::new();
        stderr.read_to_string(&mut rest).unwrap();
        let status = child.wait().unwrap();
        assert_eq!(
            status.code(),
            Some(1),
            "source {mutate_mode} must reject amend before WAL: {seen}{rest}"
        );
        assert!(
            rest.contains("newly un-ignored live source"),
            "unexpected stderr ({mutate_mode}): {rest}"
        );
        assert!(!ws.join(".lenrek/WAL").exists());
        assert_eq!(
            fs::read_to_string(ws.join(".lenrek/HEAD")).unwrap().trim(),
            head0
        );
        if mutate_mode == "modify" {
            assert_eq!(
                fs::read_to_string(&live_tmp).unwrap(),
                "MODIFIED_LIVE_SOURCE\n"
            );
        } else {
            assert!(
                !live_tmp.exists(),
                "deleted source must not be recreated on failed amend"
            );
        }
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["verify"], None)
                .status
                .code(),
            Some(0)
        );
        assert_eq!(run_verify_py(&ws).status.code(), Some(0));
    }
}

#[test]
fn t2_p3_deep_260_reclassification_succeeds_under_ulimit_256() {
    use std::os::unix::fs::{MetadataExt, PermissionsExt, symlink};

    let cfg1 = "[law]\nignore_prefixes = [\"deep\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n";
    let cfg2 =
        "[law]\nignore_prefixes = []\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n";
    let (_tmp, ws, cache, home) = setup_ws(cfg1);

    // Build a 260-level deep ignored path (`deep/d0/d1/.../d258`) containing a 0600 file and dangling symlink.
    let mut deep = ws.join("deep");
    for i in 0..259 {
        deep.push(format!("d{i}"));
    }
    fs::create_dir_all(&deep).unwrap();
    let leaf_file = deep.join("leaf.txt");
    let leaf_sym = deep.join("leaf.sym");
    fs::write(&leaf_file, "deep-reclassify\n").unwrap();
    fs::set_permissions(&leaf_file, fs::Permissions::from_mode(0o600)).unwrap();
    symlink("/nonexistent/deep/target", &leaf_sym).unwrap();

    let snap = |p: &Path| {
        let m = fs::symlink_metadata(p).unwrap();
        (m.ino(), m.mode(), m.mtime(), m.mtime_nsec())
    };
    let file_s0 = snap(&leaf_file);
    let sym_s0 = snap(&leaf_sym);

    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );

    // Reclassify the 260-deep ignored entries under `ulimit -n 256` (O(1) open FDs during bottom-up fsync).
    let amend_ul = Command::new("sh")
        .arg("-c")
        .arg(format!(
            "ulimit -n 256 && printf 'y\\n' | {} amend -- sh -c 'cat > lenrek.toml << \"EOF\"\n{}EOF'",
            bin().display(),
            cfg2
        ))
        .current_dir(&ws)
        .env("XDG_RUNTIME_DIR", &cache)
        .env("HOME", &home)
        .output()
        .unwrap();
    assert_eq!(
        amend_ul.status.code(),
        Some(0),
        "260-deep reclassification failed under ulimit -n 256: {}",
        String::from_utf8_lossy(&amend_ul.stderr)
    );
    assert_eq!(snap(&leaf_file), file_s0);
    assert_eq!(snap(&leaf_sym), sym_s0);

    let ver_ul = Command::new("sh")
        .arg("-c")
        .arg(format!(
            "ulimit -n 256 && {} verify && python3 {} .",
            bin().display(),
            verify_py().display()
        ))
        .current_dir(&ws)
        .env("XDG_RUNTIME_DIR", &cache)
        .env("HOME", &home)
        .output()
        .unwrap();
    assert_eq!(
        ver_ul.status.code(),
        Some(0),
        "verify under ulimit -n 256 failed: {}",
        String::from_utf8_lossy(&ver_ul.stderr)
    );

    // Revert back to ignored under `ulimit -n 256` and confirm files stay intact.
    let rev_ul = Command::new("sh")
        .arg("-c")
        .arg(format!(
            "ulimit -n 256 && printf 'y\\n' | {} revert",
            bin().display()
        ))
        .current_dir(&ws)
        .env("XDG_RUNTIME_DIR", &cache)
        .env("HOME", &home)
        .output()
        .unwrap();
    assert_eq!(
        rev_ul.status.code(),
        Some(0),
        "revert under ulimit -n 256 failed: {}",
        String::from_utf8_lossy(&rev_ul.stderr)
    );
    assert_eq!(snap(&leaf_file), file_s0);
    assert_eq!(snap(&leaf_sym), sym_s0);
    assert_eq!(fs::read_to_string(ws.join("lenrek.toml")).unwrap(), cfg1);
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["verify"], None)
            .status
            .code(),
        Some(0)
    );
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));
}

#[test]
fn t5_tempdir_guard_cleans_0000_trees_on_success_error_dryrun_without_following_symlinks() {
    use std::os::unix::fs::{MetadataExt, PermissionsExt};

    let tmp_root = TempDir::new().unwrap();
    let outside = tmp_root.path().join("outside_canary");
    fs::create_dir_all(&outside).unwrap();
    let canary = outside.join("keep.txt");
    fs::write(&canary, "CANARY_INTACT\n").unwrap();
    fs::set_permissions(&canary, fs::Permissions::from_mode(0o600)).unwrap();
    let canary_m0 = fs::symlink_metadata(&canary).unwrap();

    let xdg = tmp_root.path().join("xdg");
    fs::create_dir_all(&xdg).unwrap();
    fs::set_permissions(&xdg, fs::Permissions::from_mode(0o700)).unwrap();
    let xdg_lenrek = xdg.join("lenrek");

    let cfg = "[law]\nignore_names = [\"target\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"test\", \"-f\", \"a.txt\"]\nweight = 1\n";
    let (_ws_tmp, ws, cache, home) = setup_ws(cfg);

    let run_with_xdg = |argv: &[&str], stdin_data: Option<&str>| {
        let mut cmd = Command::new(bin());
        cmd.current_dir(&ws)
            .env("XDG_RUNTIME_DIR", &xdg)
            .env("XDG_CACHE_HOME", &cache)
            .env("HOME", &home)
            .args(argv)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let mut child = cmd.spawn().unwrap();
        if let Some(s) = stdin_data {
            use std::io::Write;
            let mut si = child.stdin.take().unwrap();
            let _ = si.write_all(s.as_bytes());
        } else {
            drop(child.stdin.take());
        }
        child.wait_with_output().unwrap()
    };

    let assert_clean_and_canary_intact = |label: &str, check_store_tmp: bool| {
        if check_store_tmp && ws.join(".lenrek/tmp").exists() {
            let entries: Vec<_> = fs::read_dir(ws.join(".lenrek/tmp"))
                .unwrap()
                .map(|e| e.unwrap().file_name())
                .collect();
            assert!(
                entries.is_empty(),
                "{label}: .lenrek/tmp leaked entries: {entries:?}"
            );
        }
        if xdg_lenrek.exists() {
            let entries: Vec<_> = fs::read_dir(&xdg_lenrek)
                .unwrap()
                .map(|e| e.unwrap().file_name())
                .collect();
            assert!(
                entries.is_empty(),
                "{label}: XDG temp dir leaked entries: {entries:?}"
            );
        }
        let m1 = fs::symlink_metadata(&canary).unwrap();
        assert_eq!(m1.ino(), canary_m0.ino(), "{label}: canary inode changed");
        assert_eq!(
            m1.mode() & 0o777,
            0o600,
            "{label}: canary permissions changed"
        );
        assert_eq!(
            fs::read_to_string(&canary).unwrap(),
            "CANARY_INTACT\n",
            "{label}: canary contents changed"
        );
    };

    assert_eq!(run_with_xdg(&["init"], Some("y\n")).status.code(), Some(0));
    assert_clean_and_canary_intact("after_init", true);

    // 1. Normal exit path (`run --trust-law --collapse auto`): actor creates 0000 subdirs +
    //    symlinks to outside canary inside BOTH shadow workspace (`target/...`) and `$TMPDIR`,
    //    and succeeds (`E: 1 -> 0`). Both TempDirGuards must clean up completely.
    let ok_script = format!(
        "mkdir -p target/l1/l2 \"$TMPDIR/t1/t2\" && \
         printf 'x\\n' > target/l1/l2/f && \
         ln -s '{out}' target/l1/l2/sym_dir && \
         ln -s '{can}' \"$TMPDIR/t1/t2/sym_file\" && \
         chmod 0000 target/l1/l2/f target/l1/l2 target/l1 \"$TMPDIR/t1/t2\" \"$TMPDIR/t1\" \"$TMPDIR\" && \
         printf 'ok\\n' > a.txt",
        out = outside.display(),
        can = canary.display()
    );
    let ok_res = run_with_xdg(
        &[
            "run",
            "--trust-law",
            "--collapse",
            "auto",
            "--",
            "sh",
            "-c",
            &ok_script,
        ],
        None,
    );
    assert_eq!(
        ok_res.status.code(),
        Some(0),
        "normal exit failed: {}",
        String::from_utf8_lossy(&ok_res.stderr)
    );
    assert_clean_and_canary_intact("normal_exit", true);

    // 2. Error exit path: actor creates 0000 subdirs (and 0000 root) + outside symlinks, then fails (`exit 1`).
    let err_script = format!(
        "mkdir -p locked/sub \"$TMPDIR/e1/e2\" && \
         printf 'x\\n' > locked/sub/f && \
         ln -s '{out}' locked/sub/sym_dir && \
         ln -s '{can}' \"$TMPDIR/e1/e2/sym_file\" && \
         chmod 0000 locked/sub/f locked/sub locked \"$TMPDIR/e1/e2\" \"$TMPDIR/e1\" \"$TMPDIR\" . && \
         exit 1",
        out = outside.display(),
        can = canary.display()
    );
    let err_res = run_with_xdg(
        &[
            "run",
            "--trust-law",
            "--collapse",
            "auto",
            "--",
            "sh",
            "-c",
            &err_script,
        ],
        None,
    );
    assert_eq!(err_res.status.code(), Some(1));
    assert_clean_and_canary_intact("error_exit", true);

    // 3. Dry-run zero-write guarantee (`chmod 0500 .lenrek`): both success and error paths clean
    //    external `work-*` and `tmp-*` 0000 trees without touching read-only `.lenrek/`.
    let store_dir = ws.join(".lenrek");
    fs::set_permissions(&store_dir, fs::Permissions::from_mode(0o500)).unwrap();
    let dry_ok_script = format!(
        "mkdir -p target/d1/d2 \"$TMPDIR/dt1/dt2\" && \
         ln -s '{out}' target/d1/d2/sym_dir && \
         chmod 0000 target/d1/d2 target/d1 \"$TMPDIR/dt1/dt2\" \"$TMPDIR/dt1\" \"$TMPDIR\" && \
         printf 'dry\\n' > a.txt",
        out = outside.display()
    );
    let dry_ok = run_with_xdg(
        &[
            "run",
            "--trust-law",
            "--collapse",
            "never",
            "--",
            "sh",
            "-c",
            &dry_ok_script,
        ],
        None,
    );
    assert_eq!(
        dry_ok.status.code(),
        Some(0),
        "dry-run on 0500 .lenrek failed: {}",
        String::from_utf8_lossy(&dry_ok.stderr)
    );
    assert_clean_and_canary_intact("dry_run_ok", false);

    let dry_err = run_with_xdg(
        &[
            "run",
            "--trust-law",
            "--collapse",
            "never",
            "--",
            "sh",
            "-c",
            &err_script,
        ],
        None,
    );
    assert_eq!(dry_err.status.code(), Some(1));
    assert_clean_and_canary_intact("dry_run_err", false);

    // Restore `.lenrek` permissions and confirm repo verifies cleanly.
    fs::set_permissions(&store_dir, fs::Permissions::from_mode(0o700)).unwrap();
    assert_eq!(run_with_xdg(&["verify"], None).status.code(), Some(0));
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));
}

#[test]
fn t5_remove_tree_force_blocks_same_fs_bind_mounts_and_supports_separate_fs_xdg() {
    use lenrek::fs::{SafeDir, remove_tree_force_in};
    use std::os::unix::fs::{MetadataExt, PermissionsExt};

    // Re-exec this single test inside an unprivileged user+mount namespace (`unshare -Urm`) so we
    // can create REAL same-filesystem bind mounts and a REAL separate-filesystem tmpfs XDG dir.
    if std::env::var_os("LENREK_TEST_IN_MOUNTNS").is_none() {
        let exe = std::env::current_exe().unwrap();
        let out = Command::new("unshare")
            .args([
                "-Urm",
                "--",
                exe.to_str().unwrap(),
                "--exact",
                "t5_remove_tree_force_blocks_same_fs_bind_mounts_and_supports_separate_fs_xdg",
                "--nocapture",
                "--test-threads=1",
            ])
            .env("LENREK_TEST_IN_MOUNTNS", "1")
            .output()
            .expect("unshare -Urm failed");
        assert!(
            out.status.success(),
            "mountns subtest failed (rc={:?}):\nstdout:\n{}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        return;
    }

    let tmp = TempDir::new().unwrap();
    let parent = SafeDir::open_root(tmp.path()).unwrap();

    // 1. Same-filesystem bind mount INSIDE the temp tree (`st_dev == st_dev`):
    //    must be rejected BEFORE chmod and BEFORE descending, while sibling 0000 subdirs still clean up.
    let outside = tmp.path().join("outside_bind_target");
    fs::create_dir_all(&outside).unwrap();
    let canary = outside.join("precious.txt");
    fs::write(&canary, "BIND_CANARY_INTACT\n").unwrap();
    fs::set_permissions(&outside, fs::Permissions::from_mode(0o500)).unwrap();

    let tree = tmp.path().join("tree_with_bind");
    let bound_sub = tree.join("bound_sub");
    let sibling_locked = tree.join("sibling_0000/nested");
    fs::create_dir_all(&bound_sub).unwrap();
    fs::create_dir_all(&sibling_locked).unwrap();
    fs::write(sibling_locked.join("junk.txt"), "delete-me\n").unwrap();
    fs::set_permissions(&sibling_locked, fs::Permissions::from_mode(0o000)).unwrap();
    fs::set_permissions(tree.join("sibling_0000"), fs::Permissions::from_mode(0o000)).unwrap();

    let mnt = Command::new("mount")
        .args(["--bind"])
        .arg(&outside)
        .arg(&bound_sub)
        .status()
        .unwrap();
    assert!(mnt.success(), "mount --bind failed");

    // Confirm this truly IS a same-filesystem bind mount (`st_dev` identical!).
    let tree_meta = fs::symlink_metadata(&tree).unwrap();
    let bound_meta = fs::symlink_metadata(&bound_sub).unwrap();
    assert_eq!(
        tree_meta.dev(),
        bound_meta.dev(),
        "test requires same-filesystem bind mount"
    );

    let res_sub = remove_tree_force_in(
        &parent.fd,
        "tree_with_bind",
        Some((tree_meta.dev(), tree_meta.ino())),
    );
    assert!(
        matches!(res_sub, Err(lenrek::kernel::LenrekError::Invalid(ref m)) if m.contains("mount boundary")),
        "expected mount boundary refusal, got {res_sub:?}"
    );
    // Outside target must NOT have been chmod'd (still 0500) and canary must be untouched!
    assert_eq!(
        fs::symlink_metadata(&outside).unwrap().mode() & 0o777,
        0o500,
        "same-FS bind mount target was chmod'd!"
    );
    assert_eq!(fs::read_to_string(&canary).unwrap(), "BIND_CANARY_INTACT\n");
    // Sibling 0000 subtree was still cleaned up safely.
    assert!(!tree.join("sibling_0000").exists());

    assert!(
        Command::new("umount")
            .arg(&bound_sub)
            .status()
            .unwrap()
            .success()
    );
    // Once unmounted, the remaining tree cleans up cleanly.
    remove_tree_force_in(
        &parent.fd,
        "tree_with_bind",
        Some((tree_meta.dev(), tree_meta.ino())),
    )
    .unwrap();
    assert!(!tree.exists());

    // 2. Same-filesystem bind mount OVER `root_name` itself:
    //    must be rejected BEFORE chmod and BEFORE entering `outside`.
    let over_root = tmp.path().join("overmounted_root");
    fs::create_dir(&over_root).unwrap();
    let over_meta0 = fs::symlink_metadata(&over_root).unwrap();
    assert!(
        Command::new("mount")
            .args(["--bind"])
            .arg(&outside)
            .arg(&over_root)
            .status()
            .unwrap()
            .success()
    );
    assert_eq!(
        fs::symlink_metadata(&over_root).unwrap().dev(),
        over_meta0.dev()
    );

    let res_root = remove_tree_force_in(
        &parent.fd,
        "overmounted_root",
        Some((over_meta0.dev(), over_meta0.ino())),
    );
    assert!(
        matches!(res_root, Err(lenrek::kernel::LenrekError::Invalid(ref m)) if m.contains("mount boundary")),
        "expected mount boundary refusal on root, got {res_root:?}"
    );
    assert_eq!(
        fs::symlink_metadata(&outside).unwrap().mode() & 0o777,
        0o500
    );
    assert_eq!(fs::read_to_string(&canary).unwrap(), "BIND_CANARY_INTACT\n");
    assert!(
        Command::new("umount")
            .arg(&over_root)
            .status()
            .unwrap()
            .success()
    );
    fs::set_permissions(&outside, fs::Permissions::from_mode(0o700)).unwrap();

    // 3. Separate-filesystem `XDG_RUNTIME_DIR` (`mount -t tmpfs`):
    //    TempDirGuard and dry-run zero-write MUST work cleanly when XDG_RUNTIME_DIR is on a
    //    different filesystem (`st_dev`) from the workspace!
    let xdg_mnt = tmp.path().join("xdg_tmpfs");
    fs::create_dir(&xdg_mnt).unwrap();
    assert!(
        Command::new("mount")
            .args(["-t", "tmpfs", "tmpfs"])
            .arg(&xdg_mnt)
            .status()
            .unwrap()
            .success()
    );
    fs::set_permissions(&xdg_mnt, fs::Permissions::from_mode(0o700)).unwrap();

    let ws = tmp.path().join("ws");
    fs::create_dir(&ws).unwrap();
    assert_ne!(
        fs::symlink_metadata(&xdg_mnt).unwrap().dev(),
        fs::symlink_metadata(&ws).unwrap().dev(),
        "test requires XDG_RUNTIME_DIR on a separate filesystem from workspace"
    );

    let cfg = "[law]\nignore_names = [\"target\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n";
    fs::write(ws.join("lenrek.toml"), cfg).unwrap();

    let init_out = Command::new(bin())
        .current_dir(&ws)
        .env("XDG_RUNTIME_DIR", &xdg_mnt)
        .env("HOME", tmp.path())
        .args(["init"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .and_then(|mut c| {
            use std::io::Write;
            let _ = c.stdin.take().unwrap().write_all(b"y\n");
            c.wait_with_output()
        })
        .unwrap();
    assert_eq!(
        init_out.status.code(),
        Some(0),
        "init on separate-FS XDG failed: {}",
        String::from_utf8_lossy(&init_out.stderr)
    );

    // Dry-run on read-only 0500 `.lenrek/` with separate-FS tmpfs `XDG_RUNTIME_DIR` + 0000 subdirs!
    fs::set_permissions(ws.join(".lenrek"), fs::Permissions::from_mode(0o500)).unwrap();
    let dry_out = Command::new(bin())
        .current_dir(&ws)
        .env("XDG_RUNTIME_DIR", &xdg_mnt)
        .env("HOME", tmp.path())
        .args([
            "run",
            "--trust-law",
            "--collapse",
            "never",
            "--",
            "sh",
            "-c",
            "mkdir -p target/x/y \"$TMPDIR/a/b\" && chmod 0000 target/x/y target/x \"$TMPDIR/a/b\" \"$TMPDIR/a\" \"$TMPDIR\" && printf 'hi\\n' > a.txt",
        ])
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert_eq!(
        dry_out.status.code(),
        Some(0),
        "dry-run on separate-FS XDG failed: {}",
        String::from_utf8_lossy(&dry_out.stderr)
    );
    let xdg_lenrek = xdg_mnt.join("lenrek");
    let leftovers: Vec<_> = fs::read_dir(&xdg_lenrek)
        .unwrap()
        .map(|e| e.unwrap().file_name())
        .collect();
    assert!(
        leftovers.is_empty(),
        "separate-FS XDG temp dir leaked entries: {leftovers:?}"
    );

    fs::set_permissions(ws.join(".lenrek"), fs::Permissions::from_mode(0o700)).unwrap();
    assert!(
        Command::new("umount")
            .arg(&xdg_mnt)
            .status()
            .unwrap()
            .success()
    );
}

#[test]
fn t5_crashed_work_and_tmp_reaping_preserves_active_run_and_zero_write() {
    use std::os::unix::fs::PermissionsExt;
    use std::time::{Duration, Instant};

    let tmp_root = TempDir::new().unwrap();
    let xdg = tmp_root.path().join("xdg");
    fs::create_dir_all(&xdg).unwrap();
    fs::set_permissions(&xdg, fs::Permissions::from_mode(0o700)).unwrap();
    let xdg_lenrek = xdg.join("lenrek");

    let coord = tmp_root.path().join("coord");
    fs::create_dir_all(&coord).unwrap();
    fs::set_permissions(&coord, fs::Permissions::from_mode(0o700)).unwrap();

    let cfg = "[law]\nignore_names = [\"target\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"test\", \"-f\", \"target_live.txt\"]\nweight = 1\n";
    let (_ws_tmp, ws, cache, home) = setup_ws(cfg);

    let wait_for = |p: &Path, label: &str| {
        let deadline = Instant::now() + Duration::from_secs(10);
        while !p.exists() {
            assert!(Instant::now() < deadline, "timed out waiting for {label}");
            std::thread::sleep(Duration::from_millis(10));
        }
    };
    let list_names = |dir: &Path| -> Vec<String> {
        if !dir.exists() {
            return vec![];
        }
        let mut out: Vec<String> = fs::read_dir(dir)
            .unwrap()
            .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
            .collect();
        out.sort();
        out
    };

    // Init repo.
    let init_out = Command::new(bin())
        .current_dir(&ws)
        .env("XDG_RUNTIME_DIR", &xdg)
        .env("XDG_CACHE_HOME", &cache)
        .env("HOME", &home)
        .args(["init"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .and_then(|mut c| {
            use std::io::Write;
            let _ = c.stdin.take().unwrap().write_all(b"y\n");
            c.wait_with_output()
        })
        .unwrap();
    assert_eq!(init_out.status.code(), Some(0));

    // Place ambiguous unowned directories in both `.lenrek/tmp` and `xdg/lenrek`: must NEVER be touched!
    let unowned_store = ws.join(".lenrek/tmp/work-unowned");
    let unowned_xdg = xdg_lenrek.join("tmp-unowned");
    fs::create_dir_all(&unowned_store).unwrap();
    fs::write(unowned_store.join("stay.txt"), "stay-store\n").unwrap();
    fs::create_dir_all(&unowned_xdg).unwrap();
    fs::write(unowned_xdg.join("stay.txt"), "stay-xdg\n").unwrap();

    // 1. Start an ACTIVE concurrent run (#A) using `--host-access` so its actor can signal via `coord`
    //    when its own `work-*` (in `.lenrek/tmp`) and `tmp-*` (in `xdg/lenrek`) are live, then wait.
    let active_ready = coord.join("active_ready");
    let active_release = coord.join("active_release");
    let active_script = format!(
        "printf 'live-shadow\\n' > target_live.txt && \
         printf 'live-tmp\\n' > \"$TMPDIR/live.txt\" && \
         printf 'ready\\n' > '{}' && \
         while [ ! -f '{}' ]; do sleep 0.02; done && \
         test -f target_live.txt && test -f \"$TMPDIR/live.txt\"",
        active_ready.display(),
        active_release.display()
    );
    let active_child = Command::new(bin())
        .current_dir(&ws)
        .env("XDG_RUNTIME_DIR", &xdg)
        .env("XDG_CACHE_HOME", &cache)
        .env("HOME", &home)
        .args([
            "run",
            "--trust-law",
            "--host-access",
            "--collapse",
            "auto",
            "--",
            "sh",
            "-c",
            &active_script,
        ])
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    wait_for(&active_ready, "active_child ready");

    let active_store_before = list_names(&ws.join(".lenrek/tmp"));
    let active_work_name = active_store_before
        .iter()
        .find(|n| n.starts_with("work-") && n.as_str() != "work-unowned")
        .expect("active work-* missing")
        .clone();
    let active_xdg_before = list_names(&xdg_lenrek);
    let active_tmp_name = active_xdg_before
        .iter()
        .find(|n| n.starts_with("tmp-") && n.as_str() != "tmp-unowned")
        .expect("active tmp-* missing")
        .clone();

    // 2. Start a SECOND run (#B) that creates 0000 subdirs inside BOTH its `work-*` and `tmp-*`,
    //    signals `crash_ready`, and then gets `SIGKILL`'d!
    let crash_ready = coord.join("crash_ready");
    let crash_script = format!(
        "mkdir -p target/c1/c2 \"$TMPDIR/k1/k2\" && \
         printf 'x\\n' > target/c1/c2/f && \
         chmod 0000 target/c1/c2/f target/c1/c2 target/c1 \"$TMPDIR/k1/k2\" \"$TMPDIR/k1\" && \
         printf 'ready\\n' > '{}' && \
         sleep 30",
        crash_ready.display()
    );
    let mut crash_child = Command::new(bin())
        .current_dir(&ws)
        .env("XDG_RUNTIME_DIR", &xdg)
        .env("XDG_CACHE_HOME", &cache)
        .env("HOME", &home)
        .args([
            "run",
            "--trust-law",
            "--host-access",
            "--collapse",
            "auto",
            "--",
            "sh",
            "-c",
            &crash_script,
        ])
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    wait_for(&crash_ready, "crash_child ready");
    crash_child.kill().unwrap();
    let _ = crash_child.wait().unwrap();

    // Confirm #B left crashed `work-*` in `.lenrek/tmp` AND crashed `tmp-*` in `xdg/lenrek`.
    let crashed_work_name = list_names(&ws.join(".lenrek/tmp"))
        .into_iter()
        .find(|n| n.starts_with("work-") && n != "work-unowned" && *n != active_work_name)
        .expect("crashed work-* should remain immediately after SIGKILL");
    let crashed_tmp_name = list_names(&xdg_lenrek)
        .into_iter()
        .find(|n| n.starts_with("tmp-") && n != "tmp-unowned" && *n != active_tmp_name)
        .expect("crashed tmp-* should remain immediately after SIGKILL");

    // 3. Dry-run (`--collapse never`) with read-only `0500 .lenrek/` while #A is STILL ACTIVE:
    //    - Reaps #B's crashed `tmp-*` in `xdg/lenrek`
    //    - Preserves #A's active `tmp-*` AND `tmp-unowned`
    //    - Preserves `.lenrek/` zero-write contract (does NOT touch `0500 .lenrek/tmp`!).
    fs::set_permissions(ws.join(".lenrek"), fs::Permissions::from_mode(0o500)).unwrap();
    let dry_out = Command::new(bin())
        .current_dir(&ws)
        .env("XDG_RUNTIME_DIR", &xdg)
        .env("XDG_CACHE_HOME", &cache)
        .env("HOME", &home)
        .args([
            "run",
            "--trust-law",
            "--collapse",
            "never",
            "--",
            "sh",
            "-c",
            "printf 'dry\\n' > target_live.txt",
        ])
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert_eq!(
        dry_out.status.code(),
        Some(0),
        "dry-run failed: {}",
        String::from_utf8_lossy(&dry_out.stderr)
    );
    assert!(
        !xdg_lenrek.join(&crashed_tmp_name).exists(),
        "dry-run should reap crashed tmp-* in external base"
    );
    assert!(
        xdg_lenrek.join(&active_tmp_name).exists(),
        "active run's tmp-* must stay intact"
    );
    assert!(unowned_xdg.exists(), "unowned tmp-* must stay intact");
    assert!(
        ws.join(".lenrek/tmp").join(&crashed_work_name).exists(),
        "dry-run must NOT write to 0500 .lenrek/tmp"
    );

    // 4. Restore `0700 .lenrek` and run a normal mutating `lenrek run` (#C) while #A is STILL ACTIVE:
    //    - Reaps #B's crashed 0000 `work-*` in `.lenrek/tmp`
    //    - Preserves #A's active `work-*` and `tmp-*` AND both unowned directories!
    fs::set_permissions(ws.join(".lenrek"), fs::Permissions::from_mode(0o700)).unwrap();
    let run_c = Command::new(bin())
        .current_dir(&ws)
        .env("XDG_RUNTIME_DIR", &xdg)
        .env("XDG_CACHE_HOME", &cache)
        .env("HOME", &home)
        .args([
            "run",
            "--trust-law",
            "--collapse",
            "ask",
            "--",
            "sh",
            "-c",
            "printf 'c\\n' > c.txt",
        ])
        .stdin(Stdio::null())
        .output()
        .unwrap();
    // Ask-mode declines commit on closed stdin (exit 1), which still creates/cleans its own shadow and reaps dead `work-*`.
    assert_eq!(run_c.status.code(), Some(1));
    assert!(
        !ws.join(".lenrek/tmp").join(&crashed_work_name).exists(),
        "crashed 0000 work-* in .lenrek/tmp must be reaped"
    );
    assert!(
        ws.join(".lenrek/tmp").join(&active_work_name).exists(),
        "active concurrent run's work-* must stay intact"
    );
    assert!(
        xdg_lenrek.join(&active_tmp_name).exists(),
        "active concurrent run's tmp-* must stay intact"
    );
    assert!(unowned_store.exists() && unowned_xdg.exists());

    // 5. Release active run #A and confirm it still sees its live shadow/tmp and finishes cleanly!
    fs::write(&active_release, "go\n").unwrap();
    let active_out = active_child.wait_with_output().unwrap();
    assert_eq!(
        active_out.status.code(),
        Some(0),
        "active run #A failed after concurrent reaping: {}",
        String::from_utf8_lossy(&active_out.stderr)
    );
    assert!(!ws.join(".lenrek/tmp").join(&active_work_name).exists());
    assert!(!xdg_lenrek.join(&active_tmp_name).exists());
    assert_eq!(
        fs::read_to_string(unowned_store.join("stay.txt")).unwrap(),
        "stay-store\n"
    );
    assert_eq!(
        fs::read_to_string(unowned_xdg.join("stay.txt")).unwrap(),
        "stay-xdg\n"
    );
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));
}

#[derive(Clone, Copy)]
enum HomeEnv<'a> {
    Set(&'a Path),
    Raw(&'a str),
    Unset,
}

fn run_lenrek_home_env(
    ws: &Path,
    cache: &Path,
    home_env: HomeEnv<'_>,
    args: &[&str],
    stdin_data: Option<&str>,
) -> Output {
    let mut cmd = Command::new(bin());
    cmd.args(args)
        .current_dir(ws)
        .env("XDG_RUNTIME_DIR", cache)
        .env("XDG_CACHE_HOME", cache)
        .stdin(if stdin_data.is_some() {
            Stdio::piped()
        } else {
            Stdio::null()
        })
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    match home_env {
        HomeEnv::Set(p) => {
            cmd.env("HOME", p);
        }
        HomeEnv::Raw(s) => {
            cmd.env("HOME", s);
        }
        HomeEnv::Unset => {
            cmd.env_remove("HOME");
        }
    }
    let mut child = cmd.spawn().expect("spawn lenrek");
    if let Some(data) = stdin_data {
        write_stdin_ignore_epipe(&mut child, data);
    }
    child.wait_with_output().expect("wait lenrek")
}

fn seed_historical_schema_v1_genesis(ws: &Path, toml_body: &str, extra_files: &[(&str, &str)]) {
    let spec: lenrek::kernel::LawSpec = toml::from_str(toml_body).unwrap();
    let objs_dir = ws.join(".lenrek/objects");
    let nodes_dir = ws.join(".lenrek/nodes");
    fs::create_dir_all(&objs_dir).unwrap();
    fs::create_dir_all(&nodes_dir).unwrap();

    let mut u0 = Tree::new();
    let mut insert_file = |rel: &str, body: &str| {
        fs::write(ws.join(rel), body).unwrap();
        let sha = hash_blob(body.as_bytes());
        fs::write(objs_dir.join(&sha), body.as_bytes()).unwrap();
        u0.insert(
            rel.to_string(),
            Entry::File {
                sha256: sha,
                exec: false,
            },
        );
    };
    insert_file("lenrek.toml", toml_body);
    for (rel, body) in extra_files {
        insert_file(rel, body);
    }

    let (w0, p0) = project(&u0, &spec.law);
    let mut passed: Vec<String> = spec.invariant.iter().map(|i| i.name.clone()).collect();
    passed.sort();
    let delta: Vec<DeltaEntry> = u0
        .iter()
        .map(|(k, v)| DeltaEntry {
            path: k.clone(),
            old: None,
            new: Some(v.clone()),
        })
        .collect();
    let n0 = ProofNode {
        version: SCHEMA_VERSION,
        kind: StepKind::Genesis,
        parent: None,
        message: Some("historical schema v1 genesis".to_string()),
        w1: hash_world(&Tree::new()).unwrap(),
        w2: hash_world(&w0).unwrap(),
        l1: hash_law(&Tree::new()).unwrap(),
        l2: hash_law(&p0).unwrap(),
        before: None,
        after: Metrics { energy: 0, passed },
        confirmation: Confirmation::LawAmend,
        delta,
        node_hash: String::new(),
    }
    .seal()
    .unwrap();
    fs::write(
        nodes_dir.join(format!("{}.json", n0.node_hash)),
        serde_json::to_vec_pretty(&n0).unwrap(),
    )
    .unwrap();
    fs::write(ws.join(".lenrek/HEAD"), format!("{}\n", n0.node_hash)).unwrap();
}

#[test]
fn h1_legitimate_narrow_allowlist_grants_and_confinement() {
    let tmp = TempDir::new().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let ws = root.join("ws");
    let cache = root.join("cache");
    let home = root.join("home");
    let abs_ro_dir = root.join("abs_ro_dir");
    let abs_ro_file = root.join("abs_ro_file.txt");
    let abs_rw_dir = root.join("abs_rw_dir");
    let abs_rw_file = root.join("abs_rw_file.txt");
    let home_ro_dir = home.join(".ro_dir");
    let home_ro_file = home.join("ro_file.txt");
    let home_rw_dir = home.join(".rw_dir");
    let home_rw_file = home.join("rw_file.txt");
    let sibling_secret = root.join("sibling_secret.txt");
    let home_secret = home.join("home_secret.txt");

    for d in [
        &ws,
        &cache,
        &home,
        &abs_ro_dir,
        &abs_rw_dir,
        &home_ro_dir,
        &home_rw_dir,
    ] {
        fs::create_dir_all(d).unwrap();
    }
    fs::set_permissions(&cache, fs::Permissions::from_mode(0o700)).unwrap();
    fs::write(abs_ro_dir.join("in.txt"), "ABS_RO_DIR\n").unwrap();
    fs::write(&abs_ro_file, "ABS_RO_FILE\n").unwrap();
    fs::write(&abs_rw_file, "init\n").unwrap();
    fs::write(home_ro_dir.join("in.txt"), "HOME_RO_DIR\n").unwrap();
    fs::write(&home_ro_file, "HOME_RO_FILE\n").unwrap();
    fs::write(&home_rw_file, "init\n").unwrap();
    fs::write(&sibling_secret, "TOP_SECRET_SIBLING\n").unwrap();
    fs::write(&home_secret, "TOP_SECRET_HOME\n").unwrap();

    // 1. Narrow grants (abs dir with trailing `/`, abs file, ~/ dir, ~/ file, plus ENOENT portable entries)
    //    succeed for both read_allow and rw_allow, interactively and under --trust-law.
    let probe_ok_cmd = format!(
        "grep -qx ABS_RO_DIR '{}' && \
         grep -qx ABS_RO_FILE '{}' && \
         grep -qx HOME_RO_DIR '{}' && \
         grep -qx HOME_RO_FILE '{}' && \
         printf 'rw1\\n' > '{}' && \
         printf 'rw2\\n' > '{}' && \
         printf 'rw3\\n' > '{}' && \
         printf 'rw4\\n' > '{}'",
        abs_ro_dir.join("in.txt").display(),
        abs_ro_file.display(),
        home_ro_dir.join("in.txt").display(),
        home_ro_file.display(),
        abs_rw_dir.join("out.txt").display(),
        abs_rw_file.display(),
        home_rw_dir.join("out.txt").display(),
        home_rw_file.display(),
    );
    let absent_abs = root.join("absent_portable");
    let cfg_ok = format!(
        "[law]\n\
         collapse = \"auto\"\n\
         read_allow = [\"{}/\", \"{}\", \"~/.ro_dir/\", \"~/ro_file.txt\", \"~/.absent_ro\"]\n\
         rw_allow = [\"{}\", \"{}\", \"~/.rw_dir\", \"~/rw_file.txt\", \"{}\"]\n\n\
         [[invariant]]\n\
         name = \"narrow_ok\"\n\
         cmd = [\"sh\", \"-c\", {:?}]\n\
         weight = 10\n",
        abs_ro_dir.display(),
        abs_ro_file.display(),
        abs_rw_dir.display(),
        abs_rw_file.display(),
        absent_abs.display(),
        probe_ok_cmd,
    );
    fs::write(ws.join("lenrek.toml"), &cfg_ok).unwrap();

    let st_trust = run_lenrek(&ws, &cache, &home, &["status", "--trust-law"], None);
    assert_eq!(
        st_trust.status.code(),
        Some(0),
        "narrow grants failed under --trust-law: {}",
        String::from_utf8_lossy(&st_trust.stderr)
    );
    assert!(String::from_utf8_lossy(&st_trust.stdout).contains("EQUILIBRIUM (E=0)"));
    assert_eq!(
        fs::read_to_string(abs_rw_dir.join("out.txt")).unwrap(),
        "rw1\n"
    );
    assert_eq!(fs::read_to_string(&abs_rw_file).unwrap(), "rw2\n");
    assert_eq!(
        fs::read_to_string(home_rw_dir.join("out.txt")).unwrap(),
        "rw3\n"
    );
    assert_eq!(fs::read_to_string(&home_rw_file).unwrap(), "rw4\n");

    // 2. Siblings outside allowlist remain denied for both read and write under --trust-law.
    for (label, cmd_str) in [
        (
            "read_sibling",
            format!("cat '{}'", sibling_secret.display()),
        ),
        (
            "write_sibling",
            format!("echo pwn > '{}'", sibling_secret.display()),
        ),
        (
            "read_home_sibling",
            format!("cat '{}'", home_secret.display()),
        ),
        (
            "write_home_sibling",
            format!("echo pwn > '{}'", home_secret.display()),
        ),
    ] {
        let cfg = format!(
            "[law]\n\
             read_allow = [\"{}\", \"{}\", \"~/.ro_dir\", \"~/ro_file.txt\"]\n\
             rw_allow = [\"{}\", \"{}\", \"~/.rw_dir\", \"~/rw_file.txt\"]\n\n\
             [[invariant]]\n\
             name = \"{label}\"\n\
             cmd = [\"sh\", \"-c\", {:?}]\n\
             weight = 10\n",
            abs_ro_dir.display(),
            abs_ro_file.display(),
            abs_rw_dir.display(),
            abs_rw_file.display(),
            cmd_str,
        );
        fs::write(ws.join("lenrek.toml"), &cfg).unwrap();
        let out = run_lenrek(&ws, &cache, &home, &["status", "--trust-law"], None);
        assert_eq!(
            out.status.code(),
            Some(1),
            "sibling access `{label}` must be denied by Landlock: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    assert_eq!(
        fs::read_to_string(&sibling_secret).unwrap(),
        "TOP_SECRET_SIBLING\n"
    );
    assert_eq!(
        fs::read_to_string(&home_secret).unwrap(),
        "TOP_SECRET_HOME\n"
    );

    // 3. read_allow remains strictly read-only under --trust-law (both abs and ~/ dir/file).
    for (label, target) in [
        ("ro_abs_dir", abs_ro_dir.join("pwn.txt")),
        ("ro_abs_file", abs_ro_file.clone()),
        ("ro_home_dir", home_ro_dir.join("pwn.txt")),
        ("ro_home_file", home_ro_file.clone()),
    ] {
        let cfg = format!(
            "[law]\n\
             read_allow = [\"{}\", \"{}\", \"~/.ro_dir\", \"~/ro_file.txt\"]\n\n\
             [[invariant]]\n\
             name = \"{label}\"\n\
             cmd = [\"sh\", \"-c\", {:?}]\n\
             weight = 10\n",
            abs_ro_dir.display(),
            abs_ro_file.display(),
            format!("echo pwn > '{}'", target.display()),
        );
        fs::write(ws.join("lenrek.toml"), &cfg).unwrap();
        let out = run_lenrek(&ws, &cache, &home, &["status", "--trust-law"], None);
        assert_eq!(
            out.status.code(),
            Some(1),
            "write to read_allow `{label}` must be denied"
        );
    }
    assert!(!abs_ro_dir.join("pwn.txt").exists());
    assert_eq!(fs::read_to_string(&abs_ro_file).unwrap(), "ABS_RO_FILE\n");
    assert!(!home_ro_dir.join("pwn.txt").exists());
    assert_eq!(fs::read_to_string(&home_ro_file).unwrap(), "HOME_RO_FILE\n");

    // 4. Same confinement holds across `init` and `run --trust-law` (Actor never inherits Probe allowlists).
    fs::write(ws.join("lenrek.toml"), &cfg_ok).unwrap();
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    let actor_exfil = run_lenrek(
        &ws,
        &cache,
        &home,
        &[
            "run",
            "--trust-law",
            "--",
            "sh",
            "-c",
            &format!("cat '{}' > stolen.txt", abs_ro_file.display()),
        ],
        None,
    );
    assert_eq!(
        actor_exfil.status.code(),
        Some(1),
        "Actor exfil should be rejected with exit 1, got {:?}: {}",
        actor_exfil.status.code(),
        String::from_utf8_lossy(&actor_exfil.stderr)
    );
    assert!(!ws.join("stolen.txt").exists());
}

#[test]
fn h1_invalid_allowlist_fails_closed_before_probes_run() {
    let tmp = TempDir::new().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let ws = root.join("ws");
    let cache = root.join("cache");
    let home = root.join("home");
    let sentinel_dir = root.join("sentinel_dir");
    let sentinel_file = sentinel_dir.join("probe_ran");
    let leak_file = sentinel_dir.join("leaked.txt");
    let secret_file = root.join("host_secret.txt");
    let real_host_dir = root.join("real_host_dir");

    for d in [&ws, &cache, &home, &sentinel_dir, &real_host_dir] {
        fs::create_dir_all(d).unwrap();
    }
    fs::set_permissions(&cache, fs::Permissions::from_mode(0o700)).unwrap();
    fs::create_dir_all(ws.join("sub")).unwrap();
    fs::create_dir_all(home.join(".cargo")).unwrap();
    fs::write(&secret_file, "HOST_SECRET_A09\n").unwrap();
    fs::write(home.join("secret.txt"), "HOME_SECRET_A09\n").unwrap();
    fs::write(real_host_dir.join("target.txt"), "TARGET_SECRET\n").unwrap();

    // Plant workspace symlinks for A09 relative & HOME-fallback escape tests.
    std::os::unix::fs::symlink(&secret_file, ws.join("cache")).unwrap();
    std::os::unix::fs::symlink(&secret_file, ws.join(".cargo")).unwrap();
    fs::create_dir_all(ws.join("relhome")).unwrap();
    std::os::unix::fs::symlink(&secret_file, ws.join("relhome/.cargo")).unwrap();

    // Plant host symlinks (leaf, dangling, intermediate).
    let leaf_sym = root.join("leaf_sym");
    let dangling_sym = root.join("dangling_sym");
    let dir_sym = root.join("dir_sym");
    std::os::unix::fs::symlink(&secret_file, &leaf_sym).unwrap();
    std::os::unix::fs::symlink(root.join("no_such_target"), &dangling_sym).unwrap();
    std::os::unix::fs::symlink(&real_host_dir, &dir_sym).unwrap();

    let assert_rejected_before_probe = |label: &str,
                                        bad_entry: &str,
                                        home_env: HomeEnv<'_>,
                                        expected_err: &str| {
        let probe_cmd = format!(
            "printf ran > '{}'; cat '{}' > '{}' 2>/dev/null || true",
            sentinel_file.display(),
            secret_file.display(),
            leak_file.display()
        );
        for field in ["read_allow", "rw_allow"] {
            let _ = fs::remove_file(&sentinel_file);
            let _ = fs::remove_file(&leak_file);
            let cfg = if field == "read_allow" {
                format!(
                    "[law]\nread_allow = [{bad_entry:?}]\nrw_allow = [{:?}]\n\n\
                         [[invariant]]\nname = \"sentinel\"\ncmd = [\"sh\", \"-c\", {probe_cmd:?}]\nweight = 10\n",
                    sentinel_dir.display().to_string(),
                )
            } else {
                format!(
                    "[law]\nrw_allow = [{:?}, {bad_entry:?}]\n\n\
                         [[invariant]]\nname = \"sentinel\"\ncmd = [\"sh\", \"-c\", {probe_cmd:?}]\nweight = 10\n",
                    sentinel_dir.display().to_string(),
                )
            };
            fs::write(ws.join("lenrek.toml"), &cfg).unwrap();
            let out = run_lenrek_home_env(&ws, &cache, home_env, &["status", "--trust-law"], None);
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert_eq!(
                out.status.code(),
                Some(2),
                "[{label}/{field}] expected exit 2, got {:?}, stdout={}, stderr={stderr}",
                out.status.code(),
                String::from_utf8_lossy(&out.stdout),
            );
            assert!(
                stderr.contains(field) && stderr.contains(expected_err),
                "[{label}/{field}] stderr `{stderr}` did not contain `{field}` and `{expected_err}`"
            );
            assert!(
                !sentinel_file.exists(),
                "[{label}/{field}] probe ran despite invalid allowlist entry `{bad_entry}`!"
            );
            assert!(
                !leak_file.exists(),
                "[{label}/{field}] secret leaked via `{bad_entry}`!"
            );
        }
    };

    // 1. Relative path + workspace symlink escape (A09)
    assert_rejected_before_probe(
        "rel_a09",
        "cache",
        HomeEnv::Set(&home),
        "relative paths are forbidden",
    );
    assert_rejected_before_probe(
        "rel_dot",
        "./cache",
        HomeEnv::Set(&home),
        "relative paths are forbidden",
    );
    assert_rejected_before_probe(
        "rel_parent",
        "../host_secret.txt",
        HomeEnv::Set(&home),
        "relative paths are forbidden",
    );

    // 2. Bare `~` and `~/`
    assert_rejected_before_probe(
        "bare_tilde",
        "~",
        HomeEnv::Set(&home),
        "bare `~` or `~/` is forbidden",
    );
    assert_rejected_before_probe(
        "bare_tilde_slash",
        "~/",
        HomeEnv::Set(&home),
        "bare `~` or `~/` is forbidden",
    );

    // 3. `~/...` with unset HOME, empty HOME="", relative HOME, root HOME (with planted ws/.cargo symlink!)
    assert_rejected_before_probe(
        "tilde_unset_home",
        "~/.cargo",
        HomeEnv::Unset,
        "HOME is not set",
    );
    assert_rejected_before_probe(
        "tilde_empty_home",
        "~/.cargo",
        HomeEnv::Raw(""),
        "HOME is empty",
    );
    assert_rejected_before_probe(
        "tilde_relative_home",
        "~/.cargo",
        HomeEnv::Raw("relhome"),
        "HOME must be an absolute path",
    );
    assert_rejected_before_probe(
        "tilde_root_home",
        "~/.cargo",
        HomeEnv::Raw("/"),
        "HOME must not be `/`",
    );

    // 4. `..` traversal, `~//etc`, blanket `/`, path == w_live, path inside w_live
    assert_rejected_before_probe(
        "tilde_dotdot",
        "~/.cargo/../secret.txt",
        HomeEnv::Set(&home),
        "must not contain empty, `.`, or `..` segments",
    );
    let abs_dotdot = format!("{}/../host_secret.txt", home.display());
    assert_rejected_before_probe(
        "abs_dotdot",
        &abs_dotdot,
        HomeEnv::Set(&home),
        "must not contain empty, `.`, or `..` segments",
    );
    assert_rejected_before_probe(
        "tilde_double_slash",
        "~//etc",
        HomeEnv::Set(&home),
        "invalid `~/` subpath",
    );
    assert_rejected_before_probe(
        "blanket_root",
        "/",
        HomeEnv::Set(&home),
        "blanket root `/` is forbidden",
    );
    assert_rejected_before_probe(
        "eq_w_live",
        ws.to_str().unwrap(),
        HomeEnv::Set(&home),
        "must lie outside workspace",
    );
    assert_rejected_before_probe(
        "inside_w_live",
        ws.join("sub").to_str().unwrap(),
        HomeEnv::Set(&home),
        "must lie outside workspace",
    );

    // 5. Host symlinks: leaf, dangling, intermediate (existing and missing leaf)
    assert_rejected_before_probe(
        "host_leaf_sym",
        leaf_sym.to_str().unwrap(),
        HomeEnv::Set(&home),
        "symlinks are not allowed",
    );
    assert_rejected_before_probe(
        "host_dangling_sym",
        dangling_sym.to_str().unwrap(),
        HomeEnv::Set(&home),
        "symlinks are not allowed",
    );
    assert_rejected_before_probe(
        "host_inter_sym_existing",
        dir_sym.join("target.txt").to_str().unwrap(),
        HomeEnv::Set(&home),
        "symlinks are not allowed",
    );
    assert_rejected_before_probe(
        "host_inter_sym_missing",
        dir_sym.join("missing.txt").to_str().unwrap(),
        HomeEnv::Set(&home),
        "symlinks are not allowed",
    );
    assert_eq!(
        fs::read_to_string(&secret_file).unwrap(),
        "HOST_SECRET_A09\n"
    );
}

#[test]
fn h1_cross_cli_consistency_and_schema_v1_offline_verify_compat() {
    // Part A: Pre-H1 historical Schema v1 chain with relative `read_allow = ["cache"]`.
    // Offline `verify` and `verify.py` MUST remain unaffected (rc=0, zero probes), while
    // EVERY probe-executing CLI command MUST fail closed (rc=2) BEFORE any probe runs.
    {
        let tmp = TempDir::new().unwrap();
        let root = fs::canonicalize(tmp.path()).unwrap();
        let ws = root.join("ws");
        let cache = root.join("cache");
        let home = root.join("home");
        let sentinel_dir = root.join("sentinel_dir");
        let sentinel = sentinel_dir.join("probe_ran");
        let secret = root.join("secret.txt");
        for d in [&ws, &cache, &home, &sentinel_dir] {
            fs::create_dir_all(d).unwrap();
        }
        fs::set_permissions(&cache, fs::Permissions::from_mode(0o700)).unwrap();
        fs::write(&secret, "HISTORICAL_SECRET\n").unwrap();

        let probe_cmd = format!("printf ran > '{}'", sentinel.display());
        let hist_toml = format!(
            "[law]\n\
             collapse = \"auto\"\n\
             read_allow = [\"cache\"]\n\
             rw_allow = [{:?}]\n\n\
             [[invariant]]\n\
             name = \"sentinel\"\n\
             cmd = [\"sh\", \"-c\", {probe_cmd:?}]\n\
             weight = 10\n",
            sentinel_dir.display().to_string(),
        );
        seed_historical_schema_v1_genesis(&ws, &hist_toml, &[("a.txt", "v1\n")]);

        // Offline verify + verify.py remain 100% compatible with Schema v1 historical chains.
        let v_rust = run_lenrek(&ws, &cache, &home, &["verify"], None);
        assert_eq!(
            v_rust.status.code(),
            Some(0),
            "offline verify broke Schema v1 compat: {}",
            String::from_utf8_lossy(&v_rust.stderr)
        );
        let v_py = run_verify_py(&ws);
        assert_eq!(
            v_py.status.code(),
            Some(0),
            "verify.py broke Schema v1 compat: {}",
            String::from_utf8_lossy(&v_py.stderr)
        );
        assert!(!sentinel.exists());

        // Every probe-executing CLI path enforces the same policy before running any probe.
        let a09_actor = format!("ln -s '{}' cache && echo v2 > a.txt", secret.display());
        let cases: &[(&str, Vec<&str>, Option<&str>)] = &[
            ("status_interactive", vec!["status"], Some("y\n")),
            ("status_trust", vec!["status", "--trust-law"], None),
            (
                "run_candidate_trust",
                vec!["run", "--trust-law", "--", "sh", "-c", &a09_actor],
                None,
            ),
            (
                "run_baseline_trust",
                vec![
                    "run",
                    "--verify-baseline",
                    "--trust-law",
                    "--",
                    "sh",
                    "-c",
                    "echo v2 > a.txt",
                ],
                None,
            ),
            (
                "run_interactive",
                vec!["run", "--", "sh", "-c", "echo v2 > a.txt"],
                Some("y\n"),
            ),
            ("amend_reprobe", vec!["amend", "--reprobe"], Some("y\n")),
            (
                "verify_replay_interactive",
                vec!["verify", "--replay"],
                Some("y\n"),
            ),
            (
                "verify_replay_trust",
                vec!["verify", "--replay", "--trust-law"],
                None,
            ),
        ];
        for (label, args, stdin_data) in cases {
            let out = run_lenrek(&ws, &cache, &home, args, *stdin_data);
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert_eq!(
                out.status.code(),
                Some(2),
                "[{label}] expected exit 2, got {:?}, stderr={stderr}",
                out.status.code(),
            );
            assert!(
                stderr.contains("read_allow") && stderr.contains("relative paths are forbidden"),
                "[{label}] stderr `{stderr}` did not report allowlist relative-path rejection"
            );
            assert!(!sentinel.exists(), "[{label}] probe executed!");
        }
    }

    // Part B: `init`, `amend -- <cmd>`, and runtime `HOME` unsetting on a valid `~/.cargo` repo.
    {
        let tmp = TempDir::new().unwrap();
        let root = fs::canonicalize(tmp.path()).unwrap();
        let ws = root.join("ws");
        let cache = root.join("cache");
        let home = root.join("home");
        let sentinel_dir = root.join("sentinel_dir");
        let sentinel = sentinel_dir.join("probe_ran");
        for d in [&ws, &cache, &home, &sentinel_dir] {
            fs::create_dir_all(d).unwrap();
        }
        fs::set_permissions(&cache, fs::Permissions::from_mode(0o700)).unwrap();
        fs::create_dir_all(home.join(".cargo")).unwrap();
        fs::write(ws.join("a.txt"), "v1\n").unwrap();

        let probe_cmd = format!("printf ran > '{}'", sentinel.display());

        // B1. `lenrek init` rejects invalid allowlist BEFORE creating `.lenrek/` or running probes.
        let bad_init_toml = format!(
            "[law]\nread_allow = [\"cache\"]\nrw_allow = [{:?}]\n\n\
             [[invariant]]\nname = \"sentinel\"\ncmd = [\"sh\", \"-c\", {probe_cmd:?}]\nweight = 10\n",
            sentinel_dir.display().to_string(),
        );
        fs::write(ws.join("lenrek.toml"), &bad_init_toml).unwrap();
        let init_bad = run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"));
        let init_bad_err = String::from_utf8_lossy(&init_bad.stderr);
        assert_eq!(
            init_bad.status.code(),
            Some(2),
            "init should reject relative allowlist: {init_bad_err}"
        );
        assert!(
            init_bad_err.contains("read_allow")
                && init_bad_err.contains("relative paths are forbidden"),
            "init stderr `{init_bad_err}` did not report allowlist relative-path rejection"
        );
        assert!(!sentinel.exists(), "init ran probe on invalid allowlist");
        assert!(
            !ws.join(".lenrek").exists(),
            "init created .lenrek on invalid allowlist"
        );

        // B2. Valid `~/.cargo` config initializes cleanly with valid HOME.
        let valid_toml = format!(
            "[law]\nread_allow = [\"~/.cargo\"]\nrw_allow = [{:?}]\n\n\
             [[invariant]]\nname = \"sentinel\"\ncmd = [\"sh\", \"-c\", {probe_cmd:?}]\nweight = 10\n",
            sentinel_dir.display().to_string(),
        );
        fs::write(ws.join("lenrek.toml"), &valid_toml).unwrap();
        let init_ok = run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"));
        assert_eq!(
            init_ok.status.code(),
            Some(0),
            "valid init failed: {}",
            String::from_utf8_lossy(&init_ok.stderr)
        );
        assert!(sentinel.exists());
        fs::remove_file(&sentinel).unwrap();

        // B3. `amend -- <cmd>` changing read_allow to bare `~` fails closed BEFORE running probes.
        //     Use a single-quoted heredoc so the actor writes genuine multi-line valid TOML that
        //     passes `parse_law_toml`, `check_law_orthogonality`, and confirmation, then fails in
        //     `run_probes -> open_probe_allowlist`.
        let amend_bad_toml = format!(
            "[law]\nread_allow = [\"~\"]\nrw_allow = [{:?}]\n\n\
             [[invariant]]\nname = \"sentinel\"\ncmd = [\"sh\", \"-c\", {probe_cmd:?}]\nweight = 10\n",
            sentinel_dir.display().to_string(),
        );
        let amend_script =
            format!("cat <<'LENREK_TOML_EOF' > lenrek.toml\n{amend_bad_toml}LENREK_TOML_EOF");
        let amend_bad = run_lenrek(
            &ws,
            &cache,
            &home,
            &["amend", "--", "sh", "-c", &amend_script],
            Some("y\n"),
        );
        let amend_bad_err = String::from_utf8_lossy(&amend_bad.stderr);
        assert_eq!(
            amend_bad.status.code(),
            Some(2),
            "amend should reject bare `~`: {amend_bad_err}"
        );
        assert!(
            amend_bad_err.contains("Execute invariants under amended Law?")
                && amend_bad_err.contains("read_allow")
                && amend_bad_err.contains("bare `~` or `~/` is forbidden"),
            "amend stderr `{amend_bad_err}` did not prove post-parse/post-confirm allowlist rejection"
        );
        assert!(
            !sentinel.exists(),
            "amend ran probe on invalid amended allowlist"
        );
        assert_eq!(
            fs::read_to_string(ws.join("lenrek.toml")).unwrap(),
            valid_toml
        );

        // B4. Same valid `~/.cargo` repo with HOME unset: offline verify still passes,
        //     all probe-executing commands fail closed (exit 2) before any probe runs.
        assert_eq!(
            run_lenrek_home_env(&ws, &cache, HomeEnv::Unset, &["verify"], None)
                .status
                .code(),
            Some(0)
        );
        assert_eq!(run_verify_py(&ws).status.code(), Some(0));
        for (label, args, stdin_data) in [
            ("unset_status", vec!["status", "--trust-law"], None),
            (
                "unset_run",
                vec!["run", "--trust-law", "--", "sh", "-c", "echo v2 > a.txt"],
                None,
            ),
            ("unset_reprobe", vec!["amend", "--reprobe"], Some("y\n")),
            (
                "unset_replay",
                vec!["verify", "--replay", "--trust-law"],
                None,
            ),
        ] {
            let out = run_lenrek_home_env(&ws, &cache, HomeEnv::Unset, &args, stdin_data);
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert_eq!(
                out.status.code(),
                Some(2),
                "[{label}] expected exit 2 with unset HOME, got {:?}, stderr={stderr}",
                out.status.code(),
            );
            assert!(
                stderr.contains("read_allow") && stderr.contains("HOME is not set"),
                "[{label}] stderr `{stderr}` did not report missing HOME for read_allow"
            );
            assert!(!sentinel.exists(), "[{label}] probe ran with unset HOME!");
        }
    }
}

#[test]
fn p1_h4_amend_law_preview_and_delta_wysiwys_hardening() {
    use std::os::unix::fs::PermissionsExt;

    let tmp = TempDir::new().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let ws = root.join("ws");
    let cache = root.join("cache");
    let home = root.join("home");
    let ro_dir = root.join("ro_allow");
    let rw_dir = root.join("rw_allow");
    for d in [&ws, &cache, &home, &ro_dir, &rw_dir] {
        fs::create_dir_all(d).unwrap();
    }
    fs::set_permissions(&cache, fs::Permissions::from_mode(0o700)).unwrap();
    fs::create_dir_all(ws.join("tests")).unwrap();
    fs::write(ws.join("tests/spec.txt"), "line1\n").unwrap();
    fs::write(ws.join("tests/crlf.txt"), "hello\n").unwrap();
    fs::write(ws.join("tests/nonl.txt"), "hello\n").unwrap();
    fs::write(ws.join("tests/del_exec.sh"), "#!/bin/sh\necho del\n").unwrap();
    fs::set_permissions(
        ws.join("tests/del_exec.sh"),
        fs::Permissions::from_mode(0o755),
    )
    .unwrap();

    let base_toml = format!(
        "[law]\nprotect = [\"tests\"]\nread_allow = [{:?}]\nrw_allow = [{:?}]\n\n\
         [[invariant]]\nname = \"check\"\ncmd = [\"sh\", \"-c\", \"true # h4_reprobe_marker\"]\nweight = 10\n",
        ro_dir.display().to_string(),
        rw_dir.display().to_string(),
    );
    fs::write(ws.join("lenrek.toml"), &base_toml).unwrap();
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );

    // 1. `amend --reprobe` displays full Law execution preview directly before confirmation prompt.
    let reprobe = run_lenrek(&ws, &cache, &home, &["amend", "--reprobe"], Some("n\n"));
    assert_eq!(reprobe.status.code(), Some(1));
    let reprobe_err = String::from_utf8_lossy(&reprobe.stderr);
    let p_hdr = reprobe_err
        .find("=== Law execution preview (amend --reprobe) ===")
        .unwrap_or_else(|| panic!("missing reprobe law preview: {reprobe_err}"));
    let p_ro = reprobe_err
        .find(&ro_dir.display().to_string())
        .unwrap_or_else(|| panic!("missing read_allow in reprobe preview: {reprobe_err}"));
    let p_rw = reprobe_err
        .find(&rw_dir.display().to_string())
        .unwrap_or_else(|| panic!("missing rw_allow in reprobe preview: {reprobe_err}"));
    let p_cmd = reprobe_err
        .find("h4_reprobe_marker")
        .unwrap_or_else(|| panic!("missing invariant cmd in reprobe preview: {reprobe_err}"));
    let p_prompt = reprobe_err
        .find("Re-probe existing workspace baseline to re-anchor energy?")
        .unwrap_or_else(|| panic!("missing reprobe prompt: {reprobe_err}"));
    assert!(
        p_hdr < p_ro && p_ro < p_rw && p_rw < p_cmd && p_cmd < p_prompt,
        "unexpected reprobe preview ordering: {reprobe_err}"
    );

    // 2. `amend -- <cmd>` with UNCHANGED `lenrek.toml` (editing only a protected file) STILL shows Law execution preview.
    let edit_prot = run_lenrek(
        &ws,
        &cache,
        &home,
        &["amend", "--", "sh", "-c", "echo edited >> tests/spec.txt"],
        Some("n\n"),
    );
    assert_eq!(edit_prot.status.code(), Some(1));
    let prot_err = String::from_utf8_lossy(&edit_prot.stderr);
    let p_delta = prot_err
        .find("delta ~ tests/spec.txt")
        .unwrap_or_else(|| panic!("missing delta: {prot_err}"));
    let p_prev = prot_err
        .find("=== Law execution preview (amend) ===")
        .unwrap_or_else(|| panic!("missing amend law preview: {prot_err}"));
    let p_cmd2 = prot_err
        .find("h4_reprobe_marker")
        .unwrap_or_else(|| panic!("missing cmd in amend preview: {prot_err}"));
    let p_prompt2 = prot_err
        .find("Execute invariants under amended Law?")
        .unwrap_or_else(|| panic!("missing amend prompt: {prot_err}"));
    assert!(
        p_delta < p_prev && p_prev < p_cmd2 && p_cmd2 < p_prompt2,
        "unexpected amend preview ordering: {prot_err}"
    );
    assert!(prot_err.contains(&ro_dir.display().to_string()));
    assert!(prot_err.contains(&rw_dir.display().to_string()));

    // 3. `amend -- <cmd>` with >64 KiB `lenrek.toml` adding an invariant shows binary/large,
    //    Law execution preview (exposing the new invariant!), AND truncation warning right before prompt.
    let padding = "# ".to_string() + &"p".repeat(66 * 1024) + "\n";
    let big_toml = format!(
        "{base_toml}{padding}\n[[invariant]]\nname = \"sneaky_inv\"\ncmd = [\"sh\", \"-c\", \"true # SNEAKY_BIG_TOML_CMD\"]\nweight = 5\n"
    );
    assert!(big_toml.len() > 64 * 1024);
    let big_script = format!("cat <<'LENREK_BIG_EOF' > lenrek.toml\n{big_toml}LENREK_BIG_EOF");
    let big_res = run_lenrek(
        &ws,
        &cache,
        &home,
        &["amend", "--", "sh", "-c", &big_script],
        Some("n\n"),
    );
    assert_eq!(big_res.status.code(), Some(1));
    let big_err = String::from_utf8_lossy(&big_res.stderr);
    let p_bin = big_err
        .find("binary/large:")
        .unwrap_or_else(|| panic!("missing binary/large for >64KiB lenrek.toml: {big_err}"));
    let p_prev3 = big_err
        .find("=== Law execution preview (amend) ===")
        .unwrap_or_else(|| panic!("missing amend preview on big toml: {big_err}"));
    let p_sneaky = big_err
        .find("SNEAKY_BIG_TOML_CMD")
        .unwrap_or_else(|| panic!("new invariant hidden from preview: {big_err}"));
    let p_warn3 = big_err
        .find("WARNING: preview truncated (1 file(s) clipped/omitted)")
        .unwrap_or_else(|| panic!("binary/large must increment truncated_files: {big_err}"));
    let p_prompt3 = big_err
        .find("Execute invariants under amended Law?")
        .unwrap();
    assert!(
        p_bin < p_prev3 && p_prev3 < p_sneaky && p_sneaky < p_warn3 && p_warn3 < p_prompt3,
        "unexpected big-toml preview ordering: {big_err}"
    );

    // 4A. 250 protected symlinks strictly bounded by MAX_PREVIEW_LINES_TOTAL (400) + summary.
    let sym_script = "i=1; while [ $i -le 250 ]; do ln -s target_val \"tests/sym_$(printf '%03d' $i)\"; i=$((i+1)); done";
    let sym_res = run_lenrek(
        &ws,
        &cache,
        &home,
        &["amend", "--", "sh", "-c", sym_script],
        Some("n\n"),
    );
    assert_eq!(sym_res.status.code(), Some(1));
    let sym_err = String::from_utf8_lossy(&sym_res.stderr);
    let p_sym_prev = sym_err
        .find("=== Law execution preview (amend) ===")
        .unwrap_or_else(|| panic!("missing preview after symlink flood: {sym_err}"));
    let sym_delta_lines = sym_err[..p_sym_prev].lines().count();
    assert!(
        sym_delta_lines <= 401,
        "symlink delta preview exceeded strict 401-line cap: got {sym_delta_lines} lines"
    );
    let p_sym_omit = sym_err
        .find("50 more file(s) omitted: preview budget exhausted")
        .unwrap_or_else(|| panic!("missing symlink budget exhausted line: {sym_err}"));
    let p_sym_warn = sym_err
        .find("WARNING: preview truncated (50 file(s) clipped/omitted)")
        .unwrap_or_else(|| panic!("missing symlink truncation warning: {sym_err}"));
    let p_sym_prompt = sym_err
        .find("Execute invariants under amended Law?")
        .unwrap();
    assert!(p_sym_omit < p_sym_prev && p_sym_prev < p_sym_warn && p_sym_warn < p_sym_prompt);

    // 4B. 450 empty protected files strictly bounded by MAX_PREVIEW_LINES_TOTAL (400) + summary.
    let empty_script =
        "i=1; while [ $i -le 450 ]; do : > \"tests/empty_$(printf '%03d' $i)\"; i=$((i+1)); done";
    let empty_res = run_lenrek(
        &ws,
        &cache,
        &home,
        &["amend", "--", "sh", "-c", empty_script],
        Some("n\n"),
    );
    assert_eq!(empty_res.status.code(), Some(1));
    let empty_err = String::from_utf8_lossy(&empty_res.stderr);
    let p_emp_prev = empty_err
        .find("=== Law execution preview (amend) ===")
        .unwrap_or_else(|| panic!("missing preview after empty-file flood: {empty_err}"));
    let emp_delta_lines = empty_err[..p_emp_prev].lines().count();
    assert!(
        emp_delta_lines <= 401,
        "empty-file delta preview exceeded strict 401-line cap: got {emp_delta_lines} lines"
    );
    let p_emp_omit = empty_err
        .find("50 more file(s) omitted: preview budget exhausted")
        .unwrap_or_else(|| panic!("missing empty-file budget exhausted line: {empty_err}"));
    let p_emp_warn = empty_err
        .find("WARNING: preview truncated (50 file(s) clipped/omitted)")
        .unwrap_or_else(|| panic!("missing empty-file truncation warning: {empty_err}"));
    let p_emp_prompt = empty_err
        .find("Execute invariants under amended Law?")
        .unwrap();
    assert!(p_emp_omit < p_emp_prev && p_emp_prev < p_emp_warn && p_emp_warn < p_emp_prompt);

    // 5. Single-line 10 KiB file diff: line clipped with `... (line truncated)` and `WARNING: preview truncated`.
    let long_payload = "A".repeat(10 * 1024);
    let long_script =
        format!("cat <<'LENREK_LONG_EOF' > tests/longline.txt\n{long_payload}\nLENREK_LONG_EOF");
    let long_res = run_lenrek(
        &ws,
        &cache,
        &home,
        &["amend", "--", "sh", "-c", &long_script],
        Some("n\n"),
    );
    assert_eq!(long_res.status.code(), Some(1));
    let long_err = String::from_utf8_lossy(&long_res.stderr);
    assert!(
        long_err.contains("... (line truncated)"),
        "10 KiB line was not truncated: {long_err}"
    );
    assert!(
        long_err.contains("WARNING: preview truncated (1 file(s) clipped/omitted)"),
        "clipped long line must trigger truncation warning: {long_err}"
    );
    let p_long_prev = long_err
        .find("=== Law execution preview (amend) ===")
        .unwrap();
    for l in long_err[..p_long_prev].lines() {
        assert!(
            l.chars().count() <= 400,
            "delta line exceeded bounded char width ({}): {l}",
            l.chars().count()
        );
    }

    // 6. Bijective CRLF (`\x0d`), trailing-newline removal (`[no trailing newline]`),
    //    and newly created / deleted `0755` mode visibility.
    let detail_script = "\
printf 'hello\\r\\n' > tests/crlf.txt
printf 'hello' > tests/nonl.txt
cat <<'LENREK_EXEC_EOF' > tests/new_exec.sh
#!/bin/sh
echo new
LENREK_EXEC_EOF
chmod 0755 tests/new_exec.sh
rm tests/del_exec.sh";
    let detail_res = run_lenrek(
        &ws,
        &cache,
        &home,
        &["amend", "--", "sh", "-c", detail_script],
        Some("n\n"),
    );
    assert_eq!(detail_res.status.code(), Some(1));
    let detail_err = String::from_utf8_lossy(&detail_res.stderr);
    assert!(
        !detail_err.contains('\r'),
        "raw CR leaked into terminal diff: {detail_err:?}"
    );
    assert!(
        detail_err.contains("delta ~ tests/crlf.txt")
            && detail_err.contains("-L1: hello\n")
            && detail_err.contains("+L1: hello\\x0d\n"),
        "CRLF-only change not visibly rendered as \\x0d: {detail_err}"
    );
    assert!(
        detail_err.contains("delta ~ tests/nonl.txt")
            && detail_err.contains("+L1: hello [no trailing newline]\n"),
        "trailing-newline removal not visibly rendered: {detail_err}"
    );
    assert!(
        detail_err.contains("delta + tests/new_exec.sh\n  mode 0755\n"),
        "new 0755 file mode not shown: {detail_err}"
    );
    assert!(
        detail_err.contains("delta - tests/del_exec.sh\n  mode 0755 (removed)\n"),
        "deleted 0755 file mode not shown: {detail_err}"
    );
    assert!(
        !detail_err.contains("WARNING: preview truncated"),
        "small detail diff should not report truncation: {detail_err}"
    );
}

#[test]
fn p1_m3_init_symlink_collapse_never_and_reinit_protection() {
    use std::os::unix::fs::{PermissionsExt, symlink};

    // 1. Dangling `lenrek.toml` symlink refused in BOTH normal and `--collapse never`; external target never created.
    {
        let tmp = TempDir::new().unwrap();
        let ws = tmp.path().join("ws");
        let cache = tmp.path().join("cache");
        let home = tmp.path().join("home");
        let outside = tmp.path().join("outside");
        for d in [&ws, &cache, &home, &outside] {
            fs::create_dir_all(d).unwrap();
        }
        fs::set_permissions(&cache, fs::Permissions::from_mode(0o700)).unwrap();
        let target = outside.join("should_not_exist.toml");
        symlink(&target, ws.join("lenrek.toml")).unwrap();

        for args in [&["init"][..], &["init", "--collapse", "never"][..]] {
            let out = run_lenrek(&ws, &cache, &home, args, None);
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert_eq!(out.status.code(), Some(2), "args={args:?}, stderr={stderr}");
            assert!(
                stderr.contains("symlink"),
                "expected symlink refusal for {args:?}, got: {stderr}"
            );
            assert!(
                !target.exists(),
                "dangling symlink target was created for {args:?}!"
            );
            assert!(!ws.join(".lenrek").exists());
        }

        // Also refuse a directory at `lenrek.toml` (LeafKind::Other).
        fs::remove_file(ws.join("lenrek.toml")).unwrap();
        fs::create_dir(ws.join("lenrek.toml")).unwrap();
        let dir_out = run_lenrek(&ws, &cache, &home, &["init"], None);
        assert_eq!(dir_out.status.code(), Some(2));
        assert!(
            String::from_utf8_lossy(&dir_out.stderr).contains("must be a regular file"),
            "{}",
            String::from_utf8_lossy(&dir_out.stderr)
        );
    }

    // 2. `init --collapse never` with absent `lenrek.toml` refuses to create starter config.
    {
        let tmp = TempDir::new().unwrap();
        let ws = tmp.path().join("ws");
        let cache = tmp.path().join("cache");
        let home = tmp.path().join("home");
        for d in [&ws, &cache, &home] {
            fs::create_dir_all(d).unwrap();
        }
        fs::set_permissions(&cache, fs::Permissions::from_mode(0o700)).unwrap();

        let out = run_lenrek(&ws, &cache, &home, &["init", "--collapse", "never"], None);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(2), "stderr={stderr}");
        assert!(
            stderr.contains("missing lenrek.toml") && stderr.contains("--collapse never"),
            "unexpected stderr: {stderr}"
        );
        assert!(
            !ws.join("lenrek.toml").exists(),
            "--collapse never must not create starter lenrek.toml"
        );
        assert!(!ws.join(".lenrek").exists());

        // 3. Normal `init` in empty dir creates starter `lenrek.toml` (regular file, exit 0),
        //    then second `init` seals Genesis cleanly.
        let starter = run_lenrek(&ws, &cache, &home, &["init"], None);
        assert_eq!(
            starter.status.code(),
            Some(0),
            "starter init failed: {}",
            String::from_utf8_lossy(&starter.stderr)
        );
        assert!(String::from_utf8_lossy(&starter.stdout).contains("Created starter lenrek.toml"));
        let meta = fs::symlink_metadata(ws.join("lenrek.toml")).unwrap();
        assert!(meta.file_type().is_file(), "starter must be regular file");
        assert!(!ws.join(".lenrek").exists());

        let sealed = run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"));
        assert_eq!(
            sealed.status.code(),
            Some(0),
            "genesis init failed: {}",
            String::from_utf8_lossy(&sealed.stderr)
        );
        assert!(ws.join(".lenrek/HEAD").exists());
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["verify"], None)
                .status
                .code(),
            Some(0)
        );
        assert_eq!(run_verify_py(&ws).status.code(), Some(0));

        // 4. Already-initialized repo whose `lenrek.toml` was deleted returns exit 2 (`already initialized`)
        //    and does NOT recreate starter `lenrek.toml`.
        fs::remove_file(ws.join("lenrek.toml")).unwrap();
        for args in [&["init"][..], &["init", "--collapse", "never"][..]] {
            let reinit = run_lenrek(&ws, &cache, &home, args, None);
            let stderr = String::from_utf8_lossy(&reinit.stderr);
            assert_eq!(
                reinit.status.code(),
                Some(2),
                "args={args:?}, stderr={stderr}"
            );
            assert!(
                stderr.contains("already initialized"),
                "expected already initialized for {args:?}, got: {stderr}"
            );
            assert!(
                !ws.join("lenrek.toml").exists(),
                "already-initialized repo must not recreate starter lenrek.toml for {args:?}"
            );
        }
    }
}

#[test]
fn p1_m4_terminal_sanitization_bidi_separators_and_json_clean() {
    use std::os::unix::fs::symlink;

    let assert_no_raw_hazards = |bytes: &[u8], label: &str| {
        let s = String::from_utf8_lossy(bytes);
        for (name, ch) in [
            ("ESC", '\x1b'),
            ("C1_CSI", '\u{009b}'),
            ("ALM", '\u{061c}'),
            ("LRM", '\u{200e}'),
            ("RLM", '\u{200f}'),
            ("RLO", '\u{202e}'),
            ("LRI", '\u{2066}'),
            ("PDI", '\u{2069}'),
            ("LSEP", '\u{2028}'),
            ("PSEP", '\u{2029}'),
        ] {
            assert!(
                !s.contains(ch),
                "[{label}] raw {name} ({ch:?}) leaked in terminal output: {s:?}"
            );
        }
    };

    let raw_inv_name = "inv_\x1b[31m_\u{202e}_\u{2066}_\u{2028}";
    let raw_msg = "msg_\x1b[31m_\u{202e}_\u{2066}_\u{2028}";
    let raw_sym_target = "tgt_\x1b[31m_\u{202e}_\u{2066}_\u{2028}";
    let raw_file_name = "file_\x1b_\u{202e}_\u{2066}_\u{2028}.txt";
    let raw_prot_name = "tests/prot_\x1b_\u{202e}_\u{2066}_\u{2028}.txt";

    // Valid TOML using Unicode escapes so parsed strings hold raw ESC/BiDi/U+2028.
    let toml_cfg = concat!(
        "[law]\n",
        "protect = [\"tests\"]\n\n",
        "[[invariant]]\n",
        "name = \"inv_\\u001b[31m_\\u202e_\\u2066_\\u2028\"\n",
        "cmd = [\"true\"]\n",
        "weight = 10\n",
    );
    let (_tmp, ws, cache, home) = setup_ws(toml_cfg);
    fs::create_dir_all(ws.join("tests")).unwrap();
    fs::write(ws.join(raw_file_name), "v1\n").unwrap();
    fs::write(ws.join(raw_prot_name), "p1\n").unwrap();
    symlink(raw_sym_target, ws.join("poison.sym")).unwrap();

    // 1. `init`: terminal output sanitized.
    let init = run_lenrek(&ws, &cache, &home, &["init", "-m", raw_msg], Some("y\n"));
    assert_eq!(init.status.code(), Some(0));
    assert_no_raw_hazards(&init.stdout, "init stdout");
    assert_no_raw_hazards(&init.stderr, "init stderr");

    // 2. `status` (interactive + `--trust-law`): terminal sanitized; `--json` clean valid JSON.
    let st_ask = run_lenrek(&ws, &cache, &home, &["status"], Some("n\n"));
    assert_eq!(st_ask.status.code(), Some(1));
    assert_no_raw_hazards(&st_ask.stdout, "status ask stdout");
    assert_no_raw_hazards(&st_ask.stderr, "status ask stderr");

    let st_term = run_lenrek(&ws, &cache, &home, &["status", "--trust-law"], None);
    assert_eq!(st_term.status.code(), Some(0));
    assert_no_raw_hazards(&st_term.stdout, "status stdout");
    assert_no_raw_hazards(&st_term.stderr, "status stderr");
    let st_out_s = String::from_utf8_lossy(&st_term.stdout);
    assert!(
        st_out_s.contains("\\x1b")
            && st_out_s.contains("\\u{202e}")
            && st_out_s.contains("\\u{2066}")
            && st_out_s.contains("\\u{2028}"),
        "status did not emit escaped sequences: {st_out_s}"
    );

    let st_json = run_lenrek(
        &ws,
        &cache,
        &home,
        &["status", "--json", "--trust-law"],
        None,
    );
    assert_eq!(st_json.status.code(), Some(0));
    let st_val: serde_json::Value = serde_json::from_slice(&st_json.stdout).unwrap();
    assert_eq!(st_val["invariants"][0]["name"].as_str(), Some(raw_inv_name));

    // 3. `log`: terminal sanitized; `--json` clean valid JSON.
    let log_term = run_lenrek(&ws, &cache, &home, &["log"], None);
    assert_eq!(log_term.status.code(), Some(0));
    assert_no_raw_hazards(&log_term.stdout, "log stdout");
    assert_no_raw_hazards(&log_term.stderr, "log stderr");
    let log_out_s = String::from_utf8_lossy(&log_term.stdout);
    assert!(
        log_out_s.contains("\\x1b")
            && log_out_s.contains("\\u{202e}")
            && log_out_s.contains("\\u{2066}")
            && log_out_s.contains("\\u{2028}"),
        "log did not emit escaped sequences: {log_out_s}"
    );

    let log_json = run_lenrek(&ws, &cache, &home, &["log", "--json"], None);
    assert_eq!(log_json.status.code(), Some(0));
    let log_val: serde_json::Value = serde_json::from_slice(&log_json.stdout).unwrap();
    assert_eq!(log_val[0]["message"].as_str(), Some(raw_msg));

    // 4. `show`: message, symlink target, and path sanitized; `--json` clean valid JSON.
    let show_term = run_lenrek(&ws, &cache, &home, &["show"], None);
    assert_eq!(show_term.status.code(), Some(0));
    assert_no_raw_hazards(&show_term.stdout, "show stdout");
    assert_no_raw_hazards(&show_term.stderr, "show stderr");
    let show_out_s = String::from_utf8_lossy(&show_term.stdout);
    assert!(
        show_out_s.contains("message: msg_\\x1b[31m_\\u{202e}_\\u{2066}_\\u{2028}"),
        "show message not sanitized: {show_out_s}"
    );
    assert!(
        show_out_s.contains("poison.sym -> tgt_\\x1b[31m_\\u{202e}_\\u{2066}_\\u{2028}"),
        "show symlink target not sanitized: {show_out_s}"
    );
    assert!(
        show_out_s.contains("file_\\x1b_\\u{202e}_\\u{2066}_\\u{2028}.txt"),
        "show path not sanitized: {show_out_s}"
    );

    let show_json = run_lenrek(&ws, &cache, &home, &["show", "--json"], None);
    assert_eq!(show_json.status.code(), Some(0));
    let show_val: serde_json::Value = serde_json::from_slice(&show_json.stdout).unwrap();
    assert_eq!(show_val["message"].as_str(), Some(raw_msg));
    let sym_entry = show_val["delta"]
        .as_array()
        .unwrap()
        .iter()
        .find(|d| d["path"].as_str() == Some("poison.sym"))
        .unwrap();
    assert_eq!(sym_entry["new"]["target"].as_str(), Some(raw_sym_target));

    // 5. `run`, `amend`, `revert`: terminal previews sanitized.
    let run_script = format!("printf 'v2\\n' > '{raw_file_name}'");
    let run_out = run_lenrek(
        &ws,
        &cache,
        &home,
        &[
            "run",
            "--trust-law",
            "-m",
            raw_msg,
            "--",
            "sh",
            "-c",
            &run_script,
        ],
        Some("y\n"),
    );
    assert_eq!(run_out.status.code(), Some(0));
    assert_no_raw_hazards(&run_out.stdout, "run stdout");
    assert_no_raw_hazards(&run_out.stderr, "run stderr");

    let amend_script = format!(
        "printf 'p2_\\033[31m_\\342\\200\\256_\\342\\201\\246_\\342\\200\\250\\n' > '{raw_prot_name}'"
    );
    let amend_out = run_lenrek(
        &ws,
        &cache,
        &home,
        &["amend", "--", "sh", "-c", &amend_script],
        Some("n\n"),
    );
    assert_eq!(amend_out.status.code(), Some(1));
    assert_no_raw_hazards(&amend_out.stdout, "amend stdout");
    assert_no_raw_hazards(&amend_out.stderr, "amend stderr");

    let rev_out = run_lenrek(&ws, &cache, &home, &["revert"], Some("n\n"));
    assert_eq!(rev_out.status.code(), Some(1));
    assert_no_raw_hazards(&rev_out.stdout, "revert stdout");
    assert_no_raw_hazards(&rev_out.stderr, "revert stderr");

    // 6. `main()` error fallback on stderr sanitizes error messages (usage + orthogonality error).
    let bad_cmd = format!("bogus_{raw_msg}");
    let err_usage = run_lenrek(&ws, &cache, &home, &[&bad_cmd], None);
    assert_eq!(err_usage.status.code(), Some(2));
    assert_no_raw_hazards(&err_usage.stderr, "usage error stderr");
    let usage_s = String::from_utf8_lossy(&err_usage.stderr);
    assert!(
        usage_s.contains("\\x1b")
            && usage_s.contains("\\u{202e}")
            && usage_s.contains("\\u{2066}")
            && usage_s.contains("\\u{2028}"),
        "usage error stderr did not escape hazards: {usage_s}"
    );

    let touch_prot = format!("printf 'evil\\n' > '{raw_prot_name}'");
    let err_prot = run_lenrek(
        &ws,
        &cache,
        &home,
        &["run", "--trust-law", "--", "sh", "-c", &touch_prot],
        None,
    );
    assert_eq!(err_prot.status.code(), Some(1));
    assert_no_raw_hazards(&err_prot.stderr, "orthogonality error stderr");
    let prot_err_s = String::from_utf8_lossy(&err_prot.stderr);
    assert!(
        prot_err_s.contains("prot_\\x1b_\\u{202e}_\\u{2066}_\\u{2028}.txt"),
        "protected path in error was not sanitized: {prot_err_s}"
    );
}

#[test]
fn p1_m10_m11_post_confirm_reverify_blocks_stale_probes() {
    use std::io::{Read, Write};
    use std::os::unix::fs::PermissionsExt;
    use std::process::{Command, Stdio};

    let spawn_until_prompt = |ws: &Path,
                              cache: &Path,
                              home: &Path,
                              args: &[&str],
                              prompt: &str|
     -> (std::process::Child, std::process::ChildStderr, String) {
        let mut child = Command::new(bin())
            .current_dir(ws)
            .env("XDG_RUNTIME_DIR", cache)
            .env("XDG_CACHE_HOME", cache)
            .env("HOME", home)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let mut stderr = child.stderr.take().unwrap();
        let mut seen = String::new();
        let mut chunk = [0u8; 256];
        loop {
            let n = stderr.read(&mut chunk).unwrap();
            assert!(
                n > 0,
                "cmd {args:?} exited before prompt `{prompt}`: {seen}"
            );
            seen.push_str(&String::from_utf8_lossy(&chunk[..n]));
            if seen.contains(prompt) {
                break;
            }
        }
        (child, stderr, seen)
    };

    let confirm_and_wait = |mut child: std::process::Child,
                            mut stderr: std::process::ChildStderr,
                            seen: String|
     -> (Option<i32>, String) {
        {
            let mut stdin = child.stdin.take().unwrap();
            stdin.write_all(b"y\n").unwrap();
            stdin.flush().unwrap();
        }
        let mut rest = String::new();
        stderr.read_to_string(&mut rest).unwrap();
        let status = child.wait().unwrap();
        (status.code(), format!("{seen}{rest}"))
    };

    let mk_env = |ignore_suffixes: &str| {
        let tmp = TempDir::new().unwrap();
        let root = fs::canonicalize(tmp.path()).unwrap();
        let ws = root.join("ws");
        let cache = root.join("cache");
        let home = root.join("home");
        let sdir = root.join("sentinel");
        for d in [&ws, &cache, &home, &sdir] {
            fs::create_dir_all(d).unwrap();
        }
        fs::set_permissions(&cache, fs::Permissions::from_mode(0o700)).unwrap();
        fs::create_dir_all(ws.join("tests")).unwrap();
        fs::write(ws.join("a.txt"), "v1\n").unwrap();
        fs::write(ws.join("tests/spec.txt"), "spec1\n").unwrap();
        let sentinel = sdir.join("probe_ran");
        let probe_cmd = format!("printf ran > '{}'", sentinel.display());
        let cfg = format!(
            "[law]\nprotect = [\"tests\"]\nignore_suffixes = [{ignore_suffixes}]\nrw_allow = [{:?}]\n\n\
             [[invariant]]\nname = \"sentinel\"\ncmd = [\"sh\", \"-c\", {probe_cmd:?}]\nweight = 10\n",
            sdir.display().to_string(),
        );
        fs::write(ws.join("lenrek.toml"), &cfg).unwrap();
        (tmp, ws, cache, home, sdir, sentinel, probe_cmd)
    };

    // 1A. `init` (both normal and `--collapse never`): workspace mutation during confirmation
    //     rejects with exit 1 (`workspace changed during confirmation`) BEFORE probes run.
    for args in [&["init"][..], &["init", "--collapse", "never"][..]] {
        let (_tmp, ws, cache, home, _sdir, sentinel, _) = mk_env("");
        let (child, stderr, seen) = spawn_until_prompt(
            &ws,
            &cache,
            &home,
            args,
            "Execute genesis invariants under this Law?",
        );
        assert!(!sentinel.exists());
        fs::write(ws.join("a.txt"), "mutated_during_confirm\n").unwrap();
        let (code, err) = confirm_and_wait(child, stderr, seen);
        assert_eq!(code, Some(1), "args={args:?}, err={err}");
        assert!(
            err.contains("workspace changed during confirmation"),
            "args={args:?}, err={err}"
        );
        assert!(!sentinel.exists(), "probe ran despite M10 on {args:?}");
        assert!(!ws.join(".lenrek/HEAD").exists());
    }

    // 1B. `init`: concurrent `HEAD` appearing during confirmation fails before probes run.
    {
        let (_tmp, ws, cache, home, _sdir, sentinel, _) = mk_env("");
        let (child, stderr, seen) = spawn_until_prompt(
            &ws,
            &cache,
            &home,
            &["init"],
            "Execute genesis invariants under this Law?",
        );
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        assert!(sentinel.exists());
        fs::remove_file(&sentinel).unwrap();
        let (code, err) = confirm_and_wait(child, stderr, seen);
        assert_eq!(code, Some(2), "err={err}");
        assert!(err.contains("already initialized"), "err={err}");
        assert!(
            !sentinel.exists(),
            "stale init ran probe after HEAD appeared"
        );
    }

    // 2. `amend --reprobe` (both normal and `--collapse never`):
    //    2A: concurrent HEAD advance rejects with exit 1 (`baseline changed during confirmation`), sentinel NOT created.
    for args in [
        &["amend", "--reprobe"][..],
        &["amend", "--reprobe", "--collapse", "never"][..],
    ] {
        let (_tmp, ws, cache, home, _sdir, sentinel, _) = mk_env("");
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        fs::remove_file(&sentinel).unwrap();
        let (child, stderr, seen) = spawn_until_prompt(
            &ws,
            &cache,
            &home,
            args,
            "Re-probe existing workspace baseline to re-anchor energy?",
        );
        assert_eq!(
            run_lenrek(
                &ws,
                &cache,
                &home,
                &[
                    "run",
                    "--trust-law",
                    "--",
                    "sh",
                    "-c",
                    "printf 'v2\\n' > a.txt"
                ],
                Some("y\n"),
            )
            .status
            .code(),
            Some(0)
        );
        fs::remove_file(&sentinel).unwrap();
        let (code, err) = confirm_and_wait(child, stderr, seen);
        assert_eq!(code, Some(1), "args={args:?}, err={err}");
        assert!(
            err.contains("baseline changed during confirmation"),
            "args={args:?}, err={err}"
        );
        assert!(
            !sentinel.exists(),
            "reprobe ran probe after HEAD changed on {args:?}"
        );
    }

    //    2B: direct live workspace mutation during `amend --reprobe` confirmation rejects BEFORE probes run.
    {
        let (_tmp, ws, cache, home, _sdir, sentinel, _) = mk_env("");
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        fs::remove_file(&sentinel).unwrap();
        let (child, stderr, seen) = spawn_until_prompt(
            &ws,
            &cache,
            &home,
            &["amend", "--reprobe"],
            "Re-probe existing workspace baseline to re-anchor energy?",
        );
        fs::write(ws.join("a.txt"), "dirty_uncommitted\n").unwrap();
        let (code, err) = confirm_and_wait(child, stderr, seen);
        assert_eq!(code, Some(1), "err={err}");
        assert!(
            err.contains("live workspace diverged from HEAD"),
            "err={err}"
        );
        assert!(
            !sentinel.exists(),
            "reprobe ran probe on diverged workspace"
        );
    }

    // 3A. `amend -- <cmd>` (normal and `--collapse never`): concurrent HEAD advance during confirmation
    //     rejects with exit 1 (`baseline changed during confirmation`), sentinel NOT created.
    for extra in [&[][..], &["--collapse", "never"][..]] {
        let (_tmp, ws, cache, home, _sdir, sentinel, _) = mk_env("");
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        fs::remove_file(&sentinel).unwrap();
        let mut args = vec!["amend"];
        args.extend_from_slice(extra);
        args.extend_from_slice(&["--", "sh", "-c", "echo spec2 >> tests/spec.txt"]);
        let (child, stderr, seen) = spawn_until_prompt(
            &ws,
            &cache,
            &home,
            &args,
            "Execute invariants under amended Law?",
        );
        assert_eq!(
            run_lenrek(
                &ws,
                &cache,
                &home,
                &[
                    "run",
                    "--trust-law",
                    "--",
                    "sh",
                    "-c",
                    "printf 'v2\\n' > a.txt"
                ],
                Some("y\n"),
            )
            .status
            .code(),
            Some(0)
        );
        fs::remove_file(&sentinel).unwrap();
        let (code, err) = confirm_and_wait(child, stderr, seen);
        assert_eq!(code, Some(1), "args={args:?}, err={err}");
        assert!(
            err.contains("baseline changed during confirmation"),
            "args={args:?}, err={err}"
        );
        assert!(
            !sentinel.exists(),
            "amend ran probe after HEAD changed on {args:?}"
        );
    }

    // 3B. `amend -- <cmd>` (normal and `--collapse never`): live newly-unignored source mutated during
    //     confirmation rejects BEFORE probes run (`newly un-ignored live source`, sentinel NOT created!).
    for extra in [&[][..], &["--collapse", "never"][..]] {
        let (_tmp, ws, cache, home, sdir, sentinel, probe_cmd) = mk_env("\".tmp\"");
        fs::write(ws.join("source.tmp"), "orig-live\n").unwrap();
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        fs::remove_file(&sentinel).unwrap();
        let unignore_toml = format!(
            "[law]\nprotect = [\"tests\"]\nignore_suffixes = []\nrw_allow = [{:?}]\n\n\
             [[invariant]]\nname = \"sentinel\"\ncmd = [\"sh\", \"-c\", {probe_cmd:?}]\nweight = 10\n",
            sdir.display().to_string(),
        );
        let script =
            format!("cat <<'LENREK_UNIGN_EOF' > lenrek.toml\n{unignore_toml}LENREK_UNIGN_EOF");
        let mut args = vec!["amend"];
        args.extend_from_slice(extra);
        args.extend_from_slice(&["--", "sh", "-c", &script]);
        let (child, stderr, seen) = spawn_until_prompt(
            &ws,
            &cache,
            &home,
            &args,
            "Execute invariants under amended Law?",
        );
        fs::write(ws.join("source.tmp"), "mutated-live\n").unwrap();
        let (code, err) = confirm_and_wait(child, stderr, seen);
        assert_eq!(code, Some(1), "args={args:?}, err={err}");
        assert!(
            err.contains("newly un-ignored live source"),
            "args={args:?}, err={err}"
        );
        assert!(
            !sentinel.exists(),
            "amend ran probe after newly-unignored source mutated on {args:?}"
        );
    }

    // 3C. `amend -- <cmd>`: candidate `actor_dir` tamper during confirmation (both `lenrek.toml` and
    //     a protected file) rejects BEFORE probes run (`candidate workspace changed during confirmation`).
    for tamper_target in ["lenrek.toml", "tests/spec.txt"] {
        let (_tmp, ws, cache, home, _sdir, sentinel, _) = mk_env("");
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        fs::remove_file(&sentinel).unwrap();
        let (child, stderr, seen) = spawn_until_prompt(
            &ws,
            &cache,
            &home,
            &["amend", "--", "sh", "-c", "echo spec2 >> tests/spec.txt"],
            "Execute invariants under amended Law?",
        );
        let pid_prefix = format!("work-{}-", child.id());
        let mut work_dirs: Vec<PathBuf> = fs::read_dir(ws.join(".lenrek/tmp"))
            .unwrap()
            .filter_map(|e| e.ok())
            .map(|e| e.path())
            .filter(|p| {
                p.is_dir()
                    && p.file_name()
                        .and_then(|n| n.to_str())
                        .is_some_and(|n| n.starts_with(&pid_prefix))
            })
            .collect();
        assert_eq!(
            work_dirs.len(),
            1,
            "expected exactly one work dir for pid {}, found {work_dirs:?}",
            child.id()
        );
        let work_dir = work_dirs.pop().unwrap();
        let target_path = work_dir.join(tamper_target);
        let mut content = fs::read_to_string(&target_path).unwrap();
        content.push_str("# tampered_in_candidate\n");
        fs::write(&target_path, content).unwrap();

        let (code, err) = confirm_and_wait(child, stderr, seen);
        assert_eq!(code, Some(1), "tamper={tamper_target}, err={err}");
        assert!(
            err.contains("candidate workspace changed during confirmation"),
            "tamper={tamper_target}, err={err}"
        );
        assert!(
            !sentinel.exists(),
            "amend ran probe after candidate {tamper_target} tampered"
        );
    }
}

#[test]
fn p1_m16_revert_priority_ordering_and_preview_error_gate() {
    // 1. `cmd_revert` prioritizes `lenrek.toml` first, then protected files under cur_law OR
    //    parent_law, then remaining files — never hiding `lenrek.toml` behind the 40-file cap.
    let cfg_v1 = "[law]\nprotect = [\"tests\", \"zzz_prot\"]\nignore_prefixes = [\"aaa\"]\n\n\
                  [[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\n";
    let cfg_v2 = "[law]\nprotect = [\"tests\"]\nignore_prefixes = []\n\n\
                  [[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\n";
    let (_tmp, ws, cache, home) = setup_ws(cfg_v1);
    fs::create_dir_all(ws.join("aaa")).unwrap();
    fs::create_dir_all(ws.join("tests")).unwrap();
    fs::create_dir_all(ws.join("zzz_prot")).unwrap();
    for i in 1..=50 {
        fs::write(ws.join(format!("aaa/aaa_{i:02}.txt")), format!("f{i}\n")).unwrap();
    }
    fs::write(ws.join("tests/spec.txt"), "s1\n").unwrap();
    fs::write(ws.join("zzz_prot/guard.txt"), "g1\n").unwrap();

    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );

    // LawStep v2: un-ignores all 50 `aaa/aaa_01..50.txt` files AND edits `tests/spec.txt`
    // AND updates `lenrek.toml` (also removing `zzz_prot` from protect).
    let amend_script = format!(
        "cat <<'LENREK_V2_EOF' > lenrek.toml\n{cfg_v2}LENREK_V2_EOF\necho s2 >> tests/spec.txt"
    );
    let amend = run_lenrek(
        &ws,
        &cache,
        &home,
        &["amend", "--", "sh", "-c", &amend_script],
        Some("y\n"),
    );
    assert_eq!(
        amend.status.code(),
        Some(0),
        "amend failed: {}",
        String::from_utf8_lossy(&amend.stderr)
    );

    // Delta has 52 entries (`aaa/aaa_01..50.txt`, `lenrek.toml`, `tests/spec.txt`).
    // Alphabetically `lenrek.toml` (idx 50) and `tests/spec.txt` (idx 51) would be hidden past 40.
    let rev = run_lenrek(&ws, &cache, &home, &["revert"], Some("n\n"));
    assert_eq!(rev.status.code(), Some(1));
    let rev_err = String::from_utf8_lossy(&rev.stderr);
    let p_cfg = rev_err
        .find("revert ~ lenrek.toml")
        .unwrap_or_else(|| panic!("lenrek.toml hidden in revert preview: {rev_err}"));
    let p_prot = rev_err
        .find("revert ~ tests/spec.txt")
        .unwrap_or_else(|| panic!("protected tests/spec.txt hidden in revert preview: {rev_err}"));
    let p_aaa01 = rev_err
        .find("revert - aaa/aaa_01.txt")
        .unwrap_or_else(|| panic!("missing aaa/aaa_01.txt in revert preview: {rev_err}"));
    let p_more = rev_err
        .find("... (12 more files)")
        .unwrap_or_else(|| panic!("missing 12 more files summary: {rev_err}"));
    let p_prompt = rev_err.find("Revert HEAD").unwrap();
    assert!(
        p_cfg < p_prot && p_prot < p_aaa01 && p_aaa01 < p_more && p_more < p_prompt,
        "revert preview priority order broken: {rev_err}"
    );

    // Also confirm a file protected ONLY under `parent_law` (not `cur_law`) is prioritized above
    // unprotected entries on revert! Commit a LawStep that re-ignores `aaa` (50 removals) and
    // re-protects `zzz_prot` (protected in cur_law) OR removes `zzz_prot` from `protect` when
    // `zzz_prot` was un-ignored in the same step:
    // Let's test `parent_law`-only protection cleanly: start from fresh repo where v1 protects
    // `zzz_only_parent` and ignores `aaa`; v2 edits `lenrek.toml` to keep `zzz_only_parent`
    // protected? Wait: under Law II, a file can only be edited if protected under BOTH C1 & C2,
    // OR newly un-ignored under C1 -> C2 (so `zzz_only_parent` can be ignored under C1 AND
    // protected under C1? Yes, if `protect = ["zzz_only_parent"]` and `ignore_prefixes = ["zzz_only_parent", "aaa"]`
    // in C1, and C2 drops BOTH `protect = []` and `ignore_prefixes = []`, then `zzz_only_parent/secret.txt`
    // is newly un-ignored AND protected ONLY under `parent_law` = C1, NOT under `cur_law` = C2!).
    {
        let cfg_p1 = "[law]\nprotect = [\"zzz_only_parent\"]\nignore_prefixes = [\"aaa\", \"zzz_only_parent\"]\n\n\
                      [[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\n";
        let cfg_p2 = "[law]\nprotect = []\nignore_prefixes = []\n\n\
                      [[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\n";
        let (_tmp2, ws2, cache2, home2) = setup_ws(cfg_p1);
        fs::create_dir_all(ws2.join("aaa")).unwrap();
        fs::create_dir_all(ws2.join("zzz_only_parent")).unwrap();
        for i in 1..=50 {
            fs::write(ws2.join(format!("aaa/aaa_{i:02}.txt")), format!("f{i}\n")).unwrap();
        }
        fs::write(ws2.join("zzz_only_parent/secret.txt"), "s\n").unwrap();
        assert_eq!(
            run_lenrek(&ws2, &cache2, &home2, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        let script2 = format!("cat <<'LENREK_P2_EOF' > lenrek.toml\n{cfg_p2}LENREK_P2_EOF");
        assert_eq!(
            run_lenrek(
                &ws2,
                &cache2,
                &home2,
                &["amend", "--", "sh", "-c", &script2],
                Some("y\n"),
            )
            .status
            .code(),
            Some(0)
        );
        let rev2 = run_lenrek(&ws2, &cache2, &home2, &["revert"], Some("n\n"));
        assert_eq!(rev2.status.code(), Some(1));
        let rev2_err = String::from_utf8_lossy(&rev2.stderr);
        let p2_cfg = rev2_err
            .find("revert ~ lenrek.toml")
            .unwrap_or_else(|| panic!("lenrek.toml missing: {rev2_err}"));
        let p2_parent_prot = rev2_err
            .find("revert - zzz_only_parent/secret.txt")
            .unwrap_or_else(|| panic!("parent_law-protected file hidden: {rev2_err}"));
        let p2_aaa01 = rev2_err
            .find("revert - aaa/aaa_01.txt")
            .unwrap_or_else(|| panic!("aaa_01 missing: {rev2_err}"));
        assert!(
            p2_cfg < p2_parent_prot && p2_parent_prot < p2_aaa01,
            "parent_law-protected file must appear before unprotected files: {rev2_err}"
        );
    }

    // 2. Integration-level `admit_world_step` error propagation from `confirm_zz`.
    let (_, _, _, verified) = load_verified_baseline(&ws).unwrap();
    let base = verified.baseline();
    let mut u2 = base.tree().clone();
    u2.insert(
        "aaa/aaa_01.txt".into(),
        Entry::File {
            sha256: hash_blob(b"changed\n"),
            exec: false,
        },
    );
    let auth = authorize_world_law(base, base.law(), true).unwrap();
    let res = admit_world_step(
        base,
        &u2,
        &auth,
        Metrics {
            energy: 0,
            passed: vec!["ok".into()],
        },
        CollapseMode::Ask,
        || Err(LenrekError::Io("simulated preview read error".into())),
        None,
    );
    assert!(matches!(
        res,
        Err(LenrekError::Io(ref m)) if m == "simulated preview read error"
    ));
}

#[test]
fn p2_h9a_actor_non_utf8_0000_cleanup_and_reaper_sibling() {
    use lenrek::fs::{LEASE_CREATING_HEADER, lease_file_name};
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;

    let cfg = r#"
[law]
collapse = "ask"
ignore_names = ["ign_locked"]

[[invariant]]
name = "ok"
cmd = ["true"]
weight = 10
"#;
    let (_tmp, ws, cache, home) = setup_ws(cfg);
    fs::write(ws.join("a.txt"), "v1\n").unwrap();
    let init = run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"));
    assert_eq!(
        init.status.code(),
        Some(0),
        "init failed: {}",
        String::from_utf8_lossy(&init.stderr)
    );

    // 1a. Confined Actor creates tracked 0000 subdir with non-UTF-8 `bad_\xff` and `dir_\xfe` in
    //     BOTH shadow and `$TMPDIR`; shadow scan fails (`Permission denied`, exit 2) and
    //     TempDirGuard cleans both trees leaving 0 remnants in `.lenrek/tmp` & `$XDG_RUNTIME_DIR/lenrek`.
    let actor_script_fail = r#"
d="$(printf 'dir_\376')"
f="$(printf 'bad_\377')"
i="$(printf 'inner_\374')"
mkdir -p "locked/$d" "$TMPDIR/tlocked/$d"
printf 'x\n' > "locked/$f"
printf 'x\n' > "locked/$d/$i"
printf 'x\n' > "$TMPDIR/tlocked/$f"
printf 'x\n' > "$TMPDIR/tlocked/$d/$i"
chmod 0000 "locked/$f" "locked/$d/$i" "locked/$d" locked "$TMPDIR/tlocked/$f" "$TMPDIR/tlocked/$d/$i" "$TMPDIR/tlocked/$d" "$TMPDIR/tlocked"
"#;
    let run_bad = run_lenrek(
        &ws,
        &cache,
        &home,
        &["run", "--trust-law", "--", "sh", "-c", actor_script_fail],
        None,
    );
    assert_eq!(
        run_bad.status.code(),
        Some(2),
        "expected exit 2 on 0000 shadow dir scan, stderr={}",
        String::from_utf8_lossy(&run_bad.stderr)
    );
    assert!(
        String::from_utf8_lossy(&run_bad.stderr).contains("Permission denied"),
        "stderr={}",
        String::from_utf8_lossy(&run_bad.stderr)
    );
    let tmp_leftovers: Vec<_> = fs::read_dir(ws.join(".lenrek/tmp"))
        .unwrap()
        .map(|e| e.unwrap().file_name())
        .collect();
    assert!(
        tmp_leftovers.is_empty(),
        ".lenrek/tmp leaked non-UTF-8 0000 entries: {tmp_leftovers:?}"
    );
    let xdg_leftovers: Vec<_> = fs::read_dir(cache.join("lenrek"))
        .unwrap()
        .map(|e| e.unwrap().file_name())
        .collect();
    assert!(
        xdg_leftovers.is_empty(),
        "$XDG_RUNTIME_DIR/lenrek leaked non-UTF-8 0000 entries: {xdg_leftovers:?}"
    );

    // 1b. Confined Actor creates ignored 0000 subdir with non-UTF-8 `bad_\xff` and `dir_\xfe`
    //     in shadow + `$TMPDIR` while making a valid WorldStep edit -> `lenrek run` succeeds (`rc=0`)
    //     and still leaves 0 remnants in `.lenrek/tmp` and `$XDG_RUNTIME_DIR/lenrek`.
    let actor_script_ok = r#"
d="$(printf 'dir_\376')"
f="$(printf 'bad_\377')"
i="$(printf 'inner_\374')"
mkdir -p "ign_locked/$d" "$TMPDIR/tlocked/$d"
printf 'x\n' > "ign_locked/$f"
printf 'x\n' > "ign_locked/$d/$i"
printf 'x\n' > "$TMPDIR/tlocked/$f"
printf 'x\n' > "$TMPDIR/tlocked/$d/$i"
chmod 0000 "ign_locked/$f" "ign_locked/$d/$i" "ign_locked/$d" ign_locked "$TMPDIR/tlocked/$f" "$TMPDIR/tlocked/$d/$i" "$TMPDIR/tlocked/$d" "$TMPDIR/tlocked"
printf 'v1b\n' > a.txt
"#;
    let run_ign = run_lenrek(
        &ws,
        &cache,
        &home,
        &["run", "--trust-law", "--", "sh", "-c", actor_script_ok],
        Some("y\n"),
    );
    assert_eq!(
        run_ign.status.code(),
        Some(0),
        "run with ignored non-UTF-8 0000 dir failed: {}",
        String::from_utf8_lossy(&run_ign.stderr)
    );
    assert_eq!(fs::read_dir(ws.join(".lenrek/tmp")).unwrap().count(), 0);
    assert_eq!(fs::read_dir(cache.join("lenrek")).unwrap().count(), 0);

    // 2. Dead leased `work-*` next to `.lenrek/tmp/\xff` is reaped during subsequent commit
    //    without stalling or touching the stray non-UTF-8 sibling.
    let tmp_root = ws.join(".lenrek/tmp");
    let stray_raw = tmp_root.join(OsStr::from_bytes(b"\xff"));
    fs::write(&stray_raw, "keep-stray\n").unwrap();

    let dead_name = "work-1-777";
    let dead_dir = tmp_root.join(dead_name);
    let dead_sub = dead_dir.join(OsStr::from_bytes(b"dir_\xfe"));
    fs::create_dir_all(&dead_sub).unwrap();
    fs::write(dead_sub.join(OsStr::from_bytes(b"bad_\xff")), "dead\n").unwrap();
    let dead_meta = fs::symlink_metadata(&dead_dir).unwrap();
    fs::set_permissions(&dead_sub, fs::Permissions::from_mode(0o000)).unwrap();
    fs::set_permissions(&dead_dir, fs::Permissions::from_mode(0o000)).unwrap();
    fs::write(
        tmp_root.join(lease_file_name(dead_name)),
        format!(
            "{LEASE_CREATING_HEADER}active {dead_name} {} {}\n",
            dead_meta.dev(),
            dead_meta.ino()
        ),
    )
    .unwrap();

    let run_ok = run_lenrek(
        &ws,
        &cache,
        &home,
        &[
            "run",
            "--trust-law",
            "--",
            "sh",
            "-c",
            "printf 'v2\\n' > a.txt",
        ],
        Some("y\n"),
    );
    assert_eq!(
        run_ok.status.code(),
        Some(0),
        "run failed: {}",
        String::from_utf8_lossy(&run_ok.stderr)
    );
    assert!(
        !dead_dir.exists(),
        "dead work-* next to non-UTF-8 sibling must be reaped"
    );
    assert!(!tmp_root.join(lease_file_name(dead_name)).exists());
    assert_eq!(fs::read_to_string(&stray_raw).unwrap(), "keep-stray\n");
    fs::remove_file(&stray_raw).unwrap();
    assert_eq!(fs::read_dir(&tmp_root).unwrap().count(), 0);
    assert_eq!(fs::read_dir(cache.join("lenrek")).unwrap().count(), 0);
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["verify"], None)
            .status
            .code(),
        Some(0)
    );
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));
}

#[test]
fn p2_h9b_actor_deep_0000_cleanup_and_tracked_over_path_max_under_ulimit_256() {
    let run_ulimit_256 = |ws: &Path,
                          cache: &Path,
                          home: &Path,
                          prog: &Path,
                          args: &[&str],
                          stdin_data: Option<&str>|
     -> Output {
        let mut cmd = Command::new("sh");
        cmd.args(["-c", "ulimit -n 256 && exec \"$@\"", "sh"])
            .arg(prog)
            .args(args)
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
        let mut child = cmd.spawn().expect("spawn under ulimit -n 256");
        if let Some(data) = stdin_data {
            write_stdin_ignore_epipe(&mut child, data);
        }
        child.wait_with_output().expect("wait under ulimit -n 256")
    };

    // Part (a): Confined Actor creates 25 x 200 B (~5 KB) nested tree with 0000 leaf in BOTH
    //           shadow and `$TMPDIR` -> 0 remnants in `.lenrek/tmp` and `$XDG_RUNTIME_DIR/lenrek`.
    {
        let cfg = r#"
[law]
collapse = "ask"

[[invariant]]
name = "ok"
cmd = ["true"]
weight = 10
"#;
        let (_tmp, ws, cache, home) = setup_ws(cfg);
        fs::write(ws.join("a.txt"), "v1\n").unwrap();
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        let pad = "x".repeat(196);
        let deep_actor_script = format!(
            r#"
import os, sys

pad = {pad:?}
root_fd = os.open(".", os.O_RDONLY)
try:
    for base in (".", os.environ["TMPDIR"]):
        os.fchdir(root_fd)
        os.chdir(base)
        for i in range(25):
            d = f"s{{i:02d}}_{{pad}}"
            os.mkdir(d)
            os.chdir(d)
        with open("leaf.txt", "w", encoding="utf-8") as f:
            f.write("deep-junk\n")
        os.chmod("leaf.txt", 0)
        os.chmod(".", 0)
finally:
    os.fchdir(root_fd)
    os.close(root_fd)
sys.exit(42)
"#
        );
        let r = run_ulimit_256(
            &ws,
            &cache,
            &home,
            &bin(),
            &[
                "run",
                "--trust-law",
                "--",
                "/usr/bin/python3",
                "-c",
                &deep_actor_script,
            ],
            None,
        );
        let r_err = String::from_utf8_lossy(&r.stderr);
        assert_eq!(
            r.status.code(),
            Some(1),
            "expected actor exit 42 rejection, stderr={r_err}"
        );
        assert!(
            r_err.contains("exited with 42"),
            "expected actor to complete both 25-level 0000 trees (exit 42), stderr={r_err}"
        );
        let tmp_rem: Vec<_> = fs::read_dir(ws.join(".lenrek/tmp"))
            .unwrap()
            .map(|e| e.unwrap().file_name())
            .collect();
        assert!(
            tmp_rem.is_empty(),
            ".lenrek/tmp leaked >= 5 KB 0000 tree: {tmp_rem:?}"
        );
        let xdg_rem: Vec<_> = fs::read_dir(cache.join("lenrek"))
            .unwrap()
            .map(|e| e.unwrap().file_name())
            .collect();
        assert!(
            xdg_rem.is_empty(),
            "$XDG_RUNTIME_DIR/lenrek leaked >= 5 KB 0000 tree: {xdg_rem:?}"
        );
    }

    // Part (b): Tracked files with `rel_len = 3908 / abs_len >= 4155` AND `rel_len >= 5200`
    //           across `init -> verify -> verify.py -> amend (heredoc TOML) -> revert`
    //           all under `ulimit -n 256`, plus tamper detection in BOTH verifiers.
    let tmp = TempDir::new().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let ws = root.join("p".repeat(120)).join("q".repeat(120)).join("ws");
    let cache = root.join("cache");
    let home = root.join("home");
    fs::create_dir_all(&ws).unwrap();
    fs::create_dir_all(&cache).unwrap();
    fs::create_dir_all(&home).unwrap();
    fs::set_permissions(&cache, fs::Permissions::from_mode(0o700)).unwrap();

    // Build exact 3908-byte relative path whose absolute path exceeds 4155 bytes.
    let mut mid_segs: Vec<String> = (0..19)
        .map(|i| format!("m{i:02}_{}", "m".repeat(196)))
        .collect();
    mid_segs.push(format!("m19_{}", "m".repeat(77))); // 81 bytes -> 19*201 + 81 + 1 + 7 = 3908
    let mid_rel = format!("{}/mid.txt", mid_segs.join("/"));
    assert_eq!(mid_rel.len(), 3908);
    let mid_abs_len = ws.as_os_str().len() + 1 + mid_rel.len();
    assert!(
        mid_abs_len >= 4155,
        "expected abs_len >= 4155, got {mid_abs_len}"
    );

    // Build >= 5200-byte relative path (26 x 200 B segments + `deep.txt` = 5234 B).
    let deep_segs: Vec<String> = (0..26)
        .map(|i| format!("d{i:02}_{}", "d".repeat(196)))
        .collect();
    let deep_rel = format!("{}/deep.txt", deep_segs.join("/"));
    assert!(deep_rel.len() >= 5200);

    let mid_top = &mid_segs[0];
    let deep_top = &deep_segs[0];
    let cfg_v1 = format!(
        "[law]\ncollapse = \"ask\"\nprotect = [{mid_top:?}, {deep_top:?}]\n\n\
         [[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\n"
    );
    let cfg_v2 = format!(
        "[law]\ntimeout_secs = 60\ncollapse = \"ask\"\nprotect = [{mid_top:?}, {deep_top:?}]\n\n\
         [[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 10\n"
    );
    fs::write(ws.join("lenrek.toml"), &cfg_v1).unwrap();

    // Populate both deep tracked files via SafeDir (O(1)-FD, PATH_MAX-free).
    {
        let ws_safe = SafeDir::open_root(&ws).unwrap();
        let (p_mid, l_mid) = ws_safe.open_parent_create(&mid_rel).unwrap();
        write_atomic_fsync(&p_mid, &l_mid, b"mid-v1\n", 0o644).unwrap();
        let (p_deep, l_deep) = ws_safe.open_parent_create(&deep_rel).unwrap();
        write_atomic_fsync(&p_deep, &l_deep, b"deep-v1\n", 0o644).unwrap();
    }

    let py_bin = Path::new("python3");
    let vpy = verify_py();
    let vpy_s = vpy.to_str().unwrap();

    // 1. `lenrek init` under ulimit -n 256.
    let r_init = run_ulimit_256(&ws, &cache, &home, &bin(), &["init"], Some("y\n"));
    assert_eq!(
        r_init.status.code(),
        Some(0),
        "init failed: {}",
        String::from_utf8_lossy(&r_init.stderr)
    );

    // 2. `lenrek verify` and `python3 verify.py .` under ulimit -n 256.
    let r_ver1 = run_ulimit_256(&ws, &cache, &home, &bin(), &["verify"], None);
    assert_eq!(
        r_ver1.status.code(),
        Some(0),
        "verify1 failed: {}",
        String::from_utf8_lossy(&r_ver1.stderr)
    );
    let r_py1 = run_ulimit_256(&ws, &cache, &home, py_bin, &[vpy_s, "."], None);
    assert_eq!(
        r_py1.status.code(),
        Some(0),
        "verify.py1 failed: {}",
        String::from_utf8_lossy(&r_py1.stderr)
    );

    // 3. `lenrek amend` updating `lenrek.toml` AND editing the >= 5200 B protected file under ulimit -n 256.
    //    Use Python `os.chdir` (direct kernel `chdir(2)`) rather than `sh` `cd`, because Ubuntu `dash`
    //    caps logical `$PWD` at `PATH_MAX` (4096 B).
    let amend_script = r#"
import os, sys

cfg_v2 = sys.argv[1]
segs = sys.argv[2:]
with open("lenrek.toml", "w", encoding="utf-8") as f:
    f.write(cfg_v2)
for s in segs:
    os.chdir(s)
with open("deep.txt", "w", encoding="utf-8") as f:
    f.write("deep-v2\n")
"#;
    let mut amend_args: Vec<&str> = vec![
        "amend",
        "--",
        "/usr/bin/python3",
        "-c",
        amend_script,
        &cfg_v2,
    ];
    amend_args.extend(deep_segs.iter().map(String::as_str));
    let r_amend = run_ulimit_256(&ws, &cache, &home, &bin(), &amend_args, Some("y\n"));
    assert_eq!(
        r_amend.status.code(),
        Some(0),
        "amend failed: {}",
        String::from_utf8_lossy(&r_amend.stderr)
    );
    assert_eq!(
        SafeDir::open_root(&ws)
            .unwrap()
            .read_file_bytes(&deep_rel)
            .unwrap(),
        b"deep-v2\n"
    );

    let r_ver2 = run_ulimit_256(&ws, &cache, &home, &bin(), &["verify"], None);
    assert_eq!(
        r_ver2.status.code(),
        Some(0),
        "verify2 failed: {}",
        String::from_utf8_lossy(&r_ver2.stderr)
    );
    let r_py2 = run_ulimit_256(&ws, &cache, &home, py_bin, &[vpy_s, "."], None);
    assert_eq!(
        r_py2.status.code(),
        Some(0),
        "verify.py2 failed: {}",
        String::from_utf8_lossy(&r_py2.stderr)
    );

    // 4. `lenrek revert` under ulimit -n 256 restores `deep-v1\n` and `cfg_v1`.
    let r_rev = run_ulimit_256(&ws, &cache, &home, &bin(), &["revert"], Some("y\n"));
    assert_eq!(
        r_rev.status.code(),
        Some(0),
        "revert failed: {}",
        String::from_utf8_lossy(&r_rev.stderr)
    );
    assert_eq!(
        SafeDir::open_root(&ws)
            .unwrap()
            .read_file_bytes(&deep_rel)
            .unwrap(),
        b"deep-v1\n"
    );
    assert_eq!(
        run_ulimit_256(&ws, &cache, &home, &bin(), &["verify"], None)
            .status
            .code(),
        Some(0)
    );
    assert_eq!(
        run_ulimit_256(&ws, &cache, &home, py_bin, &[vpy_s, "."], None)
            .status
            .code(),
        Some(0)
    );

    // 5. Tampering the >= 5200 B file is caught (`rc=1`) by BOTH `lenrek verify` and `verify.py`.
    {
        let ws_safe = SafeDir::open_root(&ws).unwrap();
        let (p_deep, l_deep) = ws_safe.open_parent(&deep_rel).unwrap();
        write_atomic_fsync(&p_deep, &l_deep, b"deep-TAMPERED\n", 0o644).unwrap();
    }
    let r_tamp_rs = run_ulimit_256(&ws, &cache, &home, &bin(), &["verify"], None);
    assert_eq!(
        r_tamp_rs.status.code(),
        Some(1),
        "lenrek verify must catch >= 5200 B tamper, stderr={}",
        String::from_utf8_lossy(&r_tamp_rs.stderr)
    );
    let r_tamp_py = run_ulimit_256(&ws, &cache, &home, py_bin, &[vpy_s, "."], None);
    assert_eq!(
        r_tamp_py.status.code(),
        Some(1),
        "verify.py must catch >= 5200 B tamper, stderr={}",
        String::from_utf8_lossy(&r_tamp_py.stderr)
    );
    assert_eq!(fs::read_dir(ws.join(".lenrek/tmp")).unwrap().count(), 0);
    assert_eq!(fs::read_dir(cache.join("lenrek")).unwrap().count(), 0);
}

#[test]
fn p2_m6_stage_reaper_preserves_same_fs_bind_mount_and_non_matching() {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::fs::symlink;

    if std::env::var_os("LENREK_TEST_M6_MOUNTNS").is_none() {
        let exe = std::env::current_exe().unwrap();
        let out = Command::new("unshare")
            .args([
                "-Urm",
                "--",
                exe.to_str().unwrap(),
                "--exact",
                "p2_m6_stage_reaper_preserves_same_fs_bind_mount_and_non_matching",
                "--nocapture",
                "--test-threads=1",
            ])
            .env("LENREK_TEST_M6_MOUNTNS", "1")
            .output()
            .expect("unshare -Urm failed");
        assert!(
            out.status.success(),
            "M6 mountns subtest failed (rc={:?}):\nstdout:\n{}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        return;
    }

    let cfg = r#"
[law]
collapse = "ask"

[[invariant]]
name = "ok"
cmd = ["true"]
weight = 10
"#;
    let (tmp, ws, cache, home) = setup_ws(cfg);
    fs::write(ws.join("a.txt"), "v1\n").unwrap();
    let init = run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"));
    assert_eq!(
        init.status.code(),
        Some(0),
        "init failed: {}",
        String::from_utf8_lossy(&init.stderr)
    );

    let outside_file = tmp.path().join("outside_canary.txt");
    fs::write(&outside_file, "OUTSIDE_FILE_CANARY\n").unwrap();

    let outside_bind = tmp.path().join("outside_bind_dir");
    fs::create_dir(&outside_bind).unwrap();
    let bind_canary = outside_bind.join("precious.txt");
    fs::write(&bind_canary, "BIND_DIR_CANARY\n").unwrap();
    fs::set_permissions(&outside_bind, fs::Permissions::from_mode(0o500)).unwrap();

    let tmp_root = ws.join(".lenrek/tmp");
    // 1. Seed `.lenrek/tmp` with strict PID-1 orphans, real same-FS bind mount at `stage-1-2/`,
    //    `stage-foo/` dir, `stage-1`, `stage-1-2-3`, and non-UTF-8 `b"\xff"`.
    let stage_foo = tmp_root.join("stage-foo");
    fs::create_dir(&stage_foo).unwrap();
    fs::write(stage_foo.join("keep.txt"), "keep-foo-dir\n").unwrap();
    let stage_1 = tmp_root.join("stage-1");
    fs::write(&stage_1, "keep-stage-1\n").unwrap();
    let stage_123 = tmp_root.join("stage-1-2-3");
    fs::write(&stage_123, "keep-stage-123\n").unwrap();
    let stage_raw = tmp_root.join(OsStr::from_bytes(b"\xff"));
    fs::write(&stage_raw, "keep-raw\n").unwrap();
    let stage_pid1_file = tmp_root.join("stage-1-1");
    fs::write(&stage_pid1_file, "reap-pid1-file\n").unwrap();
    let stage_pid1_sym = tmp_root.join("stage-1-9");
    symlink(&outside_file, &stage_pid1_sym).unwrap();

    let stage_bind = tmp_root.join("stage-1-2");
    fs::create_dir(&stage_bind).unwrap();
    assert!(
        Command::new("mount")
            .args(["--bind"])
            .arg(&outside_bind)
            .arg(&stage_bind)
            .status()
            .unwrap()
            .success(),
        "mount --bind failed"
    );
    assert_eq!(
        fs::symlink_metadata(&tmp_root).unwrap().dev(),
        fs::symlink_metadata(&stage_bind).unwrap().dev(),
        "test requires same-filesystem bind mount"
    );

    // Run a committing WorldStep (`LOCK_EX` triggers `reap_dead_tmp_dirs` -> `reap_stage_files_in`).
    let run1 = run_lenrek(
        &ws,
        &cache,
        &home,
        &[
            "run",
            "--trust-law",
            "--",
            "sh",
            "-c",
            "printf 'v2\\n' > a.txt",
        ],
        Some("y\n"),
    );
    assert_eq!(
        run1.status.code(),
        Some(0),
        "run1 failed: {}",
        String::from_utf8_lossy(&run1.stderr)
    );

    // Reaped:
    assert!(!stage_pid1_file.exists(), "stage-1-1 must be reaped");
    assert!(
        fs::symlink_metadata(&stage_pid1_sym).is_err(),
        "stage-1-9 must be reaped"
    );
    assert_eq!(
        fs::read_to_string(&outside_file).unwrap(),
        "OUTSIDE_FILE_CANARY\n"
    );

    // Preserved 100% untouched:
    assert!(stage_foo.is_dir());
    assert_eq!(
        fs::read_to_string(stage_foo.join("keep.txt")).unwrap(),
        "keep-foo-dir\n"
    );
    assert_eq!(fs::read_to_string(&stage_1).unwrap(), "keep-stage-1\n");
    assert_eq!(fs::read_to_string(&stage_123).unwrap(), "keep-stage-123\n");
    assert_eq!(fs::read_to_string(&stage_raw).unwrap(), "keep-raw\n");
    assert!(stage_bind.is_dir());
    assert_eq!(
        fs::symlink_metadata(&outside_bind).unwrap().mode() & 0o777,
        0o500,
        "bind mount outside target permissions were altered!"
    );
    assert_eq!(
        fs::read_to_string(&bind_canary).unwrap(),
        "BIND_DIR_CANARY\n"
    );

    // 2. Replace `stage-foo/` dir with `stage-foo` regular file + re-seed `stage-1-1` & `stage-1-9`
    //    so BOTH `stage-foo/` (dir) and `stage-foo` (file) are verified untouched.
    fs::remove_dir_all(&stage_foo).unwrap();
    fs::write(&stage_foo, "keep-foo-file\n").unwrap();
    fs::write(&stage_pid1_file, "reap-again\n").unwrap();
    symlink(&outside_file, &stage_pid1_sym).unwrap();

    let run2 = run_lenrek(
        &ws,
        &cache,
        &home,
        &[
            "run",
            "--trust-law",
            "--",
            "sh",
            "-c",
            "printf 'v3\\n' > a.txt",
        ],
        Some("y\n"),
    );
    assert_eq!(
        run2.status.code(),
        Some(0),
        "run2 failed: {}",
        String::from_utf8_lossy(&run2.stderr)
    );
    assert!(!stage_pid1_file.exists());
    assert!(fs::symlink_metadata(&stage_pid1_sym).is_err());
    assert_eq!(fs::read_to_string(&stage_foo).unwrap(), "keep-foo-file\n");
    assert_eq!(
        fs::read_to_string(&outside_file).unwrap(),
        "OUTSIDE_FILE_CANARY\n"
    );
    assert_eq!(
        fs::symlink_metadata(&outside_bind).unwrap().mode() & 0o777,
        0o500
    );
    assert_eq!(
        fs::read_to_string(&bind_canary).unwrap(),
        "BIND_DIR_CANARY\n"
    );

    // Cleanup mount & permissions so TempDir drops cleanly.
    assert!(
        Command::new("umount")
            .arg(&stage_bind)
            .status()
            .unwrap()
            .success()
    );
    fs::set_permissions(&outside_bind, fs::Permissions::from_mode(0o700)).unwrap();
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["verify"], None)
            .status
            .code(),
        Some(0)
    );
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));
}

#[test]
fn p2_l8_external_base_env_fail_closed_without_creating_dirs_in_ws() {
    use std::os::unix::fs::symlink;

    let cfg = r#"
[law]
collapse = "ask"

[[invariant]]
name = "ok"
cmd = ["true"]
weight = 10
"#;
    let (tmp, ws, cache, home) = setup_ws(cfg);
    fs::write(ws.join("a.txt"), "v1\n").unwrap();
    let ws_link = tmp.path().join("ws_link");
    symlink(&ws, &ws_link).unwrap();

    let ws_sub = ws.join("sub").to_str().unwrap().to_string();
    let ws_link_s = ws_link.to_str().unwrap().to_string();
    let ws_link_sub = ws_link.join("sub").to_str().unwrap().to_string();

    let cases: &[(&str, &str)] = &[
        (&ws_sub, "external sandbox base overlaps workspace"),
        (&ws_link_s, "external sandbox base overlaps workspace"),
        (&ws_link_sub, "external sandbox base overlaps workspace"),
        ("rel_tmp", "external sandbox base must be an absolute path"),
        (
            "/tmp/../bad",
            "external sandbox base must not contain `..` segments",
        ),
    ];

    // Test via `XDG_RUNTIME_DIR` (and again via `XDG_CACHE_HOME` with empty `XDG_RUNTIME_DIR`).
    for (xdg_val, expected_err) in cases {
        let out_rt = run_lenrek_with_env(
            &ws,
            &cache,
            &home,
            &[("XDG_RUNTIME_DIR", xdg_val)],
            &["status", "--trust-law"],
            None,
        );
        assert_eq!(
            out_rt.status.code(),
            Some(2),
            "XDG_RUNTIME_DIR={xdg_val} expected exit 2, stderr={}",
            String::from_utf8_lossy(&out_rt.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&out_rt.stderr).trim(),
            *expected_err,
            "XDG_RUNTIME_DIR={xdg_val} stderr mismatch"
        );

        let out_cache = run_lenrek_with_env(
            &ws,
            &cache,
            &home,
            &[("XDG_RUNTIME_DIR", ""), ("XDG_CACHE_HOME", xdg_val)],
            &["status", "--trust-law"],
            None,
        );
        assert_eq!(
            out_cache.status.code(),
            Some(2),
            "XDG_CACHE_HOME={xdg_val} expected exit 2, stderr={}",
            String::from_utf8_lossy(&out_cache.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&out_cache.stderr).trim(),
            *expected_err,
            "XDG_CACHE_HOME={xdg_val} stderr mismatch"
        );

        // Zero directories created in live workspace `W`!
        assert!(!ws.join("sub").exists(), "<ws>/sub must not be created");
        assert!(
            !ws.join("lenrek").exists(),
            "<ws>/lenrek must not be created"
        );
        assert!(
            !ws.join("rel_tmp").exists(),
            "<ws>/rel_tmp must not be created"
        );
        assert!(!ws.join(".lenrek").exists(), ".lenrek must not be created");
    }

    // Confirm only original files (`a.txt` and `lenrek.toml`) exist in live `W`.
    let mut entries: Vec<String> = fs::read_dir(&ws)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    entries.sort();
    assert_eq!(entries, vec!["a.txt", "lenrek.toml"]);
}

fn seal_node_hash(n: &mut ProofNode) {
    use sha2::{Digest, Sha256};
    let digest = Sha256::digest(n.canonical_bytes().unwrap());
    n.node_hash = digest.iter().map(|b| format!("{b:02x}")).collect();
    n.verify_hash().unwrap();
}

#[test]
fn p3_m1_metadata_size_caps_sparse_and_oversized_rust_and_verify_py() {
    use lenrek::fs::{MAX_CONFIG_BYTES, MAX_HEAD_BYTES, MAX_METADATA_JSON_BYTES};

    let sparse_1t: u64 = 1u64 << 40;
    let base_toml = r#"
[law]
collapse = "auto"

[[invariant]]
name = "ok"
cmd = ["true"]
weight = 10
"#;

    // 1. Live `lenrek.toml` sparse 1 TiB: `status`, `init`, `verify` exit 2 (never SIGABRT);
    //    `verify.py` exits 1 (`TAMPERED:`).
    {
        // Fresh workspace with 1 TiB sparse `lenrek.toml`: `lenrek init` exits 2 cleanly
        // without creating `.lenrek/`.
        {
            let (_tmp_init, fresh_ws, fresh_cache, fresh_home) = setup_ws(base_toml);
            let f_init = fs::File::create(fresh_ws.join("lenrek.toml")).unwrap();
            f_init.set_len(sparse_1t).unwrap();
            drop(f_init);

            let r_init = run_lenrek(&fresh_ws, &fresh_cache, &fresh_home, &["init"], Some("y\n"));
            assert_eq!(r_init.status.code(), Some(2));
            let init_err = String::from_utf8_lossy(&r_init.stderr);
            assert!(
                init_err.contains(&format!("exceeds {MAX_CONFIG_BYTES}-byte limit")),
                "init stderr: {init_err}"
            );
            assert!(
                !fresh_ws.join(".lenrek").exists(),
                "init on sparse 1T lenrek.toml must not create .lenrek/"
            );
        }

        let (_tmp, ws, cache, home) = setup_ws(base_toml);
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        let orig_cfg = fs::read(ws.join("lenrek.toml")).unwrap();

        let f = fs::File::create(ws.join("lenrek.toml")).unwrap();
        f.set_len(sparse_1t).unwrap();
        drop(f);

        let st = run_lenrek(&ws, &cache, &home, &["status", "--trust-law"], None);
        assert_eq!(st.status.code(), Some(2));
        let st_err = String::from_utf8_lossy(&st.stderr);
        assert!(
            st_err.contains(&format!("exceeds {MAX_CONFIG_BYTES}-byte limit")),
            "status stderr: {st_err}"
        );

        let vr = run_lenrek(&ws, &cache, &home, &["verify"], None);
        assert_eq!(vr.status.code(), Some(2));
        assert!(
            String::from_utf8_lossy(&vr.stderr)
                .contains(&format!("exceeds {MAX_CONFIG_BYTES}-byte limit"))
        );

        let vp = run_verify_py(&ws);
        assert_eq!(vp.status.code(), Some(1));
        let vp_err = String::from_utf8_lossy(&vp.stderr);
        assert!(vp_err.contains("TAMPERED:"), "verify.py stderr: {vp_err}");
        assert!(
            vp_err.contains(&format!("exceeds {MAX_CONFIG_BYTES}-byte limit")),
            "verify.py stderr: {vp_err}"
        );
        assert!(!vp_err.contains("Traceback"), "verify.py stderr: {vp_err}");

        // Restore live lenrek.toml for shadow & store-metadata tests.
        fs::write(ws.join("lenrek.toml"), &orig_cfg).unwrap();

        // 2. Shadow `lenrek.toml` truncated to 1 TiB inside `lenrek run` and `lenrek amend`
        //    exits 2 cleanly with zero tmp leftovers and untouched live `lenrek.toml`.
        let r_run = run_lenrek(
            &ws,
            &cache,
            &home,
            &[
                "run",
                "--trust-law",
                "--",
                "truncate",
                "-s",
                "1T",
                "lenrek.toml",
            ],
            None,
        );
        assert_eq!(r_run.status.code(), Some(2));
        assert!(
            String::from_utf8_lossy(&r_run.stderr)
                .contains(&format!("exceeds {MAX_CONFIG_BYTES}-byte limit")),
            "run stderr: {}",
            String::from_utf8_lossy(&r_run.stderr)
        );
        assert_eq!(fs::read_dir(ws.join(".lenrek/tmp")).unwrap().count(), 0);

        let r_amend = run_lenrek(
            &ws,
            &cache,
            &home,
            &["amend", "--", "truncate", "-s", "1T", "lenrek.toml"],
            None,
        );
        assert_eq!(r_amend.status.code(), Some(2));
        assert!(
            String::from_utf8_lossy(&r_amend.stderr)
                .contains(&format!("exceeds {MAX_CONFIG_BYTES}-byte limit")),
            "amend stderr: {}",
            String::from_utf8_lossy(&r_amend.stderr)
        );
        assert_eq!(fs::read_dir(ws.join(".lenrek/tmp")).unwrap().count(), 0);
        assert_eq!(fs::read(ws.join("lenrek.toml")).unwrap(), orig_cfg);

        // 3. Oversized `.lenrek/HEAD` (> 256 B and 1T sparse) -> exit 1 `TAMPERED:` on both.
        let head_p = ws.join(".lenrek/HEAD");
        let orig_head = fs::read_to_string(&head_p).unwrap();
        let head_id = orig_head.trim().to_string();
        for (label, len) in [("257B", (MAX_HEAD_BYTES + 1) as u64), ("1T", sparse_1t)] {
            let hf = fs::File::create(&head_p).unwrap();
            hf.set_len(len).unwrap();
            drop(hf);

            let vr = run_lenrek(&ws, &cache, &home, &["verify"], None);
            assert_eq!(vr.status.code(), Some(1), "HEAD {label} rust verify");
            assert!(
                String::from_utf8_lossy(&vr.stderr).contains(&format!(
                    "TAMPERED: `HEAD` exceeds {MAX_HEAD_BYTES}-byte limit"
                )),
                "HEAD {label} rust stderr: {}",
                String::from_utf8_lossy(&vr.stderr)
            );
            let vp = run_verify_py(&ws);
            assert_eq!(vp.status.code(), Some(1), "HEAD {label} verify.py");
            let vp_err = String::from_utf8_lossy(&vp.stderr);
            assert!(
                vp_err.contains("TAMPERED:")
                    && vp_err.contains(&format!("exceeds {MAX_HEAD_BYTES}-byte limit")),
                "HEAD {label} py stderr: {vp_err}"
            );
            assert!(!vp_err.contains("Traceback"));
        }
        fs::write(&head_p, &orig_head).unwrap();

        // 4. Oversized `.lenrek/nodes/<head>.json` (> 16 MiB and 1T sparse) -> exit 1 `TAMPERED:` on both.
        let node_p = ws.join(format!(".lenrek/nodes/{head_id}.json"));
        let orig_node = fs::read(&node_p).unwrap();
        fs::set_permissions(&node_p, fs::Permissions::from_mode(0o644)).unwrap();
        for (label, len) in [
            ("16MiB+1", (MAX_METADATA_JSON_BYTES + 1) as u64),
            ("1T", sparse_1t),
        ] {
            let nf = fs::File::create(&node_p).unwrap();
            nf.set_len(len).unwrap();
            drop(nf);

            let vr = run_lenrek(&ws, &cache, &home, &["verify"], None);
            assert_eq!(vr.status.code(), Some(1), "node {label} rust verify");
            assert!(
                String::from_utf8_lossy(&vr.stderr).contains(&format!(
                    "TAMPERED: `{head_id}.json` exceeds {MAX_METADATA_JSON_BYTES}-byte limit"
                )),
                "node {label} rust stderr: {}",
                String::from_utf8_lossy(&vr.stderr)
            );
            let vp = run_verify_py(&ws);
            assert_eq!(vp.status.code(), Some(1), "node {label} verify.py");
            let vp_err = String::from_utf8_lossy(&vp.stderr);
            assert!(
                vp_err.contains("TAMPERED:")
                    && vp_err.contains(&format!("exceeds {MAX_METADATA_JSON_BYTES}-byte limit")),
                "node {label} py stderr: {vp_err}"
            );
            assert!(!vp_err.contains("Traceback"));
        }
        fs::write(&node_p, &orig_node).unwrap();
        fs::set_permissions(&node_p, fs::Permissions::from_mode(0o444)).unwrap();

        // 5. Oversized `.lenrek/WAL` (1T sparse) -> exit 1 `TAMPERED:` during recovery without OOM.
        let wal_p = ws.join(".lenrek/WAL");
        let wf = fs::File::create(&wal_p).unwrap();
        wf.set_len(sparse_1t).unwrap();
        drop(wf);

        let r_wal = run_lenrek(
            &ws,
            &cache,
            &home,
            &["run", "--trust-law", "--", "true"],
            None,
        );
        assert_eq!(r_wal.status.code(), Some(1));
        assert!(
            String::from_utf8_lossy(&r_wal.stderr).contains(&format!(
                "TAMPERED: `WAL` exceeds {MAX_METADATA_JSON_BYTES}-byte limit"
            )),
            "WAL rust stderr: {}",
            String::from_utf8_lossy(&r_wal.stderr)
        );
        let vp_wal = run_verify_py(&ws);
        assert_eq!(vp_wal.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&vp_wal.stderr).contains("TAMPERED:"));
        fs::remove_file(&wal_p).unwrap();

        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["verify"], None)
                .status
                .code(),
            Some(0)
        );
        assert_eq!(run_verify_py(&ws).status.code(), Some(0));
    }

    // 6. Oversized CAS `lenrek.toml` blob (MAX_CONFIG_BYTES + 1) in a cryptographically valid
    //    2-node chain where live `lenrek.toml` is small -> BOTH `lenrek verify` and `verify.py`
    //    fail with exact exit 1 `TAMPERED:` citing the 1 MiB limit!
    {
        let small_cfg = "[law]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n";
        let mut big_cfg = String::from(small_cfg);
        while big_cfg.len() <= MAX_CONFIG_BYTES {
            big_cfg
                .push_str("# padding_line_for_oversized_cas_lenrek_toml_blob_check_0123456789\n");
        }
        assert!(big_cfg.len() > MAX_CONFIG_BYTES);

        let (_tmp, ws, cache, home) = setup_ws(small_cfg);
        let store = ws.join(".lenrek");
        let objs = store.join("objects");
        let nodes = store.join("nodes");
        fs::create_dir_all(&objs).unwrap();
        fs::create_dir_all(&nodes).unwrap();
        fs::create_dir_all(store.join("tmp")).unwrap();

        let big_sha = hash_blob(big_cfg.as_bytes());
        let small_sha = hash_blob(small_cfg.as_bytes());
        fs::write(objs.join(&big_sha), big_cfg.as_bytes()).unwrap();
        fs::write(objs.join(&small_sha), small_cfg.as_bytes()).unwrap();

        let empty_tree = Tree::new();
        let empty_w = hash_world(&empty_tree).unwrap();
        let empty_l = hash_law(&empty_tree).unwrap();

        let big_entry = Entry::File {
            sha256: big_sha.clone(),
            exec: false,
        };
        let small_entry = Entry::File {
            sha256: small_sha.clone(),
            exec: false,
        };
        let mut p1 = Tree::new();
        p1.insert("lenrek.toml".into(), big_entry.clone());
        let l1 = hash_law(&p1).unwrap();
        let mut p2 = Tree::new();
        p2.insert("lenrek.toml".into(), small_entry.clone());
        let l2 = hash_law(&p2).unwrap();

        let ok_metrics = Metrics {
            energy: 0,
            passed: vec!["ok".into()],
        };
        let mut n1 = ProofNode {
            version: SCHEMA_VERSION,
            kind: StepKind::Genesis,
            parent: None,
            message: None,
            w1: empty_w.clone(),
            w2: empty_w.clone(),
            l1: empty_l,
            l2: l1.clone(),
            before: None,
            after: ok_metrics.clone(),
            confirmation: Confirmation::LawAmend,
            delta: vec![DeltaEntry {
                path: "lenrek.toml".into(),
                old: None,
                new: Some(big_entry.clone()),
            }],
            node_hash: String::new(),
        };
        seal_node_hash(&mut n1);

        let mut n2 = ProofNode {
            version: SCHEMA_VERSION,
            kind: StepKind::Law,
            parent: Some(n1.node_hash.clone()),
            message: None,
            w1: empty_w.clone(),
            w2: empty_w,
            l1,
            l2,
            before: Some(ok_metrics.clone()),
            after: ok_metrics,
            confirmation: Confirmation::LawAmend,
            delta: vec![DeltaEntry {
                path: "lenrek.toml".into(),
                old: Some(big_entry),
                new: Some(small_entry),
            }],
            node_hash: String::new(),
        };
        seal_node_hash(&mut n2);

        fs::write(
            nodes.join(format!("{}.json", n1.node_hash)),
            serde_json::to_vec_pretty(&n1).unwrap(),
        )
        .unwrap();
        fs::write(
            nodes.join(format!("{}.json", n2.node_hash)),
            serde_json::to_vec_pretty(&n2).unwrap(),
        )
        .unwrap();
        fs::write(store.join("HEAD"), format!("{}\n", n2.node_hash)).unwrap();

        let vr = run_lenrek(&ws, &cache, &home, &["verify"], None);
        assert_eq!(vr.status.code(), Some(1));
        let vr_err = String::from_utf8_lossy(&vr.stderr);
        assert!(
            vr_err.contains("TAMPERED:")
                && vr_err.contains(&format!("exceeds {MAX_CONFIG_BYTES}-byte limit")),
            "CAS lenrek.toml rust stderr: {vr_err}"
        );

        let vp = run_verify_py(&ws);
        assert_eq!(vp.status.code(), Some(1));
        let vp_err = String::from_utf8_lossy(&vp.stderr);
        assert!(
            vp_err.contains("TAMPERED:")
                && vp_err.contains(&format!("exceeds {MAX_CONFIG_BYTES}-byte limit")),
            "CAS lenrek.toml py stderr: {vp_err}"
        );
        assert!(!vp_err.contains("Traceback"));
    }
}

#[test]
fn p3_m2_status_pipe_seccomp_failure_isolation_and_actor_stdin() {
    let seccomp_py = r#"
import ctypes, os, resource, struct, sys

syscall_name, action, *cmd = sys.argv[1:]
machine = os.uname().machine
if machine == "x86_64":
    AUDIT_ARCH = 0xC000003E
    SYSCALLS = {"unshare": 272, "landlock_create_ruleset": 444}
elif machine == "aarch64":
    AUDIT_ARCH = 0xC00000B7
    SYSCALLS = {"unshare": 97, "landlock_create_ruleset": 444}
else:
    raise SystemExit(f"unsupported arch: {machine}")

nr = SYSCALLS[syscall_name]
SECCOMP_RET_ALLOW = 0x7FFF0000
SECCOMP_RET_ERRNO_EPERM = 0x00050001
SECCOMP_RET_KILL_PROCESS = 0x80000000
ret_action = SECCOMP_RET_ERRNO_EPERM if action == "eperm" else SECCOMP_RET_KILL_PROCESS

insns = [
    (0x20, 0, 0, 4),           # LD [offsetof(seccomp_data, arch)]
    (0x15, 0, 3, AUDIT_ARCH),  # JEQ AUDIT_ARCH, +0, +3 (ALLOW)
    (0x20, 0, 0, 0),           # LD [offsetof(seccomp_data, nr)]
    (0x15, 0, 1, nr),          # JEQ nr, +0, +1 (ALLOW)
    (0x06, 0, 0, ret_action),  # RET action
    (0x06, 0, 0, SECCOMP_RET_ALLOW),
]
prog_bytes = b"".join(struct.pack("=HBBI", c, jt, jf, k) for c, jt, jf, k in insns)
buf = ctypes.create_string_buffer(prog_bytes)

class SockFprog(ctypes.Structure):
    _fields_ = [("len", ctypes.c_ushort), ("filter", ctypes.c_void_p)]

fprog = SockFprog(len(insns), ctypes.addressof(buf))
libc = ctypes.CDLL("libc.so.6", use_errno=True)
libc.prctl.argtypes = [
    ctypes.c_int,
    ctypes.c_ulong,
    ctypes.c_ulong,
    ctypes.c_ulong,
    ctypes.c_ulong,
]
libc.prctl.restype = ctypes.c_int
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
if libc.prctl(38, 1, 0, 0, 0) != 0:
    raise OSError(ctypes.get_errno(), "prctl(PR_SET_NO_NEW_PRIVS)")
if libc.prctl(22, 2, ctypes.addressof(fprog), 0, 0) != 0:
    raise OSError(ctypes.get_errno(), "prctl(PR_SET_SECCOMP)")
os.execv(cmd[0], cmd)
"#;

    let run_under_seccomp = |ws: &Path,
                             cache: &Path,
                             home: &Path,
                             helper: &Path,
                             syscall: &str,
                             action: &str,
                             args: &[&str],
                             stdin_data: Option<&str>|
     -> Output {
        let mut cmd = Command::new("python3");
        cmd.arg(helper)
            .arg(syscall)
            .arg(action)
            .arg(bin())
            .args(args)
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
        let mut child = cmd.spawn().expect("spawn seccomp helper");
        if let Some(data) = stdin_data {
            write_stdin_ignore_epipe(&mut child, data);
        }
        child.wait_with_output().expect("wait seccomp helper")
    };

    // 1. Forged Genesis node claiming `passed = []`, `energy = 10` for `cmd = ["true"]`:
    //    - Offline verify succeeds.
    //    - Normal host `verify --replay --trust-law` fails with exit 1 (`empirical replay mismatch`).
    //    - Under seccomp blocking `unshare` OR `landlock_create_ruleset` (both EPERM and SIGSYS),
    //      `verify --replay --trust-law` MUST fail with exit 2 (`sandbox setup failed`), NEVER `VERIFIED`!
    //    - Under seccomp, `lenrek init` MUST fail with exit 2 (`sandbox setup failed`) and NEVER commit `HEAD`!
    {
        let cfg = "[law]\n[[invariant]]\nname = \"always_true\"\ncmd = [\"true\"]\nweight = 10\n";
        let (tmp, ws, cache, home) = setup_ws(cfg);
        let helper = tmp.path().join("seccomp_helper.py");
        fs::write(&helper, seccomp_py).unwrap();

        let store = ws.join(".lenrek");
        let objs = store.join("objects");
        let nodes = store.join("nodes");
        fs::create_dir_all(&objs).unwrap();
        fs::create_dir_all(&nodes).unwrap();
        fs::create_dir_all(store.join("tmp")).unwrap();

        let cfg_sha = hash_blob(cfg.as_bytes());
        fs::write(objs.join(&cfg_sha), cfg.as_bytes()).unwrap();
        let cfg_entry = Entry::File {
            sha256: cfg_sha,
            exec: false,
        };
        let empty_tree = Tree::new();
        let empty_w = hash_world(&empty_tree).unwrap();
        let empty_l = hash_law(&empty_tree).unwrap();
        let mut p = Tree::new();
        p.insert("lenrek.toml".into(), cfg_entry.clone());
        let l2 = hash_law(&p).unwrap();

        let mut forged = ProofNode {
            version: SCHEMA_VERSION,
            kind: StepKind::Genesis,
            parent: None,
            message: None,
            w1: empty_w.clone(),
            w2: empty_w,
            l1: empty_l,
            l2,
            before: None,
            after: Metrics {
                energy: 10,
                passed: vec![],
            },
            confirmation: Confirmation::LawAmend,
            delta: vec![DeltaEntry {
                path: "lenrek.toml".into(),
                old: None,
                new: Some(cfg_entry),
            }],
            node_hash: String::new(),
        };
        seal_node_hash(&mut forged);
        fs::write(
            nodes.join(format!("{}.json", forged.node_hash)),
            serde_json::to_vec_pretty(&forged).unwrap(),
        )
        .unwrap();
        fs::write(store.join("HEAD"), format!("{}\n", forged.node_hash)).unwrap();

        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["verify"], None)
                .status
                .code(),
            Some(0)
        );
        assert_eq!(run_verify_py(&ws).status.code(), Some(0));

        // Without seccomp, replay catches the forged passed=[] mismatch (exit 1 TAMPERED).
        let normal_replay = run_lenrek(
            &ws,
            &cache,
            &home,
            &["verify", "--replay", "--trust-law"],
            None,
        );
        assert_eq!(normal_replay.status.code(), Some(1));
        assert!(
            String::from_utf8_lossy(&normal_replay.stderr).contains("empirical replay mismatch")
        );

        // Under seccomp (both __exec unshare and __exec-init landlock; both EPERM and SIGSYS),
        // replay MUST exit 2 with `sandbox setup failed` and NEVER print `VERIFIED`!
        for (syscall, action) in [
            ("unshare", "eperm"),
            ("unshare", "kill"),
            ("landlock_create_ruleset", "eperm"),
            ("landlock_create_ruleset", "kill"),
        ] {
            let out = run_under_seccomp(
                &ws,
                &cache,
                &home,
                &helper,
                syscall,
                action,
                &["verify", "--replay", "--trust-law"],
                None,
            );
            let stdout = String::from_utf8_lossy(&out.stdout);
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert_eq!(
                out.status.code(),
                Some(2),
                "seccomp {syscall}/{action} replay must exit 2, stdout={stdout:?} stderr={stderr:?}"
            );
            assert!(
                stderr.contains("sandbox setup failed"),
                "seccomp {syscall}/{action} expected sandbox setup failed, stderr={stderr:?}"
            );
            assert!(
                !stdout.contains("VERIFIED"),
                "seccomp {syscall}/{action} falsely verified forged node!"
            );
        }

        // Fresh repo: `lenrek init` under seccomp fails with exit 2 and NEVER commits `HEAD`.
        for (syscall, action) in [
            ("unshare", "eperm"),
            ("unshare", "kill"),
            ("landlock_create_ruleset", "eperm"),
        ] {
            let (_t2, ws2, cache2, home2) = setup_ws(cfg);
            let out = run_under_seccomp(
                &ws2,
                &cache2,
                &home2,
                &helper,
                syscall,
                action,
                &["init"],
                Some("y\n"),
            );
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert_eq!(
                out.status.code(),
                Some(2),
                "seccomp {syscall}/{action} init must exit 2, stderr={stderr:?}"
            );
            assert!(
                stderr.contains("sandbox setup failed"),
                "seccomp {syscall}/{action} init stderr={stderr:?}"
            );
            assert!(
                !ws2.join(".lenrek/HEAD").exists(),
                "seccomp {syscall}/{action} init must never commit HEAD"
            );
        }
    }

    // 2. Normal probe sees `/proc/self/fd/0 -> /dev/null` and NO status pipe FD in `/proc/self/fd/`
    //    (proves status pipe is O_CLOEXEC and dropped before exec, cannot be spoofed).
    {
        // Passing probe verifies fd 0 is `/dev/null` directly.
        let fd0_cfg = r#"
[law]
collapse = "ask"

[[invariant]]
name = "fd0_is_dev_null"
cmd = ["sh", "-c", "readlink /proc/self/fd/0 > fd0.txt && grep -qx '/dev/null' fd0.txt"]
weight = 10
"#;
        let (_tmp, ws, cache, home) = setup_ws(fd0_cfg);
        let st = run_lenrek(&ws, &cache, &home, &["status", "--trust-law"], None);
        assert_eq!(
            st.status.code(),
            Some(0),
            "probe fd0 check failed: stdout={} stderr={}",
            String::from_utf8_lossy(&st.stdout),
            String::from_utf8_lossy(&st.stderr)
        );
        assert!(String::from_utf8_lossy(&st.stdout).contains("EQUILIBRIUM (E=0)"));

        // Inspect full `/proc/self/fd` of PID 1 (via `exec ls -la /proc/self/fd /no_such_fd_sentinel`
        // so `ls` runs as PID 1 and fails, flushing the exact fd table into `.probe.log`).
        let fd_dump_cfg = r#"
[law]
collapse = "ask"

[[invariant]]
name = "fd_dump"
cmd = ["sh", "-c", "exec ls -la /proc/self/fd /no_such_fd_sentinel"]
weight = 10
"#;
        let (_tmp2, ws2, cache2, home2) = setup_ws(fd_dump_cfg);
        // Launch `lenrek` with `close_fds=True` so inherited non-CLOEXEC FDs >= 3 from parent
        // test harnesses (IDE/Electron/CI) do not pollute `/proc/self/fd` or overflow `MAX_TAIL_BYTES`.
        let dump = Command::new("python3")
            .arg("-c")
            .arg(
                "import subprocess,sys; raise SystemExit(subprocess.run(sys.argv[1:], close_fds=True).returncode)",
            )
            .arg(bin())
            .args(["status", "--trust-law"])
            .current_dir(&ws2)
            .env("XDG_RUNTIME_DIR", &cache2)
            .env("XDG_CACHE_HOME", &cache2)
            .env("HOME", &home2)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .output()
            .expect("run lenrek fd_dump with close_fds=True");
        assert_eq!(dump.status.code(), Some(1));
        let dump_err = String::from_utf8_lossy(&dump.stderr);
        assert!(
            dump_err.contains(" 0 -> /dev/null"),
            "expected fd 0 -> /dev/null in probe fd table:\n{dump_err}"
        );
        assert!(
            !dump_err.contains("pipe:"),
            "status pipe leaked into probe /proc/self/fd:\n{dump_err}"
        );
        let fd_lines: Vec<&str> = dump_err.lines().filter(|l| l.contains(" -> ")).collect();
        assert!(
            fd_lines.iter().any(|l| l.contains(" 0 -> /dev/null")),
            "missing fd 0 -> /dev/null in /proc/self/fd listing:\n{dump_err}"
        );
        assert!(
            fd_lines
                .iter()
                .any(|l| l.contains(" 1 -> ") && l.contains(".probe.log")),
            "missing fd 1 -> .probe.log in /proc/self/fd listing:\n{dump_err}"
        );
        assert!(
            fd_lines
                .iter()
                .any(|l| l.contains(" 2 -> ") && l.contains(".probe.log")),
            "missing fd 2 -> .probe.log in /proc/self/fd listing:\n{dump_err}"
        );
        assert!(
            !fd_lines.iter().any(|l| l.contains("pipe:")),
            "status pipe leaked into probe /proc/self/fd:\n{dump_err}"
        );
    }

    // 3. Nonexistent probe binary stays a failed probe (`passed=false`, exit 1 on status,
    //    NOT `sandbox setup failed` exit 2!), and replays cleanly as `VERIFIED`.
    {
        let missing_cfg = r#"
[law]
collapse = "ask"

[[invariant]]
name = "missing_bin"
cmd = ["/no_such_lenrek_probe_bin"]
weight = 10
"#;
        let (_tmp, ws, cache, home) = setup_ws(missing_cfg);
        let st = run_lenrek(&ws, &cache, &home, &["status", "--trust-law"], None);
        assert_eq!(
            st.status.code(),
            Some(1),
            "missing probe bin must exit 1 (failed probe), stderr={}",
            String::from_utf8_lossy(&st.stderr)
        );
        let st_err = String::from_utf8_lossy(&st.stderr);
        assert!(
            !st_err.contains("sandbox setup failed"),
            "missing probe bin must not be misclassified as sandbox setup error: {st_err}"
        );
        assert!(st_err.contains("REJECTED: energy E=10"), "{st_err}");

        let init = run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"));
        assert_eq!(init.status.code(), Some(0));
        let rep = run_lenrek(
            &ws,
            &cache,
            &home,
            &["verify", "--replay", "--trust-law"],
            None,
        );
        assert_eq!(
            rep.status.code(),
            Some(0),
            "replay of missing probe bin failed: {}",
            String::from_utf8_lossy(&rep.stderr)
        );
    }

    // 4. Actor piped stdin (`echo hi | lenrek run --trust-law -- ...`) still works untouched.
    {
        let actor_cfg = r#"
[law]
collapse = "auto"

[[invariant]]
name = "has_output"
cmd = ["test", "-f", "from_stdin.txt"]
weight = 10
"#;
        let (_tmp, ws, cache, home) = setup_ws(actor_cfg);
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        let r_run = run_lenrek(
            &ws,
            &cache,
            &home,
            &[
                "run",
                "--trust-law",
                "--collapse",
                "auto",
                "--",
                "sh",
                "-c",
                "cat > from_stdin.txt",
            ],
            Some("hello_from_actor_stdin\n"),
        );
        assert_eq!(
            r_run.status.code(),
            Some(0),
            "actor piped stdin failed: {}",
            String::from_utf8_lossy(&r_run.stderr)
        );
        assert_eq!(
            fs::read_to_string(ws.join("from_stdin.txt")).unwrap(),
            "hello_from_actor_stdin\n"
        );
    }
}

#[test]
fn p3_m7_toml_1_0_strict_parity_on_python_3_15() {
    let valid_base = r#"
[law]
collapse = "ask"

[[invariant]]
name = "ok"
cmd = ["true"]
weight = 10
"#;

    // 1. All TOML 1.1 constructs MUST be rejected by BOTH Rust `lenrek` (exit 2) AND `verify.py` (exit 1).
    let toml_1_1_cases: &[(&str, &str)] = &[
        (
            "inline_table_trailing_comma",
            "law = { timeout_secs = 10, }\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n",
        ),
        (
            "inline_table_multiline",
            "law = {\ntimeout_secs = 10\n}\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n",
        ),
        (
            "inline_table_comment",
            "law = { timeout_secs = 10 # comment\n}\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n",
        ),
        (
            "basic_str_hex_escape",
            "[law]\n[[invariant]]\nname = \"\\x21\"\ncmd = [\"true\"]\nweight = 1\n",
        ),
        (
            "basic_str_esc_escape",
            "[law]\n[[invariant]]\nname = \"\\e\"\ncmd = [\"true\"]\nweight = 1\n",
        ),
        (
            "nested_inline_table_trailing_comma",
            "law = { a = { b = 1, } }\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n",
        ),
        (
            "multiline_basic_str_esc",
            "[law]\n[[invariant]]\nname = \"\"\"\\e\"\"\"\ncmd = [\"true\"]\nweight = 1\n",
        ),
        (
            "multiline_basic_str_hex",
            "[law]\n[[invariant]]\nname = \"\"\"\\x21\"\"\"\ncmd = [\"true\"]\nweight = 1\n",
        ),
    ];

    let (_tmp, ws, cache, home) = setup_ws(valid_base);
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    for (label, bad_toml) in toml_1_1_cases {
        fs::write(ws.join("lenrek.toml"), bad_toml).unwrap();
        let rust_st = run_lenrek(&ws, &cache, &home, &["status", "--trust-law"], None);
        assert_eq!(
            rust_st.status.code(),
            Some(2),
            "{label}: Rust must reject TOML 1.1, stderr={}",
            String::from_utf8_lossy(&rust_st.stderr)
        );
        let py_v = run_verify_py(&ws);
        let py_err = String::from_utf8_lossy(&py_v.stderr);
        assert_eq!(
            py_v.status.code(),
            Some(1),
            "{label}: verify.py must reject TOML 1.1, stderr={py_err}"
        );
        assert!(
            py_err.contains("TAMPERED:") && py_err.contains("TOML 1.1"),
            "{label}: verify.py expected TOML 1.1 rejection, got: {py_err}"
        );
        assert!(!py_err.contains("Traceback"), "{label}: {py_err}");
    }

    // 2. Valid TOML 1.0 edge cases MUST be accepted by BOTH Rust `lenrek` AND `verify.py`.
    let toml_1_0_valid_cases: &[(&str, &str)] = &[
        (
            "inline_table_with_array_trailing_comma",
            "law = { ignore_names = [\"a\", \"b\",] }\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n",
        ),
        (
            "escaped_backslashes_before_e_and_x",
            "[law]\n[[invariant]]\nname = \"\\\\e_\\\\x21\"\ncmd = [\"true\"]\nweight = 1\n",
        ),
        (
            "single_literal_string_hex_and_esc",
            "[law]\n[[invariant]]\nname = '\\x21\\e'\ncmd = [\"true\"]\nweight = 1\n",
        ),
        (
            "multiline_literal_string_esc",
            "[law]\n[[invariant]]\nname = '''\\e\\x21'''\ncmd = [\"true\"]\nweight = 1\n",
        ),
        (
            "comment_and_string_containing_inline_table",
            "# { a = 1, }\n[law]\n[[invariant]]\nname = \"{ a = 1, }\"\ncmd = [\"true\"]\nweight = 1\n",
        ),
        (
            "inline_table_with_multiline_basic_str_and_array_nl",
            "law = { collapse = \"\"\"\nask\"\"\", ignore_names = [\n\"a\", # comment in array\n] }\n[[invariant]]\nname = \"\"\"\"quoted\"\"\"\"\ncmd = [\"true\"]\nweight = 1\n",
        ),
    ];

    for (label, good_toml) in toml_1_0_valid_cases {
        let (_t, ws_ok, cache_ok, home_ok) = setup_ws(good_toml);
        let init = run_lenrek(&ws_ok, &cache_ok, &home_ok, &["init"], Some("y\n"));
        assert_eq!(
            init.status.code(),
            Some(0),
            "{label}: Rust init failed on valid TOML 1.0: {}",
            String::from_utf8_lossy(&init.stderr)
        );
        let vr = run_lenrek(&ws_ok, &cache_ok, &home_ok, &["verify"], None);
        assert_eq!(
            vr.status.code(),
            Some(0),
            "{label}: Rust verify failed: {}",
            String::from_utf8_lossy(&vr.stderr)
        );
        let vp = run_verify_py(&ws_ok);
        assert_eq!(
            vp.status.code(),
            Some(0),
            "{label}: verify.py failed on valid TOML 1.0: {}",
            String::from_utf8_lossy(&vp.stderr)
        );
    }
}

#[test]
fn p3_m8_a23_run_recovers_wal_despite_live_collapse_never() {
    let committed_cfg = r#"
[law]
collapse = "auto"

[[invariant]]
name = "ok"
cmd = ["test", "-f", "ok.flag"]
weight = 10
"#;
    let torn_live_cfg = r#"
[law]
collapse = "never"

[[invariant]]
name = "ok"
cmd = ["test", "-f", "ok.flag"]
weight = 10
"#;
    let (_tmp, ws, cache, home) = setup_ws(committed_cfg);
    fs::write(ws.join("a.txt"), "v1\n").unwrap();
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );

    // Simulate a torn LawStep/commit that left `.lenrek/WAL` on disk and live `lenrek.toml`
    // containing `collapse = "never"` (plus a torn `a.txt`), while `HEAD` still points to Genesis.
    let cfg_sha = hash_blob(committed_cfg.as_bytes());
    let torn_cfg_sha = hash_blob(torn_live_cfg.as_bytes());
    let a_v1_sha = hash_blob(b"v1\n");
    let a_torn_sha = hash_blob(b"torn\n");
    fs::write(
        ws.join(".lenrek/objects").join(&torn_cfg_sha),
        torn_live_cfg,
    )
    .unwrap();
    fs::write(ws.join(".lenrek/objects").join(&a_torn_sha), b"torn\n").unwrap();
    fs::write(ws.join("lenrek.toml"), torn_live_cfg).unwrap();
    fs::write(ws.join("a.txt"), "torn\n").unwrap();

    let wal = WalEntry {
        target_head: Some("0".repeat(64)),
        delta: vec![
            DeltaEntry {
                path: "a.txt".into(),
                old: Some(Entry::File {
                    sha256: a_v1_sha,
                    exec: false,
                }),
                new: Some(Entry::File {
                    sha256: a_torn_sha,
                    exec: false,
                }),
            },
            DeltaEntry {
                path: "lenrek.toml".into(),
                old: Some(Entry::File {
                    sha256: cfg_sha,
                    exec: false,
                }),
                new: Some(Entry::File {
                    sha256: torn_cfg_sha,
                    exec: false,
                }),
            },
        ],
    };
    fs::write(
        ws.join(".lenrek/WAL"),
        serde_json::to_vec_pretty(&wal).unwrap(),
    )
    .unwrap();

    // Explicit `--collapse never` STILL refuses unresolved WAL without mutating WAL or live disk.
    let r_dry = run_lenrek(
        &ws,
        &cache,
        &home,
        &[
            "run",
            "--trust-law",
            "--collapse",
            "never",
            "--",
            "touch",
            "ok.flag",
        ],
        None,
    );
    assert_eq!(r_dry.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&r_dry.stderr).contains("unresolved .lenrek/WAL"));
    assert!(ws.join(".lenrek/WAL").exists());
    assert_eq!(fs::read_to_string(ws.join("a.txt")).unwrap(), "torn\n");

    // Without `--collapse never`, `lenrek run` ignores unverified live `collapse = "never"`,
    // recovers WAL (rolling back `a.txt` and `lenrek.toml`), and commits the WorldStep cleanly!
    let r_run = run_lenrek(
        &ws,
        &cache,
        &home,
        &["run", "--trust-law", "--", "touch", "ok.flag"],
        None,
    );
    assert_eq!(
        r_run.status.code(),
        Some(0),
        "run failed to recover WAL when live lenrek.toml had collapse=never: {}",
        String::from_utf8_lossy(&r_run.stderr)
    );
    assert!(!ws.join(".lenrek/WAL").exists());
    assert_eq!(fs::read_to_string(ws.join("a.txt")).unwrap(), "v1\n");
    assert_eq!(
        fs::read_to_string(ws.join("lenrek.toml")).unwrap(),
        committed_cfg
    );
    assert!(ws.join("ok.flag").exists());
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["verify"], None)
            .status
            .code(),
        Some(0)
    );
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));
}

#[test]
fn p3_m9_empty_and_whitespace_head_tampered_and_blocks_init() {
    let cfg = r#"
[law]
collapse = "ask"

[[invariant]]
name = "ok"
cmd = ["true"]
weight = 10
"#;
    let (_tmp, ws, cache, home) = setup_ws(cfg);
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    let head_p = ws.join(".lenrek/HEAD");
    let orig_head = fs::read_to_string(&head_p).unwrap();

    for (label, content) in [("empty", ""), ("whitespace", "   \n\t  \n")] {
        fs::write(&head_p, content).unwrap();

        let vr = run_lenrek(&ws, &cache, &home, &["verify"], None);
        assert_eq!(vr.status.code(), Some(1), "{label}: rust verify exit");
        assert!(
            String::from_utf8_lossy(&vr.stderr).contains("TAMPERED: corrupt HEAD"),
            "{label}: rust verify stderr: {}",
            String::from_utf8_lossy(&vr.stderr)
        );

        let vp = run_verify_py(&ws);
        assert_eq!(vp.status.code(), Some(1), "{label}: verify.py exit");
        assert!(
            String::from_utf8_lossy(&vp.stderr).contains("TAMPERED: corrupt HEAD"),
            "{label}: verify.py stderr: {}",
            String::from_utf8_lossy(&vp.stderr)
        );

        let init = run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"));
        assert_eq!(init.status.code(), Some(1), "{label}: rust init exit");
        assert!(
            String::from_utf8_lossy(&init.stderr).contains("TAMPERED: corrupt HEAD"),
            "{label}: rust init stderr: {}",
            String::from_utf8_lossy(&init.stderr)
        );
        assert_eq!(
            fs::read_to_string(&head_p).unwrap(),
            content,
            "{label}: init must NOT overwrite corrupt HEAD"
        );
    }

    fs::write(&head_p, orig_head).unwrap();
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["verify"], None)
            .status
            .code(),
        Some(0)
    );
}

#[test]
fn p3_m14_cli_rejects_fifo_symlink_dir_lock_and_tightens_0644() {
    use std::os::unix::fs::symlink;

    let cfg = r#"
[law]
collapse = "auto"

[[invariant]]
name = "ok"
cmd = ["test", "-f", "ok.flag"]
weight = 10
"#;
    let (_tmp, ws, cache, home) = setup_ws(cfg);
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    let lock_p = ws.join(".lenrek/LOCK");
    fs::remove_file(&lock_p).unwrap();

    let timeout = std::time::Duration::from_secs(5);
    let run_bounded = |args: &[&str]| -> Output {
        let child = Command::new(bin())
            .args(args)
            .current_dir(&ws)
            .env("XDG_RUNTIME_DIR", &cache)
            .env("XDG_CACHE_HOME", &cache)
            .env("HOME", &home)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn lenrek");
        wait_for_child_with_timeout(child, timeout)
    };

    // 1. FIFO `.lenrek/LOCK`: does NOT hang; writer commands that enter `lock_exclusive` directly
    //    (`amend --reprobe`, `revert`) and readers (`verify`, `verify.py`) all fail exit 1 TAMPERED.
    assert!(
        Command::new("mkfifo")
            .arg(&lock_p)
            .status()
            .expect("mkfifo")
            .success()
    );
    for (label, args) in [
        (
            "fifo amend --reprobe (lock_exclusive)",
            &["amend", "--reprobe"][..],
        ),
        ("fifo revert (lock_exclusive)", &["revert"][..]),
        ("fifo verify (lock_shared_existing)", &["verify"][..]),
    ] {
        let out = run_bounded(args);
        assert_eq!(out.status.code(), Some(1), "{label} exit");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("TAMPERED: non-regular lock file"),
            "{label} stderr: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    let py_fifo_child = Command::new("python3")
        .arg(verify_py())
        .arg(&ws)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn verify.py");
    let p_fifo_ver = wait_for_child_with_timeout(py_fifo_child, timeout);
    assert_eq!(p_fifo_ver.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&p_fifo_ver.stderr).contains("TAMPERED:"));
    fs::remove_file(&lock_p).unwrap();

    // 2. Symlink `.lenrek/LOCK`: writer `lock_exclusive` (`amend --reprobe`, `revert`) and reader
    //    `lock_shared_existing` (`verify`) fail exit 1 TAMPERED.
    symlink("HEAD", &lock_p).unwrap();
    for (label, args) in [
        (
            "symlink amend --reprobe (lock_exclusive)",
            &["amend", "--reprobe"][..],
        ),
        ("symlink revert (lock_exclusive)", &["revert"][..]),
        ("symlink verify (lock_shared_existing)", &["verify"][..]),
    ] {
        let out = run_bounded(args);
        assert_eq!(out.status.code(), Some(1), "{label} exit");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("TAMPERED: symlinked lock file"),
            "{label} stderr: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    fs::remove_file(&lock_p).unwrap();

    // 3. Directory `.lenrek/LOCK`: writer `lock_exclusive` (`amend --reprobe`, `revert`) and reader
    //    `lock_shared_existing` (`verify`) fail exit 1 TAMPERED.
    fs::create_dir(&lock_p).unwrap();
    for (label, args) in [
        (
            "dir amend --reprobe (lock_exclusive)",
            &["amend", "--reprobe"][..],
        ),
        ("dir revert (lock_exclusive)", &["revert"][..]),
        ("dir verify (lock_shared_existing)", &["verify"][..]),
    ] {
        let out = run_bounded(args);
        assert_eq!(out.status.code(), Some(1), "{label} exit");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("TAMPERED: non-regular lock file"),
            "{label} stderr: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    fs::remove_dir(&lock_p).unwrap();

    // 4. 0644 regular file `.lenrek/LOCK`: commit succeeds and tightens mode to 0600.
    fs::write(&lock_p, b"").unwrap();
    fs::set_permissions(&lock_p, fs::Permissions::from_mode(0o644)).unwrap();
    let r_ok = run_lenrek(
        &ws,
        &cache,
        &home,
        &["run", "--trust-law", "--", "touch", "ok.flag"],
        None,
    );
    assert_eq!(
        r_ok.status.code(),
        Some(0),
        "run with 0644 LOCK failed: {}",
        String::from_utf8_lossy(&r_ok.stderr)
    );
    assert_eq!(
        fs::symlink_metadata(&lock_p).unwrap().permissions().mode() & 0o777,
        0o600,
        "LOCK mode must be tightened to 0600"
    );
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["verify"], None)
            .status
            .code(),
        Some(0)
    );
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));
}

#[test]
fn p4_m17_verify_py_passes_with_and_without_fcntl() {
    let cfg = r#"
[law]
collapse = "auto"

[[invariant]]
name = "ok"
cmd = ["test", "-f", "ready.txt"]
weight = 5
"#;
    let (_tmp, ws, cache, home) = setup_ws(cfg);
    fs::write(ws.join("a.txt"), "v1\n").unwrap();

    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    assert_eq!(
        run_lenrek(
            &ws,
            &cache,
            &home,
            &["run", "--trust-law", "--", "touch", "ready.txt"],
            None,
        )
        .status
        .code(),
        Some(0)
    );

    // 1. Normal verify.py run passes.
    let v_norm = run_verify_py(&ws);
    assert_eq!(
        v_norm.status.code(),
        Some(0),
        "verify.py normal stderr: {}",
        String::from_utf8_lossy(&v_norm.stderr)
    );
    assert!(
        String::from_utf8_lossy(&v_norm.stdout).starts_with("VERIFIED 2 nodes "),
        "stdout: {}",
        String::from_utf8_lossy(&v_norm.stdout)
    );

    // 2. Imported and executed with `sys.modules["fcntl"] = None` degrades cleanly and passes.
    let repo_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let py_no_fcntl = Command::new("python3")
        .arg("-B")
        .arg("-c")
        .arg(
            r#"
import pathlib, sys
sys.modules["fcntl"] = None
sys.path.insert(0, sys.argv[1])
import verify
assert verify.fcntl is None, f"expected fcntl=None, got {verify.fcntl!r}"
verify.verify_workspace(pathlib.Path(sys.argv[2]))
"#,
        )
        .arg(&repo_dir)
        .arg(&ws)
        .output()
        .expect("run python3 without fcntl");
    assert_eq!(
        py_no_fcntl.status.code(),
        Some(0),
        "verify.py without fcntl failed: stderr={}",
        String::from_utf8_lossy(&py_no_fcntl.stderr)
    );
    assert!(
        String::from_utf8_lossy(&py_no_fcntl.stdout).starts_with("VERIFIED 2 nodes "),
        "stdout: {}",
        String::from_utf8_lossy(&py_no_fcntl.stdout)
    );
    assert!(
        py_no_fcntl.stderr.is_empty(),
        "unexpected stderr: {}",
        String::from_utf8_lossy(&py_no_fcntl.stderr)
    );
}

#[test]
fn p4_l2_worldstep_config_tamper_rejected_and_forged_node_tampered_symmetry() {
    let cfg = r#"
[law]
collapse = "auto"

[[invariant]]
name = "ok"
cmd = ["true"]
weight = 10
"#;
    let (_tmp, ws, cache, home) = setup_ws(cfg);
    fs::write(ws.join("src.txt"), "v1\n").unwrap();
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );

    // Part A: Actor tampering with lenrek.toml in `lenrek run` MUST return exit 1 (REJECTED:), never exit 2.
    for (label, script) in [
        ("rm lenrek.toml", "rm lenrek.toml"),
        (
            "symlink lenrek.toml",
            "rm lenrek.toml && ln -s src.txt lenrek.toml",
        ),
        ("dir lenrek.toml", "rm lenrek.toml && mkdir lenrek.toml"),
        ("broken TOML lenrek.toml", "echo '[[bad' > lenrek.toml"),
        ("modified lenrek.toml", "echo '# extra' >> lenrek.toml"),
    ] {
        let out = run_lenrek(
            &ws,
            &cache,
            &home,
            &["run", "--trust-law", "--", "sh", "-c", script],
            Some("y\n"),
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(
            out.status.code(),
            Some(1),
            "{label}: expected exit 1 (REJECTED), got {:?}; stderr={stderr}",
            out.status.code()
        );
        assert!(
            stderr.contains("REJECTED:"),
            "{label}: expected REJECTED: on stderr, got: {stderr}"
        );
    }
    assert_eq!(fs::read_to_string(ws.join("lenrek.toml")).unwrap(), cfg);
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["verify"], None)
            .status
            .code(),
        Some(0)
    );

    // Part B: Forged nodes (bad delta path, NUL symlink target, malformed stored config TOML)
    // MUST return Tampered (exit 1, TAMPERED:) on BOTH `lenrek verify` and `verify.py` (and `load_node`).
    let head_id = fs::read_to_string(ws.join(".lenrek/HEAD"))
        .unwrap()
        .trim()
        .to_string();
    let node_path = ws.join(format!(".lenrek/nodes/{head_id}.json"));
    let orig_node_bytes = fs::read(&node_path).unwrap();
    let orig_node: ProofNode = serde_json::from_slice(&orig_node_bytes).unwrap();
    let nodes_dir = SafeDir::open_root(&ws)
        .unwrap()
        .open_subdir(".lenrek/nodes")
        .unwrap();

    // Case 1: Bad delta path (`../escape`).
    {
        let mut forged = orig_node.clone();
        forged.delta.push(DeltaEntry {
            path: "../escape".into(),
            old: None,
            new: Some(Entry::File {
                sha256: hash_blob(b"x"),
                exec: false,
            }),
        });
        fs::set_permissions(&node_path, fs::Permissions::from_mode(0o644)).unwrap();
        fs::write(&node_path, serde_json::to_vec_pretty(&forged).unwrap()).unwrap();
        assert!(matches!(
            load_node(&nodes_dir, &head_id),
            Err(LenrekError::Tampered(_))
        ));
        let rv = run_lenrek(&ws, &cache, &home, &["verify"], None);
        let pv = run_verify_py(&ws);
        assert_eq!(rv.status.code(), Some(1), "rust verify bad-path");
        assert!(String::from_utf8_lossy(&rv.stderr).contains("TAMPERED:"));
        assert_eq!(pv.status.code(), Some(1), "verify.py bad-path");
        assert!(String::from_utf8_lossy(&pv.stderr).contains("TAMPERED:"));
    }

    // Case 2: NUL in symlink target (`a\0b`).
    {
        let mut forged = orig_node.clone();
        forged.delta.push(DeltaEntry {
            path: "bad_link".into(),
            old: None,
            new: Some(Entry::Symlink {
                target: "a\0b".into(),
            }),
        });
        fs::write(&node_path, serde_json::to_vec_pretty(&forged).unwrap()).unwrap();
        assert!(matches!(
            load_node(&nodes_dir, &head_id),
            Err(LenrekError::Tampered(_))
        ));
        let rv = run_lenrek(&ws, &cache, &home, &["verify"], None);
        let pv = run_verify_py(&ws);
        assert_eq!(rv.status.code(), Some(1), "rust verify NUL-symlink");
        assert!(String::from_utf8_lossy(&rv.stderr).contains("TAMPERED:"));
        assert_eq!(pv.status.code(), Some(1), "verify.py NUL-symlink");
        assert!(String::from_utf8_lossy(&pv.stderr).contains("TAMPERED:"));
    }

    // Restore original node and confirm valid again.
    fs::write(&node_path, &orig_node_bytes).unwrap();
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["verify"], None)
            .status
            .code(),
        Some(0)
    );

    // Case 3: Sealed Genesis node whose CAS `lenrek.toml` blob is malformed TOML (`[[bad`) ->
    // BOTH `lenrek verify` and `verify.py` exit 1 with `TAMPERED:` (never exit 2!).
    {
        let bad_cfg = b"[[bad\n";
        let bad_cfg_sha = hash_blob(bad_cfg);
        fs::write(ws.join(".lenrek/objects").join(&bad_cfg_sha), bad_cfg).unwrap();
        let bad_cfg_entry = Entry::File {
            sha256: bad_cfg_sha,
            exec: false,
        };
        let mut bad_p = Tree::new();
        bad_p.insert("lenrek.toml".into(), bad_cfg_entry.clone());
        let bad_node = ProofNode {
            version: SCHEMA_VERSION,
            kind: StepKind::Genesis,
            parent: None,
            message: None,
            w1: hash_world(&Tree::new()).unwrap(),
            w2: hash_world(&Tree::new()).unwrap(),
            l1: hash_law(&Tree::new()).unwrap(),
            l2: hash_law(&bad_p).unwrap(),
            before: None,
            after: Metrics {
                energy: 0,
                passed: vec![],
            },
            confirmation: Confirmation::LawAmend,
            delta: vec![DeltaEntry {
                path: "lenrek.toml".into(),
                old: None,
                new: Some(bad_cfg_entry),
            }],
            node_hash: String::new(),
        }
        .seal()
        .unwrap();
        let bad_id = bad_node.node_hash.clone();
        fs::write(
            ws.join(format!(".lenrek/nodes/{bad_id}.json")),
            serde_json::to_vec_pretty(&bad_node).unwrap(),
        )
        .unwrap();
        fs::write(ws.join(".lenrek/HEAD"), format!("{bad_id}\n")).unwrap();

        let rv = run_lenrek(&ws, &cache, &home, &["verify"], None);
        let pv = run_verify_py(&ws);
        assert_eq!(
            rv.status.code(),
            Some(1),
            "rust verify malformed stored TOML: stderr={}",
            String::from_utf8_lossy(&rv.stderr)
        );
        assert!(String::from_utf8_lossy(&rv.stderr).contains("TAMPERED:"));
        assert_eq!(
            pv.status.code(),
            Some(1),
            "verify.py malformed stored TOML: stderr={}",
            String::from_utf8_lossy(&pv.stderr)
        );
        assert!(String::from_utf8_lossy(&pv.stderr).contains("TAMPERED:"));
    }
}

#[test]
fn p4_l3_cross_device_tmpfs_store_artifacts_rejected_by_both_verifiers() {
    if std::env::var_os("LENREK_TEST_L3_XDEV_NS").is_none() {
        let exe = std::env::current_exe().unwrap();
        let out = Command::new("unshare")
            .args([
                "-Urm",
                "--",
                exe.to_str().unwrap(),
                "--exact",
                "p4_l3_cross_device_tmpfs_store_artifacts_rejected_by_both_verifiers",
                "--nocapture",
                "--test-threads=1",
            ])
            .env("LENREK_TEST_L3_XDEV_NS", "1")
            .output()
            .expect("unshare -Urm failed");
        assert!(
            out.status.success(),
            "xdev mountns subtest failed (rc={:?}):\nstdout:\n{}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        return;
    }

    struct UmountGuard(PathBuf);
    impl Drop for UmountGuard {
        fn drop(&mut self) {
            let _ = Command::new("umount").arg(&self.0).status();
        }
    }

    let cfg = r#"
[law]
collapse = "ask"

[[invariant]]
name = "ok"
cmd = ["true"]
weight = 1
"#;
    let (tmp, ws, cache, home) = setup_ws(cfg);
    fs::write(ws.join("a.txt"), "payload\n").unwrap();

    // Initialize store via library calls (no nested userns needed inside unshare -Urm).
    let (ws_safe, u0, law0) = scan_workspace(&ws).unwrap();
    let auth = authorize_law_amend(&law0, true).unwrap();
    let genesis = admit_genesis(
        &u0,
        &auth,
        Metrics {
            energy: 0,
            passed: vec!["ok".into()],
        },
        Some("genesis".into()),
    )
    .unwrap();
    let head_id = genesis.node.node_hash.clone();
    commit_admitted(&ws, &ws_safe, &genesis, None).unwrap();

    // Baseline check: both verifiers exit 0.
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["verify"], None)
            .status
            .code(),
        Some(0)
    );
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));

    let ws_dev = fs::symlink_metadata(&ws).unwrap().dev();
    let xdev = tmp.path().join("xdev_tmpfs");
    fs::create_dir(&xdev).unwrap();
    assert!(
        Command::new("mount")
            .args(["-t", "tmpfs", "tmpfs"])
            .arg(&xdev)
            .status()
            .expect("mount tmpfs")
            .success(),
        "mount -t tmpfs failed"
    );
    let _xdev_guard = UmountGuard(xdev.clone());
    let xdev_dev = fs::symlink_metadata(&xdev).unwrap().dev();
    assert_ne!(ws_dev, xdev_dev, "tmpfs must have a distinct st_dev");

    let blob_sha = hash_blob(b"payload\n");
    let cases = [
        (".lenrek/HEAD", ws.join(".lenrek/HEAD"), xdev.join("HEAD")),
        (
            ".lenrek/nodes/<h>.json",
            ws.join(format!(".lenrek/nodes/{head_id}.json")),
            xdev.join("node.json"),
        ),
        (
            ".lenrek/objects/<sha>",
            ws.join(format!(".lenrek/objects/{blob_sha}")),
            xdev.join("blob"),
        ),
    ];

    for (label, target, staging) in cases {
        fs::copy(&target, &staging).unwrap();
        assert!(
            Command::new("mount")
                .args(["--bind"])
                .arg(&staging)
                .arg(&target)
                .status()
                .expect("mount --bind file")
                .success(),
            "mount --bind failed for {label}"
        );
        let _file_guard = UmountGuard(target.clone());
        assert_eq!(
            fs::symlink_metadata(&target).unwrap().dev(),
            xdev_dev,
            "{label} must reside on cross-device tmpfs"
        );

        let rv = run_lenrek(&ws, &cache, &home, &["verify"], None);
        let r_err = String::from_utf8_lossy(&rv.stderr);
        assert_eq!(
            rv.status.code(),
            Some(1),
            "{label}: lenrek verify expected exit 1, got {:?}; stderr={r_err}",
            rv.status.code()
        );
        assert!(
            r_err.contains("TAMPERED:"),
            "{label}: lenrek verify stderr missing TAMPERED:: {r_err}"
        );

        let pv = run_verify_py(&ws);
        let p_err = String::from_utf8_lossy(&pv.stderr);
        assert_eq!(
            pv.status.code(),
            Some(1),
            "{label}: verify.py expected exit 1, got {:?}; stderr={p_err}",
            pv.status.code()
        );
        assert!(
            p_err.contains("TAMPERED:"),
            "{label}: verify.py stderr missing TAMPERED:: {p_err}"
        );

        drop(_file_guard);
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["verify"], None)
                .status
                .code(),
            Some(0),
            "{label}: lenrek verify should pass after umount"
        );
        assert_eq!(
            run_verify_py(&ws).status.code(),
            Some(0),
            "{label}: verify.py should pass after umount"
        );
    }

    // Bonus: cross-device directory mount on `.lenrek/nodes/` also returns exit 1 TAMPERED on both.
    let nodes_dir = ws.join(".lenrek/nodes");
    let saved_node = fs::read(nodes_dir.join(format!("{head_id}.json"))).unwrap();
    assert!(
        Command::new("mount")
            .args(["-t", "tmpfs", "tmpfs"])
            .arg(&nodes_dir)
            .status()
            .expect("mount tmpfs on nodes/")
            .success()
    );
    let _nodes_guard = UmountGuard(nodes_dir.clone());
    fs::write(nodes_dir.join(format!("{head_id}.json")), &saved_node).unwrap();
    assert_ne!(fs::symlink_metadata(&nodes_dir).unwrap().dev(), ws_dev);

    let rv_dir = run_lenrek(&ws, &cache, &home, &["verify"], None);
    let pv_dir = run_verify_py(&ws);
    assert_eq!(rv_dir.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&rv_dir.stderr).contains("TAMPERED:"));
    assert_eq!(pv_dir.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&pv_dir.stderr).contains("TAMPERED:"));

    drop(_nodes_guard);
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["verify"], None)
            .status
            .code(),
        Some(0)
    );
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));
}

#[test]
fn p4_l4_verify_py_rust_blank_and_fd_pinned_store_and_blob_checks() {
    use std::os::unix::fs::symlink;

    let repo_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));

    // Part A: RUST_BLANK (U+001C..=U+001F) rejected in lockstep by Rust & verify.py across all 5 fields.
    for cp in ["\\u001c", "\\u001d", "\\u001e", "\\u001f"] {
        let cases = [
            (
                "read_allow",
                format!(
                    "[law]\nread_allow = [\"{cp}\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n"
                ),
            ),
            (
                "rw_allow",
                format!(
                    "[law]\nrw_allow = [\"{cp}\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n"
                ),
            ),
            (
                "env_allow",
                format!(
                    "[law]\nenv_allow = [\"{cp}\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n"
                ),
            ),
            (
                "invariant.name",
                format!("[[invariant]]\nname = \"{cp}\"\ncmd = [\"true\"]\nweight = 1\n"),
            ),
            (
                "cmd[0]",
                format!("[[invariant]]\nname = \"ok\"\ncmd = [\"{cp}\"]\nweight = 1\n"),
            ),
        ];
        for (field, toml_src) in cases {
            assert!(
                matches!(
                    lenrek::store::parse_law_toml(&toml_src),
                    Err(LenrekError::Invalid(_))
                ),
                "Rust should reject {cp} in {field}"
            );
            let py = Command::new("python3")
                .arg("-B")
                .arg("-c")
                .arg(
                    r#"
import sys
sys.path.insert(0, sys.argv[1])
import verify
verify.validate_law(verify.load_toml_strict(sys.argv[2].encode("utf-8")))
"#,
                )
                .arg(&repo_dir)
                .arg(&toml_src)
                .output()
                .expect("run verify.py validate_law");
            let stderr = String::from_utf8_lossy(&py.stderr);
            assert_eq!(
                py.status.code(),
                Some(1),
                "verify.py should reject {cp} in {field}: stderr={stderr}"
            );
            assert!(
                stderr.contains("TAMPERED:") && !stderr.contains("Traceback"),
                "verify.py {cp} in {field}: unexpected stderr={stderr}"
            );
        }
    }

    // Part B: FD-pinned check_store_dir and check_blob on dangling symlink, live symlink, FIFO, and wrong type.
    let cfg = r#"
[law]
collapse = "ask"

[[invariant]]
name = "ok"
cmd = ["true"]
weight = 1
"#;
    let (tmp, ws, cache, home) = setup_ws(cfg);
    fs::write(ws.join("a.txt"), "blob-bytes\n").unwrap();
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
            .status
            .code(),
        Some(0)
    );
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));

    let timeout = std::time::Duration::from_secs(5);
    let run_verify_py_bounded = || -> Output {
        let child = Command::new("python3")
            .arg(verify_py())
            .arg(&ws)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn verify.py");
        wait_for_child_with_timeout(child, timeout)
    };
    let assert_py_tampered_clean = |label: &str| {
        let out = run_verify_py_bounded();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(
            out.status.code(),
            Some(1),
            "{label}: expected exit 1, got {:?}; stderr={stderr}",
            out.status.code()
        );
        assert!(
            stderr.contains("TAMPERED:") && !stderr.contains("Traceback"),
            "{label}: expected clean TAMPERED: without Traceback; stderr={stderr}"
        );
    };

    // B1: Blob checks (dangling symlink, live symlink to valid bytes, FIFO, directory).
    let blob_sha = hash_blob(b"blob-bytes\n");
    let blob_p = ws.join(".lenrek/objects").join(&blob_sha);
    let saved_blob = fs::read(&blob_p).unwrap();
    let real_copy = tmp.path().join("valid_blob_copy");
    fs::write(&real_copy, &saved_blob).unwrap();

    fs::remove_file(&blob_p).unwrap();
    symlink("/nonexistent/blob_target", &blob_p).unwrap();
    assert_py_tampered_clean("blob dangling symlink");
    fs::remove_file(&blob_p).unwrap();

    symlink(&real_copy, &blob_p).unwrap();
    assert_py_tampered_clean("blob live symlink");
    fs::remove_file(&blob_p).unwrap();

    assert!(
        Command::new("mkfifo")
            .arg(&blob_p)
            .status()
            .expect("mkfifo blob")
            .success()
    );
    assert_py_tampered_clean("blob FIFO");
    fs::remove_file(&blob_p).unwrap();

    fs::create_dir(&blob_p).unwrap();
    assert_py_tampered_clean("blob dir");
    fs::remove_dir(&blob_p).unwrap();

    // Restore valid blob and confirm clean pass.
    fs::write(&blob_p, &saved_blob).unwrap();
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));

    // B2: Store dir checks (.lenrek/objects): dangling symlink, live symlink, FIFO, regular file.
    let objs_p = ws.join(".lenrek/objects");
    let objs_backup = tmp.path().join("objects_backup");
    fs::rename(&objs_p, &objs_backup).unwrap();

    symlink("/nonexistent/objs_dir", &objs_p).unwrap();
    assert_py_tampered_clean("store dir dangling symlink");
    fs::remove_file(&objs_p).unwrap();

    symlink(&objs_backup, &objs_p).unwrap();
    assert_py_tampered_clean("store dir live symlink");
    fs::remove_file(&objs_p).unwrap();

    assert!(
        Command::new("mkfifo")
            .arg(&objs_p)
            .status()
            .expect("mkfifo store dir")
            .success()
    );
    assert_py_tampered_clean("store dir FIFO");
    fs::remove_file(&objs_p).unwrap();

    fs::write(&objs_p, b"not-a-dir").unwrap();
    assert_py_tampered_clean("store dir regular file");
    fs::remove_file(&objs_p).unwrap();

    fs::rename(&objs_backup, &objs_p).unwrap();
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));
}

#[test]
fn p4_l6_revert_non_creating_reader_lock_sh_and_genesis_wal_refusal() {
    let cfg = r#"
[law]
collapse = "auto"

[[invariant]]
name = "ok"
cmd = ["test", "-f", "done.txt"]
weight = 5
"#;

    // 1. `lenrek revert` (and `--collapse never`) in uninitialized dir fails WITHOUT creating `.lenrek/`.
    {
        let (_tmp, ws, cache, home) = setup_ws(cfg);
        for args in [&["revert"][..], &["revert", "--collapse", "never"][..]] {
            let out = run_lenrek(&ws, &cache, &home, args, Some("y\n"));
            assert_eq!(
                out.status.code(),
                Some(2),
                "{args:?} expected exit 2, stderr={}",
                String::from_utf8_lossy(&out.stderr)
            );
            assert!(
                !ws.join(".lenrek").exists(),
                "{args:?} must NEVER create .lenrek/ in uninitialized workspace"
            );
        }
    }

    // 2. `cmd_log`, `cmd_show`, and dry-run `cmd_revert` block on active `LOCK_EX` (proved via /proc/locks)
    //    AND succeed cleanly on read-only `0555 .lenrek/`.
    {
        struct RestoreDirs(Vec<PathBuf>);
        impl Drop for RestoreDirs {
            fn drop(&mut self) {
                for p in &self.0 {
                    let _ = fs::set_permissions(p, fs::Permissions::from_mode(0o700));
                }
            }
        }

        let (_tmp, ws, cache, home) = setup_ws(cfg);
        fs::write(ws.join("a.txt"), "v1\n").unwrap();
        assert_eq!(
            run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"))
                .status
                .code(),
            Some(0)
        );
        assert_eq!(
            run_lenrek(
                &ws,
                &cache,
                &home,
                &["run", "--trust-law", "--", "touch", "done.txt"],
                None,
            )
            .status
            .code(),
            Some(0)
        );

        let store = SafeDir::open_root(&ws)
            .unwrap()
            .open_subdir(".lenrek")
            .unwrap();
        let ex_lock = lock_exclusive(&store, "LOCK").unwrap();
        let lock_ino = fs::symlink_metadata(ws.join(".lenrek/LOCK")).unwrap().ino();
        let timeout = std::time::Duration::from_secs(5);

        let spawn_reader = |args: &[&str]| {
            Command::new(bin())
                .args(args)
                .current_dir(&ws)
                .env("XDG_RUNTIME_DIR", &cache)
                .env("XDG_CACHE_HOME", &cache)
                .env("HOME", &home)
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .expect("spawn reader")
        };

        let mut c_log = spawn_reader(&["log"]);
        let mut c_show = spawn_reader(&["show"]);
        let mut c_rev = spawn_reader(&["revert", "--collapse", "never"]);

        wait_for_flock_waiter(&mut c_log, lock_ino, "READ", timeout);
        wait_for_flock_waiter(&mut c_show, lock_ino, "READ", timeout);
        wait_for_flock_waiter(&mut c_rev, lock_ino, "READ", timeout);

        // Release LOCK_EX -> all three readers unblock and exit 0.
        drop(ex_lock);
        let o_log = wait_for_child_with_timeout(c_log, timeout);
        let o_show = wait_for_child_with_timeout(c_show, timeout);
        let o_rev = wait_for_child_with_timeout(c_rev, timeout);
        assert_eq!(
            o_log.status.code(),
            Some(0),
            "log stderr: {}",
            String::from_utf8_lossy(&o_log.stderr)
        );
        assert_eq!(
            o_show.status.code(),
            Some(0),
            "show stderr: {}",
            String::from_utf8_lossy(&o_show.stderr)
        );
        assert_eq!(
            o_rev.status.code(),
            Some(0),
            "dry-run revert stderr: {}",
            String::from_utf8_lossy(&o_rev.stderr)
        );
        assert!(String::from_utf8_lossy(&o_rev.stdout).starts_with("DRY-RUN REVERT "));

        // Now freeze `.lenrek/` tree as 0555 read-only -> all three still succeed cleanly.
        let ro_dirs = vec![
            ws.join(".lenrek/objects"),
            ws.join(".lenrek/nodes"),
            ws.join(".lenrek/tmp"),
            ws.join(".lenrek"),
        ];
        let _restore = RestoreDirs(vec![
            ws.join(".lenrek"),
            ws.join(".lenrek/objects"),
            ws.join(".lenrek/nodes"),
            ws.join(".lenrek/tmp"),
        ]);
        for d in &ro_dirs {
            fs::set_permissions(d, fs::Permissions::from_mode(0o555)).unwrap();
        }
        for (label, args) in [
            ("log on 0555", &["log"][..]),
            ("show on 0555", &["show"][..]),
            (
                "dry-run revert on 0555",
                &["revert", "--collapse", "never"][..],
            ),
        ] {
            let out = run_lenrek(&ws, &cache, &home, args, None);
            assert_eq!(
                out.status.code(),
                Some(0),
                "{label} failed: stderr={}",
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }

    // 3. CLI `lenrek init` refuses pre-existing `.lenrek/WAL` without modifying live disk.
    {
        let (_tmp, ws, cache, home) = setup_ws(cfg);
        fs::write(ws.join("precious.txt"), "keep-me\n").unwrap();
        fs::create_dir_all(ws.join(".lenrek/objects")).unwrap();
        fs::create_dir_all(ws.join(".lenrek/nodes")).unwrap();
        fs::create_dir_all(ws.join(".lenrek/tmp")).unwrap();
        let evil_wal = WalEntry {
            target_head: Some("b".repeat(64)),
            delta: vec![DeltaEntry {
                path: "precious.txt".into(),
                old: None,
                new: Some(Entry::File {
                    sha256: hash_blob(b"keep-me\n"),
                    exec: false,
                }),
            }],
        };
        fs::write(
            ws.join(".lenrek/WAL"),
            serde_json::to_vec_pretty(&evil_wal).unwrap(),
        )
        .unwrap();

        let out = run_lenrek(&ws, &cache, &home, &["init"], Some("y\n"));
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(
            out.status.code(),
            Some(1),
            "init with preexisting WAL expected exit 1, stderr={stderr}"
        );
        assert!(
            stderr.contains("TAMPERED:")
                && stderr.contains("unresolved .lenrek/WAL during genesis"),
            "unexpected stderr: {stderr}"
        );
        assert_eq!(
            fs::read_to_string(ws.join("precious.txt")).unwrap(),
            "keep-me\n",
            "live disk must not be rolled back or modified during refused Genesis"
        );
        assert!(ws.join(".lenrek/WAL").exists());
        assert!(!ws.join(".lenrek/HEAD").exists());
    }
}
