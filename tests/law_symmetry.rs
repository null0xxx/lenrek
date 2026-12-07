#![forbid(unsafe_code)]

use lenrek::kernel::{EntryState, ProofNode, scan_manifest, store_root, world_hash};
use lenrek::shell::commit::{JournalEntry, JournalKind, recover_journal_if_present};
use std::fs;
use std::io::Write;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use tempfile::TempDir;

fn bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_lenrek"))
}

fn verify_py_path() -> PathBuf {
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
        .arg(verify_py_path())
        .arg(ws)
        .output()
        .expect("run python3 verify.py")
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
fn law1_world_separation_protect_exclude_and_git_sovereignty() {
    let cfg = r#"
[law]
offline = false
sandbox = false
collapse = "auto"
protect = ["tests/"]
exclude = ["ignored_build"]

[[invariant]]
name = "ok"
run = "true"
weight = 10
"#;
    let (_tmp, ws, cache, home) = setup_ws(cfg);
    fs::create_dir_all(ws.join("tests")).unwrap();
    fs::write(ws.join("tests/spec.txt"), "v1\n").unwrap();
    fs::write(ws.join("main.txt"), "hello\n").unwrap();
    fs::write(ws.join(".gitignore"), "ignored_build/\n").unwrap();
    fs::create_dir_all(ws.join("ignored_build")).unwrap();
    fs::write(ws.join("ignored_build/big.bin"), vec![7u8; 4096]).unwrap();
    fs::create_dir_all(ws.join(".git")).unwrap();
    fs::write(ws.join(".git/config"), "SECRET_GIT_TOKEN=xyz\n").unwrap();

    // h(W) changes on mode and symlink, ignores .git
    let m1 = scan_manifest(&ws).unwrap();
    assert!(!m1.keys().any(|k| k == ".git" || k.starts_with(".git/")));
    assert!(!m1.keys().any(|k| k.starts_with("ignored_build")));
    let w1 = world_hash(&m1);
    fs::write(ws.join(".git/HEAD"), "ref: refs/heads/main\n").unwrap();
    assert_eq!(w1, world_hash(&scan_manifest(&ws).unwrap()));

    // Genesis commit on main.txt (0 -> 0 requires ask + y)
    let r1 = run_lenrek(
        &ws,
        &cache,
        &home,
        &[
            "run",
            "-m",
            "add note",
            "--collapse",
            "ask",
            "--",
            "sh",
            "-c",
            "echo ok > note.txt",
        ],
        Some("y\n"),
    );
    assert_eq!(
        r1.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&r1.stderr)
    );

    // Verify .git is NOT leaked into shadow workdir
    let r_git = run_lenrek(
        &ws,
        &cache,
        &home,
        &[
            "run",
            "--collapse",
            "ask",
            "--",
            "sh",
            "-c",
            "test ! -e .git && test ! -e ignored_build && echo clean > note.txt",
        ],
        Some("n\n"),
    );
    assert_eq!(r_git.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&r_git.stderr).contains("declined"));

    // Protected path tests/ without --amend-law must fail (exit 1) and leave tests/ unchanged
    let r_prot_fail = run_lenrek(
        &ws,
        &cache,
        &home,
        &[
            "run",
            "--collapse",
            "ask",
            "--",
            "sh",
            "-c",
            "echo tampered > tests/spec.txt",
        ],
        Some("y\n"),
    );
    assert_eq!(r_prot_fail.status.code(), Some(1));
    assert_eq!(
        fs::read_to_string(ws.join("tests/spec.txt")).unwrap(),
        "v1\n"
    );

    // Protected path with --amend-law + --collapse auto must fail
    let r_auto_fail = run_lenrek(
        &ws,
        &cache,
        &home,
        &[
            "run",
            "--amend-law",
            "--collapse",
            "auto",
            "--",
            "sh",
            "-c",
            "echo v2 > tests/spec.txt",
        ],
        None,
    );
    assert_eq!(r_auto_fail.status.code(), Some(1));

    // Protected path with --amend-law + ask + y succeeds
    let r_prot_ok = run_lenrek(
        &ws,
        &cache,
        &home,
        &[
            "run",
            "-m",
            "amend test",
            "--amend-law",
            "--collapse",
            "ask",
            "--",
            "sh",
            "-c",
            "echo v2 > tests/spec.txt",
        ],
        Some("y\n"),
    );
    assert_eq!(r_prot_ok.status.code(), Some(0));
    assert_eq!(
        fs::read_to_string(ws.join("tests/spec.txt")).unwrap(),
        "v2\n"
    );

    // Amending lenrek.toml declines pre-execution probe if answered N
    let r_cfg_n = run_lenrek(
        &ws,
        &cache,
        &home,
        &[
            "run",
            "--amend-law",
            "--collapse",
            "ask",
            "--",
            "sh",
            "-c",
            "printf '%s\n' '# comment' >> lenrek.toml",
        ],
        Some("n\n"),
    );
    assert_eq!(r_cfg_n.status.code(), Some(1));

    // Listing a tracked file in [law].exclude must fail closed (exit 2)
    fs::write(ws.join("tracked_ex.txt"), "tracked\n").unwrap();
    let cfg_bad_ex = cfg.replace(
        "exclude = [\"ignored_build\"]",
        "exclude = [\"tracked_ex.txt\"]",
    );
    fs::write(ws.join("lenrek.toml"), cfg_bad_ex).unwrap();
    let r_ex_fail = run_lenrek(&ws, &cache, &home, &["status"], None);
    assert_eq!(r_ex_fail.status.code(), Some(2));
}

#[test]
fn law2_pareto_monotone_and_zero_zero_gate() {
    let cfg = r#"
[law]
offline = false
sandbox = false
collapse = "auto"

[[invariant]]
name = "fast"
run = "test -f ok_fast"
weight = 5

[[invariant]]
name = "heavy"
run = "test -f ok_heavy"
weight = 20
"#;
    let (_tmp, ws, cache, home) = setup_ws(cfg);
    fs::write(ws.join("ok_fast"), "1").unwrap();

    // Currently: fast=PASS, heavy=FAIL (E=20).
    // Regression attempt: create ok_heavy (w=20) while deleting ok_fast (w=5). E drops 20 -> 5, MUST BE REJECTED!
    let r_reg = run_lenrek(
        &ws,
        &cache,
        &home,
        &["run", "--", "sh", "-c", "touch ok_heavy && rm ok_fast"],
        None,
    );
    assert_eq!(r_reg.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&r_reg.stderr).contains("Pareto regression"));

    // Valid strict decrease: keep ok_fast and create ok_heavy -> E: 20 -> 0 auto-collapses!
    let r_ok = run_lenrek(
        &ws,
        &cache,
        &home,
        &["run", "--", "touch", "ok_heavy"],
        None,
    );
    assert_eq!(r_ok.status.code(), Some(0));

    // Empty delta -> rejected (exit 1)
    let r_empty = run_lenrek(&ws, &cache, &home, &["run", "--", "true"], None);
    assert_eq!(r_empty.status.code(), Some(1));

    // 0 -> 0 rejected under --collapse auto, accepted under ask+y, rejected under ask+EOF
    let r_zz_auto = run_lenrek(
        &ws,
        &cache,
        &home,
        &["run", "--", "touch", "extra.txt"],
        None,
    );
    assert_eq!(r_zz_auto.status.code(), Some(1));

    let r_zz_eof = run_lenrek(
        &ws,
        &cache,
        &home,
        &["run", "--collapse", "ask", "--", "touch", "extra.txt"],
        None,
    );
    assert_eq!(r_zz_eof.status.code(), Some(1));

    let r_zz_yes = run_lenrek(
        &ws,
        &cache,
        &home,
        &["run", "--collapse", "ask", "--", "touch", "extra.txt"],
        Some("y\n"),
    );
    assert_eq!(r_zz_yes.status.code(), Some(0));
}

#[test]
fn law3_non_disturbance_status_env_scrub_and_strict_landlock() {
    let secret_outside = "SUPER_SECRET_SSH_BYTES_42";
    let cfg_template = r#"
[law]
offline = true
sandbox = true
timeout_secs = 15
collapse = "ask"
read_paths = []

[[invariant]]
name = "hermetic"
run = "__CMD__"
weight = 10
"#;
    let (_tmp, ws, cache, home) = setup_ws(&cfg_template.replace("__CMD__", "true"));
    let home_secret = home.join("ssh_priv_secret.txt");
    fs::write(&home_secret, secret_outside).unwrap();
    let outside_write = home.join("escaped_write.txt");

    // status never creates .lenrek/
    let st0 = run_lenrek(&ws, &cache, &home, &["status", "--json"], None);
    assert_eq!(
        st0.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&st0.stderr)
    );
    assert!(!ws.join(".lenrek").exists());

    // 1) Landlock blocks writing outside W'
    let cmd_write = format!("echo pwn > {}", outside_write.display());
    fs::write(
        ws.join("lenrek.toml"),
        cfg_template.replace("__CMD__", &cmd_write),
    )
    .unwrap();
    let st_w = run_lenrek(&ws, &cache, &home, &["status"], None);
    assert_eq!(st_w.status.code(), Some(1));
    assert!(!outside_write.exists());

    // 2) Landlock blocks reading $HOME secret outside W' (NO blanket "/" read!)
    //    and allows reading a file explicitly listed in [law].read_paths (symmetry!)
    let cmd_read = format!("cat {}", home_secret.display());
    fs::write(
        ws.join("lenrek.toml"),
        cfg_template.replace("__CMD__", &cmd_read),
    )
    .unwrap();
    let st_r = run_lenrek(&ws, &cache, &home, &["status"], None);
    assert_eq!(st_r.status.code(), Some(1));

    let allowed_dir = home.join("allowed_ro");
    fs::create_dir_all(&allowed_dir).unwrap();
    let allowed_file = allowed_dir.join("pub.txt");
    fs::write(&allowed_file, "public-ok").unwrap();
    let cfg_read_ok = cfg_template
        .replace(
            "read_paths = []",
            &format!("read_paths = [\"{}\"]", allowed_dir.display()),
        )
        .replace(
            "__CMD__",
            &format!("cat {} >/dev/null", allowed_file.display()),
        );
    fs::write(ws.join("lenrek.toml"), cfg_read_ok).unwrap();
    let st_ro_ok = run_lenrek(&ws, &cache, &home, &["status"], None);
    assert_eq!(
        st_ro_ok.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&st_ro_ok.stderr)
    );

    // 3) Offline namespace blocks network socket connect
    let cmd_net = "python3 -c 'import socket; s=socket.socket(); s.settimeout(0.2); s.connect((chr(49)+chr(46)+chr(49)+chr(46)+chr(49)+chr(46)+chr(49), 80))'";
    fs::write(
        ws.join("lenrek.toml"),
        cfg_template.replace("__CMD__", cmd_net),
    )
    .unwrap();
    let st_n = run_lenrek(&ws, &cache, &home, &["status"], None);
    assert_eq!(st_n.status.code(), Some(1));

    // 4) Sensitive env vars are scrubbed inside probe
    let cmd_env = r#"test -z \"$AWS_SECRET_ACCESS_KEY\" && test -z \"$GITHUB_TOKEN\" && test -z \"$MY_API_KEY\""#;
    fs::write(
        ws.join("lenrek.toml"),
        cfg_template.replace("__CMD__", cmd_env),
    )
    .unwrap();
    let mut c = Command::new(bin());
    c.arg("status")
        .current_dir(&ws)
        .env("XDG_CACHE_HOME", &cache)
        .env("HOME", &home)
        .env("AWS_SECRET_ACCESS_KEY", "leak1")
        .env("GITHUB_TOKEN", "leak2")
        .env("MY_API_KEY", "leak3");
    let st_env = c.output().unwrap();
    assert_eq!(
        st_env.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&st_env.stderr)
    );
}

#[test]
fn law4_unitary_verify_wal_recovery_revert_and_zero_monopoly() {
    let cfg = r#"
[law]
offline = true
sandbox = true
collapse = "ask"

[[invariant]]
name = "file_ok"
run = "test -f a.txt"
weight = 10
"#;
    let (_tmp, ws, cache, home) = setup_ws(cfg);
    fs::write(ws.join("old.txt"), "before\n").unwrap();
    fs::write(ws.join("untouched.txt"), "constant\n").unwrap();

    // Node 1: E=10 -> E=0 (adds a.txt, modifies old.txt, adds symlink)
    let r1 = run_lenrek(
        &ws,
        &cache,
        &home,
        &[
            "run",
            "-m",
            "n1",
            "--collapse",
            "auto",
            "--",
            "sh",
            "-c",
            "echo hi > a.txt && echo mod > old.txt && ln -s a.txt link_a",
        ],
        None,
    );
    assert_eq!(
        r1.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&r1.stderr)
    );

    // Node 2: 0 -> 0 chmod + remove old.txt
    let r2 = run_lenrek(
        &ws,
        &cache,
        &home,
        &[
            "run",
            "-m",
            "n2",
            "--",
            "sh",
            "-c",
            "chmod 755 a.txt && rm old.txt",
        ],
        Some("y\n"),
    );
    assert_eq!(
        r2.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&r2.stderr)
    );

    // BOTH lenrek verify AND independent python3 verify.py must verify the full chain!
    let v_rust = run_lenrek(&ws, &cache, &home, &["verify"], None);
    assert_eq!(
        v_rust.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&v_rust.stderr)
    );
    let v_py = run_verify_py(&ws);
    assert_eq!(
        v_py.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&v_py.stderr)
    );
    assert!(String::from_utf8_lossy(&v_py.stdout).contains("VERIFIED 2 nodes"));

    // Tamper live file -> BOTH lenrek verify AND verify.py reject (exit 1)
    fs::write(ws.join("a.txt"), "corrupted\n").unwrap();
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["verify", "--structural"], None)
            .status
            .code(),
        Some(1)
    );
    assert_eq!(run_verify_py(&ws).status.code(), Some(1));
    fs::write(ws.join("a.txt"), "hi\n").unwrap(); // restore
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));

    // Simulated mid-commit crash WAL recovery back to HEAD's world_before
    let head_hex = fs::read_to_string(store_root(&ws).join("HEAD")).unwrap();
    let head_node: ProofNode = serde_json::from_str(
        &fs::read_to_string(
            store_root(&ws)
                .join("objects/nodes")
                .join(format!("{}.json", head_hex.trim())),
        )
        .unwrap(),
    )
    .unwrap();
    // Pretend a commit started mutating disk after writing JOURNAL for revert back to n2's world_before
    let partial_journal = JournalEntry {
        schema_version: 1,
        kind: JournalKind::Commit,
        target_head: Some("f".repeat(64)),
        expected_before: head_node.world_after.clone(),
        expected_after: "0".repeat(64),
        delta: vec![lenrek::kernel::DeltaEntry {
            path: "a.txt".into(),
            before: Some(EntryState::File {
                mode: 0o755,
                sha256: lenrek::kernel::sha256_hex(b"hi\n"),
            }),
            after: Some(EntryState::File {
                mode: 0o644,
                sha256: lenrek::kernel::sha256_hex(b"crash\n"),
            }),
        }],
    };
    fs::write(
        store_root(&ws).join("JOURNAL"),
        serde_json::to_vec(&partial_journal).unwrap(),
    )
    .unwrap();
    fs::write(ws.join("a.txt"), "crash\n").unwrap();
    assert_eq!(run_verify_py(&ws).status.code(), Some(1)); // unresolved JOURNAL fails verify
    assert!(recover_journal_if_present(&ws).unwrap());
    assert_eq!(fs::read_to_string(ws.join("a.txt")).unwrap(), "hi\n");
    assert_eq!(run_verify_py(&ws).status.code(), Some(0));

    // Revert HEAD -> restores old.txt and mode 0o644 on a.txt, verifies again!
    let rev = run_lenrek(&ws, &cache, &home, &["revert"], Some("y\n"));
    assert_eq!(
        rev.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&rev.stderr)
    );
    assert_eq!(fs::read_to_string(ws.join("old.txt")).unwrap(), "mod\n");
    assert_eq!(
        fs::symlink_metadata(ws.join("a.txt"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777,
        0o644
    );
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["verify"], None)
            .status
            .code(),
        Some(0)
    );
    let v_py2 = run_verify_py(&ws);
    assert_eq!(
        v_py2.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&v_py2.stderr)
    );
    assert!(String::from_utf8_lossy(&v_py2.stdout).contains("VERIFIED 1 nodes"));

    // Tamper blob on disk -> verify.py catches digest corruption
    let blob_dir = store_root(&ws).join("objects/blobs");
    let first_blob = fs::read_dir(&blob_dir)
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    fs::set_permissions(&first_blob, fs::Permissions::from_mode(0o644)).unwrap();
    fs::write(&first_blob, b"TAMPER").unwrap();
    assert_eq!(
        run_lenrek(&ws, &cache, &home, &["verify", "--structural"], None)
            .status
            .code(),
        Some(1)
    );
    assert_eq!(run_verify_py(&ws).status.code(), Some(1));
}
