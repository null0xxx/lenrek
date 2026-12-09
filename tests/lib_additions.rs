#![forbid(unsafe_code)]

use lenrek::fs::{
    BlobSource, SafeDir, StageLocation, UnignoredPutMode, apply_delta_disk, apply_delta_disk_with,
    materialize_tree_nosync,
};
use lenrek::kernel::{DeltaEntry, Entry, LawConfig, LenrekError, Tree, hash_blob};
use rustix::fs::{AtFlags, StatxFlags, statx};
use std::fs;
use std::os::unix::fs::{MetadataExt, PermissionsExt, symlink};
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::TempDir;

fn collect_all_rel_names(root: &Path) -> Vec<String> {
    let mut out = Vec::new();
    let mut stack = vec![String::new()];
    while let Some(rel) = stack.pop() {
        let dir = if rel.is_empty() {
            root.to_path_buf()
        } else {
            root.join(&rel)
        };
        for entry in fs::read_dir(&dir).unwrap() {
            let entry = entry.unwrap();
            let name = entry.file_name().to_string_lossy().into_owned();
            let child_rel = if rel.is_empty() {
                name.clone()
            } else {
                format!("{rel}/{name}")
            };
            let meta = fs::symlink_metadata(entry.path()).unwrap();
            if meta.file_type().is_dir() {
                stack.push(child_rel);
            } else {
                out.push(child_rel);
            }
        }
    }
    out.sort();
    out
}

fn assert_no_temp_leftovers(root: &Path, extra_prefix: Option<&str>) {
    for rel in collect_all_rel_names(root) {
        let leaf = rel.rsplit('/').next().unwrap_or(&rel);
        assert!(
            !leaf.starts_with(".lenrek.tmp.")
                && !leaf.starts_with(".lenrek.sym.")
                && !leaf.starts_with(".lenrek.stage.")
                && !leaf.starts_with("stage-"),
            "unexpected leftover temp entry `{rel}`"
        );
        if let Some(p) = extra_prefix {
            assert!(
                !leaf.starts_with(p),
                "unexpected leftover prefixed temp `{rel}`"
            );
        }
    }
}

#[test]
fn materialize_tree_nosync_cas_and_dir_with_shared_dirs_modes_empty_and_symlinks() {
    let tmp_fast = TempDir::new().unwrap();
    let tmp_target = TempDir::new_in(env!("CARGO_TARGET_TMPDIR")).unwrap();

    let cas_p = tmp_fast.path().join("cas");
    let src_p = tmp_target.path().join("src_dir");
    fs::create_dir_all(&cas_p).unwrap();
    fs::create_dir_all(&src_p).unwrap();

    let mut tree = Tree::new();

    // 45 nested files sharing directories `a/b/c`, `a/b/d`, and `a/e` to exercise dir cache.
    for i in 0..45 {
        let subdir = match i % 3 {
            0 => "a/b/c",
            1 => "a/b/d",
            _ => "a/e",
        };
        let ext = if i % 5 == 0 { "sh" } else { "txt" };
        let rel = format!("{subdir}/item_{i:02}.{ext}");
        let content = format!("content-{i}-{}\n", "x".repeat(i * 17));
        let sha = hash_blob(content.as_bytes());
        fs::write(cas_p.join(&sha), content.as_bytes()).unwrap();
        fs::create_dir_all(src_p.join(subdir)).unwrap();
        fs::write(src_p.join(&rel), content.as_bytes()).unwrap();
        tree.insert(
            rel,
            Entry::File {
                sha256: sha,
                exec: i % 5 == 0,
            },
        );
    }

    // Root-level file, empty file, and symlinks (relative & dangling).
    let root_bytes = b"#!/bin/sh\necho root\n";
    let root_sha = hash_blob(root_bytes);
    fs::write(cas_p.join(&root_sha), root_bytes).unwrap();
    fs::write(src_p.join("run.sh"), root_bytes).unwrap();
    tree.insert(
        "run.sh".into(),
        Entry::File {
            sha256: root_sha,
            exec: true,
        },
    );

    let empty_sha = hash_blob(b"");
    fs::write(cas_p.join(&empty_sha), b"").unwrap();
    fs::write(src_p.join("a/b/c/empty.txt"), b"").unwrap();
    tree.insert(
        "a/b/c/empty.txt".into(),
        Entry::File {
            sha256: empty_sha,
            exec: false,
        },
    );

    symlink("../run.sh", src_p.join("a/link_rel")).unwrap();
    tree.insert(
        "a/link_rel".into(),
        Entry::Symlink {
            target: "../run.sh".into(),
        },
    );

    symlink("/nonexistent/dangling/target", src_p.join("dangling_sym")).unwrap();
    tree.insert(
        "dangling_sym".into(),
        Entry::Symlink {
            target: "/nonexistent/dangling/target".into(),
        },
    );

    // Deep path exceeding Linux PATH_MAX (4096 B).
    let deep_segs: Vec<String> = (0..25)
        .map(|i| format!("d{i:02}_{}", "z".repeat(196)))
        .collect();
    let deep_dir_rel = deep_segs.join("/");
    let deep_file_rel = format!("{deep_dir_rel}/deep.txt");
    assert!(deep_file_rel.len() > 4900);
    let deep_bytes = b"deep-shadow-payload\n";
    let deep_sha = hash_blob(deep_bytes);
    fs::write(cas_p.join(&deep_sha), deep_bytes).unwrap();
    let src_safe = SafeDir::open_root(&src_p).unwrap();
    let (deep_pfd, deep_leaf) = src_safe.open_parent_create(&deep_file_rel).unwrap();
    let deep_fd = rustix::fs::openat(
        &deep_pfd,
        &deep_leaf,
        rustix::fs::OFlags::WRONLY
            | rustix::fs::OFlags::CREATE
            | rustix::fs::OFlags::EXCL
            | rustix::fs::OFlags::CLOEXEC,
        rustix::fs::Mode::from_bits_truncate(0o644),
    )
    .unwrap();
    lenrek::fs::write_all_fd(&deep_fd, deep_bytes).unwrap();
    drop(deep_fd);
    drop(deep_pfd);
    tree.insert(
        deep_file_rel.clone(),
        Entry::File {
            sha256: deep_sha,
            exec: false,
        },
    );

    let cas_safe = SafeDir::open_root(&cas_p).unwrap();

    // Test combinations covering same-fs (reflink probe + fallback) & cross-fs (streaming):
    // 1. Cas(tmpfs) -> dst(tmpfs) with verify_sha=false
    // 2. Cas(tmpfs) -> dst(ext4 target) with verify_sha=true
    // 3. Dir(ext4 target) -> dst(ext4 target) with verify_sha=false (must still verify SHA!)
    // 4. Dir(ext4 target) -> dst(tmpfs) with verify_sha=true
    let dst1_p = tmp_fast.path().join("dst_cas_samefs");
    let dst2_p = tmp_target.path().join("dst_cas_crossfs");
    let dst3_p = tmp_target.path().join("dst_dir_samefs");
    let dst4_p = tmp_fast.path().join("dst_dir_crossfs");
    for d in [&dst1_p, &dst2_p, &dst3_p, &dst4_p] {
        fs::create_dir_all(d).unwrap();
    }

    materialize_tree_nosync(
        &BlobSource::Cas(&cas_safe),
        &SafeDir::open_root(&dst1_p).unwrap(),
        &tree,
        false,
    )
    .unwrap();
    materialize_tree_nosync(
        &BlobSource::Cas(&cas_safe),
        &SafeDir::open_root(&dst2_p).unwrap(),
        &tree,
        true,
    )
    .unwrap();
    materialize_tree_nosync(
        &BlobSource::Dir(&src_safe),
        &SafeDir::open_root(&dst3_p).unwrap(),
        &tree,
        false,
    )
    .unwrap();
    materialize_tree_nosync(
        &BlobSource::Dir(&src_safe),
        &SafeDir::open_root(&dst4_p).unwrap(),
        &tree,
        true,
    )
    .unwrap();

    // Optional CoW filesystem check on /var/tmp (e.g. btrfs on this host) when writable.
    let _var_tmp_holder = if let Ok(vt) = TempDir::new_in("/var/tmp") {
        let vt_src = vt.path().join("src");
        let vt_dst = vt.path().join("dst");
        fs::create_dir_all(vt_src.join("a")).unwrap();
        fs::create_dir_all(&vt_dst).unwrap();
        let big = vec![b'B'; 65536];
        let big_sha = hash_blob(&big);
        fs::write(vt_src.join("a/big.bin"), &big).unwrap();
        let mut vt_tree = Tree::new();
        vt_tree.insert(
            "a/big.bin".into(),
            Entry::File {
                sha256: big_sha,
                exec: true,
            },
        );
        materialize_tree_nosync(
            &BlobSource::Dir(&SafeDir::open_root(&vt_src).unwrap()),
            &SafeDir::open_root(&vt_dst).unwrap(),
            &vt_tree,
            false,
        )
        .unwrap();
        assert_eq!(fs::read(vt_dst.join("a/big.bin")).unwrap(), big);
        assert_eq!(
            fs::symlink_metadata(vt_dst.join("a/big.bin"))
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o755
        );
        Some(vt)
    } else {
        None
    };

    for dst_p in [&dst1_p, &dst2_p, &dst3_p, &dst4_p] {
        let dst_safe = SafeDir::open_root(dst_p).unwrap();
        let scanned = dst_safe.scan_tree(&LawConfig::default()).unwrap();
        assert_eq!(scanned, tree, "materialized tree mismatch in {dst_p:?}");
        assert_eq!(
            fs::symlink_metadata(dst_p.join("run.sh"))
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o755
        );
        assert_eq!(
            fs::symlink_metadata(dst_p.join("a/b/c/empty.txt"))
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o644
        );
        assert_eq!(fs::read(dst_p.join("a/b/c/empty.txt")).unwrap(), b"");
        assert_eq!(
            fs::read_link(dst_p.join("dangling_sym")).unwrap(),
            Path::new("/nonexistent/dangling/target")
        );
        assert_eq!(
            dst_safe.read_file_bytes(&deep_file_rel).unwrap(),
            deep_bytes
        );
    }

    // Empty tree succeeds immediately without error.
    let empty_dst_p = tmp_fast.path().join("empty_dst");
    fs::create_dir_all(&empty_dst_p).unwrap();
    materialize_tree_nosync(
        &BlobSource::Cas(&cas_safe),
        &SafeDir::open_root(&empty_dst_p).unwrap(),
        &Tree::new(),
        true,
    )
    .unwrap();
    assert_eq!(fs::read_dir(&empty_dst_p).unwrap().count(), 0);
}

#[test]
fn materialize_tree_nosync_sha_verification_and_failure_cleanup() {
    let tmp = TempDir::new().unwrap();
    let src_p = tmp.path().join("src");
    let cas_p = tmp.path().join("cas");
    let dst_p = tmp.path().join("dst");
    fs::create_dir_all(&src_p).unwrap();
    fs::create_dir_all(&cas_p).unwrap();
    fs::create_dir_all(&dst_p).unwrap();

    let expected_bytes = b"authentic-bytes\n";
    let expected_sha = hash_blob(expected_bytes);

    // Tampered file in BlobSource::Dir (same-fs) MUST fail even with verify_sha = false!
    fs::write(src_p.join("doc.txt"), b"tampered-bytes!!\n").unwrap();
    let mut dir_tree = Tree::new();
    dir_tree.insert(
        "doc.txt".into(),
        Entry::File {
            sha256: expected_sha.clone(),
            exec: false,
        },
    );
    let src = SafeDir::open_root(&src_p).unwrap();
    let dst = SafeDir::open_root(&dst_p).unwrap();
    let err = materialize_tree_nosync(&BlobSource::Dir(&src), &dst, &dir_tree, false).unwrap_err();
    assert!(matches!(err, LenrekError::Tampered(_)));
    assert!(!dst_p.join("doc.txt").exists());
    assert_no_temp_leftovers(&dst_p, None);

    // Tampered 0-byte truncated file in BlobSource::Dir MUST also fail with verify_sha = false.
    fs::write(src_p.join("doc.txt"), b"").unwrap();
    let err_empty =
        materialize_tree_nosync(&BlobSource::Dir(&src), &dst, &dir_tree, false).unwrap_err();
    assert!(matches!(err_empty, LenrekError::Tampered(_)));
    assert_no_temp_leftovers(&dst_p, None);

    // Optional CoW filesystem check (/var/tmp) ensuring BlobSource::Dir and verified Cas both catch corruption after ficlone.
    if let Ok(vt) = TempDir::new_in("/var/tmp") {
        let vt_src_p = vt.path().join("src");
        let vt_cas_p = vt.path().join("cas");
        let vt_dst_p = vt.path().join("dst");
        fs::create_dir_all(&vt_src_p).unwrap();
        fs::create_dir_all(&vt_cas_p).unwrap();
        fs::create_dir_all(&vt_dst_p).unwrap();
        let tampered = vec![b'T'; 16384];
        fs::write(vt_src_p.join("doc.txt"), &tampered).unwrap();
        fs::write(vt_cas_p.join(&expected_sha), &tampered).unwrap();
        let vt_dst = SafeDir::open_root(&vt_dst_p).unwrap();
        let err_vt_dir = materialize_tree_nosync(
            &BlobSource::Dir(&SafeDir::open_root(&vt_src_p).unwrap()),
            &vt_dst,
            &dir_tree,
            false,
        )
        .unwrap_err();
        assert!(matches!(err_vt_dir, LenrekError::Tampered(_)));
        assert_no_temp_leftovers(&vt_dst_p, None);

        let vt_cas = SafeDir::open_root(&vt_cas_p).unwrap();
        let err_vt_cas =
            materialize_tree_nosync(&BlobSource::Cas(&vt_cas), &vt_dst, &dir_tree, true)
                .unwrap_err();
        assert!(matches!(err_vt_cas, LenrekError::Tampered(_)));
        assert_no_temp_leftovers(&vt_dst_p, None);

        materialize_tree_nosync(&BlobSource::Cas(&vt_cas), &vt_dst, &dir_tree, false).unwrap();
        assert_eq!(fs::read(vt_dst_p.join("doc.txt")).unwrap(), tampered);
    }

    // Corrupted BlobSource::Cas blob: verify_sha = true fails with Tampered; verify_sha = false skips re-hash.
    let tampered_cas_bytes = b"corrupt-cas-payload\n";
    fs::write(cas_p.join(&expected_sha), tampered_cas_bytes).unwrap();
    let cas = SafeDir::open_root(&cas_p).unwrap();
    let err_cas =
        materialize_tree_nosync(&BlobSource::Cas(&cas), &dst, &dir_tree, true).unwrap_err();
    assert!(matches!(err_cas, LenrekError::Tampered(_)));
    assert!(!dst_p.join("doc.txt").exists());
    assert_no_temp_leftovers(&dst_p, None);

    materialize_tree_nosync(&BlobSource::Cas(&cas), &dst, &dir_tree, false).unwrap();
    assert_eq!(fs::read(dst_p.join("doc.txt")).unwrap(), tampered_cas_bytes);

    // Symlink in dst path segment must be refused without following it.
    let outside = tmp.path().join("outside");
    fs::create_dir_all(&outside).unwrap();
    symlink(&outside, dst_p.join("symdir")).unwrap();
    let mut sym_parent_tree = Tree::new();
    sym_parent_tree.insert(
        "symdir/escape.txt".into(),
        Entry::File {
            sha256: expected_sha,
            exec: false,
        },
    );
    assert!(
        materialize_tree_nosync(&BlobSource::Cas(&cas), &dst, &sym_parent_tree, false).is_err()
    );
    assert!(!outside.join("escape.txt").exists());

    // Symlink rename failure over non-empty directory cleans up `.lenrek.sym.*`.
    fs::create_dir_all(dst_p.join("nonempty_dir/child")).unwrap();
    let mut bad_sym_tree = Tree::new();
    bad_sym_tree.insert(
        "nonempty_dir".into(),
        Entry::Symlink {
            target: "anywhere".into(),
        },
    );
    assert!(materialize_tree_nosync(&BlobSource::Cas(&cas), &dst, &bad_sym_tree, false).is_err());
    assert_no_temp_leftovers(&dst_p, None);
}

#[test]
fn apply_delta_disk_with_in_target_parent_files_overwrites_symlinks_deletes_and_cas_dir() {
    let tmp = TempDir::new().unwrap();
    let ws_p = tmp.path().join("ws");
    let cas_p = tmp.path().join("cas");
    let src_p = tmp.path().join("src");
    let outside_p = tmp.path().join("outside");
    for d in [&ws_p, &cas_p, &src_p, &outside_p] {
        fs::create_dir_all(d).unwrap();
    }

    let canary = outside_p.join("canary.txt");
    fs::write(&canary, "outside-intact\n").unwrap();

    // Seed workspace with existing files, symlinks (live & dangling), FIFO, empty dir, and old dir tree.
    let old_bytes = b"old-file\n";
    let old_sha = hash_blob(old_bytes);
    fs::write(ws_p.join("overwrite.txt"), old_bytes).unwrap();
    symlink(&canary, ws_p.join("replace_live_sym")).unwrap();
    symlink("/nonexistent/target", ws_p.join("replace_dangling_sym")).unwrap();
    fs::create_dir_all(ws_p.join("empty_to_file")).unwrap();
    fs::create_dir_all(ws_p.join("gone/nested")).unwrap();
    fs::write(ws_p.join("gone/nested/old.txt"), b"bye\n").unwrap();

    let ws = SafeDir::open_root(&ws_p).unwrap();
    let cas = SafeDir::open_root(&cas_p).unwrap();
    let src = SafeDir::open_root(&src_p).unwrap();

    // Create a FIFO at `fifo_target` to prove overwrite never opens it.
    rustix::fs::mknodat(
        &ws.fd,
        "fifo_target",
        rustix::fs::FileType::Fifo,
        rustix::fs::Mode::from_bits_truncate(0o600),
        0,
    )
    .unwrap();

    let new_bytes = b"#!/bin/sh\necho new\n";
    let new_sha = hash_blob(new_bytes);
    let ow_bytes = b"overwritten-bytes\n";
    let ow_sha = hash_blob(ow_bytes);
    let empty_sha = hash_blob(b"");
    for (sha, bytes) in [
        (&new_sha, new_bytes.as_slice()),
        (&ow_sha, ow_bytes.as_slice()),
        (&empty_sha, b"".as_slice()),
    ] {
        fs::write(cas_p.join(sha), bytes).unwrap();
    }

    let delta_cas = [
        DeltaEntry {
            path: "gone/nested/old.txt".into(),
            old: Some(Entry::File {
                sha256: old_sha,
                exec: false,
            }),
            new: None,
        },
        DeltaEntry {
            path: "sub/new_exec.sh".into(),
            old: None,
            new: Some(Entry::File {
                sha256: new_sha.clone(),
                exec: true,
            }),
        },
        DeltaEntry {
            path: "empty.txt".into(),
            old: None,
            new: Some(Entry::File {
                sha256: empty_sha,
                exec: false,
            }),
        },
        DeltaEntry {
            path: "overwrite.txt".into(),
            old: Some(Entry::File {
                sha256: hash_blob(old_bytes),
                exec: false,
            }),
            new: Some(Entry::File {
                sha256: ow_sha.clone(),
                exec: true,
            }),
        },
        DeltaEntry {
            path: "replace_live_sym".into(),
            old: Some(Entry::Symlink {
                target: canary.to_string_lossy().into_owned(),
            }),
            new: Some(Entry::File {
                sha256: ow_sha.clone(),
                exec: false,
            }),
        },
        DeltaEntry {
            path: "replace_dangling_sym".into(),
            old: Some(Entry::Symlink {
                target: "/nonexistent/target".into(),
            }),
            new: Some(Entry::Symlink {
                target: "sub/new_exec.sh".into(),
            }),
        },
        DeltaEntry {
            path: "fifo_target".into(),
            old: None,
            new: Some(Entry::File {
                sha256: ow_sha.clone(),
                exec: false,
            }),
        },
        DeltaEntry {
            path: "empty_to_file".into(),
            old: None,
            new: Some(Entry::File {
                sha256: ow_sha.clone(),
                exec: false,
            }),
        },
        DeltaEntry {
            path: "sub/sym_new".into(),
            old: None,
            new: Some(Entry::Symlink {
                target: "new_exec.sh".into(),
            }),
        },
    ];

    apply_delta_disk_with(
        &ws,
        &BlobSource::Cas(&cas),
        StageLocation::InTargetParent {
            prefix: ".len-stage",
        },
        &delta_cas,
        None,
        None,
        UnignoredPutMode::RequireExistingMatch,
    )
    .unwrap();

    assert_no_temp_leftovers(&ws_p, Some(".len-stage."));
    assert!(!ws_p.join("gone").exists());
    assert_eq!(fs::read(ws_p.join("sub/new_exec.sh")).unwrap(), new_bytes);
    assert_eq!(
        fs::symlink_metadata(ws_p.join("sub/new_exec.sh"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777,
        0o755
    );
    assert_eq!(fs::read(ws_p.join("empty.txt")).unwrap(), b"");
    assert_eq!(fs::read(ws_p.join("overwrite.txt")).unwrap(), ow_bytes);
    assert_eq!(
        fs::symlink_metadata(ws_p.join("overwrite.txt"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777,
        0o755
    );
    assert_eq!(fs::read(ws_p.join("replace_live_sym")).unwrap(), ow_bytes);
    assert_eq!(fs::read_to_string(&canary).unwrap(), "outside-intact\n");
    assert_eq!(
        fs::read_link(ws_p.join("replace_dangling_sym")).unwrap(),
        Path::new("sub/new_exec.sh")
    );
    assert_eq!(fs::read(ws_p.join("fifo_target")).unwrap(), ow_bytes);
    assert_eq!(fs::read(ws_p.join("empty_to_file")).unwrap(), ow_bytes);
    assert_eq!(
        fs::read_link(ws_p.join("sub/sym_new")).unwrap(),
        Path::new("new_exec.sh")
    );

    // Now test BlobSource::Dir with InTargetParent for files (new, overwrite, sym->file, file->sym) and symlinks.
    let dir_bytes = b"from-dir-source\n";
    let dir_sha = hash_blob(dir_bytes);
    fs::create_dir_all(src_p.join("dir_sub")).unwrap();
    fs::create_dir_all(src_p.join("sub")).unwrap();
    fs::write(src_p.join("dir_sub/added.txt"), dir_bytes).unwrap();
    fs::write(src_p.join("overwrite.txt"), dir_bytes).unwrap();
    fs::write(src_p.join("sub/sym_new"), dir_bytes).unwrap();
    symlink("added.txt", src_p.join("dir_sub/link")).unwrap();
    symlink("overwrite.txt", src_p.join("empty.txt")).unwrap();

    let delta_dir = [
        DeltaEntry {
            path: "dir_sub/added.txt".into(),
            old: None,
            new: Some(Entry::File {
                sha256: dir_sha.clone(),
                exec: true,
            }),
        },
        DeltaEntry {
            path: "overwrite.txt".into(),
            old: Some(Entry::File {
                sha256: ow_sha,
                exec: true,
            }),
            new: Some(Entry::File {
                sha256: dir_sha.clone(),
                exec: false,
            }),
        },
        DeltaEntry {
            path: "sub/sym_new".into(),
            old: Some(Entry::Symlink {
                target: "new_exec.sh".into(),
            }),
            new: Some(Entry::File {
                sha256: dir_sha,
                exec: false,
            }),
        },
        DeltaEntry {
            path: "empty.txt".into(),
            old: Some(Entry::File {
                sha256: hash_blob(b""),
                exec: false,
            }),
            new: Some(Entry::Symlink {
                target: "overwrite.txt".into(),
            }),
        },
        DeltaEntry {
            path: "dir_sub/link".into(),
            old: None,
            new: Some(Entry::Symlink {
                target: "added.txt".into(),
            }),
        },
    ];

    apply_delta_disk_with(
        &ws,
        &BlobSource::Dir(&src),
        StageLocation::InTargetParent {
            prefix: ".len-stage",
        },
        &delta_dir,
        None,
        None,
        UnignoredPutMode::RequireExistingMatch,
    )
    .unwrap();
    assert_no_temp_leftovers(&ws_p, Some(".len-stage."));
    assert_eq!(fs::read(ws_p.join("dir_sub/added.txt")).unwrap(), dir_bytes);
    assert_eq!(
        fs::symlink_metadata(ws_p.join("dir_sub/added.txt"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777,
        0o755
    );
    assert_eq!(fs::read(ws_p.join("overwrite.txt")).unwrap(), dir_bytes);
    assert_eq!(
        fs::symlink_metadata(ws_p.join("overwrite.txt"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777,
        0o644
    );
    assert_eq!(fs::read(ws_p.join("sub/sym_new")).unwrap(), dir_bytes);
    assert_eq!(
        fs::read_link(ws_p.join("empty.txt")).unwrap(),
        Path::new("overwrite.txt")
    );
    assert_eq!(
        fs::read_link(ws_p.join("dir_sub/link")).unwrap(),
        Path::new("added.txt")
    );
}

fn query_mount_id(dir: &SafeDir) -> Option<u64> {
    match statx(&dir.fd, "", AtFlags::EMPTY_PATH, StatxFlags::MNT_ID) {
        Ok(stx) if StatxFlags::from_bits_retain(stx.stx_mask).contains(StatxFlags::MNT_ID) => {
            Some(stx.stx_mnt_id)
        }
        _ => None,
    }
}

fn is_distinct_mount(a: &SafeDir, b: &SafeDir) -> bool {
    a.root_dev != b.root_dev
        || matches!(
            (query_mount_id(a), query_mount_id(b)),
            (Some(m1), Some(m2)) if m1 != m2
        )
}

fn verify_external_stage_apply(ws_p: &Path, stage_p: &Path, cas_p: &Path, src_p: &Path) {
    let ws = SafeDir::open_root(ws_p).unwrap();
    let stage = SafeDir::open_root(stage_p).unwrap();
    let cas = SafeDir::open_root(cas_p).unwrap();
    let src = SafeDir::open_root(src_p).unwrap();

    // 1. Test external staging via backward-compatible `apply_delta_disk` wrapper (Cas).
    let b1 = b"cross-mount-v1\n";
    let sha1 = hash_blob(b1);
    let del_bytes = b"will-be-deleted\n";
    let del_sha = hash_blob(del_bytes);
    fs::write(cas_p.join(&sha1), b1).unwrap();
    fs::write(cas_p.join(&del_sha), del_bytes).unwrap();
    let delta1 = [
        DeltaEntry {
            path: "nested/a.txt".into(),
            old: None,
            new: Some(Entry::File {
                sha256: sha1.clone(),
                exec: true,
            }),
        },
        DeltaEntry {
            path: "nested/sym".into(),
            old: None,
            new: Some(Entry::Symlink {
                target: "a.txt".into(),
            }),
        },
        DeltaEntry {
            path: "obsolete/old.txt".into(),
            old: None,
            new: Some(Entry::File {
                sha256: del_sha.clone(),
                exec: false,
            }),
        },
    ];
    apply_delta_disk(
        &ws,
        &cas,
        &stage,
        &delta1,
        None,
        None,
        UnignoredPutMode::RequireExistingMatch,
    )
    .unwrap();
    assert_eq!(fs::read(ws_p.join("nested/a.txt")).unwrap(), b1);
    assert_eq!(
        fs::symlink_metadata(ws_p.join("nested/a.txt"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777,
        0o755
    );
    assert_eq!(
        fs::read_link(ws_p.join("nested/sym")).unwrap(),
        Path::new("a.txt")
    );
    assert_eq!(fs::read(ws_p.join("obsolete/old.txt")).unwrap(), del_bytes);
    assert_no_temp_leftovers(ws_p, None);
    assert_eq!(fs::read_dir(stage_p).unwrap().count(), 0);

    // 2. Test overwrite + symlink replace + new file + delete via `apply_delta_disk_with` (`BlobSource::Dir`).
    let b2 = b"cross-mount-v2-from-dir\n";
    let sha2 = hash_blob(b2);
    fs::create_dir_all(src_p.join("nested")).unwrap();
    fs::write(src_p.join("nested/a.txt"), b2).unwrap();
    fs::write(src_p.join("fresh.txt"), b2).unwrap();
    symlink("../fresh.txt", src_p.join("nested/sym")).unwrap();

    let delta2 = [
        DeltaEntry {
            path: "obsolete/old.txt".into(),
            old: Some(Entry::File {
                sha256: del_sha,
                exec: false,
            }),
            new: None,
        },
        DeltaEntry {
            path: "nested/a.txt".into(),
            old: Some(Entry::File {
                sha256: sha1,
                exec: true,
            }),
            new: Some(Entry::File {
                sha256: sha2.clone(),
                exec: false,
            }),
        },
        DeltaEntry {
            path: "nested/sym".into(),
            old: Some(Entry::Symlink {
                target: "a.txt".into(),
            }),
            new: Some(Entry::Symlink {
                target: "../fresh.txt".into(),
            }),
        },
        DeltaEntry {
            path: "fresh.txt".into(),
            old: None,
            new: Some(Entry::File {
                sha256: sha2,
                exec: false,
            }),
        },
    ];

    apply_delta_disk_with(
        &ws,
        &BlobSource::Dir(&src),
        StageLocation::External(&stage),
        &delta2,
        None,
        None,
        UnignoredPutMode::RequireExistingMatch,
    )
    .unwrap();
    assert!(!ws_p.join("obsolete").exists());
    assert_eq!(fs::read(ws_p.join("nested/a.txt")).unwrap(), b2);
    assert_eq!(fs::read(ws_p.join("fresh.txt")).unwrap(), b2);
    assert_eq!(
        fs::read_link(ws_p.join("nested/sym")).unwrap(),
        Path::new("../fresh.txt")
    );
    assert_no_temp_leftovers(ws_p, None);
    assert_eq!(fs::read_dir(stage_p).unwrap().count(), 0);
}

#[test]
fn apply_delta_disk_with_cross_mount_external_is_exdev_free() {
    let tmp_mount_a = TempDir::new().unwrap();
    let tmp_mount_b = TempDir::new_in(env!("CARGO_TARGET_TMPDIR")).unwrap();

    let stage_p = tmp_mount_a.path().join("ext_stage");
    let cas_p = tmp_mount_a.path().join("cas");
    let src_p = tmp_mount_a.path().join("src");
    let ws_p = tmp_mount_b.path().join("ws");
    for d in [&stage_p, &cas_p, &src_p, &ws_p] {
        fs::create_dir_all(d).unwrap();
    }

    // Exercise `/tmp` vs `CARGO_TARGET_TMPDIR` conditionally when they reside on distinct mounts
    // (avoiding a panic on single-filesystem CI/container hosts).
    let stage_probe = SafeDir::open_root(&stage_p).unwrap();
    let ws_probe = SafeDir::open_root(&ws_p).unwrap();
    if is_distinct_mount(&stage_probe, &ws_probe) {
        drop(stage_probe);
        drop(ws_probe);
        verify_external_stage_apply(&ws_p, &stage_p, &cas_p, &src_p);
    }
}

#[test]
fn apply_delta_disk_with_same_dev_bind_mount_is_exdev_free() {
    if std::env::var_os("LENREK_TEST_LIB_BIND_MOUNTNS").is_none() {
        let probe = Command::new("unshare")
            .args(["-Urm", "--", "true"])
            .output();
        let can_userns = match probe {
            Ok(o) if o.status.success() => true,
            Ok(o) => {
                let stderr = String::from_utf8_lossy(&o.stderr);
                if stderr.contains("Permission denied")
                    || stderr.contains("Operation not permitted")
                    || stderr.contains("Invalid argument")
                    || stderr.contains("unshare failed")
                {
                    false
                } else {
                    panic!("unexpected failure probing `unshare -Urm`: {stderr}");
                }
            }
            Err(e)
                if matches!(
                    e.kind(),
                    std::io::ErrorKind::NotFound | std::io::ErrorKind::PermissionDenied
                ) =>
            {
                false
            }
            Err(e) => panic!("failed to invoke `unshare -Urm`: {e}"),
        };
        if !can_userns {
            return;
        }

        let exe = std::env::current_exe().unwrap();
        let out = Command::new("unshare")
            .args([
                "-Urm",
                "--",
                exe.to_str().unwrap(),
                "--exact",
                "apply_delta_disk_with_same_dev_bind_mount_is_exdev_free",
                "--nocapture",
                "--test-threads=1",
            ])
            .env("LENREK_TEST_LIB_BIND_MOUNTNS", "1")
            .output()
            .expect("unshare -Urm failed");
        assert!(
            out.status.success(),
            "same-st_dev bind-mount subtest failed (rc={:?}):\nstdout:\n{}\nstderr:\n{}",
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

    let tmp = TempDir::new().unwrap();
    let stage_p = tmp.path().join("ext_stage");
    let cas_p = tmp.path().join("cas");
    let src_p = tmp.path().join("src");
    let ws_backing = tmp.path().join("ws_backing");
    let ws_p = tmp.path().join("ws_mount");
    for d in [&stage_p, &cas_p, &src_p, &ws_backing, &ws_p] {
        fs::create_dir_all(d).unwrap();
    }

    let mnt = Command::new("mount")
        .args(["--bind"])
        .arg(&ws_backing)
        .arg(&ws_p)
        .status()
        .expect("mount --bind");
    assert!(mnt.success(), "mount --bind failed");
    let _umount = UmountGuard(ws_p.clone());

    // Verify identical st_dev alongside distinct statx(MNT_ID).
    let dev_stage = fs::symlink_metadata(&stage_p).unwrap().dev();
    let dev_ws = fs::symlink_metadata(&ws_p).unwrap().dev();
    assert_eq!(
        dev_stage, dev_ws,
        "bind mount must share st_dev with external stage dir"
    );
    let stage_probe = SafeDir::open_root(&stage_p).unwrap();
    let ws_probe = SafeDir::open_root(&ws_p).unwrap();
    let (Some(mnt_stage), Some(mnt_ws)) = (query_mount_id(&stage_probe), query_mount_id(&ws_probe))
    else {
        return;
    };
    assert_ne!(
        mnt_stage, mnt_ws,
        "bind mount must have distinct statx MNT_ID from stage dir on same st_dev"
    );
    drop(stage_probe);
    drop(ws_probe);

    verify_external_stage_apply(&ws_p, &stage_p, &cas_p, &src_p);
    assert_eq!(
        fs::read(ws_backing.join("fresh.txt")).unwrap(),
        b"cross-mount-v2-from-dir\n"
    );
}

#[test]
fn apply_delta_disk_with_rejects_invalid_prefixes_tampered_sources_and_store_targets() {
    let tmp = TempDir::new().unwrap();
    let ws_p = tmp.path().join("ws");
    let cas_p = tmp.path().join("cas");
    let src_p = tmp.path().join("src");
    let outside_p = tmp.path().join("outside");
    for d in [&ws_p, &cas_p, &src_p, &outside_p] {
        fs::create_dir_all(d).unwrap();
    }
    fs::write(outside_p.join("secret.txt"), "secret\n").unwrap();

    let ws = SafeDir::open_root(&ws_p).unwrap();
    let cas = SafeDir::open_root(&cas_p).unwrap();
    let src = SafeDir::open_root(&src_p).unwrap();

    let good_bytes = b"good\n";
    let good_sha = hash_blob(good_bytes);
    fs::write(ws_p.join("keep.txt"), good_bytes).unwrap();

    // 1. Invalid `InTargetParent` prefixes rejected cleanly.
    for bad_prefix in [
        "",
        ".",
        "..",
        "a/b",
        "../x",
        "bad\0",
        "bad\\x",
        &"p".repeat(224),
    ] {
        let err = apply_delta_disk_with(
            &ws,
            &BlobSource::Cas(&cas),
            StageLocation::InTargetParent { prefix: bad_prefix },
            &[],
            None,
            None,
            UnignoredPutMode::RequireExistingMatch,
        )
        .unwrap_err();
        assert!(
            matches!(err, LenrekError::Invalid(_)),
            "expected Invalid for prefix `{bad_prefix:?}`, got {err:?}"
        );
    }

    // 2. `.lenrek` target rejected.
    let err_store = apply_delta_disk_with(
        &ws,
        &BlobSource::Cas(&cas),
        StageLocation::InTargetParent {
            prefix: ".len-stage",
        },
        &[DeltaEntry {
            path: ".lenrek/HEAD".into(),
            old: None,
            new: Some(Entry::File {
                sha256: good_sha.clone(),
                exec: false,
            }),
        }],
        None,
        None,
        UnignoredPutMode::RequireExistingMatch,
    )
    .unwrap_err();
    assert!(matches!(err_store, LenrekError::Tampered(_)));

    // 3. Corrupted CAS blob rejected and temp cleaned up.
    fs::write(cas_p.join(&good_sha), b"corrupt-cas\n").unwrap();
    let err_cas = apply_delta_disk_with(
        &ws,
        &BlobSource::Cas(&cas),
        StageLocation::InTargetParent {
            prefix: ".len-stage",
        },
        &[DeltaEntry {
            path: "keep.txt".into(),
            old: Some(Entry::File {
                sha256: good_sha.clone(),
                exec: false,
            }),
            new: Some(Entry::File {
                sha256: good_sha.clone(),
                exec: false,
            }),
        }],
        None,
        None,
        UnignoredPutMode::RequireExistingMatch,
    )
    .unwrap_err();
    assert!(matches!(err_cas, LenrekError::Tampered(_)));
    assert_eq!(fs::read(ws_p.join("keep.txt")).unwrap(), good_bytes);
    assert_no_temp_leftovers(&ws_p, Some(".len-stage."));

    // 4. BlobSource::Dir tampered file, tampered symlink, missing symlink, non-symlink, FIFO, and symlink parent.
    fs::write(src_p.join("keep.txt"), b"wrong-dir-bytes\n").unwrap();
    let err_dir_hash = apply_delta_disk_with(
        &ws,
        &BlobSource::Dir(&src),
        StageLocation::InTargetParent {
            prefix: ".len-stage",
        },
        &[DeltaEntry {
            path: "keep.txt".into(),
            old: Some(Entry::File {
                sha256: good_sha.clone(),
                exec: false,
            }),
            new: Some(Entry::File {
                sha256: good_sha.clone(),
                exec: false,
            }),
        }],
        None,
        None,
        UnignoredPutMode::RequireExistingMatch,
    )
    .unwrap_err();
    assert!(matches!(err_dir_hash, LenrekError::Tampered(_)));
    assert_eq!(fs::read(ws_p.join("keep.txt")).unwrap(), good_bytes);
    assert_no_temp_leftovers(&ws_p, Some(".len-stage."));

    // Tampered symlink target in BlobSource::Dir.
    symlink("evil-target", src_p.join("sym_bad")).unwrap();
    let err_sym_mismatch = apply_delta_disk_with(
        &ws,
        &BlobSource::Dir(&src),
        StageLocation::InTargetParent {
            prefix: ".len-stage",
        },
        &[DeltaEntry {
            path: "sym_bad".into(),
            old: None,
            new: Some(Entry::Symlink {
                target: "good-target".into(),
            }),
        }],
        None,
        None,
        UnignoredPutMode::RequireExistingMatch,
    )
    .unwrap_err();
    assert!(matches!(err_sym_mismatch, LenrekError::Tampered(_)));
    assert!(!ws_p.join("sym_bad").exists());

    // Missing symlink in BlobSource::Dir.
    let err_sym_missing = apply_delta_disk_with(
        &ws,
        &BlobSource::Dir(&src),
        StageLocation::InTargetParent {
            prefix: ".len-stage",
        },
        &[DeltaEntry {
            path: "sym_missing".into(),
            old: None,
            new: Some(Entry::Symlink {
                target: "good-target".into(),
            }),
        }],
        None,
        None,
        UnignoredPutMode::RequireExistingMatch,
    )
    .unwrap_err();
    assert!(matches!(err_sym_missing, LenrekError::Tampered(_)));

    // Regular file instead of symlink in BlobSource::Dir.
    fs::write(src_p.join("not_a_sym"), b"reg").unwrap();
    let err_not_sym = apply_delta_disk_with(
        &ws,
        &BlobSource::Dir(&src),
        StageLocation::InTargetParent {
            prefix: ".len-stage",
        },
        &[DeltaEntry {
            path: "not_a_sym".into(),
            old: None,
            new: Some(Entry::Symlink {
                target: "good-target".into(),
            }),
        }],
        None,
        None,
        UnignoredPutMode::RequireExistingMatch,
    )
    .unwrap_err();
    assert!(matches!(err_not_sym, LenrekError::Tampered(_)));

    // FIFO in BlobSource::Dir does not hang and is refused as Invalid.
    rustix::fs::mknodat(
        &src.fd,
        "fifo_src",
        rustix::fs::FileType::Fifo,
        rustix::fs::Mode::from_bits_truncate(0o600),
        0,
    )
    .unwrap();
    let err_fifo = apply_delta_disk_with(
        &ws,
        &BlobSource::Dir(&src),
        StageLocation::InTargetParent {
            prefix: ".len-stage",
        },
        &[DeltaEntry {
            path: "fifo_src".into(),
            old: None,
            new: Some(Entry::File {
                sha256: good_sha.clone(),
                exec: false,
            }),
        }],
        None,
        None,
        UnignoredPutMode::RequireExistingMatch,
    )
    .unwrap_err();
    assert!(matches!(err_fifo, LenrekError::Invalid(_)));

    // Symlinked parent directory in BlobSource::Dir is refused.
    symlink(&outside_p, src_p.join("symdir")).unwrap();
    let err_symdir = apply_delta_disk_with(
        &ws,
        &BlobSource::Dir(&src),
        StageLocation::InTargetParent {
            prefix: ".len-stage",
        },
        &[DeltaEntry {
            path: "symdir/secret.txt".into(),
            old: None,
            new: Some(Entry::File {
                sha256: hash_blob(b"secret\n"),
                exec: false,
            }),
        }],
        None,
        None,
        UnignoredPutMode::RequireExistingMatch,
    )
    .unwrap_err();
    assert!(matches!(
        err_symdir,
        LenrekError::Io(_) | LenrekError::Invalid(_)
    ));
    assert!(!ws_p.join("symdir/secret.txt").exists());
    assert_no_temp_leftovers(&ws_p, Some(".len-stage."));

    // 5. UnignoredPutMode::RequireExistingMatch rejects missing newly un-ignored entry,
    //    while PreserveIfMatchingOrRestore restores it from CAS.
    let mut c1 = LawConfig::default();
    c1.ignore_names.push("ignored.txt".into());
    let restore_bytes = b"restored-unignored\n";
    let restore_sha = hash_blob(restore_bytes);
    fs::write(cas_p.join(&restore_sha), restore_bytes).unwrap();
    let unign_delta = [DeltaEntry {
        path: "ignored.txt".into(),
        old: None,
        new: Some(Entry::File {
            sha256: restore_sha,
            exec: false,
        }),
    }];
    let err_req = apply_delta_disk_with(
        &ws,
        &BlobSource::Cas(&cas),
        StageLocation::InTargetParent {
            prefix: ".len-stage",
        },
        &unign_delta,
        Some(&c1),
        None,
        UnignoredPutMode::RequireExistingMatch,
    )
    .unwrap_err();
    assert!(matches!(err_req, LenrekError::Rejected(_)));
    assert!(!ws_p.join("ignored.txt").exists());

    apply_delta_disk_with(
        &ws,
        &BlobSource::Cas(&cas),
        StageLocation::InTargetParent {
            prefix: ".len-stage",
        },
        &unign_delta,
        Some(&c1),
        None,
        UnignoredPutMode::PreserveIfMatchingOrRestore,
    )
    .unwrap();
    assert_eq!(fs::read(ws_p.join("ignored.txt")).unwrap(), restore_bytes);
    assert_no_temp_leftovers(&ws_p, Some(".len-stage."));
}
