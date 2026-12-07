use crate::kernel::{
    DeltaEntry, EntryState, LenrekError, Manifest, ProofNode, Result, encode_manifest,
    invert_delta, load_verified_blob, normalize_rel_path, read_regular_bytes, scan_manifest,
    store_root, world_hash,
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::fs::{self, File, OpenOptions};
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_SEQ: AtomicU64 = AtomicU64::new(1);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum JournalKind {
    Commit,
    Revert,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct JournalEntry {
    pub schema_version: u32,
    pub kind: JournalKind,
    pub target_head: Option<String>,
    pub expected_before: String,
    pub expected_after: String,
    pub delta: Vec<DeltaEntry>,
}

pub struct StoreLock {
    _file: File,
}

pub fn lock_store(ws: &Path) -> Result<StoreLock> {
    let root = store_root(ws);
    for sub in ["objects/blobs", "objects/trees", "objects/nodes"] {
        fs::create_dir_all(root.join(sub))?;
    }
    let file = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(root.join("LOCK"))?;
    #[cfg(unix)]
    {
        use rustix::fs::{FlockOperation, flock};
        flock(&file, FlockOperation::LockExclusive)
            .map_err(|e| std::io::Error::from_raw_os_error(e.raw_os_error()))?;
    }
    Ok(StoreLock { _file: file })
}

pub fn write_atomic_fsync(path: &Path, bytes: &[u8], mode: u32) -> Result<()> {
    let parent = path
        .parent()
        .ok_or_else(|| LenrekError::Io("missing parent".into()))?;
    fs::create_dir_all(parent)?;
    let tmp = parent.join(format!(
        ".lenrek-tmp-{}-{}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(mode & 0o777);
    }
    let mut f = opts.open(&tmp)?;
    f.write_all(bytes)?;
    f.sync_all()?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&tmp, fs::Permissions::from_mode(mode & 0o777))?;
    }
    fs::rename(&tmp, path)?;
    if let Ok(d) = File::open(parent) {
        let _ = d.sync_all();
    }
    Ok(())
}

pub fn recover_journal_if_present(ws: &Path) -> Result<bool> {
    let jpath = store_root(ws).join("JOURNAL");
    match fs::symlink_metadata(&jpath) {
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(e.into()),
        Ok(m) if m.file_type().is_symlink() || !m.file_type().is_file() => {
            return Err(LenrekError::Tampered("JOURNAL not file".into()));
        }
        Ok(_) => {}
    }
    let _lock = lock_store(ws)?;
    let entry: JournalEntry = serde_json::from_str(&fs::read_to_string(&jpath)?)
        .map_err(|e| LenrekError::Tampered(format!("corrupt JOURNAL: {e}")))?;
    if world_hash(&scan_manifest(ws)?) == entry.expected_after {
        commit_head_file(ws, entry.target_head.as_deref())?;
    } else {
        for d in &entry.delta {
            apply_entry_state(ws, &d.path, d.before.as_ref())?;
        }
        prune_empty_dirs(ws, &entry.delta);
        if world_hash(&scan_manifest(ws)?) != entry.expected_before {
            return Err(LenrekError::Tampered("WAL recovery mismatch".into()));
        }
    }
    fs::remove_file(&jpath)?;
    if let Ok(d) = File::open(store_root(ws)) {
        let _ = d.sync_all();
    }
    Ok(true)
}

fn ensure_safe_parents(ws: &Path, norm_rel: &str) -> Result<PathBuf> {
    let mut cur = ws.to_path_buf();
    let parts: Vec<&str> = norm_rel.split('/').collect();
    for comp in &parts[..parts.len().saturating_sub(1)] {
        cur.push(comp);
        match fs::symlink_metadata(&cur) {
            Ok(m) if m.file_type().is_symlink() => {
                return Err(LenrekError::Tampered(format!(
                    "symlink parent directory refused: {}",
                    cur.display()
                )));
            }
            Ok(m) if !m.is_dir() => {
                return Err(LenrekError::Tampered(format!(
                    "non-directory parent refused: {}",
                    cur.display()
                )));
            }
            Ok(_) => {}
            Err(e) if e.kind() == ErrorKind::NotFound => {}
            Err(e) => return Err(e.into()),
        }
    }
    Ok(ws.join(norm_rel))
}

fn apply_entry_state(ws: &Path, rel: &str, target: Option<&EntryState>) -> Result<()> {
    let norm = normalize_rel_path(rel)?;
    let full = ensure_safe_parents(ws, &norm)?;
    match target {
        None => match fs::symlink_metadata(&full) {
            Err(e) if e.kind() == ErrorKind::NotFound => Ok(()),
            Err(e) => Err(e.into()),
            Ok(_) => Ok(fs::remove_file(&full)?),
        },
        Some(EntryState::File { mode, sha256 }) => {
            let bytes = load_verified_blob(ws, sha256)?;
            if fs::symlink_metadata(&full).is_ok_and(|m| m.file_type().is_symlink()) {
                fs::remove_file(&full)?;
            }
            write_atomic_fsync(&full, &bytes, *mode)
        }
        Some(EntryState::Symlink { target }) => {
            if let Some(p) = full.parent() {
                fs::create_dir_all(p)?;
            }
            let tmp = full.with_file_name(format!(
                ".lenrek-sym-{}-{}",
                std::process::id(),
                TMP_SEQ.fetch_add(1, Ordering::Relaxed)
            ));
            #[cfg(unix)]
            std::os::unix::fs::symlink(target, &tmp)?;
            #[cfg(not(unix))]
            return Err(LenrekError::Invalid("symlinks unsupported".into()));
            fs::rename(&tmp, &full)?;
            if let Some(p) = full.parent().and_then(|p| File::open(p).ok()) {
                let _ = p.sync_all();
            }
            Ok(())
        }
    }
}

fn prune_empty_dirs(ws: &Path, delta: &[DeltaEntry]) {
    let mut dirs = BTreeSet::new();
    for d in delta {
        let mut cur = PathBuf::from(&d.path);
        while let Some(p) = cur.parent().filter(|p| !p.as_os_str().is_empty()) {
            dirs.insert(p.to_path_buf());
            cur = p.to_path_buf();
        }
    }
    for rel in dirs.into_iter().rev() {
        let _ = fs::remove_dir(ws.join(rel));
    }
}

fn store_blob(ws: &Path, src: &Path, sha256: &str) -> Result<()> {
    let dst = store_root(ws).join("objects/blobs").join(sha256);
    if dst.exists() {
        let _ = load_verified_blob(ws, sha256)?;
        return Ok(());
    }
    write_atomic_fsync(&dst, &read_regular_bytes(src)?, 0o444)
}

fn commit_head_file(ws: &Path, head: Option<&str>) -> Result<()> {
    let hp = store_root(ws).join("HEAD");
    match head {
        Some(id) => write_atomic_fsync(&hp, format!("{id}\n").as_bytes(), 0o644),
        None => match fs::remove_file(&hp) {
            Err(e) if e.kind() == ErrorKind::NotFound => Ok(()),
            r => r.map_err(Into::into),
        },
    }
}

pub fn persist_commit(
    ws: &Path,
    node: &ProofNode,
    m_before: &Manifest,
    m_after: &Manifest,
    shadow_after: &Path,
) -> Result<()> {
    let _lock = lock_store(ws)?;
    if node.parent.is_none() {
        for (rel, st) in m_before {
            if let EntryState::File { sha256, .. } = st {
                store_blob(ws, &ws.join(rel), sha256)?;
            }
        }
        write_atomic_fsync(
            &store_root(ws)
                .join("objects/trees")
                .join(&node.world_before),
            &encode_manifest(m_before),
            0o444,
        )?;
    }
    for (rel, st) in m_after {
        if let EntryState::File { sha256, .. } = st
            && (node.parent.is_none()
                || !store_root(ws).join("objects/blobs").join(sha256).exists())
        {
            store_blob(ws, &shadow_after.join(rel), sha256)?;
        }
    }
    for d in &node.delta {
        if let Some(EntryState::File { sha256, .. }) = &d.before {
            store_blob(ws, &ws.join(&d.path), sha256)?;
        }
        if let Some(EntryState::File { sha256, .. }) = &d.after {
            store_blob(ws, &shadow_after.join(&d.path), sha256)?;
        }
    }
    write_atomic_fsync(
        &store_root(ws).join("objects/trees").join(&node.world_after),
        &encode_manifest(m_after),
        0o444,
    )?;
    write_atomic_fsync(
        &store_root(ws)
            .join("objects/nodes")
            .join(format!("{}.json", node.id)),
        &serde_json::to_vec_pretty(node).map_err(|e| LenrekError::Io(e.to_string()))?,
        0o444,
    )?;

    let jpath = store_root(ws).join("JOURNAL");
    let journal = JournalEntry {
        schema_version: 1,
        kind: JournalKind::Commit,
        target_head: Some(node.id.clone()),
        expected_before: node.world_before.clone(),
        expected_after: node.world_after.clone(),
        delta: node.delta.clone(),
    };
    write_atomic_fsync(
        &jpath,
        &serde_json::to_vec_pretty(&journal).map_err(|e| LenrekError::Io(e.to_string()))?,
        0o600,
    )?;

    for d in &node.delta {
        apply_entry_state(ws, &d.path, d.after.as_ref())?;
    }
    prune_empty_dirs(ws, &node.delta);
    if world_hash(&scan_manifest(ws)?) != node.world_after {
        for d in &node.delta {
            apply_entry_state(ws, &d.path, d.before.as_ref())?;
        }
        let _ = fs::remove_file(&jpath);
        return Err(LenrekError::Tampered("post-commit world mismatch".into()));
    }
    commit_head_file(ws, Some(&node.id))?;
    fs::remove_file(&jpath)?;
    Ok(())
}

pub fn persist_revert(ws: &Path, head: &ProofNode) -> Result<()> {
    let _lock = lock_store(ws)?;
    for d in &head.delta {
        if let Some(EntryState::File { sha256, .. }) = &d.before {
            load_verified_blob(ws, sha256)?;
        }
    }
    let jpath = store_root(ws).join("JOURNAL");
    let journal = JournalEntry {
        schema_version: 1,
        kind: JournalKind::Revert,
        target_head: head.parent.clone(),
        expected_before: head.world_after.clone(),
        expected_after: head.world_before.clone(),
        delta: invert_delta(&head.delta),
    };
    write_atomic_fsync(
        &jpath,
        &serde_json::to_vec_pretty(&journal).map_err(|e| LenrekError::Io(e.to_string()))?,
        0o600,
    )?;
    for d in &head.delta {
        apply_entry_state(ws, &d.path, d.before.as_ref())?;
    }
    prune_empty_dirs(ws, &head.delta);
    if world_hash(&scan_manifest(ws)?) != head.world_before {
        return Err(LenrekError::Tampered("revert mismatch".into()));
    }
    commit_head_file(ws, head.parent.as_deref())?;
    fs::remove_file(&jpath)?;
    Ok(())
}
