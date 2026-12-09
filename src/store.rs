use crate::fs::{
    MAX_CONFIG_BYTES, MAX_HEAD_BYTES, MAX_METADATA_JSON_BYTES, SafeDir, UnignoredPutMode,
    apply_delta_disk, fsync_dir_fd, lock_exclusive, lock_shared_existing, preflight_delta_disk,
    read_dir_names, reap_atomic_tmp_files_in, reap_dead_leased_dirs_in, reap_stage_files_in,
    store_blob_streaming, sync_preserved_live_entry, write_atomic_fsync,
};
use crate::kernel::{
    AdmittedStep, CONFIG_FILE, Delta, DeltaEntry, Entry, LawConfig, LawSpec, LenrekError,
    ProofNode, Result, STORE_DIR, StepKind, Tree, VerifiedChain, hash_blob, invert, is_ignored,
    is_valid_hex64, project, validate_law, verify_cas, verify_chain, verify_genesis_cas,
    verify_newly_unignored_sources,
};
use rustix::fd::OwnedFd;
use rustix::fs::{AtFlags, unlinkat};
use serde::{Deserialize, Serialize};
use std::collections::HashSet;
use std::path::Path;

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WalEntry {
    pub target_head: Option<String>,
    pub delta: Delta,
}

pub fn parse_law_toml(raw: &str) -> Result<LawSpec> {
    if raw.starts_with('\u{feff}') {
        return Err(LenrekError::Invalid(format!(
            "invalid {CONFIG_FILE}: UTF-8 BOM disallowed"
        )));
    }
    let val: toml::Value = toml::from_str(raw)
        .map_err(|e| LenrekError::Invalid(format!("invalid {CONFIG_FILE}: {e}")))?;
    let root = val.as_table().ok_or_else(|| {
        LenrekError::Invalid(format!("invalid {CONFIG_FILE}: root must be table"))
    })?;
    if let Some(law_v) = root.get("law") {
        let law_tbl = law_v.as_table().ok_or_else(|| {
            LenrekError::Invalid(format!("invalid {CONFIG_FILE}: [law] must be table"))
        })?;
        if let Some(col_v) = law_tbl.get("collapse")
            && !col_v.is_str()
        {
            return Err(LenrekError::Invalid(format!(
                "invalid {CONFIG_FILE}: [law].collapse must be string"
            )));
        }
    }
    if let Some(invs_v) = root.get("invariant") {
        let invs = invs_v.as_array().ok_or_else(|| {
            LenrekError::Invalid(format!("invalid {CONFIG_FILE}: invariant must be array"))
        })?;
        if invs.iter().any(|item| !item.is_table()) {
            return Err(LenrekError::Invalid(format!(
                "invalid {CONFIG_FILE}: each [[invariant]] must be table"
            )));
        }
    }
    let spec: LawSpec = toml::from_str(raw)
        .map_err(|e| LenrekError::Invalid(format!("invalid {CONFIG_FILE}: {e}")))?;
    validate_law(spec)
}

fn scan_workspace_dir(dir: &SafeDir) -> Result<(Tree, LawSpec)> {
    let cfg_bytes = dir
        .read_file_bytes_limited(CONFIG_FILE, MAX_CONFIG_BYTES)
        .map_err(|e| LenrekError::Invalid(format!("reading {CONFIG_FILE}: {e}")))?;
    let cfg_str = std::str::from_utf8(&cfg_bytes)
        .map_err(|_| LenrekError::Invalid(format!("non-UTF-8 {CONFIG_FILE}")))?;
    let spec = parse_law_toml(cfg_str)?;
    let tree = dir.scan_tree(&spec.law)?;
    if let Some(Entry::File { sha256, .. }) = tree.get(CONFIG_FILE) {
        if *sha256 != hash_blob(&cfg_bytes) {
            return Err(LenrekError::Invalid(format!(
                "{CONFIG_FILE} modified during scan"
            )));
        }
    } else {
        return Err(LenrekError::Invalid(format!(
            "missing {CONFIG_FILE} in scan"
        )));
    }
    Ok((tree, spec))
}

pub fn scan_workspace(ws_path: &Path) -> Result<(SafeDir, Tree, LawSpec)> {
    let dir = SafeDir::open_root(ws_path)?;
    let (tree, spec) = scan_workspace_dir(&dir)?;
    Ok((dir, tree, spec))
}

pub fn ensure_store_dirs(ws: &SafeDir) -> Result<(SafeDir, SafeDir, SafeDir, SafeDir)> {
    let store = ws.ensure_subdir(STORE_DIR, 0o700)?;
    let objs = store.ensure_subdir("objects", 0o700)?;
    let nodes = store.ensure_subdir("nodes", 0o700)?;
    let tmp = store.ensure_subdir("tmp", 0o700)?;
    Ok((store, objs, nodes, tmp))
}

fn open_store_readonly(ws: &SafeDir) -> Result<SafeDir> {
    match ws.open_subdir(STORE_DIR) {
        Ok(d) => Ok(d),
        Err(e) => {
            if ws.leaf_kind_nofollow(STORE_DIR)?.is_none() {
                return Err(LenrekError::Invalid(
                    "missing .lenrek/ store (run `lenrek init`)".into(),
                ));
            }
            Err(LenrekError::Tampered(format!(
                "invalid .lenrek/ store: {e}"
            )))
        }
    }
}

pub fn open_store_dirs(ws: &SafeDir) -> Result<(SafeDir, SafeDir, SafeDir, SafeDir)> {
    let store = open_store_readonly(ws)?;
    let objs = store
        .open_subdir("objects")
        .map_err(|e| LenrekError::Tampered(format!("invalid .lenrek/objects/: {e}")))?;
    let nodes = store
        .open_subdir("nodes")
        .map_err(|e| LenrekError::Tampered(format!("invalid .lenrek/nodes/: {e}")))?;
    let tmp = store
        .open_subdir("tmp")
        .map_err(|e| LenrekError::Tampered(format!("invalid .lenrek/tmp/: {e}")))?;
    Ok((store, objs, nodes, tmp))
}

pub fn has_store(ws_path: &Path) -> bool {
    ws_path.join(STORE_DIR).is_dir()
}

pub fn has_wal_entry(ws_path: &Path) -> Result<bool> {
    let ws = SafeDir::open_root(ws_path)?;
    let store = ws.open_subdir(STORE_DIR)?;
    Ok(store.leaf_kind_nofollow("WAL")?.is_some())
}

pub fn read_head_from_store(store: &SafeDir) -> Result<Option<String>> {
    let Some(bytes) = store.read_file_bytes_opt_limited("HEAD", MAX_HEAD_BYTES)? else {
        return Ok(None);
    };
    let s = std::str::from_utf8(&bytes)
        .map_err(|_| LenrekError::Tampered("non-UTF-8 HEAD".into()))?
        .trim()
        .to_string();
    if !is_valid_hex64(&s) {
        return Err(LenrekError::Tampered("corrupt HEAD".into()));
    }
    Ok(Some(s))
}

fn validate_metrics_json_shape(v: &serde_json::Value) -> Result<()> {
    let obj = v
        .as_object()
        .ok_or_else(|| LenrekError::Tampered("corrupt node json: metrics must be object".into()))?;
    if obj.len() != 2
        || !obj.get("energy").is_some_and(serde_json::Value::is_u64)
        || !obj
            .get("passed")
            .and_then(serde_json::Value::as_array)
            .is_some_and(|a| a.iter().all(serde_json::Value::is_string))
    {
        return Err(LenrekError::Tampered(
            "corrupt node json: invalid metrics shape".into(),
        ));
    }
    Ok(())
}

fn validate_entry_json_shape(v: &serde_json::Value) -> Result<()> {
    if v.is_null() {
        return Ok(());
    }
    let obj = v
        .as_object()
        .ok_or_else(|| LenrekError::Tampered("corrupt node json: entry must be object".into()))?;
    match obj.get("type").and_then(serde_json::Value::as_str) {
        Some("file")
            if obj.len() == 3
                && obj.get("sha256").is_some_and(serde_json::Value::is_string)
                && obj.get("exec").is_some_and(serde_json::Value::is_boolean) =>
        {
            Ok(())
        }
        Some("symlink")
            if obj.len() == 2 && obj.get("target").is_some_and(serde_json::Value::is_string) =>
        {
            Ok(())
        }
        _ => Err(LenrekError::Tampered(
            "corrupt node json: invalid entry shape".into(),
        )),
    }
}

fn validate_node_json_shape(v: &serde_json::Value) -> Result<()> {
    const REQ: &[&str] = &[
        "version",
        "kind",
        "parent",
        "w1",
        "w2",
        "l1",
        "l2",
        "before",
        "after",
        "confirmation",
        "delta",
        "node_hash",
    ];
    let obj = v
        .as_object()
        .ok_or_else(|| LenrekError::Tampered("corrupt node json: root must be object".into()))?;
    for k in REQ {
        if !obj.contains_key(*k) {
            return Err(LenrekError::Tampered(format!(
                "corrupt node json: missing key `{k}`"
            )));
        }
    }
    for k in obj.keys() {
        if k != "message" && !REQ.contains(&k.as_str()) {
            return Err(LenrekError::Tampered(format!(
                "corrupt node json: unknown key `{k}`"
            )));
        }
    }
    if !obj.get("version").is_some_and(serde_json::Value::is_u64)
        || !obj.get("kind").is_some_and(serde_json::Value::is_string)
        || !obj
            .get("parent")
            .is_some_and(|p| p.is_null() || p.is_string())
        || obj
            .get("message")
            .is_some_and(|m| !m.is_null() && !m.is_string())
        || !obj
            .get("confirmation")
            .is_some_and(serde_json::Value::is_string)
    {
        return Err(LenrekError::Tampered(
            "corrupt node json: invalid header field type".into(),
        ));
    }
    for h in ["w1", "w2", "l1", "l2", "node_hash"] {
        if !obj.get(h).is_some_and(serde_json::Value::is_string) {
            return Err(LenrekError::Tampered(format!(
                "corrupt node json: `{h}` must be string"
            )));
        }
    }
    let before = &obj["before"];
    if !before.is_null() {
        validate_metrics_json_shape(before)?;
    }
    validate_metrics_json_shape(&obj["after"])?;
    let delta = obj["delta"]
        .as_array()
        .ok_or_else(|| LenrekError::Tampered("corrupt node json: delta must be array".into()))?;
    for d in delta {
        let do_obj = d.as_object().ok_or_else(|| {
            LenrekError::Tampered("corrupt node json: delta item must be object".into())
        })?;
        if do_obj.len() != 3
            || !do_obj.get("path").is_some_and(serde_json::Value::is_string)
            || !do_obj.contains_key("old")
            || !do_obj.contains_key("new")
        {
            return Err(LenrekError::Tampered(
                "corrupt node json: invalid delta item shape".into(),
            ));
        }
        validate_entry_json_shape(&do_obj["old"])?;
        validate_entry_json_shape(&do_obj["new"])?;
    }
    Ok(())
}

pub fn load_node(nodes: &SafeDir, hash: &str) -> Result<ProofNode> {
    if !is_valid_hex64(hash) {
        return Err(LenrekError::Tampered("invalid node hash".into()));
    }
    let bytes =
        match nodes.read_file_bytes_opt_limited(&format!("{hash}.json"), MAX_METADATA_JSON_BYTES) {
            Ok(Some(b)) => b,
            Ok(None) => {
                return Err(LenrekError::Tampered(format!(
                    "missing node `{}`",
                    &hash[..12]
                )));
            }
            Err(LenrekError::Tampered(m)) => return Err(LenrekError::Tampered(m)),
            Err(e) => {
                return Err(LenrekError::Tampered(format!(
                    "corrupt node `{}`: {e}",
                    &hash[..12]
                )));
            }
        };
    let val: serde_json::Value = serde_json::from_slice(&bytes)
        .map_err(|e| LenrekError::Tampered(format!("corrupt node json: {e}")))?;
    validate_node_json_shape(&val)?;
    let node: ProofNode = serde_json::from_slice(&bytes)
        .map_err(|e| LenrekError::Tampered(format!("corrupt node json: {e}")))?;
    if node.node_hash != hash {
        return Err(LenrekError::Tampered("node filename/hash mismatch".into()));
    }
    node.verify_hash()?;
    Ok(node)
}

pub fn resolve_node_hash(nodes: &SafeDir, head: &str, prefix: Option<&str>) -> Result<String> {
    let Some(p) = prefix else {
        return Ok(head.to_string());
    };
    if is_valid_hex64(p) {
        return Ok(p.to_string());
    }
    if p.len() < 4 || !p.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(LenrekError::Usage(format!("invalid node prefix `{p}`")));
    }
    let low = p.to_ascii_lowercase();
    let hits: Vec<String> = read_dir_names(&nodes.fd)?
        .into_iter()
        .filter_map(|n| {
            n.strip_suffix(".json")
                .filter(|s| s.starts_with(&low))
                .map(str::to_string)
        })
        .collect();
    match hits.as_slice() {
        [one] => Ok(one.clone()),
        [] => Err(LenrekError::Invalid(format!("node `{p}` not found"))),
        _ => Err(LenrekError::Invalid(format!("ambiguous node prefix `{p}`"))),
    }
}

pub fn walk_chronological(store: &SafeDir, nodes: &SafeDir) -> Result<Vec<ProofNode>> {
    let head = read_head_from_store(store)?.ok_or_else(|| {
        LenrekError::Invalid(
            "repository not initialized (`HEAD` missing; run `lenrek init`)".into(),
        )
    })?;
    let mut rev = Vec::new();
    let mut seen = HashSet::new();
    let mut cur = Some(head);
    while let Some(id) = cur {
        if !seen.insert(id.clone()) {
            return Err(LenrekError::Tampered("cycle in proof chain".into()));
        }
        let n = load_node(nodes, &id)?;
        cur = n.parent.clone();
        rev.push(n);
    }
    rev.reverse();
    Ok(rev)
}

fn load_verified_snapshot_locked(
    ws: &SafeDir,
    store: &SafeDir,
) -> Result<(SafeDir, SafeDir, Vec<ProofNode>, VerifiedChain)> {
    if rustix::fs::statat(&store.fd, "WAL", AtFlags::SYMLINK_NOFOLLOW).is_ok() {
        return Err(LenrekError::Tampered(
            "unresolved .lenrek/WAL present".into(),
        ));
    }
    let objs = store
        .open_subdir("objects")
        .map_err(|e| LenrekError::Tampered(format!("invalid .lenrek/objects/: {e}")))?;
    let nodes_dir = store
        .open_subdir("nodes")
        .map_err(|e| LenrekError::Tampered(format!("invalid .lenrek/nodes/: {e}")))?;
    let (live_u, live_law) = scan_workspace_dir(ws)?;
    let chain = walk_chronological(store, &nodes_dir)?;
    let verified = verify_chain(
        &chain,
        |sha| objs.verify_blob_file(sha),
        |sha| {
            objs.read_file_bytes_limited(sha, MAX_CONFIG_BYTES)
                .map_err(|e| {
                    LenrekError::Tampered(format!(
                        "reading config blob `{}`: {e}",
                        &sha[..12.min(sha.len())]
                    ))
                })
        },
        parse_law_toml,
        &live_u,
        &live_law,
    )?;
    Ok((objs, nodes_dir, chain, verified))
}

pub fn load_verified_snapshot(
    ws_path: &Path,
) -> Result<(SafeDir, SafeDir, SafeDir, Vec<ProofNode>, VerifiedChain)> {
    let ws = SafeDir::open_root(ws_path)?;
    let store = open_store_readonly(&ws)?;
    // Hold LOCK_SH on existing LOCK (O_RDONLY, no-create) across the entire snapshot.
    let _shared_lock = lock_shared_existing(&store, "LOCK")?;
    let (objs, nodes_dir, chain, verified) = load_verified_snapshot_locked(&ws, &store)?;
    Ok((ws, objs, nodes_dir, chain, verified))
}

pub fn load_verified_baseline(
    ws_path: &Path,
) -> Result<(SafeDir, SafeDir, SafeDir, VerifiedChain)> {
    let (ws, objs, nodes_dir, _, verified) = load_verified_snapshot(ws_path)?;
    Ok((ws, objs, nodes_dir, verified))
}

fn parse_config_blob(objs: &SafeDir, entry: &Option<Entry>, which: &str) -> Result<LawConfig> {
    let Some(Entry::File { sha256, .. }) = entry else {
        return Err(LenrekError::Tampered(format!(
            "delta {which} removes or symlinks lenrek.toml"
        )));
    };
    let bytes = objs
        .read_file_bytes_limited(sha256, MAX_CONFIG_BYTES)
        .map_err(|e| LenrekError::Tampered(format!("reading {which} lenrek.toml blob: {e}")))?;
    if hash_blob(&bytes) != *sha256 {
        return Err(LenrekError::Tampered(format!(
            "corrupt {which} lenrek.toml blob `{}`",
            &sha256[..12.min(sha256.len())]
        )));
    }
    let raw = std::str::from_utf8(&bytes)
        .map_err(|_| LenrekError::Tampered(format!("non-UTF-8 {which} lenrek.toml")))?;
    let spec = parse_law_toml(raw).map_err(|e| match e {
        LenrekError::Invalid(m) => LenrekError::Tampered(m),
        other => other,
    })?;
    Ok(spec.law)
}

fn derive_delta_laws(
    objs: &SafeDir,
    delta: &[DeltaEntry],
) -> Result<(Option<LawConfig>, Option<LawConfig>)> {
    let Some(d) = delta.iter().find(|d| d.path == CONFIG_FILE) else {
        return Ok((None, None));
    };
    let src = if d.old.is_some() {
        Some(parse_config_blob(objs, &d.old, "source")?)
    } else {
        None
    };
    let dst = Some(parse_config_blob(objs, &d.new, "target")?);
    Ok((src, dst))
}

fn derive_next_law_from_dir(
    src_tree_dir: &SafeDir,
    delta: &[DeltaEntry],
    fallback: &LawConfig,
) -> Result<LawConfig> {
    let Some(d) = delta.iter().find(|d| d.path == CONFIG_FILE) else {
        return Ok(fallback.clone());
    };
    let Some(Entry::File { sha256, .. }) = &d.new else {
        return Err(LenrekError::Tampered(
            "delta removes or symlinks lenrek.toml".into(),
        ));
    };
    let bytes = src_tree_dir.read_file_bytes_limited(CONFIG_FILE, MAX_CONFIG_BYTES)?;
    if hash_blob(&bytes) != *sha256 {
        return Err(LenrekError::Tampered(
            "source lenrek.toml digest mismatch before commit".into(),
        ));
    }
    let raw = std::str::from_utf8(&bytes)
        .map_err(|_| LenrekError::Tampered("non-UTF-8 target lenrek.toml".into()))?;
    Ok(parse_law_toml(raw)?.law)
}

fn ignore_rules_equal(a: &LawConfig, b: &LawConfig) -> bool {
    a.ignore_names == b.ignore_names
        && a.ignore_prefixes == b.ignore_prefixes
        && a.ignore_suffixes == b.ignore_suffixes
}

struct WalCommitTarget<'a> {
    next_head: &'a str,
    delta: &'a [DeltaEntry],
    source_law: Option<&'a LawConfig>,
    target_law: Option<&'a LawConfig>,
    unignored_put: UnignoredPutMode,
    expected_tree: &'a Tree,
    expected_w2: &'a str,
    expected_l2: &'a str,
}

fn try_rollback_and_cleanup_wal(
    ws: &SafeDir,
    store: &SafeDir,
    objs: &SafeDir,
    tmp_dir: &SafeDir,
    delta: &[DeltaEntry],
) {
    let inv = invert(delta);
    let rollback_ok = derive_delta_laws(objs, &inv)
        .and_then(|(src_law, dst_law)| {
            apply_delta_disk(
                ws,
                objs,
                tmp_dir,
                &inv,
                src_law.as_ref(),
                dst_law.as_ref(),
                UnignoredPutMode::PreserveIfMatchingOrRestore,
            )
        })
        .is_ok();
    if rollback_ok && unlinkat(&store.fd, "WAL", AtFlags::empty()).is_ok() {
        let _ = fsync_dir_fd(&store.fd, "rollback_wal:unlink");
    }
}

fn apply_wal_commit_locked(
    ws: &SafeDir,
    store: &SafeDir,
    objs: &SafeDir,
    tmp_dir: &SafeDir,
    target: WalCommitTarget<'_>,
) -> Result<()> {
    let wal = WalEntry {
        target_head: Some(target.next_head.to_string()),
        delta: target.delta.to_vec(),
    };
    let wal_bytes = serde_json::to_vec_pretty(&wal).map_err(|e| LenrekError::Io(e.to_string()))?;
    write_atomic_fsync(&store.fd, "WAL", &wal_bytes, 0o600)?;

    if let Err(e) = apply_delta_disk(
        ws,
        objs,
        tmp_dir,
        target.delta,
        target.source_law,
        target.target_law,
        target.unignored_put,
    ) {
        try_rollback_and_cleanup_wal(ws, store, objs, tmp_dir, target.delta);
        return Err(e);
    }

    let post_check = (|| -> Result<bool> {
        let (check_u, check_law) = scan_workspace_dir(ws)?;
        let (w2_t, p2_t) = project(&check_u, &check_law.law);
        Ok(&check_u == target.expected_tree
            && crate::kernel::hash_world(&w2_t)? == target.expected_w2
            && crate::kernel::hash_law(&p2_t)? == target.expected_l2)
    })();
    match post_check {
        Ok(true) => {}
        Ok(false) => {
            try_rollback_and_cleanup_wal(ws, store, objs, tmp_dir, target.delta);
            return Err(LenrekError::Tampered("post-commit world mismatch".into()));
        }
        Err(e) => {
            try_rollback_and_cleanup_wal(ws, store, objs, tmp_dir, target.delta);
            return Err(e);
        }
    }

    write_atomic_fsync(
        &store.fd,
        "HEAD",
        format!("{}\n", target.next_head).as_bytes(),
        0o644,
    )?;
    unlinkat(&store.fd, "WAL", AtFlags::empty())
        .map_err(|e| LenrekError::Io(format!("unlink WAL: {e}")))?;
    fsync_dir_fd(&store.fd, "commit_wal:unlink")?;
    Ok(())
}

fn recover_wal_locked(
    ws_path: &Path,
    ws: &SafeDir,
    store: &SafeDir,
    objs: &SafeDir,
    nodes_dir: &SafeDir,
    tmp_dir: &SafeDir,
    _lock: &OwnedFd,
) -> Result<bool> {
    reap_dead_tmp_dirs(ws_path, tmp_dir);
    reap_atomic_tmp_files_in(store);
    reap_atomic_tmp_files_in(objs);
    reap_atomic_tmp_files_in(nodes_dir);
    let Some(bytes) = store.read_file_bytes_opt_limited("WAL", MAX_METADATA_JSON_BYTES)? else {
        return Ok(false);
    };
    let wal: WalEntry = serde_json::from_slice(&bytes)
        .map_err(|e| LenrekError::Tampered(format!("corrupt WAL: {e}")))?;
    let head = read_head_from_store(store)?;
    if wal.target_head.is_some() && head == wal.target_head {
        let (source_law, target_law) = derive_delta_laws(objs, &wal.delta)?;
        apply_delta_disk(
            ws,
            objs,
            tmp_dir,
            &wal.delta,
            source_law.as_ref(),
            target_law.as_ref(),
            UnignoredPutMode::PreserveIfMatchingOrRestore,
        )?;
        // Ensure persisted HEAD entry is durably synced before unlinking WAL.
        fsync_dir_fd(&store.fd, "recover_wal:head")?;
    } else {
        let inv = invert(&wal.delta);
        let (source_law, target_law) = derive_delta_laws(objs, &inv)?;
        apply_delta_disk(
            ws,
            objs,
            tmp_dir,
            &inv,
            source_law.as_ref(),
            target_law.as_ref(),
            UnignoredPutMode::PreserveIfMatchingOrRestore,
        )?;
    }
    unlinkat(&store.fd, "WAL", AtFlags::empty())
        .map_err(|e| LenrekError::Io(format!("unlink WAL: {e}")))?;
    fsync_dir_fd(&store.fd, "recover_wal:unlink")?;
    Ok(true)
}

pub fn recover_wal_if_present(ws_path: &Path, ws: &SafeDir) -> Result<bool> {
    let (store, objs, nodes_dir, tmp_dir) = open_store_dirs(ws)?;
    let lock = lock_exclusive(&store, "LOCK")?;
    recover_wal_locked(ws_path, ws, &store, &objs, &nodes_dir, &tmp_dir, &lock)
}

fn reap_dead_tmp_dirs(ws_path: &Path, tmp_dir: &SafeDir) {
    // Reap crashed flock-leased `work-*`/`tmp-*` directories in `.lenrek/tmp` and verified external base.
    reap_dead_leased_dirs_in(&tmp_dir.fd);
    crate::sandbox::reap_external_base_if_exists(ws_path);
    // Caller holds exclusive `.lenrek/LOCK` (`LOCK_EX`), so no concurrent commit can own any
    // `stage-<pid>-<seq>` regular file or symlink in `.lenrek/tmp`.
    reap_stage_files_in(tmp_dir);
}

pub fn commit_admitted(
    ws_path: &Path,
    src_tree_dir: &SafeDir,
    admitted: &AdmittedStep,
    expected_cas: Option<(&str, &str, &str)>,
) -> Result<()> {
    let ws = SafeDir::open_root(ws_path)?;
    let (store, objs, nodes_dir, tmp_dir) = ensure_store_dirs(&ws)?;
    let lock = lock_exclusive(&store, "LOCK")?;
    if expected_cas.is_none() && store.leaf_kind_nofollow("WAL")?.is_some() {
        return Err(LenrekError::Tampered(
            "unresolved .lenrek/WAL during genesis".into(),
        ));
    }
    recover_wal_locked(ws_path, &ws, &store, &objs, &nodes_dir, &tmp_dir, &lock)?;

    let (live_u, live_law) = scan_workspace_dir(&ws)?;
    let live_head = read_head_from_store(&store)?;
    match expected_cas {
        None => verify_genesis_cas(admitted, &live_u, &live_law, live_head.as_deref())?,
        Some((ew, el, eh)) => verify_cas(ew, el, eh, &live_u, &live_law, live_head.as_deref())?,
    }

    // P3 lock-time precondition: before writing blobs, node JSON, or WAL, confirm that every
    // newly un-ignored entry in a LawStep still exists unchanged on live disk (1-to-1).
    if admitted.node.kind == StepKind::Law {
        let next_law = derive_next_law_from_dir(src_tree_dir, &admitted.node.delta, &live_law.law)?;
        if ignore_rules_equal(&live_law.law, &next_law) {
            verify_newly_unignored_sources(&admitted.node.delta, &live_law.law, &Tree::new())?;
        } else {
            let live_under_c2 = ws.scan_tree(&next_law)?;
            verify_newly_unignored_sources(&admitted.node.delta, &live_law.law, &live_under_c2)?;
        }
    }

    // Stream and verify every blob referenced by delta into objects/<sha256> before writing metadata.
    for d in &admitted.node.delta {
        if let Some(Entry::File { sha256, .. }) = &d.old {
            store_blob_streaming(&objs, &ws, &d.path, sha256)?;
        }
        if let Some(Entry::File { sha256, .. }) = &d.new {
            let src = if admitted.node.kind == StepKind::Law && is_ignored(&live_law.law, &d.path) {
                &ws
            } else {
                src_tree_dir
            };
            store_blob_streaming(&objs, src, &d.path, sha256)?;
        }
    }

    let node_json =
        serde_json::to_vec_pretty(&admitted.node).map_err(|e| LenrekError::Io(e.to_string()))?;
    write_atomic_fsync(
        &nodes_dir.fd,
        &format!("{}.json", admitted.node.node_hash),
        &node_json,
        0o444,
    )?;

    if expected_cas.is_none() {
        let (check_u, check_law) = scan_workspace_dir(&ws)?;
        let check_head = read_head_from_store(&store)?;
        verify_genesis_cas(admitted, &check_u, &check_law, check_head.as_deref())?;
        // Genesis does not rewrite live disk (`U_0` is already on disk), so durably fsync
        // every tracked live entry and its ancestor directories before publishing `HEAD`.
        for d in &admitted.node.delta {
            if let Some(expected) = &d.new
                && !sync_preserved_live_entry(&ws, &d.path, expected)?
            {
                return Err(LenrekError::Tampered(format!(
                    "genesis live entry `{}` missing or modified before HEAD publish",
                    d.path
                )));
            }
        }
        write_atomic_fsync(
            &store.fd,
            "HEAD",
            format!("{}\n", admitted.node.node_hash).as_bytes(),
            0o644,
        )?;
        return Ok(());
    }

    let (source_law, target_law) = derive_delta_laws(&objs, &admitted.node.delta)?;
    preflight_delta_disk(&ws, &admitted.node.delta, target_law.as_ref())?;
    apply_wal_commit_locked(
        &ws,
        &store,
        &objs,
        &tmp_dir,
        WalCommitTarget {
            next_head: &admitted.node.node_hash,
            delta: &admitted.node.delta,
            source_law: source_law.as_ref(),
            target_law: target_law.as_ref(),
            unignored_put: UnignoredPutMode::RequireExistingMatch,
            expected_tree: &admitted.next_tree,
            expected_w2: &admitted.node.w2,
            expected_l2: &admitted.node.l2,
        },
    )
}

type RevertPlan = (String, Delta, Option<LawConfig>, Option<LawConfig>);

fn validate_revert_plan(
    ws: &SafeDir,
    objs: &SafeDir,
    live_u: &Tree,
    live_law: &LawSpec,
    head: &ProofNode,
) -> Result<RevertPlan> {
    if head.kind == StepKind::Genesis {
        return Err(LenrekError::Rejected("cannot revert Genesis node".into()));
    }
    let parent_id = head
        .parent
        .as_deref()
        .ok_or_else(|| LenrekError::Tampered("missing parent".into()))?;
    let prev_tree = crate::kernel::apply(live_u, &invert(&head.delta))?;

    // Guard ignored-file collision on LawStep revert: refuse if any file modified or left while ignored differs from prev_tree.
    if head.kind == StepKind::Law {
        let cfg_b = match prev_tree.get(CONFIG_FILE) {
            Some(Entry::File { sha256, .. }) => {
                let raw_cfg = objs
                    .read_file_bytes_limited(sha256, MAX_CONFIG_BYTES)
                    .map_err(|e| {
                        LenrekError::Tampered(format!("reading parent config blob: {e}"))
                    })?;
                if hash_blob(&raw_cfg) != *sha256 {
                    return Err(LenrekError::Tampered("corrupt parent config blob".into()));
                }
                parse_law_toml(
                    std::str::from_utf8(&raw_cfg)
                        .map_err(|_| LenrekError::Tampered("bad cfg".into()))?,
                )
                .map_err(|e| match e {
                    LenrekError::Invalid(m) => LenrekError::Tampered(m),
                    other => other,
                })?
            }
            _ => return Err(LenrekError::Tampered("missing parent config".into())),
        };
        if cfg_b.law != live_law.law {
            let under_parent = ws.scan_tree(&cfg_b.law)?;
            for (k, v) in &under_parent {
                if prev_tree.get(k) != Some(v) && is_ignored(&live_law.law, k) {
                    return Err(LenrekError::Rejected(format!(
                        "reverting LawStep would overwrite or expose currently-ignored file `{k}` under parent ignore rules"
                    )));
                }
            }
        }
    }

    let inv = invert(&head.delta);
    let (source_law, target_law) = derive_delta_laws(objs, &inv)?;
    preflight_delta_disk(ws, &inv, target_law.as_ref())?;
    Ok((parent_id.to_string(), inv, source_law, target_law))
}

fn load_and_validate_revert(
    ws: &SafeDir,
    store: &SafeDir,
    objs: &SafeDir,
    nodes_dir: &SafeDir,
) -> Result<(crate::kernel::VerifiedBaseline, RevertPlan)> {
    let (live_u, live_law) = scan_workspace_dir(ws)?;
    let chain = walk_chronological(store, nodes_dir)?;
    let verified = verify_chain(
        &chain,
        |s| objs.verify_blob_file(s),
        |s| {
            objs.read_file_bytes_limited(s, MAX_CONFIG_BYTES)
                .map_err(|e| {
                    LenrekError::Tampered(format!(
                        "reading config blob `{}`: {e}",
                        &s[..12.min(s.len())]
                    ))
                })
        },
        parse_law_toml,
        &live_u,
        &live_law,
    )?;
    let plan = validate_revert_plan(
        ws,
        objs,
        verified.baseline().tree(),
        verified.baseline().law(),
        verified.baseline().head(),
    )?;
    Ok((verified.into_baseline(), plan))
}

pub fn revert_head(
    ws_path: &Path,
    dry_run: bool,
    confirm: impl FnOnce(&ProofNode, &LawConfig, &LawConfig) -> bool,
) -> Result<ProofNode> {
    if dry_run {
        let ws = SafeDir::open_root(ws_path)?;
        let store = open_store_readonly(&ws)?;
        // Hold LOCK_SH across the entire dry-run revert (snapshot verification + revert preflight).
        let _shared_lock = lock_shared_existing(&store, "LOCK")?;
        let (objs, _nodes_dir, _chain, verified) = load_verified_snapshot_locked(&ws, &store)?;
        validate_revert_plan(
            &ws,
            &objs,
            verified.baseline().tree(),
            verified.baseline().law(),
            verified.baseline().head(),
        )?;
        return Ok(verified.into_baseline().into_head());
    }

    let ws = SafeDir::open_root(ws_path)?;
    let (store, objs, nodes_dir, tmp_dir) = open_store_dirs(&ws)?;
    let (expected_head, expected_parent, expected_w, expected_l, cur_law, parent_law) = {
        let lock = lock_exclusive(&store, "LOCK")?;
        recover_wal_locked(ws_path, &ws, &store, &objs, &nodes_dir, &tmp_dir, &lock)?;
        let (base, (parent_id, _, _, target_law)) =
            load_and_validate_revert(&ws, &store, &objs, &nodes_dir)?;
        let expected_w = base.world_hash().to_string();
        let expected_l = base.law_hash().to_string();
        let cur_law = base.law().law.clone();
        let parent_law = target_law.unwrap_or_else(|| cur_law.clone());
        (
            base.into_head(),
            parent_id,
            expected_w,
            expected_l,
            cur_law,
            parent_law,
        )
    };
    if !confirm(&expected_head, &cur_law, &parent_law) {
        return Err(LenrekError::Rejected("revert declined".into()));
    }

    let lock = lock_exclusive(&store, "LOCK")?;
    recover_wal_locked(ws_path, &ws, &store, &objs, &nodes_dir, &tmp_dir, &lock)?;
    if read_head_from_store(&store)?.as_deref() != Some(expected_head.node_hash.as_str()) {
        return Err(LenrekError::Rejected(
            "revert preconditions changed during confirmation (HEAD changed); re-run `lenrek revert` to confirm".into(),
        ));
    }
    let (base, (parent_id, inv, source_law, target_law)) =
        load_and_validate_revert(&ws, &store, &objs, &nodes_dir)?;
    if base.head().node_hash != expected_head.node_hash
        || parent_id != expected_parent
        || base.world_hash() != expected_w
        || base.law_hash() != expected_l
    {
        return Err(LenrekError::Rejected(
            "revert preconditions changed during confirmation; re-run `lenrek revert` to confirm"
                .into(),
        ));
    }
    let parent_node = load_node(&nodes_dir, &parent_id)?;
    let parent_tree = crate::kernel::apply(base.tree(), &inv)?;
    let head = base.into_head();

    apply_wal_commit_locked(
        &ws,
        &store,
        &objs,
        &tmp_dir,
        WalCommitTarget {
            next_head: &parent_id,
            delta: &inv,
            source_law: source_law.as_ref(),
            target_law: target_law.as_ref(),
            unignored_put: UnignoredPutMode::PreserveIfMatchingOrRestore,
            expected_tree: &parent_tree,
            expected_w2: &parent_node.w2,
            expected_l2: &parent_node.l2,
        },
    )?;
    Ok(head)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fs::fsync_fault;
    use crate::kernel::{
        CollapseMode, Metrics, WorldOutcome, admit_genesis, admit_world_step, authorize_law_amend,
        authorize_world_law,
    };
    use std::fs;
    use std::os::unix::fs::PermissionsExt;
    use std::path::PathBuf;
    use tempfile::TempDir;

    const TEST_TOML: &str = "[law]\nignore_names = [\"ign.txt\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n";

    fn test_metrics() -> Metrics {
        Metrics {
            energy: 0,
            passed: vec!["ok".to_string()],
        }
    }

    fn copy_tree_raw(src: &Path, dst: &Path) {
        fs::create_dir_all(dst).unwrap();
        for entry in fs::read_dir(src).unwrap() {
            let entry = entry.unwrap();
            let ty = entry.file_type().unwrap();
            let target = dst.join(entry.file_name());
            if ty.is_dir() {
                copy_tree_raw(&entry.path(), &target);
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
                if let Ok(m) = fs::symlink_metadata(entry.path()) {
                    let _ = fs::set_permissions(&target, m.permissions());
                }
            }
        }
    }

    fn init_ws_genesis() -> (TempDir, PathBuf, String) {
        let tmp = TempDir::new().unwrap();
        let ws = tmp.path().join("ws");
        fs::create_dir_all(&ws).unwrap();
        fs::write(ws.join("lenrek.toml"), TEST_TOML).unwrap();
        fs::write(ws.join("a.txt"), "v1\n").unwrap();
        fs::write(ws.join("ign.txt"), "keep\n").unwrap();

        let (ws_dir, u0, law0) = scan_workspace(&ws).unwrap();
        let auth = authorize_law_amend(&law0, true).unwrap();
        let genesis = admit_genesis(&u0, &auth, test_metrics(), None).unwrap();
        commit_admitted(&ws, &ws_dir, &genesis, None).unwrap();
        let head = genesis.node.node_hash;
        (tmp, ws, head)
    }

    fn prepare_v2_step(ws: &Path, cand_dir: &Path) -> (VerifiedChain, AdmittedStep) {
        copy_tree_raw(ws, cand_dir);
        let _ = fs::remove_dir_all(cand_dir.join(".lenrek"));
        fs::write(cand_dir.join("a.txt"), "v2\n").unwrap();
        fs::write(cand_dir.join("b.txt"), "new\n").unwrap();

        let (_, _, _, verified) = load_verified_baseline(ws).unwrap();
        let (_, u2, law2) = scan_workspace(cand_dir).unwrap();
        let auth = authorize_world_law(verified.baseline(), &law2, true).unwrap();
        let admitted = match admit_world_step(
            verified.baseline(),
            &u2,
            &auth,
            test_metrics(),
            CollapseMode::Ask,
            || Ok(true),
            Some("v2".to_string()),
        )
        .unwrap()
        {
            WorldOutcome::Admitted(step) => *step,
            other => panic!("expected Admitted, got {other:?}"),
        };
        (verified, admitted)
    }

    #[test]
    fn t3_head_rename_dir_fsync_failure_retains_wal_and_recovers() {
        let (tmp, ws, head_v1) = init_ws_genesis();
        let cand = tmp.path().join("cand");
        let (verified, admitted_v2) = prepare_v2_step(&ws, &cand);
        let head_v2 = admitted_v2.node.node_hash.clone();
        let cand_safe = SafeDir::open_root(&cand).unwrap();

        // Fail dir fsync right after HEAD rename in commit_admitted.
        let guard = fsync_fault::arm("write_atomic:HEAD", 1);
        let err = commit_admitted(
            &ws,
            &cand_safe,
            &admitted_v2,
            Some((
                verified.baseline().world_hash(),
                verified.baseline().law_hash(),
                &head_v1,
            )),
        )
        .unwrap_err();
        drop(guard);
        assert!(
            matches!(err, LenrekError::Io(ref msg) if msg.contains("write_atomic:HEAD")),
            "expected write_atomic:HEAD fsync error, got {err:?}"
        );

        // HEAD was renamed, AND WAL must remain on disk until finalized cleanly.
        assert_eq!(
            fs::read_to_string(ws.join(".lenrek/HEAD")).unwrap().trim(),
            head_v2
        );
        let wal_bytes = fs::read(ws.join(".lenrek/WAL")).expect("WAL must be retained");
        let wal: WalEntry = serde_json::from_slice(&wal_bytes).unwrap();
        assert_eq!(wal.target_head.as_deref(), Some(head_v2.as_str()));
        assert!(matches!(
            load_verified_baseline(&ws),
            Err(LenrekError::Tampered(ref m)) if m.contains("unresolved .lenrek/WAL present")
        ));

        // Branch A (F6a): HEAD persisted at head_v2. First test recover_wal:head fsync failure
        // retains WAL, then clean recovery finishes with recover_wal:head before recover_wal:unlink.
        let ws_persisted = tmp.path().join("ws_persisted");
        copy_tree_raw(&ws, &ws_persisted);
        let guard_rec = fsync_fault::arm("recover_wal:head", 1);
        let err_rec =
            recover_wal_if_present(&ws_persisted, &SafeDir::open_root(&ws_persisted).unwrap())
                .unwrap_err();
        drop(guard_rec);
        assert!(
            matches!(err_rec, LenrekError::Io(ref msg) if msg.contains("recover_wal:head")),
            "expected recover_wal:head error, got {err_rec:?}"
        );
        assert!(ws_persisted.join(".lenrek/WAL").exists());

        fsync_fault::clear_log();
        assert!(
            recover_wal_if_present(&ws_persisted, &SafeDir::open_root(&ws_persisted).unwrap())
                .unwrap()
        );
        let rec_log = fsync_fault::take_log();
        let pos_head = rec_log
            .iter()
            .position(|x| x == "recover_wal:head")
            .expect("missing recover_wal:head sync");
        let pos_unlink = rec_log
            .iter()
            .position(|x| x == "recover_wal:unlink")
            .expect("missing recover_wal:unlink sync");
        assert!(pos_head < pos_unlink, "HEAD sync must precede WAL unlink");

        assert!(!ws_persisted.join(".lenrek/WAL").exists());
        assert_eq!(
            fs::read_to_string(ws_persisted.join(".lenrek/HEAD"))
                .unwrap()
                .trim(),
            head_v2
        );
        assert_eq!(
            fs::read_to_string(ws_persisted.join("a.txt")).unwrap(),
            "v2\n"
        );
        assert_eq!(
            fs::read_to_string(ws_persisted.join("b.txt")).unwrap(),
            "new\n"
        );
        assert_eq!(
            fs::read_to_string(ws_persisted.join("ign.txt")).unwrap(),
            "keep\n"
        );
        assert_eq!(
            load_verified_baseline(&ws_persisted)
                .unwrap()
                .3
                .baseline()
                .head()
                .node_hash,
            head_v2
        );

        // Branch B (F6b): unsynced HEAD rename dropped (disk still sees head_v1) -> rolls back to v1.
        let ws_dropped = tmp.path().join("ws_dropped");
        copy_tree_raw(&ws, &ws_dropped);
        fs::write(ws_dropped.join(".lenrek/HEAD"), format!("{head_v1}\n")).unwrap();
        assert!(
            recover_wal_if_present(&ws_dropped, &SafeDir::open_root(&ws_dropped).unwrap()).unwrap()
        );
        assert!(!ws_dropped.join(".lenrek/WAL").exists());
        assert_eq!(
            fs::read_to_string(ws_dropped.join(".lenrek/HEAD"))
                .unwrap()
                .trim(),
            head_v1
        );
        assert_eq!(
            fs::read_to_string(ws_dropped.join("a.txt")).unwrap(),
            "v1\n"
        );
        assert!(!ws_dropped.join("b.txt").exists());
        assert_eq!(
            fs::read_to_string(ws_dropped.join("ign.txt")).unwrap(),
            "keep\n"
        );
        assert_eq!(
            load_verified_baseline(&ws_dropped)
                .unwrap()
                .3
                .baseline()
                .head()
                .node_hash,
            head_v1
        );

        // Revert path: fail dir fsync after HEAD rename in revert_head, confirm WAL retained & recovers.
        let guard_rev = fsync_fault::arm("write_atomic:HEAD", 1);
        let err_rev = revert_head(&ws_persisted, false, |_, _, _| true).unwrap_err();
        drop(guard_rev);
        assert!(matches!(err_rev, LenrekError::Io(ref m) if m.contains("write_atomic:HEAD")));
        assert_eq!(
            fs::read_to_string(ws_persisted.join(".lenrek/HEAD"))
                .unwrap()
                .trim(),
            head_v1
        );
        assert!(ws_persisted.join(".lenrek/WAL").exists());
        assert!(
            recover_wal_if_present(&ws_persisted, &SafeDir::open_root(&ws_persisted).unwrap())
                .unwrap()
        );
        assert!(!ws_persisted.join(".lenrek/WAL").exists());
        assert_eq!(
            fs::read_to_string(ws_persisted.join("a.txt")).unwrap(),
            "v1\n"
        );
        assert!(!ws_persisted.join("b.txt").exists());
        assert_eq!(
            fs::read_to_string(ws_persisted.join("ign.txt")).unwrap(),
            "keep\n"
        );
        assert_eq!(
            load_verified_baseline(&ws_persisted)
                .unwrap()
                .3
                .baseline()
                .head()
                .node_hash,
            head_v1
        );
    }

    #[test]
    fn t3_blob_and_store_dir_fsync_failure_retry_blocks_head_until_durable() {
        // Part 1: store_blob fsync failure + retry must still fail and block HEAD until durable.
        {
            let (tmp, ws, head_v1) = init_ws_genesis();
            let cand = tmp.path().join("cand");
            copy_tree_raw(&ws, &cand);
            let _ = fs::remove_dir_all(cand.join(".lenrek"));
            fs::write(cand.join("c.txt"), "brand_new_v2\n").unwrap();
            let (_, _, _, verified) = load_verified_baseline(&ws).unwrap();
            let (_, u2, law2) = scan_workspace(&cand).unwrap();
            let auth = authorize_world_law(verified.baseline(), &law2, true).unwrap();
            let admitted_v2 = match admit_world_step(
                verified.baseline(),
                &u2,
                &auth,
                test_metrics(),
                CollapseMode::Ask,
                || Ok(true),
                Some("new_blob".to_string()),
            )
            .unwrap()
            {
                WorldOutcome::Admitted(step) => *step,
                other => panic!("expected Admitted, got {other:?}"),
            };
            let head_v2 = admitted_v2.node.node_hash.clone();
            let blob_sha = hash_blob(b"brand_new_v2\n");
            let cand_safe = SafeDir::open_root(&cand).unwrap();

            let guard = fsync_fault::arm("store_blob", 2);
            // Attempt 1: creates blob on disk, fails store_blob fsync -> HEAD unchanged.
            let e1 = commit_admitted(
                &ws,
                &cand_safe,
                &admitted_v2,
                Some((
                    verified.baseline().world_hash(),
                    verified.baseline().law_hash(),
                    &head_v1,
                )),
            )
            .unwrap_err();
            assert!(matches!(e1, LenrekError::Io(ref m) if m.contains("store_blob")));
            assert!(ws.join(".lenrek/objects").join(&blob_sha).exists());
            assert_eq!(
                fs::read_to_string(ws.join(".lenrek/HEAD")).unwrap().trim(),
                head_v1
            );
            assert!(!ws.join(".lenrek/WAL").exists());

            // Attempt 2 (retry while fsync fault persists): existing blob path must STILL fsync and fail!
            let e2 = commit_admitted(
                &ws,
                &cand_safe,
                &admitted_v2,
                Some((
                    verified.baseline().world_hash(),
                    verified.baseline().law_hash(),
                    &head_v1,
                )),
            )
            .unwrap_err();
            assert!(matches!(e2, LenrekError::Io(ref m) if m.contains("store_blob")));
            assert_eq!(
                fs::read_to_string(ws.join(".lenrek/HEAD")).unwrap().trim(),
                head_v1
            );
            drop(guard);

            // Attempt 3: fault cleared -> confirms store_blob durable strictly before HEAD rename/sync.
            fsync_fault::clear_log();
            commit_admitted(
                &ws,
                &cand_safe,
                &admitted_v2,
                Some((
                    verified.baseline().world_hash(),
                    verified.baseline().law_hash(),
                    &head_v1,
                )),
            )
            .unwrap();
            let log = fsync_fault::take_log();
            let pos_blob = log
                .iter()
                .position(|x| x == "store_blob")
                .expect("expected store_blob fsync");
            let pos_head = log
                .iter()
                .position(|x| x == "write_atomic:HEAD")
                .expect("expected write_atomic:HEAD fsync");
            assert!(pos_blob < pos_head, "blob sync must precede HEAD publish");
            assert_eq!(
                load_verified_baseline(&ws)
                    .unwrap()
                    .3
                    .baseline()
                    .head()
                    .node_hash,
                head_v2
            );
        }

        // Part 2: store subdir fsync failure + retry (.lenrek and objects) must block HEAD until durable.
        for (tag, created_rel) in [
            ("ensure_subdir:.lenrek", ".lenrek"),
            ("ensure_subdir:objects", ".lenrek/objects"),
        ] {
            let tmp = TempDir::new().unwrap();
            let ws = tmp.path().join("ws");
            fs::create_dir_all(&ws).unwrap();
            fs::write(ws.join("lenrek.toml"), TEST_TOML).unwrap();
            fs::write(ws.join("a.txt"), "v1\n").unwrap();
            let (ws_dir, u0, law0) = scan_workspace(&ws).unwrap();
            let auth = authorize_law_amend(&law0, true).unwrap();
            let genesis = admit_genesis(&u0, &auth, test_metrics(), None).unwrap();

            let guard = fsync_fault::arm(tag, 2);
            let e1 = commit_admitted(&ws, &ws_dir, &genesis, None).unwrap_err();
            assert!(matches!(e1, LenrekError::Io(ref m) if m.contains(tag)));
            assert!(ws.join(created_rel).is_dir());
            assert!(!ws.join(".lenrek/HEAD").exists());

            // Retry with Errno::EXIST must STILL fsync and reject while fault persists.
            let e2 = commit_admitted(&ws, &ws_dir, &genesis, None).unwrap_err();
            assert!(matches!(e2, LenrekError::Io(ref m) if m.contains(tag)));
            assert!(!ws.join(".lenrek/HEAD").exists());
            drop(guard);

            // Attempt 3: fault cleared -> ensure_subdir, store_blob, and node json sync all precede HEAD.
            fsync_fault::clear_log();
            commit_admitted(&ws, &ws_dir, &genesis, None).unwrap();
            let log = fsync_fault::take_log();
            let pos_dir = log
                .iter()
                .position(|x| x == tag)
                .unwrap_or_else(|| panic!("missing {tag} in log: {log:?}"));
            let pos_blob = log
                .iter()
                .position(|x| x == "store_blob")
                .expect("missing store_blob in log");
            let node_tag = format!("write_atomic:{}.json", genesis.node.node_hash);
            let pos_node = log
                .iter()
                .position(|x| x == &node_tag)
                .expect("missing node write_atomic in log");
            let pos_head = log
                .iter()
                .position(|x| x == "write_atomic:HEAD")
                .expect("missing HEAD write_atomic in log");
            assert!(pos_dir < pos_head && pos_blob < pos_head && pos_node < pos_head);
            assert_eq!(
                load_verified_baseline(&ws)
                    .unwrap()
                    .3
                    .baseline()
                    .head()
                    .node_hash,
                genesis.node.node_hash
            );
        }
    }

    #[test]
    fn t3_stage_name_collision_picks_free_name_and_preserves_existing() {
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt;

        let pid = std::process::id();

        // Part A: Direct `apply_delta_disk` collision coverage across all 4 entry types
        // (regular file, live symlink, dangling symlink, directory) — all 256 preserved intact.
        {
            let tmp_direct = TempDir::new().unwrap();
            let ws_d = tmp_direct.path().join("ws");
            let cas_d = tmp_direct.path().join("cas");
            let stage_d = tmp_direct.path().join("stage");
            fs::create_dir_all(&ws_d).unwrap();
            fs::create_dir_all(&cas_d).unwrap();
            fs::create_dir_all(&stage_d).unwrap();
            let payload = b"#!/bin/sh\necho direct\n";
            let sha = hash_blob(payload);
            fs::write(cas_d.join(&sha), payload).unwrap();

            let occupy_all4 = |start: u64, count: u64| {
                for s in start..(start + count) {
                    let p = stage_d.join(format!("stage-{pid}-{s}"));
                    match s % 4 {
                        0 => fs::write(&p, "preexisting-file").unwrap(),
                        1 => std::os::unix::fs::symlink("a.txt", &p).unwrap(),
                        2 => std::os::unix::fs::symlink("/nonexistent/preexisting", &p).unwrap(),
                        _ => {
                            fs::create_dir(&p).unwrap();
                            fs::write(p.join("sentinel.txt"), "keep-dir").unwrap();
                        }
                    }
                }
            };
            let assert_all4_intact = |start: u64, count: u64| {
                for s in start..(start + count) {
                    let p = stage_d.join(format!("stage-{pid}-{s}"));
                    let meta = fs::symlink_metadata(&p).unwrap();
                    match s % 4 {
                        0 => {
                            assert!(meta.file_type().is_file());
                            assert_eq!(fs::read_to_string(&p).unwrap(), "preexisting-file");
                        }
                        1 => {
                            assert!(meta.file_type().is_symlink());
                            assert_eq!(fs::read_link(&p).unwrap(), Path::new("a.txt"));
                        }
                        2 => {
                            assert!(meta.file_type().is_symlink());
                            assert_eq!(
                                fs::read_link(&p).unwrap(),
                                Path::new("/nonexistent/preexisting")
                            );
                        }
                        _ => {
                            assert!(meta.file_type().is_dir());
                            assert_eq!(
                                fs::read_to_string(p.join("sentinel.txt")).unwrap(),
                                "keep-dir"
                            );
                        }
                    }
                }
            };

            let ws_safe = SafeDir::open_root(&ws_d).unwrap();
            let cas_safe = SafeDir::open_root(&cas_d).unwrap();
            let stage_safe = SafeDir::open_root(&stage_d).unwrap();

            // Direct regular-file delta collision across 256 all-4-type slots.
            let seq_f = crate::fs::peek_tmp_seq();
            occupy_all4(seq_f, 256);
            apply_delta_disk(
                &ws_safe,
                &cas_safe,
                &stage_safe,
                &[DeltaEntry {
                    path: "direct.sh".into(),
                    old: None,
                    new: Some(Entry::File {
                        sha256: sha,
                        exec: true,
                    }),
                }],
                None,
                None,
                UnignoredPutMode::RequireExistingMatch,
            )
            .unwrap();
            assert!(crate::fs::peek_tmp_seq() > seq_f + 256);
            assert_eq!(
                fs::read_to_string(ws_d.join("direct.sh")).unwrap(),
                "#!/bin/sh\necho direct\n"
            );
            assert_eq!(
                fs::symlink_metadata(ws_d.join("direct.sh"))
                    .unwrap()
                    .permissions()
                    .mode()
                    & 0o777,
                0o755
            );
            assert_eq!(fs::read_dir(&stage_d).unwrap().count(), 256);
            assert_all4_intact(seq_f, 256);

            // Direct symlink delta collision across a fresh 256 all-4-type block.
            let seq_s = crate::fs::peek_tmp_seq();
            occupy_all4(seq_s, 256);
            apply_delta_disk(
                &ws_safe,
                &cas_safe,
                &stage_safe,
                &[DeltaEntry {
                    path: "direct_link".into(),
                    old: None,
                    new: Some(Entry::Symlink {
                        target: "direct.sh".into(),
                    }),
                }],
                None,
                None,
                UnignoredPutMode::RequireExistingMatch,
            )
            .unwrap();
            assert!(crate::fs::peek_tmp_seq() > seq_s + 256);
            assert_eq!(
                fs::read_link(ws_d.join("direct_link")).unwrap(),
                Path::new("direct.sh")
            );
            assert_eq!(fs::read_dir(&stage_d).unwrap().count(), 512);
            assert_all4_intact(seq_f, 256);
            assert_all4_intact(seq_s, 256);
        }

        // Part B: End-to-end `commit_admitted` with `LOCK_EX` reaper:
        // (a) reaps orphan `stage-1-1` (PID 1 reuse) and `stage-<self_pid>-<s>` regular files +
        //     live/dangling symlinks without touching symlink targets,
        // (b) NEVER removes `stage-<self_pid>-<s>` directories (forcing collision dodging in both
        //     `stage_create_file` and `stage_create_symlink`), `stage-foo/` (dir & file),
        //     `stage-1`, `stage-1-2-3`, or non-UTF-8 files.
        let (tmp, ws, head_v1) = init_ws_genesis();
        let tmp_root = ws.join(".lenrek/tmp");
        let outside_canary = tmp.path().join("outside_canary.txt");
        fs::write(&outside_canary, "canary-untouched\n").unwrap();

        let seed_non_matching = || {
            fs::write(tmp_root.join("stage-1"), "keep-stage-1").unwrap();
            fs::write(tmp_root.join("stage-1-2-3"), "keep-stage-123").unwrap();
            fs::write(tmp_root.join(OsStr::from_bytes(b"stage-\xff")), "keep-raw").unwrap();
        };
        let assert_non_matching_intact = || {
            assert_eq!(
                fs::read_to_string(tmp_root.join("stage-1")).unwrap(),
                "keep-stage-1"
            );
            assert_eq!(
                fs::read_to_string(tmp_root.join("stage-1-2-3")).unwrap(),
                "keep-stage-123"
            );
            assert_eq!(
                fs::read_to_string(tmp_root.join(OsStr::from_bytes(b"stage-\xff"))).unwrap(),
                "keep-raw"
            );
            assert_eq!(
                fs::read_to_string(&outside_canary).unwrap(),
                "canary-untouched\n"
            );
        };
        let occupy_dirs = |start: u64, count: u64| {
            for s in start..(start + count) {
                let p = tmp_root.join(format!("stage-{pid}-{s}"));
                fs::create_dir(&p).unwrap();
                fs::write(p.join("sentinel.txt"), "keep-dir").unwrap();
            }
        };
        let assert_dirs_intact = |start: u64, count: u64| {
            for s in start..(start + count) {
                let p = tmp_root.join(format!("stage-{pid}-{s}"));
                let meta = fs::symlink_metadata(&p).unwrap();
                assert!(meta.file_type().is_dir());
                assert_eq!(
                    fs::read_to_string(p.join("sentinel.txt")).unwrap(),
                    "keep-dir"
                );
            }
        };
        let assert_wal_order = |log: &[String]| {
            let pos_wal = log
                .iter()
                .position(|x| x == "write_atomic:WAL")
                .expect("missing WAL write");
            let pos_rename = log
                .iter()
                .position(|x| x == "apply_delta:rename")
                .expect("missing apply_delta:rename");
            let pos_head = log
                .iter()
                .position(|x| x == "write_atomic:HEAD")
                .expect("missing HEAD write");
            let pos_unlink = log
                .iter()
                .position(|x| x == "commit_wal:unlink")
                .expect("missing commit_wal:unlink");
            assert!(pos_wal < pos_rename && pos_rename < pos_head && pos_head < pos_unlink);
        };

        seed_non_matching();
        fs::create_dir(tmp_root.join("stage-foo")).unwrap();
        fs::write(tmp_root.join("stage-foo/sentinel.txt"), "keep-foo-dir").unwrap();

        // Phase 1: Regular-file commit. Seed orphan PID-1 + self-PID files/symlinks + 64 colliding dirs.
        let cand_file = tmp.path().join("cand_file");
        copy_tree_raw(&ws, &cand_file);
        let _ = fs::remove_dir_all(cand_file.join(".lenrek"));
        fs::write(cand_file.join("bin.sh"), "#!/bin/sh\necho ok\n").unwrap();
        fs::set_permissions(cand_file.join("bin.sh"), fs::Permissions::from_mode(0o755)).unwrap();

        let (_, _, _, verified_v1) = load_verified_baseline(&ws).unwrap();
        let (_, u2, law2) = scan_workspace(&cand_file).unwrap();
        let auth2 = authorize_world_law(verified_v1.baseline(), &law2, true).unwrap();
        let admitted_v2 = match admit_world_step(
            verified_v1.baseline(),
            &u2,
            &auth2,
            test_metrics(),
            CollapseMode::Ask,
            || Ok(true),
            Some("stage_file_collision".to_string()),
        )
        .unwrap()
        {
            WorldOutcome::Admitted(step) => *step,
            other => panic!("expected Admitted, got {other:?}"),
        };
        assert_eq!(admitted_v2.node.delta.len(), 1);
        let head_v2 = admitted_v2.node.node_hash.clone();
        let cand_file_safe = SafeDir::open_root(&cand_file).unwrap();

        let seq_file_start = crate::fs::peek_tmp_seq();
        occupy_dirs(seq_file_start, 64);
        let orphan_pid1 = tmp_root.join("stage-1-1");
        let orphan_self_reg = tmp_root.join(format!("stage-{pid}-{}", seq_file_start + 1000));
        let orphan_self_live_sym = tmp_root.join(format!("stage-{pid}-{}", seq_file_start + 1001));
        let orphan_self_dang_sym = tmp_root.join(format!("stage-{pid}-{}", seq_file_start + 1002));
        fs::write(&orphan_pid1, "stale-pid1").unwrap();
        fs::write(&orphan_self_reg, "stale-self-reg").unwrap();
        std::os::unix::fs::symlink(&outside_canary, &orphan_self_live_sym).unwrap();
        std::os::unix::fs::symlink("/nonexistent/dangling", &orphan_self_dang_sym).unwrap();

        let guard1 = fsync_fault::arm("__none__", 0);
        commit_admitted(
            &ws,
            &cand_file_safe,
            &admitted_v2,
            Some((
                verified_v1.baseline().world_hash(),
                verified_v1.baseline().law_hash(),
                &head_v1,
            )),
        )
        .unwrap();
        let log1 = fsync_fault::take_log();
        drop(guard1);

        assert!(crate::fs::peek_tmp_seq() > seq_file_start + 64);
        assert!(!ws.join(".lenrek/WAL").exists());
        assert!(!orphan_pid1.exists(), "PID-1 stage file must be reaped");
        assert!(!orphan_self_reg.exists());
        assert!(fs::symlink_metadata(&orphan_self_live_sym).is_err());
        assert!(fs::symlink_metadata(&orphan_self_dang_sym).is_err());
        assert_eq!(
            fs::read_to_string(ws.join("bin.sh")).unwrap(),
            "#!/bin/sh\necho ok\n"
        );
        assert_eq!(
            fs::symlink_metadata(ws.join("bin.sh"))
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o755
        );
        assert_dirs_intact(seq_file_start, 64);
        assert_eq!(
            fs::read_to_string(tmp_root.join("stage-foo/sentinel.txt")).unwrap(),
            "keep-foo-dir"
        );
        assert_non_matching_intact();
        assert_wal_order(&log1);
        assert_eq!(
            load_verified_baseline(&ws)
                .unwrap()
                .3
                .baseline()
                .head()
                .node_hash,
            head_v2
        );

        // Phase 2: Symlink commit. Replace `stage-foo/` dir with `stage-foo` regular file to cover
        // both dir and file variants, seed fresh colliding dirs + orphan symlinks.
        fs::remove_dir_all(tmp_root.join("stage-foo")).unwrap();
        fs::write(tmp_root.join("stage-foo"), "keep-foo-file").unwrap();

        let cand_sym = tmp.path().join("cand_sym");
        copy_tree_raw(&ws, &cand_sym);
        let _ = fs::remove_dir_all(cand_sym.join(".lenrek"));
        std::os::unix::fs::symlink("a.txt", cand_sym.join("link_a")).unwrap();

        let (_, _, _, verified_v2) = load_verified_baseline(&ws).unwrap();
        let (_, u3, law3) = scan_workspace(&cand_sym).unwrap();
        let auth3 = authorize_world_law(verified_v2.baseline(), &law3, true).unwrap();
        let admitted_v3 = match admit_world_step(
            verified_v2.baseline(),
            &u3,
            &auth3,
            test_metrics(),
            CollapseMode::Ask,
            || Ok(true),
            Some("stage_symlink_collision".to_string()),
        )
        .unwrap()
        {
            WorldOutcome::Admitted(step) => *step,
            other => panic!("expected Admitted, got {other:?}"),
        };
        assert_eq!(admitted_v3.node.delta.len(), 1);
        assert!(matches!(
            admitted_v3.node.delta[0].new,
            Some(Entry::Symlink { .. })
        ));
        let head_v3 = admitted_v3.node.node_hash.clone();
        let cand_sym_safe = SafeDir::open_root(&cand_sym).unwrap();

        let seq_sym_start = crate::fs::peek_tmp_seq();
        occupy_dirs(seq_sym_start, 64);
        let orphan_pid1_sym = tmp_root.join("stage-1-9");
        std::os::unix::fs::symlink(&outside_canary, &orphan_pid1_sym).unwrap();

        let guard2 = fsync_fault::arm("__none__", 0);
        commit_admitted(
            &ws,
            &cand_sym_safe,
            &admitted_v3,
            Some((
                verified_v2.baseline().world_hash(),
                verified_v2.baseline().law_hash(),
                &head_v2,
            )),
        )
        .unwrap();
        let log2 = fsync_fault::take_log();
        drop(guard2);

        assert!(crate::fs::peek_tmp_seq() > seq_sym_start + 64);
        assert!(!ws.join(".lenrek/WAL").exists());
        assert!(fs::symlink_metadata(&orphan_pid1_sym).is_err());
        let link_meta = fs::symlink_metadata(ws.join("link_a")).unwrap();
        assert!(link_meta.file_type().is_symlink());
        assert_eq!(
            fs::read_link(ws.join("link_a")).unwrap(),
            Path::new("a.txt")
        );
        assert_eq!(fs::read_to_string(ws.join("ign.txt")).unwrap(), "keep\n");
        assert_dirs_intact(seq_file_start, 64);
        assert_dirs_intact(seq_sym_start, 64);
        assert_eq!(
            fs::read_to_string(tmp_root.join("stage-foo")).unwrap(),
            "keep-foo-file"
        );
        assert_non_matching_intact();
        assert_wal_order(&log2);
        assert_eq!(
            load_verified_baseline(&ws)
                .unwrap()
                .3
                .baseline()
                .head()
                .node_hash,
            head_v3
        );
    }

    #[test]
    fn t2_p3_lock_time_newly_unignored_source_checks_and_no_overwrite() {
        use crate::kernel::admit_law_step;
        use std::os::unix::fs::MetadataExt;

        let tmp = TempDir::new().unwrap();
        let ws = tmp.path().join("ws");
        fs::create_dir_all(ws.join("sec")).unwrap();
        let cfg1 = "[law]\nprotect = [\"sec\"]\nignore_prefixes = [\"sec\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n";
        let cfg2 = "[law]\nprotect = [\"sec\"]\nignore_prefixes = []\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n";
        fs::write(ws.join("lenrek.toml"), cfg1).unwrap();
        let secret = ws.join("sec/key.txt");
        fs::write(&secret, "live-secret-v1\n").unwrap();
        fs::set_permissions(&secret, fs::Permissions::from_mode(0o600)).unwrap();

        // Genesis with `sec/key.txt` ignored.
        let (ws_safe, u0, law0) = scan_workspace(&ws).unwrap();
        assert!(!u0.contains_key("sec/key.txt"));
        let auth0 = authorize_law_amend(&law0, true).unwrap();
        let g = admit_genesis(&u0, &auth0, test_metrics(), None).unwrap();
        let head_v1 = g.node.node_hash.clone();
        commit_admitted(&ws, &ws_safe, &g, None).unwrap();

        // Prepare an admitted LawStep un-ignoring `sec/` from the live `sec/key.txt`.
        let cand = tmp.path().join("cand");
        copy_tree_raw(&ws, &cand);
        let _ = fs::remove_dir_all(cand.join(".lenrek"));
        fs::write(cand.join("lenrek.toml"), cfg2).unwrap();

        let (_, _, _, verified_v1) = load_verified_baseline(&ws).unwrap();
        let (cand_safe, u2, law2) = scan_workspace(&cand).unwrap();
        assert!(u2.contains_key("sec/key.txt"));
        let auth2 = authorize_law_amend(&law2, true).unwrap();
        let admitted = admit_law_step(
            verified_v1.baseline(),
            &u2,
            &auth2,
            test_metrics(),
            Some("unignore_sec".to_string()),
        )
        .unwrap();
        let cas = (
            verified_v1.baseline().world_hash(),
            verified_v1.baseline().law_hash(),
            head_v1.as_str(),
        );

        let assert_rejected_before_wal = |label: &str| {
            let guard = fsync_fault::arm("__none__", 0);
            let res = commit_admitted(&ws, &cand_safe, &admitted, Some(cas));
            let log = fsync_fault::take_log();
            drop(guard);
            assert!(
                matches!(res, Err(LenrekError::Rejected(_))),
                "{label}: expected Rejected, got {res:?}"
            );
            assert!(
                !log.iter().any(|x| x == "write_atomic:WAL"),
                "{label}: must reject BEFORE writing WAL; log={log:?}"
            );
            assert!(!ws.join(".lenrek/WAL").exists());
            assert_eq!(
                fs::read_to_string(ws.join(".lenrek/HEAD")).unwrap().trim(),
                head_v1
            );
        };

        // 1. Live source content changed before LOCK_EX.
        fs::write(&secret, "live-secret-v2\n").unwrap();
        assert_rejected_before_wal("content_changed");
        assert_eq!(fs::read_to_string(&secret).unwrap(), "live-secret-v2\n");

        // 2. Live source exec bit toggled before LOCK_EX.
        fs::write(&secret, "live-secret-v1\n").unwrap();
        fs::set_permissions(&secret, fs::Permissions::from_mode(0o755)).unwrap();
        assert_rejected_before_wal("exec_changed");

        // 3. Live source deleted before LOCK_EX.
        fs::remove_file(&secret).unwrap();
        assert_rejected_before_wal("source_deleted");
        assert!(!secret.exists(), "deleted source must not be recreated");

        // 4. Live source replaced by an empty directory before LOCK_EX.
        fs::create_dir(&secret).unwrap();
        assert_rejected_before_wal("replaced_with_empty_dir");
        assert!(secret.is_dir(), "empty dir must not be deleted");
        fs::remove_dir(&secret).unwrap();

        // 5. Concurrent extra newly un-ignored file appeared before LOCK_EX.
        fs::write(&secret, "live-secret-v1\n").unwrap();
        fs::set_permissions(&secret, fs::Permissions::from_mode(0o600)).unwrap();
        let extra = ws.join("sec/extra.txt");
        fs::write(&extra, "surprise\n").unwrap();
        assert_rejected_before_wal("concurrent_extra_file");
        fs::remove_file(&extra).unwrap();

        // 6. With exact unchanged live source, commit succeeds WITHOUT physically overwriting it!
        let meta_before = fs::symlink_metadata(&secret).unwrap();
        let ino_before = meta_before.ino();
        let mode_before = meta_before.mode() & 0o777;
        assert_eq!(mode_before, 0o600);

        commit_admitted(&ws, &cand_safe, &admitted, Some(cas)).unwrap();
        let meta_after = fs::symlink_metadata(&secret).unwrap();
        assert_eq!(
            meta_after.ino(),
            ino_before,
            "reclassifying existing file must not physically overwrite it (inode changed)"
        );
        assert_eq!(meta_after.mode() & 0o777, 0o600);
        assert_eq!(
            fs::read_to_string(ws.join(".lenrek/HEAD")).unwrap().trim(),
            admitted.node.node_hash
        );

        // 7. Revert restores old classification and preserves exact same inode & mode.
        revert_head(&ws, false, |_, _, _| true).unwrap();
        let meta_reverted = fs::symlink_metadata(&secret).unwrap();
        assert_eq!(meta_reverted.ino(), ino_before);
        assert_eq!(meta_reverted.mode() & 0o777, 0o600);
        assert_eq!(fs::read_to_string(&secret).unwrap(), "live-secret-v1\n");
        assert_eq!(
            fs::read_to_string(ws.join(".lenrek/HEAD")).unwrap().trim(),
            head_v1
        );
        assert!(load_verified_baseline(&ws).is_ok());
    }

    #[test]
    fn t2_p3_reclassified_live_entry_fsync_durability_and_recovery() {
        use crate::kernel::admit_law_step;
        use std::os::unix::fs::{MetadataExt, symlink};

        let snap = |p: &Path| {
            let m = fs::symlink_metadata(p).unwrap();
            (m.ino(), m.mode(), m.mtime(), m.mtime_nsec())
        };

        // Part A: Nested regular file (`0o600`) + nested dangling symlink (`-> /nonexistent/...`).
        let tmp = TempDir::new().unwrap();
        let ws = tmp.path().join("ws");
        fs::create_dir_all(ws.join("sec/nested")).unwrap();
        let cfg1 = "[law]\nprotect = [\"sec\"]\nignore_prefixes = [\"sec\"]\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n";
        let cfg2 = "[law]\nprotect = [\"sec\"]\nignore_prefixes = []\n[[invariant]]\nname = \"ok\"\ncmd = [\"true\"]\nweight = 1\n";
        fs::write(ws.join("lenrek.toml"), cfg1).unwrap();
        let reg = ws.join("sec/nested/key.txt");
        let sym = ws.join("sec/nested/link.sym");
        fs::write(&reg, "durable-secret\n").unwrap();
        fs::set_permissions(&reg, fs::Permissions::from_mode(0o600)).unwrap();
        symlink("/nonexistent/outside/target", &sym).unwrap();
        let reg_s0 = snap(&reg);
        let sym_s0 = snap(&sym);

        let (ws_safe, u0, law0) = scan_workspace(&ws).unwrap();
        let auth0 = authorize_law_amend(&law0, true).unwrap();
        let g = admit_genesis(&u0, &auth0, test_metrics(), None).unwrap();
        let head_v1 = g.node.node_hash.clone();
        commit_admitted(&ws, &ws_safe, &g, None).unwrap();

        let cand = tmp.path().join("cand");
        copy_tree_raw(&ws, &cand);
        let _ = fs::remove_dir_all(cand.join(".lenrek"));
        fs::write(cand.join("lenrek.toml"), cfg2).unwrap();

        let (_, _, _, verified_v1) = load_verified_baseline(&ws).unwrap();
        let (cand_safe, u2, law2) = scan_workspace(&cand).unwrap();
        assert!(u2.contains_key("sec/nested/key.txt"));
        assert!(u2.contains_key("sec/nested/link.sym"));
        let auth2 = authorize_law_amend(&law2, true).unwrap();
        let admitted = admit_law_step(
            verified_v1.baseline(),
            &u2,
            &auth2,
            test_metrics(),
            Some("unignore_nested".to_string()),
        )
        .unwrap();
        let head_v2 = admitted.node.node_hash.clone();
        let cas = (
            verified_v1.baseline().world_hash(),
            verified_v1.baseline().law_hash(),
            head_v1.as_str(),
        );

        // 1. Injected fsync faults on preserve_file and preserve_dir must block HEAD publication.
        for fault_tag in ["apply_delta:preserve_file", "apply_delta:preserve_dir"] {
            let guard = fsync_fault::arm(fault_tag, 1);
            let res = commit_admitted(&ws, &cand_safe, &admitted, Some(cas));
            let log = fsync_fault::take_log();
            drop(guard);
            assert!(
                matches!(res, Err(LenrekError::Io(_))),
                "{fault_tag}: expected Io err, got {res:?}"
            );
            assert!(
                !log.iter().any(|x| x == "write_atomic:HEAD"),
                "{fault_tag}: HEAD must not be published when fsync fails; log={log:?}"
            );
            assert_eq!(
                fs::read_to_string(ws.join(".lenrek/HEAD")).unwrap().trim(),
                head_v1
            );
            assert_eq!(fs::read_to_string(ws.join("lenrek.toml")).unwrap(), cfg1);
            assert!(!ws.join(".lenrek/WAL").exists());
            assert_eq!(snap(&reg), reg_s0);
            assert_eq!(snap(&sym), sym_s0);
            assert!(load_verified_baseline(&ws).is_ok());
        }

        // 2. Successful commit fsyncs regular file (1x) + all ancestor dir links (3x per nested entry)
        //    BEFORE publishing HEAD, without changing inode, mode, or mtime.
        let guard_ok = fsync_fault::arm("__none__", 0);
        commit_admitted(&ws, &cand_safe, &admitted, Some(cas)).unwrap();
        let log_ok = fsync_fault::take_log();
        drop(guard_ok);

        let pos_head = log_ok
            .iter()
            .position(|x| x == "write_atomic:HEAD")
            .expect("missing HEAD write");
        let file_syncs: Vec<usize> = log_ok
            .iter()
            .enumerate()
            .filter_map(|(i, x)| (x == "apply_delta:preserve_file").then_some(i))
            .collect();
        let dir_syncs: Vec<usize> = log_ok
            .iter()
            .enumerate()
            .filter_map(|(i, x)| (x == "apply_delta:preserve_dir").then_some(i))
            .collect();
        assert_eq!(
            file_syncs.len(),
            1,
            "regular file synced once, symlink target never opened: {log_ok:?}"
        );
        assert_eq!(
            dir_syncs.len(),
            6,
            "3 ancestor dirs (nested, sec, ws) per nested entry: {log_ok:?}"
        );
        assert!(file_syncs[0] < dir_syncs[0] && *dir_syncs.last().unwrap() < pos_head);
        assert_eq!(snap(&reg), reg_s0);
        assert_eq!(snap(&sym), sym_s0);
        assert_eq!(
            fs::read_to_string(ws.join(".lenrek/HEAD")).unwrap().trim(),
            head_v2
        );
        assert!(!ws.join(".lenrek/WAL").exists());

        // 3. Recovery path (active WAL with existing WalEntry format): injected fsync error on
        //    either preserve_file or preserve_dir MUST retain WAL on disk until recovery succeeds.
        let store = ws_safe.open_subdir(STORE_DIR).unwrap();
        let wal = WalEntry {
            target_head: Some(head_v2.clone()),
            delta: admitted.node.delta.clone(),
        };
        let wal_bytes = serde_json::to_vec_pretty(&wal).unwrap();
        write_atomic_fsync(&store.fd, "WAL", &wal_bytes, 0o600).unwrap();

        for fault_tag in ["apply_delta:preserve_file", "apply_delta:preserve_dir"] {
            let guard = fsync_fault::arm(fault_tag, 1);
            let res = recover_wal_if_present(&ws, &ws_safe);
            let log = fsync_fault::take_log();
            drop(guard);
            assert!(
                matches!(res, Err(LenrekError::Io(_))),
                "recovery {fault_tag}: expected Io err, got {res:?}"
            );
            assert!(
                ws.join(".lenrek/WAL").exists(),
                "recovery {fault_tag}: WAL must remain on disk on fsync failure; log={log:?}"
            );
            assert_eq!(snap(&reg), reg_s0);
            assert_eq!(snap(&sym), sym_s0);
        }

        let guard_rec = fsync_fault::arm("__none__", 0);
        assert!(recover_wal_if_present(&ws, &ws_safe).unwrap());
        let log_rec = fsync_fault::take_log();
        drop(guard_rec);

        let pos_rec_head = log_rec
            .iter()
            .position(|x| x == "recover_wal:head")
            .expect("missing recover_wal:head");
        let pos_rec_unlink = log_rec
            .iter()
            .position(|x| x == "recover_wal:unlink")
            .expect("missing recover_wal:unlink");
        let rec_file_syncs = log_rec
            .iter()
            .filter(|x| x.as_str() == "apply_delta:preserve_file")
            .count();
        let rec_dir_syncs: Vec<usize> = log_rec
            .iter()
            .enumerate()
            .filter_map(|(i, x)| (x == "apply_delta:preserve_dir").then_some(i))
            .collect();
        assert_eq!(rec_file_syncs, 1);
        assert_eq!(rec_dir_syncs.len(), 6);
        assert!(*rec_dir_syncs.last().unwrap() < pos_rec_head && pos_rec_head < pos_rec_unlink);
        assert!(!ws.join(".lenrek/WAL").exists());
        assert_eq!(snap(&reg), reg_s0);
        assert_eq!(snap(&sym), sym_s0);
        assert_eq!(
            load_verified_baseline(&ws)
                .unwrap()
                .3
                .baseline()
                .head()
                .node_hash,
            head_v2
        );

        // Part B: Symlink-only un-ignore (`sec/only.sym -> /does/not/exist`) syncs ONLY directory
        //         entries (0 preserve_file calls, never follows dangling target) on commit & recovery.
        let tmp_s = TempDir::new().unwrap();
        let ws_s = tmp_s.path().join("ws");
        fs::create_dir_all(ws_s.join("sec")).unwrap();
        fs::write(ws_s.join("lenrek.toml"), cfg1).unwrap();
        let only_sym = ws_s.join("sec/only.sym");
        symlink("/does/not/exist/target", &only_sym).unwrap();
        let only_s0 = snap(&only_sym);

        let (ws_s_safe, u0_s, law0_s) = scan_workspace(&ws_s).unwrap();
        let g_s = admit_genesis(
            &u0_s,
            &authorize_law_amend(&law0_s, true).unwrap(),
            test_metrics(),
            None,
        )
        .unwrap();
        let head_s1 = g_s.node.node_hash.clone();
        commit_admitted(&ws_s, &ws_s_safe, &g_s, None).unwrap();

        let cand_s = tmp_s.path().join("cand");
        copy_tree_raw(&ws_s, &cand_s);
        let _ = fs::remove_dir_all(cand_s.join(".lenrek"));
        fs::write(cand_s.join("lenrek.toml"), cfg2).unwrap();

        let (_, _, _, ver_s1) = load_verified_baseline(&ws_s).unwrap();
        let (cand_s_safe, u2_s, law2_s) = scan_workspace(&cand_s).unwrap();
        let adm_s = admit_law_step(
            ver_s1.baseline(),
            &u2_s,
            &authorize_law_amend(&law2_s, true).unwrap(),
            test_metrics(),
            Some("unignore_symlink_only".to_string()),
        )
        .unwrap();
        let cas_s = (
            ver_s1.baseline().world_hash(),
            ver_s1.baseline().law_hash(),
            head_s1.as_str(),
        );

        // Fault on symlink parent/ancestor dir fsync blocks HEAD publish.
        let guard_sf = fsync_fault::arm("apply_delta:preserve_dir", 1);
        assert!(matches!(
            commit_admitted(&ws_s, &cand_s_safe, &adm_s, Some(cas_s)),
            Err(LenrekError::Io(_))
        ));
        let log_sf = fsync_fault::take_log();
        drop(guard_sf);
        assert!(!log_sf.iter().any(|x| x == "write_atomic:HEAD"));
        assert_eq!(
            fs::read_to_string(ws_s.join(".lenrek/HEAD"))
                .unwrap()
                .trim(),
            head_s1
        );
        assert_eq!(snap(&only_sym), only_s0);

        // Success path: 0 preserve_file, 2 preserve_dir (`sec` + `ws`) before HEAD.
        let guard_sok = fsync_fault::arm("__none__", 0);
        commit_admitted(&ws_s, &cand_s_safe, &adm_s, Some(cas_s)).unwrap();
        let log_sok = fsync_fault::take_log();
        drop(guard_sok);
        assert_eq!(
            log_sok
                .iter()
                .filter(|x| x.as_str() == "apply_delta:preserve_file")
                .count(),
            0
        );
        assert_eq!(
            log_sok
                .iter()
                .filter(|x| x.as_str() == "apply_delta:preserve_dir")
                .count(),
            2
        );
        assert_eq!(snap(&only_sym), only_s0);
        assert_eq!(
            fs::read_link(&only_sym).unwrap(),
            Path::new("/does/not/exist/target")
        );

        // Recovery path on symlink-only WAL: fault on preserve_dir retains WAL; retry clears it.
        let store_s = ws_s_safe.open_subdir(STORE_DIR).unwrap();
        let wal_s = WalEntry {
            target_head: Some(adm_s.node.node_hash.clone()),
            delta: adm_s.node.delta.clone(),
        };
        write_atomic_fsync(
            &store_s.fd,
            "WAL",
            &serde_json::to_vec_pretty(&wal_s).unwrap(),
            0o600,
        )
        .unwrap();
        let guard_srf = fsync_fault::arm("apply_delta:preserve_dir", 1);
        assert!(matches!(
            recover_wal_if_present(&ws_s, &ws_s_safe),
            Err(LenrekError::Io(_))
        ));
        drop(guard_srf);
        assert!(ws_s.join(".lenrek/WAL").exists());

        assert!(recover_wal_if_present(&ws_s, &ws_s_safe).unwrap());
        assert!(!ws_s.join(".lenrek/WAL").exists());
        assert_eq!(snap(&only_sym), only_s0);
        assert!(load_verified_baseline(&ws_s).is_ok());
    }

    #[test]
    fn p3_m5_wal_recovery_retains_wal_on_eacces_during_phase1() {
        struct RestorePerm(PathBuf);
        impl Drop for RestorePerm {
            fn drop(&mut self) {
                let _ = fs::set_permissions(&self.0, fs::Permissions::from_mode(0o700));
            }
        }

        let tmp = TempDir::new().unwrap();
        let ws = tmp.path().join("ws");
        fs::create_dir_all(ws.join("locked")).unwrap();
        fs::write(ws.join("lenrek.toml"), TEST_TOML).unwrap();
        fs::write(ws.join("locked/f.txt"), "v1\n").unwrap();

        let (ws_safe, u0, law0) = scan_workspace(&ws).unwrap();
        let g = admit_genesis(
            &u0,
            &authorize_law_amend(&law0, true).unwrap(),
            test_metrics(),
            None,
        )
        .unwrap();
        let head_v1 = g.node.node_hash.clone();
        commit_admitted(&ws, &ws_safe, &g, None).unwrap();

        // Prepare a WAL whose rollback deletes `locked/f.txt` (Phase 1 delete under 0000 dir).
        let store = ws_safe.open_subdir(STORE_DIR).unwrap();
        let wal = WalEntry {
            target_head: Some(head_v1.clone()),
            delta: vec![DeltaEntry {
                path: "locked/f.txt".into(),
                old: Some(Entry::File {
                    sha256: hash_blob(b"v1\n"),
                    exec: false,
                }),
                new: None,
            }],
        };
        write_atomic_fsync(
            &store.fd,
            "WAL",
            &serde_json::to_vec_pretty(&wal).unwrap(),
            0o600,
        )
        .unwrap();

        let locked = ws.join("locked");
        fs::set_permissions(&locked, fs::Permissions::from_mode(0o000)).unwrap();
        let _restore = RestorePerm(locked.clone());

        let err = recover_wal_if_present(&ws, &ws_safe).unwrap_err();
        assert!(
            matches!(err, LenrekError::Io(_)),
            "expected EACCES Io error, got {err:?}"
        );
        assert!(
            ws.join(".lenrek/WAL").exists(),
            "WAL must NOT be unlinked when Phase 1 encounters EACCES"
        );

        // Restore permissions -> recovery succeeds, deletes `locked/f.txt` & prunes `locked/`, unlinks WAL.
        fs::set_permissions(&locked, fs::Permissions::from_mode(0o700)).unwrap();
        assert!(recover_wal_if_present(&ws, &ws_safe).unwrap());
        assert!(!ws.join(".lenrek/WAL").exists());
        assert!(!ws.join("locked").exists());
    }

    #[test]
    fn p3_m12_genesis_fsyncs_live_files_and_ancestors_before_head() {
        use std::os::unix::fs::symlink;

        let tmp = TempDir::new().unwrap();
        let ws = tmp.path().join("ws");
        fs::create_dir_all(ws.join("sub")).unwrap();
        fs::write(ws.join("lenrek.toml"), TEST_TOML).unwrap();
        fs::write(ws.join("sub/a.txt"), "genesis-file\n").unwrap();
        symlink("/nonexistent/genesis_target", ws.join("sub/dangling.sym")).unwrap();

        let (ws_safe, u0, law0) = scan_workspace(&ws).unwrap();
        let auth = authorize_law_amend(&law0, true).unwrap();
        let genesis = admit_genesis(&u0, &auth, test_metrics(), None).unwrap();

        // 1. Fault on preserve_file blocks HEAD publication (`!HEAD.exists()`).
        let guard_f = fsync_fault::arm("apply_delta:preserve_file", 1);
        let err_f = commit_admitted(&ws, &ws_safe, &genesis, None).unwrap_err();
        drop(guard_f);
        assert!(matches!(err_f, LenrekError::Io(ref m) if m.contains("apply_delta:preserve_file")));
        assert!(
            !ws.join(".lenrek/HEAD").exists(),
            "HEAD must not be published when Genesis preserve_file fsync fails"
        );

        // 2. Fault on preserve_dir blocks HEAD publication (`!HEAD.exists()`).
        let guard_d = fsync_fault::arm("apply_delta:preserve_dir", 1);
        let err_d = commit_admitted(&ws, &ws_safe, &genesis, None).unwrap_err();
        drop(guard_d);
        assert!(matches!(err_d, LenrekError::Io(ref m) if m.contains("apply_delta:preserve_dir")));
        assert!(
            !ws.join(".lenrek/HEAD").exists(),
            "HEAD must not be published when Genesis preserve_dir fsync fails"
        );

        // 3. Clean Genesis logs preserve_file (2 regular files, 0 for dangling symlink) and
        //    preserve_dir (all ancestor links) strictly BEFORE write_atomic:HEAD.
        let guard_ok = fsync_fault::arm("__none__", 0);
        commit_admitted(&ws, &ws_safe, &genesis, None).unwrap();
        let log = fsync_fault::take_log();
        drop(guard_ok);

        let pos_head = log
            .iter()
            .position(|x| x == "write_atomic:HEAD")
            .expect("missing write_atomic:HEAD");
        let file_syncs: Vec<usize> = log
            .iter()
            .enumerate()
            .filter_map(|(i, x)| (x == "apply_delta:preserve_file").then_some(i))
            .collect();
        let dir_syncs: Vec<usize> = log
            .iter()
            .enumerate()
            .filter_map(|(i, x)| (x == "apply_delta:preserve_dir").then_some(i))
            .collect();
        assert_eq!(
            file_syncs.len(),
            2,
            "expected preserve_file for lenrek.toml + sub/a.txt only; log={log:?}"
        );
        assert_eq!(
            dir_syncs.len(),
            5,
            "expected preserve_dir for ws (lenrek.toml) + sub,ws (sub/a.txt) + sub,ws (sub/dangling.sym); log={log:?}"
        );
        assert!(
            *file_syncs.last().unwrap() < pos_head && *dir_syncs.last().unwrap() < pos_head,
            "all Genesis live file & ancestor fsyncs must precede write_atomic:HEAD; log={log:?}"
        );
        assert_eq!(
            load_verified_baseline(&ws)
                .unwrap()
                .3
                .baseline()
                .head()
                .node_hash,
            genesis.node.node_hash
        );
    }

    #[test]
    fn p3_m13_lock_ex_reaps_atomic_tmp_in_store_objs_and_nodes() {
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt;
        use std::os::unix::fs::symlink;

        let (tmp, ws, head_v1) = init_ws_genesis();
        let outside = tmp.path().join("outside_canary.txt");
        fs::write(&outside, "canary\n").unwrap();

        let store_dirs = [
            ws.join(".lenrek"),
            ws.join(".lenrek/objects"),
            ws.join(".lenrek/nodes"),
        ];
        for d in &store_dirs {
            fs::write(d.join(".lenrek.tmp.1.1"), "orphan-pid1").unwrap();
            fs::write(
                d.join(format!(".lenrek.tmp.{}.888", std::process::id())),
                "orphan-self",
            )
            .unwrap();
            fs::write(d.join(".lenrek.tmp.foo"), "keep-foo").unwrap();
            fs::create_dir(d.join(".lenrek.tmp.1.2")).unwrap();
            fs::write(d.join(".lenrek.tmp.1.2/keep"), "keep-dir").unwrap();
            symlink(&outside, d.join(".lenrek.tmp.1.3")).unwrap();
            fs::write(d.join(OsStr::from_bytes(b".lenrek.tmp.1.\xff")), "keep-raw").unwrap();
        }

        let ws_safe = SafeDir::open_root(&ws).unwrap();
        assert!(!recover_wal_if_present(&ws, &ws_safe).unwrap());

        for d in &store_dirs {
            assert!(!d.join(".lenrek.tmp.1.1").exists(), "not reaped in {d:?}");
            assert!(
                !d.join(format!(".lenrek.tmp.{}.888", std::process::id()))
                    .exists(),
                "not reaped in {d:?}"
            );
            assert_eq!(
                fs::read_to_string(d.join(".lenrek.tmp.foo")).unwrap(),
                "keep-foo"
            );
            assert!(d.join(".lenrek.tmp.1.2").is_dir());
            assert_eq!(
                fs::read_to_string(d.join(".lenrek.tmp.1.2/keep")).unwrap(),
                "keep-dir"
            );
            assert!(
                fs::symlink_metadata(d.join(".lenrek.tmp.1.3"))
                    .unwrap()
                    .file_type()
                    .is_symlink()
            );
            assert_eq!(
                fs::read_to_string(d.join(OsStr::from_bytes(b".lenrek.tmp.1.\xff"))).unwrap(),
                "keep-raw"
            );
        }
        assert_eq!(fs::read_to_string(&outside).unwrap(), "canary\n");
        assert_eq!(
            load_verified_baseline(&ws)
                .unwrap()
                .3
                .baseline()
                .head()
                .node_hash,
            head_v1
        );
    }

    #[test]
    fn l5_genesis_write_atomic_faults_and_corrupt_cas_blob_in_wal_recovery() {
        // Part 1: Genesis write_atomic:file fault blocks HEAD creation; write_atomic:HEAD fault
        // propagates Io; clean Genesis logs write_atomic:file before write_atomic:HEAD.
        {
            let tmp = TempDir::new().unwrap();
            let ws = tmp.path().join("ws");
            fs::create_dir_all(&ws).unwrap();
            fs::write(ws.join("lenrek.toml"), TEST_TOML).unwrap();
            fs::write(ws.join("a.txt"), "v1\n").unwrap();

            let (ws_safe, u0, law0) = scan_workspace(&ws).unwrap();
            let genesis = admit_genesis(
                &u0,
                &authorize_law_amend(&law0, true).unwrap(),
                test_metrics(),
                None,
            )
            .unwrap();

            // First write_atomic:file in Genesis is the node JSON; arm fail_count=1 on
            // write_atomic:file (blocking node + HEAD), then fail_count=1 on write_atomic:HEAD.
            let guard_node = fsync_fault::arm("write_atomic:file", 1);
            let e_node = commit_admitted(&ws, &ws_safe, &genesis, None).unwrap_err();
            drop(guard_node);
            assert!(matches!(e_node, LenrekError::Io(ref m) if m.contains("write_atomic:file")));
            assert!(!ws.join(".lenrek/HEAD").exists());
            assert!(
                !ws.join(format!(".lenrek/nodes/{}.json", genesis.node.node_hash))
                    .exists()
            );

            // Fail on Genesis write_atomic:HEAD dir fsync: reports Io error.
            let guard_head = fsync_fault::arm("write_atomic:HEAD", 1);
            let e_head = commit_admitted(&ws, &ws_safe, &genesis, None).unwrap_err();
            let log_head = fsync_fault::take_log();
            drop(guard_head);
            assert!(matches!(e_head, LenrekError::Io(ref m) if m.contains("write_atomic:HEAD")));
            let last_file_pos = log_head
                .iter()
                .rposition(|x| x == "write_atomic:file")
                .expect("expected write_atomic:file before HEAD");
            let head_pos = log_head
                .iter()
                .position(|x| x == "write_atomic:HEAD")
                .expect("expected write_atomic:HEAD");
            assert!(last_file_pos < head_pos);
            assert_eq!(
                fs::read_to_string(ws.join(".lenrek/HEAD")).unwrap().trim(),
                genesis.node.node_hash
            );
            assert!(load_verified_baseline(&ws).is_ok());

            // Fresh workspace: clean Genesis orders write_atomic:file < write_atomic:HEAD.
            let ws2 = tmp.path().join("ws2");
            fs::create_dir_all(&ws2).unwrap();
            fs::write(ws2.join("lenrek.toml"), TEST_TOML).unwrap();
            fs::write(ws2.join("a.txt"), "v1\n").unwrap();
            let (ws2_safe, u0_2, law0_2) = scan_workspace(&ws2).unwrap();
            let g2 = admit_genesis(
                &u0_2,
                &authorize_law_amend(&law0_2, true).unwrap(),
                test_metrics(),
                None,
            )
            .unwrap();
            let guard_ok = fsync_fault::arm("__none__", 0);
            commit_admitted(&ws2, &ws2_safe, &g2, None).unwrap();
            let log_ok = fsync_fault::take_log();
            drop(guard_ok);
            let pos_node_dir = log_ok
                .iter()
                .position(|x| x == &format!("write_atomic:{}.json", g2.node.node_hash))
                .expect("missing node dir sync");
            let pos_head_file = log_ok[pos_node_dir..]
                .iter()
                .position(|x| x == "write_atomic:file")
                .map(|off| pos_node_dir + off)
                .expect("missing HEAD write_atomic:file");
            let pos_head_dir = log_ok
                .iter()
                .position(|x| x == "write_atomic:HEAD")
                .expect("missing HEAD dir sync");
            assert!(pos_node_dir < pos_head_file && pos_head_file < pos_head_dir);
        }

        // Part 2: Corrupt CAS blob during recover_wal_locked returns Tampered, retains WAL,
        // and NEVER overwrites or corrupts the live file!
        {
            let (tmp, ws, head_v1) = init_ws_genesis();
            let cand = tmp.path().join("cand");
            let (verified, admitted_v2) = prepare_v2_step(&ws, &cand);
            let head_v2 = admitted_v2.node.node_hash.clone();
            let cand_safe = SafeDir::open_root(&cand).unwrap();

            // Commit v2 with fault on HEAD dir sync so HEAD=v2 and WAL remains active.
            let guard = fsync_fault::arm("write_atomic:HEAD", 1);
            let _ = commit_admitted(
                &ws,
                &cand_safe,
                &admitted_v2,
                Some((
                    verified.baseline().world_hash(),
                    verified.baseline().law_hash(),
                    &head_v1,
                )),
            )
            .unwrap_err();
            drop(guard);
            assert!(ws.join(".lenrek/WAL").exists());
            assert_eq!(fs::read_to_string(ws.join("a.txt")).unwrap(), "v2\n");

            // Simulate rollback path (HEAD still at v1) AND corrupt v1's CAS blob for `a.txt`!
            fs::write(ws.join(".lenrek/HEAD"), format!("{head_v1}\n")).unwrap();
            let v1_sha = hash_blob(b"v1\n");
            let blob_p = ws.join(".lenrek/objects").join(&v1_sha);
            fs::set_permissions(&blob_p, fs::Permissions::from_mode(0o644)).unwrap();
            fs::write(&blob_p, b"CORRUPT_PAYLOAD\n").unwrap();

            let ws_safe = SafeDir::open_root(&ws).unwrap();
            let err = recover_wal_if_present(&ws, &ws_safe).unwrap_err();
            assert!(
                matches!(err, LenrekError::Tampered(ref m) if m.contains("hash mismatch")),
                "expected Tampered on corrupt CAS blob in WAL recovery, got {err:?}"
            );
            assert!(
                ws.join(".lenrek/WAL").exists(),
                "WAL must remain intact when CAS blob verification fails"
            );
            assert_eq!(
                fs::read_to_string(ws.join("a.txt")).unwrap(),
                "v2\n",
                "live file must NOT be overwritten with corrupt CAS bytes"
            );
            assert_eq!(
                fs::read_dir(ws.join(".lenrek/tmp")).unwrap().count(),
                0,
                "failed staged file must be unlinked"
            );
            let _ = head_v2;
        }
    }

    #[test]
    fn l6_genesis_refuses_preexisting_wal_and_non_creating_store_open() {
        use std::os::unix::fs::symlink;

        // 1. Uninitialized workspace: open_store_dirs, recover_wal_if_present, and revert_head
        //    (both dry_run and non-dry_run) all fail WITHOUT creating `.lenrek/`.
        let tmp_uninit = TempDir::new().unwrap();
        let ws_uninit = tmp_uninit.path().join("ws");
        fs::create_dir_all(&ws_uninit).unwrap();
        fs::write(ws_uninit.join("lenrek.toml"), TEST_TOML).unwrap();
        let ws_uninit_safe = SafeDir::open_root(&ws_uninit).unwrap();

        assert!(matches!(
            open_store_dirs(&ws_uninit_safe),
            Err(LenrekError::Invalid(_))
        ));
        assert!(matches!(
            recover_wal_if_present(&ws_uninit, &ws_uninit_safe),
            Err(LenrekError::Invalid(_))
        ));
        assert!(matches!(
            revert_head(&ws_uninit, true, |_, _, _| true),
            Err(LenrekError::Invalid(_))
        ));
        assert!(matches!(
            revert_head(&ws_uninit, false, |_, _, _| true),
            Err(LenrekError::Invalid(_))
        ));
        assert!(
            !ws_uninit.join(".lenrek").exists(),
            "read-only/revert/WAL-recovery calls must never create .lenrek/"
        );

        // 2. Genesis commit_admitted refuses pre-existing `.lenrek/WAL` (both regular WAL whose
        //    rollback would delete/clobber live files, and dangling symlink WAL) without modifying disk.
        let tmp = TempDir::new().unwrap();
        let ws = tmp.path().join("ws");
        fs::create_dir_all(ws.join(".lenrek/objects")).unwrap();
        fs::create_dir_all(ws.join(".lenrek/nodes")).unwrap();
        fs::create_dir_all(ws.join(".lenrek/tmp")).unwrap();
        fs::write(ws.join("lenrek.toml"), TEST_TOML).unwrap();
        fs::write(ws.join("precious.txt"), "do-not-delete\n").unwrap();

        let (ws_safe, u0, law0) = scan_workspace(&ws).unwrap();
        let genesis = admit_genesis(
            &u0,
            &authorize_law_amend(&law0, true).unwrap(),
            test_metrics(),
            None,
        )
        .unwrap();

        // Plant a regular WAL whose inverse would DELETE `precious.txt`!
        let evil_wal = WalEntry {
            target_head: Some("a".repeat(64)),
            delta: vec![DeltaEntry {
                path: "precious.txt".into(),
                old: None,
                new: Some(Entry::File {
                    sha256: hash_blob(b"do-not-delete\n"),
                    exec: false,
                }),
            }],
        };
        fs::write(
            ws.join(".lenrek/WAL"),
            serde_json::to_vec_pretty(&evil_wal).unwrap(),
        )
        .unwrap();

        let err_reg = commit_admitted(&ws, &ws_safe, &genesis, None).unwrap_err();
        assert!(
            matches!(err_reg, LenrekError::Tampered(ref m) if m.contains("unresolved .lenrek/WAL during genesis")),
            "expected Tampered genesis WAL refusal, got {err_reg:?}"
        );
        assert_eq!(
            fs::read_to_string(ws.join("precious.txt")).unwrap(),
            "do-not-delete\n",
            "Genesis must NEVER roll back a pre-existing WAL against live disk"
        );
        assert!(ws.join(".lenrek/WAL").exists());
        assert!(!ws.join(".lenrek/HEAD").exists());

        // Also refuse a dangling symlink at `.lenrek/WAL` during Genesis.
        fs::remove_file(ws.join(".lenrek/WAL")).unwrap();
        symlink("/nonexistent/wal_target", ws.join(".lenrek/WAL")).unwrap();
        let err_sym = commit_admitted(&ws, &ws_safe, &genesis, None).unwrap_err();
        assert!(
            matches!(err_sym, LenrekError::Tampered(ref m) if m.contains("unresolved .lenrek/WAL during genesis")),
            "expected Tampered on symlinked WAL during genesis, got {err_sym:?}"
        );
        assert_eq!(
            fs::read_to_string(ws.join("precious.txt")).unwrap(),
            "do-not-delete\n"
        );
        assert!(!ws.join(".lenrek/HEAD").exists());
    }
}
