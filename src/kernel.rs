use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fmt;
use std::fs::{self, File};
use std::io::{ErrorKind, Read};
use std::path::{Path, PathBuf};
use std::str::FromStr;

pub const CONFIG_FILE: &str = "lenrek.toml";
pub const STORE_DIR: &str = ".lenrek";
pub const SCHEMA_VERSION: u32 = 1;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LenrekError {
    Rejected(String),
    Tampered(String),
    Usage(String),
    Invalid(String),
    Io(String),
}

impl LenrekError {
    pub fn exit_code(&self) -> i32 {
        match self {
            Self::Rejected(_) | Self::Tampered(_) => 1,
            _ => 2,
        }
    }
}
impl fmt::Display for LenrekError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Rejected(m) => write!(f, "REJECTED: {m}"),
            Self::Tampered(m) => write!(f, "TAMPERED: {m}"),
            Self::Usage(m) => write!(f, "usage error: {m}"),
            Self::Invalid(m) => write!(f, "{m}"),
            Self::Io(m) => write!(f, "I/O error: {m}"),
        }
    }
}
impl std::error::Error for LenrekError {}
impl From<std::io::Error> for LenrekError {
    fn from(e: std::io::Error) -> Self {
        Self::Io(e.to_string())
    }
}
pub type Result<T> = std::result::Result<T, LenrekError>;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum CollapseMode {
    #[default]
    Ask,
    Auto,
    Never,
}

impl FromStr for CollapseMode {
    type Err = LenrekError;
    fn from_str(s: &str) -> Result<Self> {
        match s {
            "ask" => Ok(Self::Ask),
            "auto" => Ok(Self::Auto),
            "never" => Ok(Self::Never),
            _ => Err(LenrekError::Usage(format!("invalid collapse `{s}`"))),
        }
    }
}
impl fmt::Display for CollapseMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Ask => "ask",
            Self::Auto => "auto",
            Self::Never => "never",
        })
    }
}

fn default_timeout() -> u64 {
    120
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LawConfig {
    #[serde(default)]
    pub offline: bool,
    #[serde(default)]
    pub sandbox: bool,
    #[serde(default = "default_timeout")]
    pub timeout_secs: u64,
    #[serde(default)]
    pub collapse: CollapseMode,
    #[serde(default)]
    pub protect: Vec<String>,
    #[serde(default)]
    pub read_paths: Vec<String>,
    #[serde(default)]
    pub exclude: Vec<String>,
}
impl Default for LawConfig {
    fn default() -> Self {
        Self {
            offline: false,
            sandbox: false,
            timeout_secs: 120,
            collapse: CollapseMode::Ask,
            protect: vec![],
            read_paths: vec![],
            exclude: vec![],
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InvariantSpec {
    pub name: String,
    pub run: String,
    pub weight: u64,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LenrekConfig {
    #[serde(default)]
    pub law: LawConfig,
    #[serde(default)]
    pub invariant: Vec<InvariantSpec>,
}

pub fn normalize_rel_path(raw: &str) -> Result<String> {
    let t = raw.trim_end_matches('/');
    if t.is_empty() || t.starts_with('/') || t.contains('\0') || t.contains('\\') {
        return Err(LenrekError::Invalid(format!("invalid path `{raw}`")));
    }
    let parts: Vec<&str> = t.split('/').collect();
    if parts
        .iter()
        .any(|p| p.is_empty() || *p == "." || *p == "..")
    {
        return Err(LenrekError::Invalid(format!("invalid segment `{raw}`")));
    }
    Ok(parts.join("/"))
}

pub fn normalize_prefixes(raw: &[String]) -> Result<Vec<String>> {
    raw.iter()
        .map(|s| normalize_rel_path(s))
        .collect::<Result<BTreeSet<_>>>()
        .map(|s| s.into_iter().collect())
}

impl LenrekConfig {
    pub fn parse(raw: &str) -> Result<Self> {
        let mut cfg: Self = toml::from_str(raw)
            .map_err(|e| LenrekError::Invalid(format!("invalid {CONFIG_FILE}: {e}")))?;
        let mut seen = HashSet::new();
        for inv in &cfg.invariant {
            if inv.name.trim().is_empty()
                || inv.run.trim().is_empty()
                || inv.weight == 0
                || !seen.insert(&inv.name)
            {
                return Err(LenrekError::Invalid(format!(
                    "invalid invariant `{}`",
                    inv.name
                )));
            }
        }
        cfg.law.protect = normalize_prefixes(&cfg.law.protect)?;
        cfg.law.exclude = normalize_prefixes(&cfg.law.exclude)?;
        if cfg
            .law
            .read_paths
            .iter()
            .any(|p| p.trim().is_empty() || p.contains('\0'))
        {
            return Err(LenrekError::Invalid("invalid read_paths".into()));
        }
        Ok(cfg)
    }
    pub fn load(ws: &Path) -> Result<Self> {
        ensure_single_root_config(ws)?;
        Self::parse(&read_regular_text(&ws.join(CONFIG_FILE))?)
    }
}

pub fn ensure_single_root_config(ws: &Path) -> Result<()> {
    let matches: Vec<String> = fs::read_dir(ws)?
        .filter_map(|e| {
            e.ok().and_then(|d| {
                d.file_name()
                    .to_str()
                    .filter(|n| n.eq_ignore_ascii_case(CONFIG_FILE))
                    .map(str::to_string)
            })
        })
        .collect();
    if matches.len() > 1 || (matches.len() == 1 && matches[0] != CONFIG_FILE) {
        return Err(LenrekError::Invalid(format!(
            "ambiguous/mis-cased {CONFIG_FILE}: {matches:?}"
        )));
    }
    Ok(())
}

fn read_regular_text(path: &Path) -> Result<String> {
    String::from_utf8(read_regular_bytes(path)?)
        .map_err(|_| LenrekError::Invalid(format!("non-UTF-8 {}", path.display())))
}

pub fn read_regular_bytes(path: &Path) -> Result<Vec<u8>> {
    let meta = fs::symlink_metadata(path)?;
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return Err(LenrekError::Invalid(format!(
            "not regular file: {}",
            path.display()
        )));
    }
    #[cfg(unix)]
    let mut f = {
        use rustix::fs::{Mode, OFlags, open};
        File::from(
            open(
                path,
                OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
                Mode::empty(),
            )
            .map_err(|e| std::io::Error::from_raw_os_error(e.raw_os_error()))?,
        )
    };
    #[cfg(not(unix))]
    let mut f = File::open(path)?;
    if !f.metadata()?.file_type().is_file() {
        return Err(LenrekError::Invalid(format!(
            "not regular file: {}",
            path.display()
        )));
    }
    let mut buf = Vec::new();
    f.read_to_end(&mut buf)?;
    Ok(buf)
}

pub fn sha256_hex(b: &[u8]) -> String {
    Sha256::digest(b)
        .iter()
        .map(|x| format!("{x:02x}"))
        .collect()
}
pub fn is_valid_sha256(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase")]
pub enum EntryState {
    File { mode: u32, sha256: String },
    Symlink { target: String },
}
pub type Manifest = BTreeMap<String, EntryState>;

pub fn is_internal_component(n: &str) -> bool {
    n.eq_ignore_ascii_case(STORE_DIR) || n.eq_ignore_ascii_case(".git")
}
pub fn path_matches_prefix(path: &str, prefix: &str) -> bool {
    path == prefix
        || path
            .strip_prefix(prefix)
            .is_some_and(|r| r.starts_with('/'))
}
pub fn is_law_path(path: &str, protect: &[String]) -> bool {
    path.eq_ignore_ascii_case(CONFIG_FILE)
        || path
            .rsplit('/')
            .next()
            .unwrap_or(path)
            .eq_ignore_ascii_case(".gitignore")
        || protect.iter().any(|p| path_matches_prefix(path, p))
}

#[cfg(unix)]
fn file_mode_0o777(m: &fs::Metadata) -> u32 {
    use std::os::unix::fs::PermissionsExt;
    m.permissions().mode() & 0o777
}
#[cfg(not(unix))]
fn file_mode_0o777(m: &fs::Metadata) -> u32 {
    if m.permissions().readonly() {
        0o444
    } else {
        0o644
    }
}

pub fn scan_manifest(ws: &Path) -> Result<Manifest> {
    ensure_single_root_config(ws)?;
    let walk = ignore::WalkBuilder::new(ws)
        .parents(false)
        .git_global(false)
        .git_exclude(false)
        .require_git(false)
        .hidden(false)
        .follow_links(false)
        .filter_entry(|e| {
            e.file_name()
                .to_str()
                .is_none_or(|n| !is_internal_component(n))
        })
        .build();
    let mut out = BTreeMap::new();
    for item in walk {
        let entry = item.map_err(|e| LenrekError::Io(e.to_string()))?;
        let full = entry.path();
        if full == ws {
            continue;
        }
        let rel = normalize_rel_path(
            &full
                .strip_prefix(ws)
                .map_err(|e| LenrekError::Io(e.to_string()))?
                .to_str()
                .ok_or_else(|| LenrekError::Invalid("non-UTF-8 path".into()))?
                .replace('\\', "/"),
        )?;
        let meta = fs::symlink_metadata(full)?;
        if meta.file_type().is_symlink() {
            let target = fs::read_link(full)?
                .to_str()
                .ok_or_else(|| LenrekError::Invalid("non-UTF-8 symlink".into()))?
                .to_string();
            out.insert(rel, EntryState::Symlink { target });
        } else if meta.file_type().is_file() {
            out.insert(
                rel,
                EntryState::File {
                    mode: file_mode_0o777(&meta),
                    sha256: sha256_hex(&read_regular_bytes(full)?),
                },
            );
        }
    }
    Ok(out)
}

fn push_line(buf: &mut Vec<u8>, path: &str, st: &EntryState) {
    match st {
        EntryState::File { mode, sha256 } => {
            buf.extend_from_slice(format!("F\0{path}\0{:04o}\0{sha256}\n", mode & 0o777).as_bytes())
        }
        EntryState::Symlink { target } => {
            buf.extend_from_slice(b"L\0");
            buf.extend_from_slice(path.as_bytes());
            buf.push(0);
            buf.extend_from_slice(&(target.len() as u64).to_le_bytes());
            buf.extend_from_slice(target.as_bytes());
            buf.push(b'\n');
        }
    }
}

pub fn encode_manifest(m: &Manifest) -> Vec<u8> {
    let mut buf = Vec::from(&b"LENREK-W1\0"[..]);
    for (p, s) in m {
        push_line(&mut buf, p, s);
    }
    buf
}

fn take_until<'a>(b: &'a [u8], pos: &mut usize, delim: u8) -> Result<&'a str> {
    let idx = b[*pos..]
        .iter()
        .position(|&c| c == delim)
        .ok_or_else(|| LenrekError::Tampered("truncated manifest".into()))?;
    let s = std::str::from_utf8(&b[*pos..*pos + idx])
        .map_err(|_| LenrekError::Tampered("non-UTF-8 manifest".into()))?;
    *pos += idx + 1;
    Ok(s)
}

pub fn decode_manifest(b: &[u8]) -> Result<Manifest> {
    if !b.starts_with(b"LENREK-W1\0") {
        return Err(LenrekError::Tampered("bad manifest header".into()));
    }
    let (mut pos, mut out) = (10usize, BTreeMap::new());
    while pos < b.len() {
        let kind = b[pos];
        if b.get(pos + 1) != Some(&0) {
            return Err(LenrekError::Tampered("malformed manifest".into()));
        }
        pos += 2;
        let path = normalize_rel_path(take_until(b, &mut pos, 0)?)
            .map_err(|e| LenrekError::Tampered(e.to_string()))?;
        match kind {
            b'F' => {
                let mode = u32::from_str_radix(take_until(b, &mut pos, 0)?, 8)
                    .map_err(|_| LenrekError::Tampered("bad mode".into()))?;
                let sha256 = take_until(b, &mut pos, b'\n')?.to_string();
                if !is_valid_sha256(&sha256) {
                    return Err(LenrekError::Tampered("bad sha256".into()));
                }
                out.insert(
                    path,
                    EntryState::File {
                        mode: mode & 0o777,
                        sha256,
                    },
                );
            }
            b'L' => {
                let lb: [u8; 8] = b
                    .get(pos..pos + 8)
                    .and_then(|s| s.try_into().ok())
                    .ok_or_else(|| LenrekError::Tampered("bad symlink".into()))?;
                let tl = u64::from_le_bytes(lb) as usize;
                pos += 8;
                let target = std::str::from_utf8(
                    b.get(pos..pos + tl)
                        .ok_or_else(|| LenrekError::Tampered("bad symlink".into()))?,
                )
                .map_err(|_| LenrekError::Tampered("non-UTF-8 symlink".into()))?
                .to_string();
                pos += tl;
                if b.get(pos) != Some(&b'\n') {
                    return Err(LenrekError::Tampered("bad symlink".into()));
                }
                pos += 1;
                out.insert(path, EntryState::Symlink { target });
            }
            _ => return Err(LenrekError::Tampered("unknown entry kind".into())),
        }
    }
    Ok(out)
}

pub fn world_hash(m: &Manifest) -> String {
    sha256_hex(&encode_manifest(m))
}

pub fn law_hash(m: &Manifest, protect: &[String]) -> Result<String> {
    let prefixes = normalize_prefixes(protect)?;
    let mut buf = Vec::from(&b"LENREK-L1\0TOML\0"[..]);
    for (p, s) in m
        .iter()
        .filter(|(p, _)| p.eq_ignore_ascii_case(CONFIG_FILE))
    {
        push_line(&mut buf, p, s);
    }
    buf.extend_from_slice(b"IGN\0");
    for (p, s) in m.iter().filter(|(p, _)| {
        p.rsplit('/')
            .next()
            .unwrap_or(p)
            .eq_ignore_ascii_case(".gitignore")
    }) {
        push_line(&mut buf, p, s);
    }
    buf.extend_from_slice(b"PROT\0");
    buf.extend_from_slice(&(prefixes.len() as u64).to_le_bytes());
    for p in &prefixes {
        buf.extend_from_slice(&(p.len() as u64).to_le_bytes());
        buf.extend_from_slice(p.as_bytes());
    }
    buf.push(0);
    for (path, s) in m
        .iter()
        .filter(|(path, _)| prefixes.iter().any(|p| path_matches_prefix(path, p)))
    {
        push_line(&mut buf, path, s);
    }
    Ok(sha256_hex(&buf))
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeltaEntry {
    pub path: String,
    pub before: Option<EntryState>,
    pub after: Option<EntryState>,
}

pub fn diff_manifests(before: &Manifest, after: &Manifest) -> Vec<DeltaEntry> {
    before
        .keys()
        .chain(after.keys())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .filter_map(|p| {
            let (b, a) = (before.get(p).cloned(), after.get(p).cloned());
            (b != a).then(|| DeltaEntry {
                path: p.clone(),
                before: b,
                after: a,
            })
        })
        .collect()
}

pub fn invert_delta(delta: &[DeltaEntry]) -> Vec<DeltaEntry> {
    delta
        .iter()
        .map(|d| DeltaEntry {
            path: d.path.clone(),
            before: d.after.clone(),
            after: d.before.clone(),
        })
        .collect()
}

pub fn apply_delta(m: &Manifest, delta: &[DeltaEntry]) -> Result<Manifest> {
    let mut next = m.clone();
    for d in delta {
        if next.get(&d.path) != d.before.as_ref() {
            return Err(LenrekError::Tampered(format!(
                "pre-image mismatch `{}`",
                d.path
            )));
        }
        match &d.after {
            Some(s) => {
                next.insert(d.path.clone(), s.clone());
            }
            None => {
                next.remove(&d.path);
            }
        }
    }
    Ok(next)
}

pub fn validate_delta(delta: &[DeltaEntry]) -> Result<()> {
    if delta.is_empty() {
        return Err(LenrekError::Rejected("empty delta".into()));
    }
    let mut prev = "";
    for d in delta {
        normalize_rel_path(&d.path)?;
        if d.before == d.after || (!prev.is_empty() && prev >= d.path.as_str()) {
            return Err(LenrekError::Tampered(format!("invalid delta `{}`", d.path)));
        }
        for st in [&d.before, &d.after].into_iter().flatten() {
            if let EntryState::File { sha256, .. } = st
                && !is_valid_sha256(sha256)
            {
                return Err(LenrekError::Tampered("bad blob sha256".into()));
            }
        }
        prev = &d.path;
    }
    Ok(())
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofNode {
    pub schema_version: u32,
    pub id: String,
    pub parent: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub message: Option<String>,
    pub world_before: String,
    pub world_after: String,
    pub law_before: String,
    pub law_after: String,
    pub energy_before: u64,
    pub energy_after: u64,
    pub failing_before: Vec<(String, String)>,
    pub failing_after: Vec<(String, String)>,
    pub delta: Vec<DeltaEntry>,
    pub timestamp_ms: u128,
}

fn push_len(buf: &mut Vec<u8>, s: &str) {
    buf.extend_from_slice(&(s.len() as u64).to_le_bytes());
    buf.extend_from_slice(s.as_bytes());
}
fn push_opt_str(buf: &mut Vec<u8>, s: Option<&str>) {
    match s {
        None => buf.push(0),
        Some(v) => {
            buf.push(1);
            push_len(buf, v);
        }
    }
}
fn push_opt_state(buf: &mut Vec<u8>, st: Option<&EntryState>) {
    match st {
        None => buf.push(0),
        Some(EntryState::File { mode, sha256 }) => {
            buf.push(1);
            buf.extend_from_slice(&(mode & 0o777).to_le_bytes());
            push_len(buf, sha256);
        }
        Some(EntryState::Symlink { target }) => {
            buf.push(2);
            push_len(buf, target);
        }
    }
}

impl ProofNode {
    pub fn canonical_bytes(&self) -> Vec<u8> {
        let mut buf = Vec::from(&b"LENREK-N1\0"[..]);
        buf.extend_from_slice(&self.schema_version.to_le_bytes());
        push_opt_str(&mut buf, self.parent.as_deref());
        push_opt_str(&mut buf, self.message.as_deref());
        for s in [
            &self.world_before,
            &self.world_after,
            &self.law_before,
            &self.law_after,
        ] {
            push_len(&mut buf, s);
        }
        buf.extend_from_slice(&self.energy_before.to_le_bytes());
        buf.extend_from_slice(&self.energy_after.to_le_bytes());
        for list in [&self.failing_before, &self.failing_after] {
            buf.extend_from_slice(&(list.len() as u64).to_le_bytes());
            for (k, v) in list {
                push_len(&mut buf, k);
                push_len(&mut buf, v);
            }
        }
        buf.extend_from_slice(&(self.delta.len() as u64).to_le_bytes());
        for d in &self.delta {
            push_len(&mut buf, &d.path);
            push_opt_state(&mut buf, d.before.as_ref());
            push_opt_state(&mut buf, d.after.as_ref());
        }
        buf.extend_from_slice(&self.timestamp_ms.to_le_bytes());
        buf
    }
    pub fn seal(mut self) -> Self {
        self.schema_version = SCHEMA_VERSION;
        self.id = sha256_hex(&self.canonical_bytes());
        self
    }
    pub fn verify_id(&self) -> Result<()> {
        if self.schema_version != SCHEMA_VERSION
            || !is_valid_sha256(&self.id)
            || sha256_hex(&self.canonical_bytes()) != self.id
        {
            return Err(LenrekError::Tampered(format!(
                "node id mismatch {}",
                self.id
            )));
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AdmitDecision {
    Reject(String),
    Auto,
    NeedsHuman(String),
}

pub fn law_touched(delta: &[DeltaEntry], lb: &str, la: &str, pb: &[String], pa: &[String]) -> bool {
    lb != la
        || delta
            .iter()
            .any(|d| is_law_path(&d.path, pb) || is_law_path(&d.path, pa))
}

pub fn check_pareto_monotone(
    inv_b: &[(String, String)],
    fb: &[(String, String)],
    fa: &[(String, String)],
) -> Result<()> {
    let (fb_s, fa_s): (HashSet<_>, HashSet<_>) = (fb.iter().collect(), fa.iter().collect());
    for inv in inv_b {
        if !fb_s.contains(inv) && fa_s.contains(inv) {
            return Err(LenrekError::Rejected(format!(
                "Pareto regression on `{}`",
                inv.0
            )));
        }
    }
    Ok(())
}

pub struct AdmitInput<'a> {
    pub delta: &'a [DeltaEntry],
    pub invariants_before: &'a [(String, String)],
    pub failing_before: &'a [(String, String)],
    pub failing_after: &'a [(String, String)],
    pub energy_before: u64,
    pub energy_after: u64,
    pub law_amend_required: bool,
    pub amend_law_flag: bool,
    pub collapse: CollapseMode,
}

pub fn admit(inp: AdmitInput<'_>) -> AdmitDecision {
    if let Err(e) = validate_delta(inp.delta) {
        return AdmitDecision::Reject(e.to_string());
    }
    if inp.law_amend_required {
        return if !inp.amend_law_flag {
            AdmitDecision::Reject("law/protected path changed; pass --amend-law".into())
        } else if inp.collapse == CollapseMode::Auto {
            AdmitDecision::Reject("--collapse auto forbidden on law change".into())
        } else {
            AdmitDecision::NeedsHuman("law amendment".into())
        };
    }
    if let Err(e) =
        check_pareto_monotone(inp.invariants_before, inp.failing_before, inp.failing_after)
    {
        return AdmitDecision::Reject(e.to_string());
    }
    if inp.energy_after < inp.energy_before {
        if inp.collapse == CollapseMode::Auto {
            AdmitDecision::Auto
        } else {
            AdmitDecision::NeedsHuman(format!("E {} -> {}", inp.energy_before, inp.energy_after))
        }
    } else if inp.energy_before == 0 && inp.energy_after == 0 {
        if inp.collapse == CollapseMode::Auto {
            AdmitDecision::Reject("0 -> 0 requires confirmation (not --collapse auto)".into())
        } else {
            AdmitDecision::NeedsHuman("equilibrium 0 -> 0".into())
        }
    } else {
        AdmitDecision::Reject(format!(
            "energy did not decrease ({} -> {})",
            inp.energy_before, inp.energy_after
        ))
    }
}

pub fn store_root(ws: &Path) -> PathBuf {
    ws.join(STORE_DIR)
}

pub fn read_head(ws: &Path) -> Result<Option<String>> {
    let hp = store_root(ws).join("HEAD");
    match fs::symlink_metadata(&hp) {
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e.into()),
        Ok(m) if m.file_type().is_symlink() || !m.file_type().is_file() => {
            return Err(LenrekError::Tampered("HEAD not a file".into()));
        }
        Ok(_) => {}
    }
    let id = read_regular_text(&hp)?.trim().to_string();
    if id.is_empty() {
        return Ok(None);
    }
    if !is_valid_sha256(&id) {
        return Err(LenrekError::Tampered("corrupt HEAD".into()));
    }
    Ok(Some(id))
}

pub fn load_node(ws: &Path, id: &str) -> Result<ProofNode> {
    if !is_valid_sha256(id) {
        return Err(LenrekError::Tampered("invalid node id".into()));
    }
    let raw = read_regular_text(
        &store_root(ws)
            .join("objects/nodes")
            .join(format!("{id}.json")),
    )
    .map_err(|_| LenrekError::Tampered(format!("missing node {}", &id[..12])))?;
    let n: ProofNode =
        serde_json::from_str(&raw).map_err(|e| LenrekError::Tampered(e.to_string()))?;
    if n.id != id {
        return Err(LenrekError::Tampered("node id mismatch".into()));
    }
    n.verify_id()?;
    Ok(n)
}

pub fn resolve_node_id(ws: &Path, prefix: Option<&str>) -> Result<String> {
    match prefix {
        None => read_head(ws)?.ok_or_else(|| LenrekError::Invalid("missing HEAD".into())),
        Some(p) if is_valid_sha256(p) => Ok(p.to_string()),
        Some(p) if p.len() >= 4 && p.bytes().all(|b| b.is_ascii_hexdigit()) => {
            let low = p.to_ascii_lowercase();
            let hits: Vec<String> = fs::read_dir(store_root(ws).join("objects/nodes"))
                .map_err(|_| LenrekError::Invalid(format!("unknown node `{p}`")))?
                .filter_map(|e| {
                    e.ok().and_then(|d| {
                        d.file_name()
                            .to_str()?
                            .strip_suffix(".json")
                            .filter(|s| s.starts_with(&low))
                            .map(str::to_string)
                    })
                })
                .collect();
            match hits.as_slice() {
                [one] => Ok(one.clone()),
                [] => Err(LenrekError::Invalid(format!("node `{p}` not found"))),
                _ => Err(LenrekError::Invalid("ambiguous prefix".into())),
            }
        }
        Some(p) => Err(LenrekError::Usage(format!("invalid node `{p}`"))),
    }
}

pub fn load_verified_blob(ws: &Path, sha256: &str) -> Result<Vec<u8>> {
    if !is_valid_sha256(sha256) {
        return Err(LenrekError::Tampered("bad blob hash".into()));
    }
    let b = read_regular_bytes(&store_root(ws).join("objects/blobs").join(sha256))
        .map_err(|_| LenrekError::Tampered("missing blob".into()))?;
    if sha256_hex(&b) != sha256 {
        return Err(LenrekError::Tampered("corrupt blob".into()));
    }
    Ok(b)
}

pub fn load_verified_tree(ws: &Path, wh: &str) -> Result<Manifest> {
    if !is_valid_sha256(wh) {
        return Err(LenrekError::Tampered("bad tree hash".into()));
    }
    let b = read_regular_bytes(&store_root(ws).join("objects/trees").join(wh))
        .map_err(|_| LenrekError::Tampered("missing tree".into()))?;
    if sha256_hex(&b) != wh {
        return Err(LenrekError::Tampered("corrupt tree".into()));
    }
    decode_manifest(&b)
}

#[derive(Debug, Clone)]
pub struct StructuralProof {
    pub total_nodes: usize,
    pub target_node: ProofNode,
    pub manifest_before: Manifest,
    pub manifest_after: Manifest,
    pub config_before: Option<LenrekConfig>,
    pub config_after: LenrekConfig,
}

fn cfg_from_manifest(ws: &Path, m: &Manifest) -> Result<Option<LenrekConfig>> {
    match m.get(CONFIG_FILE) {
        None => Ok(None),
        Some(EntryState::File { sha256, .. }) => {
            let b = load_verified_blob(ws, sha256)?;
            let s = std::str::from_utf8(&b)
                .map_err(|_| LenrekError::Tampered("non-UTF-8 config".into()))?;
            Ok(Some(
                LenrekConfig::parse(s).map_err(|e| LenrekError::Tampered(e.to_string()))?,
            ))
        }
        Some(EntryState::Symlink { .. }) => {
            Err(LenrekError::Tampered("lenrek.toml symlink".into()))
        }
    }
}

pub fn verify_chain_structural(ws: &Path, target_prefix: Option<&str>) -> Result<StructuralProof> {
    if store_root(ws).join("JOURNAL").exists() {
        return Err(LenrekError::Tampered("unresolved JOURNAL".into()));
    }
    let head_id = read_head(ws)?.ok_or_else(|| LenrekError::Tampered("missing HEAD".into()))?;
    let target_id = resolve_node_id(ws, target_prefix)?;
    let (mut cur_id, mut m_cur) = (Some(head_id), scan_manifest(ws)?);
    let live_world = world_hash(&m_cur);
    let (mut visited, mut found, mut count) = (HashSet::new(), None, 0usize);

    while let Some(id) = cur_id {
        if !visited.insert(id.clone()) {
            return Err(LenrekError::Tampered("cycle".into()));
        }
        let node = load_node(ws, &id)?;
        validate_delta(&node.delta)?;
        if world_hash(&m_cur) != node.world_after
            || (count == 0 && live_world != node.world_after)
            || load_verified_tree(ws, &node.world_after)? != m_cur
        {
            return Err(LenrekError::Tampered(format!(
                "world_after mismatch {}",
                &id[..12]
            )));
        }
        for d in &node.delta {
            for st in [&d.before, &d.after].into_iter().flatten() {
                if let EntryState::File { sha256, .. } = st {
                    load_verified_blob(ws, sha256)?;
                }
            }
        }
        let m_before = apply_delta(&m_cur, &invert_delta(&node.delta))?;
        if diff_manifests(&m_before, &m_cur) != node.delta
            || world_hash(&m_before) != node.world_before
        {
            return Err(LenrekError::Tampered("unitarity failed".into()));
        }
        let cfg_a = cfg_from_manifest(ws, &m_cur)?
            .ok_or_else(|| LenrekError::Tampered("missing config".into()))?;
        let cfg_b = cfg_from_manifest(ws, &m_before)?;
        let pb = cfg_b.as_ref().map_or(&[][..], |c| &c.law.protect);
        if law_hash(&m_cur, &cfg_a.law.protect)? != node.law_after
            || law_hash(&m_before, pb)? != node.law_before
        {
            return Err(LenrekError::Tampered("law hash mismatch".into()));
        }
        if !law_touched(
            &node.delta,
            &node.law_before,
            &node.law_after,
            pb,
            &cfg_a.law.protect,
        ) {
            let inv_b: Vec<_> = cfg_b
                .as_ref()
                .map(|c| {
                    c.invariant
                        .iter()
                        .map(|i| (i.name.clone(), i.run.clone()))
                        .collect()
                })
                .unwrap_or_default();
            check_pareto_monotone(&inv_b, &node.failing_before, &node.failing_after)
                .map_err(|e| LenrekError::Tampered(e.to_string()))?;
            if node.energy_after > node.energy_before
                || (node.energy_before > 0 && node.energy_after == node.energy_before)
            {
                return Err(LenrekError::Tampered("energy law violated".into()));
            }
        }
        count += 1;
        if node.id == target_id {
            found = Some((node.clone(), m_before.clone(), m_cur.clone(), cfg_b, cfg_a));
        }
        cur_id = node.parent;
        m_cur = m_before;
    }
    let (target_node, manifest_before, manifest_after, config_before, config_after) =
        found.ok_or_else(|| LenrekError::Tampered("target not in chain".into()))?;
    Ok(StructuralProof {
        total_nodes: count,
        target_node,
        manifest_before,
        manifest_after,
        config_before,
        config_after,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn unitarity_and_law_separation() {
        let mut w1 = Manifest::from([
            (
                CONFIG_FILE.into(),
                EntryState::File {
                    mode: 0o644,
                    sha256: sha256_hex(b"a"),
                },
            ),
            (
                "src/lib.rs".into(),
                EntryState::File {
                    mode: 0o644,
                    sha256: sha256_hex(b"x"),
                },
            ),
        ]);
        let mut w2 = w1.clone();
        w2.insert(
            "src/lib.rs".into(),
            EntryState::File {
                mode: 0o755,
                sha256: sha256_hex(b"x"),
            },
        );
        w2.insert(
            "link".into(),
            EntryState::Symlink {
                target: "src/lib.rs".into(),
            },
        );
        assert_ne!(world_hash(&w1), world_hash(&w2));
        assert_eq!(law_hash(&w1, &[]).unwrap(), law_hash(&w2, &[]).unwrap());
        let d = diff_manifests(&w1, &w2);
        validate_delta(&d).unwrap();
        assert_eq!(apply_delta(&w2, &invert_delta(&d)).unwrap(), w1);
        assert_eq!(decode_manifest(&encode_manifest(&w2)).unwrap(), w2);
        let _ = &mut w1;
    }

    #[test]
    fn pareto_rejects_regression_and_auto_on_zero_zero() {
        let inv = vec![("a".into(), "t1".into()), ("b".into(), "t2".into())];
        let (fb, fa) = (
            vec![("b".into(), "t2".into())],
            vec![("a".into(), "t1".into())],
        );
        let d = vec![DeltaEntry {
            path: "x".into(),
            before: None,
            after: Some(EntryState::Symlink { target: "y".into() }),
        }];
        assert!(matches!(
            admit(AdmitInput {
                delta: &d,
                invariants_before: &inv,
                failing_before: &fb,
                failing_after: &fa,
                energy_before: 10,
                energy_after: 5,
                law_amend_required: false,
                amend_law_flag: false,
                collapse: CollapseMode::Auto
            }),
            AdmitDecision::Reject(_)
        ));
        assert!(matches!(
            admit(AdmitInput {
                delta: &d,
                invariants_before: &inv,
                failing_before: &[],
                failing_after: &[],
                energy_before: 0,
                energy_after: 0,
                law_amend_required: false,
                amend_law_flag: false,
                collapse: CollapseMode::Auto
            }),
            AdmitDecision::Reject(_)
        ));
        assert!(matches!(
            admit(AdmitInput {
                delta: &d,
                invariants_before: &inv,
                failing_before: &[],
                failing_after: &[],
                energy_before: 0,
                energy_after: 0,
                law_amend_required: false,
                amend_law_flag: false,
                collapse: CollapseMode::Ask
            }),
            AdmitDecision::NeedsHuman(_)
        ));
        assert!(matches!(
            admit(AdmitInput {
                delta: &d,
                invariants_before: &inv,
                failing_before: &fb,
                failing_after: &[],
                energy_before: 10,
                energy_after: 0,
                law_amend_required: false,
                amend_law_flag: false,
                collapse: CollapseMode::Auto
            }),
            AdmitDecision::Auto
        ));
    }
}
