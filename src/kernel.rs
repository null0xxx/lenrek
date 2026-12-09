use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fmt;
use std::str::FromStr;

pub const CONFIG_FILE: &str = "lenrek.toml";
pub const STORE_DIR: &str = ".lenrek";
pub const SCHEMA_VERSION: u32 = 1;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LenrekError {
    Rejected(String),
    Tampered(String),
    LiveDiverged { law: Delta, world: Delta },
    Usage(String),
    Invalid(String),
    Io(String),
}

impl LenrekError {
    pub fn exit_code(&self) -> i32 {
        match self {
            Self::Rejected(_) | Self::Tampered(_) | Self::LiveDiverged { .. } => 1,
            Self::Usage(_) | Self::Invalid(_) | Self::Io(_) => 2,
        }
    }
}

impl fmt::Display for LenrekError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Rejected(m) => write!(f, "REJECTED: {m}"),
            Self::Tampered(m) => write!(f, "TAMPERED: {m}"),
            Self::LiveDiverged { law, world } => write!(
                f,
                "TAMPERED: live workspace diverged from HEAD (L: {}, W: {})",
                law.len(),
                world.len()
            ),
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

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum StepKind {
    Genesis = 0,
    World = 1,
    Law = 2,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Confirmation {
    None = 0,
    ZeroToZero = 1,
    LawAmend = 2,
}

fn default_timeout() -> u64 {
    120
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LawConfig {
    #[serde(default = "default_timeout")]
    pub timeout_secs: u64,
    #[serde(default)]
    pub collapse: CollapseMode,
    #[serde(default)]
    pub protect: Vec<String>,
    #[serde(default)]
    pub ignore_names: Vec<String>,
    #[serde(default)]
    pub ignore_prefixes: Vec<String>,
    #[serde(default)]
    pub ignore_suffixes: Vec<String>,
    #[serde(default)]
    pub read_allow: Vec<String>,
    #[serde(default)]
    pub rw_allow: Vec<String>,
    #[serde(default)]
    pub env_allow: Vec<String>,
}

impl Default for LawConfig {
    fn default() -> Self {
        Self {
            timeout_secs: default_timeout(),
            collapse: CollapseMode::Ask,
            protect: vec![],
            ignore_names: vec![],
            ignore_prefixes: vec![],
            ignore_suffixes: vec![],
            read_allow: vec![],
            rw_allow: vec![],
            env_allow: vec![],
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InvariantSpec {
    pub name: String,
    pub cmd: Vec<String>,
    pub weight: u64,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LawSpec {
    #[serde(default)]
    pub law: LawConfig,
    #[serde(default)]
    pub invariant: Vec<InvariantSpec>,
}

pub fn normalize_rel_path(raw: &str) -> Result<String> {
    if raw.is_empty()
        || raw.starts_with('/')
        || raw.ends_with('/')
        || raw.contains('\0')
        || raw.contains('\n')
        || raw.contains('\\')
    {
        return Err(LenrekError::Invalid(format!("invalid path `{raw}`")));
    }
    for seg in raw.split('/') {
        if seg.is_empty() || seg == "." || seg == ".." {
            return Err(LenrekError::Invalid(format!("invalid segment in `{raw}`")));
        }
    }
    Ok(raw.to_string())
}

fn is_blank(s: &str) -> bool {
    s.chars()
        .all(|c| c.is_whitespace() || matches!(c, '\u{001c}'..='\u{001f}'))
}

fn norm_rules(raw: &[String], kind: &str) -> Result<Vec<String>> {
    let mut out = BTreeSet::new();
    for item in raw {
        let p = normalize_rel_path(item)?;
        if matches_prefix(&p, STORE_DIR) || p == CONFIG_FILE {
            return Err(LenrekError::Invalid(format!("{kind} cannot contain `{p}`")));
        }
        out.insert(p);
    }
    Ok(out.into_iter().collect())
}

pub fn validate_law(mut spec: LawSpec) -> Result<LawSpec> {
    if spec.law.timeout_secs > i64::MAX as u64 {
        return Err(LenrekError::Invalid("timeout_secs exceeds i64::MAX".into()));
    }
    spec.law.protect = norm_rules(&spec.law.protect, "protect")?;
    spec.law.ignore_prefixes = norm_rules(&spec.law.ignore_prefixes, "ignore_prefixes")?;
    let mut names = BTreeSet::new();
    for n in &spec.law.ignore_names {
        if n.is_empty()
            || n.contains('/')
            || n.contains('\0')
            || n == "."
            || n == ".."
            || n == CONFIG_FILE
        {
            return Err(LenrekError::Invalid(format!("invalid ignore_names `{n}`")));
        }
        names.insert(n.clone());
    }
    spec.law.ignore_names = names.into_iter().collect();
    let mut sufs = BTreeSet::new();
    for s in &spec.law.ignore_suffixes {
        if s.is_empty() || s.contains('/') || s.contains('\0') {
            return Err(LenrekError::Invalid(format!(
                "invalid ignore_suffixes `{s}`"
            )));
        }
        sufs.insert(s.clone());
    }
    spec.law.ignore_suffixes = sufs.into_iter().collect();
    for a in spec.law.read_allow.iter().chain(&spec.law.rw_allow) {
        if is_blank(a) || a.contains('\0') {
            return Err(LenrekError::Invalid(format!("invalid sandbox path `{a}`")));
        }
    }
    let mut env_set = BTreeSet::new();
    for ev in &spec.law.env_allow {
        if is_blank(ev) || ev.contains('=') || ev.contains('\0') {
            return Err(LenrekError::Invalid(format!("invalid env_allow `{ev}`")));
        }
        env_set.insert(ev.clone());
    }
    spec.law.env_allow = env_set.into_iter().collect();
    if spec.invariant.is_empty() {
        return Err(LenrekError::Invalid(
            "at least one [[invariant]] is required".into(),
        ));
    }
    let mut inv_names = HashSet::new();
    let mut total_w: u64 = 0;
    for inv in &spec.invariant {
        if is_blank(&inv.name)
            || inv.name.contains('\0')
            || inv.cmd.is_empty()
            || is_blank(&inv.cmd[0])
            || inv.cmd.iter().any(|c| c.contains('\0'))
            || inv.weight == 0
            || !inv_names.insert(&inv.name)
        {
            return Err(LenrekError::Invalid(format!(
                "invalid invariant `{}`",
                inv.name
            )));
        }
        total_w = total_w
            .checked_add(inv.weight)
            .filter(|&w| w <= i64::MAX as u64)
            .ok_or_else(|| LenrekError::Invalid("invariant weight overflow".into()))?;
    }
    let _ = total_w;
    Ok(spec)
}

pub fn matches_prefix(path: &str, prefix: &str) -> bool {
    path == prefix
        || path
            .strip_prefix(prefix)
            .is_some_and(|r| r.starts_with('/'))
}

pub fn is_ignored(law: &LawConfig, path: &str) -> bool {
    if path == CONFIG_FILE {
        return false;
    }
    let first = path.split('/').next().unwrap_or(path);
    if first == STORE_DIR {
        return true;
    }
    if path
        .split('/')
        .any(|s| law.ignore_names.iter().any(|n| n == s))
    {
        return true;
    }
    if law.ignore_prefixes.iter().any(|q| matches_prefix(path, q)) {
        return true;
    }
    path.split('/')
        .any(|s| law.ignore_suffixes.iter().any(|x| s.ends_with(x)))
}

pub fn is_protected(law: &LawConfig, path: &str) -> bool {
    path == CONFIG_FILE || law.protect.iter().any(|q| matches_prefix(path, q))
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "lowercase", deny_unknown_fields)]
pub enum Entry {
    File { sha256: String, exec: bool },
    Symlink { target: String },
}

pub type Tree = BTreeMap<String, Entry>;

pub fn project(u: &Tree, c: &LawConfig) -> (Tree, Tree) {
    let (mut w, mut p) = (Tree::new(), Tree::new());
    for (k, v) in u {
        if is_protected(c, k) {
            p.insert(k.clone(), v.clone());
        } else {
            w.insert(k.clone(), v.clone());
        }
    }
    (w, p)
}

pub fn is_valid_hex64(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn to_hex(digest: &[u8]) -> String {
    digest.iter().map(|b| format!("{b:02x}")).collect()
}

fn sha256_hex(bytes: &[u8]) -> String {
    to_hex(&Sha256::digest(bytes))
}

fn raw32(hex: &str) -> Result<[u8; 32]> {
    if !is_valid_hex64(hex) {
        return Err(LenrekError::Tampered(format!("invalid sha256 `{hex}`")));
    }
    let mut out = [0u8; 32];
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = u8::from_str_radix(&hex[i * 2..i * 2 + 2], 16)
            .map_err(|_| LenrekError::Tampered("bad hex".into()))?;
    }
    Ok(out)
}

fn enc_str(buf: &mut Vec<u8>, s: &str) {
    buf.extend_from_slice(&(s.len() as u64).to_be_bytes());
    buf.extend_from_slice(s.as_bytes());
}

fn enc_opt_entry(buf: &mut Vec<u8>, opt: Option<&Entry>) -> Result<()> {
    match opt {
        None => buf.push(0x00),
        Some(Entry::File { sha256, exec }) => {
            buf.push(0x01);
            buf.extend_from_slice(&raw32(sha256)?);
            buf.push(u8::from(*exec));
        }
        Some(Entry::Symlink { target }) => {
            if target.contains('\0') {
                return Err(LenrekError::Invalid("NUL in symlink target".into()));
            }
            buf.push(0x02);
            enc_str(buf, target);
        }
    }
    Ok(())
}

pub struct BlobHasher(Sha256);

impl BlobHasher {
    pub fn new() -> Self {
        let mut h = Sha256::new();
        h.update(b"lenrek:blob:v1\0");
        Self(h)
    }
    pub fn update(&mut self, chunk: &[u8]) {
        self.0.update(chunk);
    }
    pub fn finish(self) -> String {
        to_hex(&self.0.finalize())
    }
}

impl Default for BlobHasher {
    fn default() -> Self {
        Self::new()
    }
}

pub fn hash_blob(bytes: &[u8]) -> String {
    let mut h = BlobHasher::new();
    h.update(bytes);
    h.finish()
}

pub fn hash_map(domain: &[u8], m: &Tree) -> Result<String> {
    let mut buf = Vec::from(domain);
    buf.extend_from_slice(&(m.len() as u64).to_be_bytes());
    for (k, v) in m {
        normalize_rel_path(k)?;
        enc_str(&mut buf, k);
        enc_opt_entry(&mut buf, Some(v))?;
    }
    Ok(sha256_hex(&buf))
}

pub fn hash_world(w: &Tree) -> Result<String> {
    hash_map(b"lenrek:world:v1\0", w)
}

pub fn hash_law(p: &Tree) -> Result<String> {
    hash_map(b"lenrek:law:v1\0", p)
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DeltaEntry {
    pub path: String,
    pub old: Option<Entry>,
    pub new: Option<Entry>,
}

pub type Delta = Vec<DeltaEntry>;

pub fn diff(u1: &Tree, u2: &Tree) -> Delta {
    u1.keys()
        .chain(u2.keys())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .filter_map(|k| {
            let (o, n) = (u1.get(k).cloned(), u2.get(k).cloned());
            (o != n).then(|| DeltaEntry {
                path: k.clone(),
                old: o,
                new: n,
            })
        })
        .collect()
}

pub fn invert(delta: &[DeltaEntry]) -> Delta {
    delta
        .iter()
        .map(|d| DeltaEntry {
            path: d.path.clone(),
            old: d.new.clone(),
            new: d.old.clone(),
        })
        .collect()
}

pub fn validate_delta(delta: &[DeltaEntry]) -> Result<()> {
    let mut prev = "";
    for d in delta {
        normalize_rel_path(&d.path)?;
        if d.old == d.new || (!prev.is_empty() && prev >= d.path.as_str()) {
            return Err(LenrekError::Tampered(format!("invalid delta `{}`", d.path)));
        }
        prev = &d.path;
    }
    Ok(())
}

pub fn apply(u: &Tree, delta: &[DeltaEntry]) -> Result<Tree> {
    validate_delta(delta)?;
    let mut next = u.clone();
    for d in delta {
        if next.get(&d.path) != d.old.as_ref() {
            return Err(LenrekError::Tampered(format!(
                "pre-image mismatch `{}`",
                d.path
            )));
        }
        match &d.new {
            Some(e) => {
                next.insert(d.path.clone(), e.clone());
            }
            None => {
                next.remove(&d.path);
            }
        }
    }
    Ok(next)
}

pub fn hash_delta(delta: &[DeltaEntry]) -> Result<String> {
    validate_delta(delta)?;
    let mut buf = Vec::from(&b"lenrek:delta:v1\0"[..]);
    buf.extend_from_slice(&(delta.len() as u64).to_be_bytes());
    for d in delta {
        enc_str(&mut buf, &d.path);
        enc_opt_entry(&mut buf, d.old.as_ref())?;
        enc_opt_entry(&mut buf, d.new.as_ref())?;
    }
    Ok(sha256_hex(&buf))
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Metrics {
    pub energy: u64,
    pub passed: Vec<String>,
}

pub fn compute_energy(spec: &LawSpec, passed_set: &BTreeSet<String>) -> Result<Metrics> {
    let valid: HashSet<&str> = spec.invariant.iter().map(|i| i.name.as_str()).collect();
    for p in passed_set {
        if !valid.contains(p.as_str()) {
            return Err(LenrekError::Tampered(format!(
                "unknown passed invariant `{p}`"
            )));
        }
    }
    let mut energy = 0u64;
    for inv in &spec.invariant {
        if !passed_set.contains(&inv.name) {
            energy = energy
                .checked_add(inv.weight)
                .ok_or_else(|| LenrekError::Invalid("energy overflow".into()))?;
        }
    }
    Ok(Metrics {
        energy,
        passed: passed_set.iter().cloned().collect(),
    })
}

fn verify_metrics_shape(spec: &LawSpec, m: &Metrics) -> Result<()> {
    let mut set = BTreeSet::new();
    let mut prev = "";
    for n in &m.passed {
        if !prev.is_empty() && prev >= n.as_str() {
            return Err(LenrekError::Tampered("unsorted/duplicate passed".into()));
        }
        prev = n;
        set.insert(n.clone());
    }
    if compute_energy(spec, &set)?.energy != m.energy {
        return Err(LenrekError::Tampered("energy/weight mismatch".into()));
    }
    Ok(())
}

fn enc_metrics(buf: &mut Vec<u8>, m: &Metrics) {
    buf.extend_from_slice(&m.energy.to_be_bytes());
    buf.extend_from_slice(&(m.passed.len() as u64).to_be_bytes());
    for n in &m.passed {
        enc_str(buf, n);
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProofNode {
    pub version: u32,
    pub kind: StepKind,
    pub parent: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub message: Option<String>,
    pub w1: String,
    pub w2: String,
    pub l1: String,
    pub l2: String,
    pub before: Option<Metrics>,
    pub after: Metrics,
    pub confirmation: Confirmation,
    pub delta: Delta,
    pub node_hash: String,
}

fn invalid_to_tampered(e: LenrekError) -> LenrekError {
    match e {
        LenrekError::Invalid(m) => LenrekError::Tampered(m),
        other => other,
    }
}

impl ProofNode {
    pub fn canonical_bytes(&self) -> Result<Vec<u8>> {
        let mut buf = Vec::from(&b"lenrek:node:v1\0"[..]);
        buf.extend_from_slice(&self.version.to_be_bytes());
        buf.push(self.kind as u8);
        match &self.parent {
            None => buf.push(0x00),
            Some(p) => {
                buf.push(0x01);
                buf.extend_from_slice(&raw32(p)?);
            }
        }
        match &self.message {
            None => buf.push(0x00),
            Some(m) => {
                buf.push(0x01);
                enc_str(&mut buf, m);
            }
        }
        for h in [&self.w1, &self.w2, &self.l1, &self.l2] {
            buf.extend_from_slice(&raw32(h)?);
        }
        match &self.before {
            None => buf.push(0x00),
            Some(m) => {
                buf.push(0x01);
                enc_metrics(&mut buf, m);
            }
        }
        enc_metrics(&mut buf, &self.after);
        buf.push(self.confirmation as u8);
        buf.extend_from_slice(&raw32(&hash_delta(&self.delta)?)?);
        Ok(buf)
    }

    pub fn seal(mut self) -> Result<Self> {
        self.version = SCHEMA_VERSION;
        self.node_hash = sha256_hex(&self.canonical_bytes()?);
        Ok(self)
    }

    pub fn verify_hash(&self) -> Result<()> {
        let canon = self.canonical_bytes().map_err(invalid_to_tampered)?;
        if self.version != SCHEMA_VERSION || sha256_hex(&canon) != self.node_hash {
            return Err(LenrekError::Tampered(format!(
                "node_hash mismatch `{}`",
                self.node_hash
            )));
        }
        Ok(())
    }
}

// --- Unforgeable Typestate Tokens (Private Constructors) ---

#[derive(Debug, Clone)]
pub struct AuthorizedLaw {
    spec: LawSpec,
}

impl AuthorizedLaw {
    pub fn spec(&self) -> &LawSpec {
        &self.spec
    }
}

#[derive(Debug, Clone)]
pub struct VerifiedBaseline {
    head: ProofNode,
    tree: Tree,
    law: LawSpec,
    world_hash: String,
    law_hash: String,
}

impl VerifiedBaseline {
    pub fn head(&self) -> &ProofNode {
        &self.head
    }

    pub fn tree(&self) -> &Tree {
        &self.tree
    }

    pub fn law(&self) -> &LawSpec {
        &self.law
    }

    pub fn world_hash(&self) -> &str {
        &self.world_hash
    }

    pub fn law_hash(&self) -> &str {
        &self.law_hash
    }

    pub fn into_head(self) -> ProofNode {
        self.head
    }
}

#[derive(Debug, Clone)]
pub struct AdmittedStep {
    pub node: ProofNode,
    pub next_tree: Tree,
}

pub fn authorize_world_law(
    base: &VerifiedBaseline,
    disk: &LawSpec,
    confirmed: bool,
) -> Result<AuthorizedLaw> {
    if &base.law != disk {
        return Err(LenrekError::Rejected(
            "lenrek.toml changed; use `lenrek amend` for Law steps".into(),
        ));
    }
    if !confirmed {
        return Err(LenrekError::Rejected("law execution declined".into()));
    }
    Ok(AuthorizedLaw {
        spec: validate_law(base.law.clone())?,
    })
}

pub fn authorize_law_amend(proposed: &LawSpec, confirmed: bool) -> Result<AuthorizedLaw> {
    if !confirmed {
        return Err(LenrekError::Rejected("law execution declined".into()));
    }
    Ok(AuthorizedLaw {
        spec: validate_law(proposed.clone())?,
    })
}

#[derive(Debug, Clone)]
pub enum WorldOutcome {
    DryRun {
        energy_before: u64,
        energy_after: u64,
        changed: usize,
    },
    Admitted(Box<AdmittedStep>),
}

#[derive(Debug, Clone)]
pub struct VerifiedChain {
    baseline: VerifiedBaseline,
    chain_len: usize,
}

impl VerifiedChain {
    pub fn baseline(&self) -> &VerifiedBaseline {
        &self.baseline
    }

    pub fn into_baseline(self) -> VerifiedBaseline {
        self.baseline
    }

    pub fn chain_len(&self) -> usize {
        self.chain_len
    }
}

pub fn check_world_orthogonality(
    delta: &[DeltaEntry],
    c1: &LawConfig,
    p1: &Tree,
    u2: &Tree,
    c2: &LawConfig,
) -> Result<()> {
    if delta.is_empty() {
        return Err(LenrekError::Rejected("empty WorldStep delta".into()));
    }
    if c1 != c2 {
        return Err(LenrekError::Rejected(
            "WorldStep cannot modify lenrek.toml (use `lenrek amend`)".into(),
        ));
    }
    for d in delta {
        if is_ignored(c1, &d.path) {
            return Err(LenrekError::Rejected(format!(
                "WorldStep cannot touch ignored `{}`",
                d.path
            )));
        }
        if is_protected(c1, &d.path) {
            return Err(LenrekError::Rejected(format!(
                "WorldStep cannot touch protected `{}` (use `lenrek amend`)",
                d.path
            )));
        }
    }
    let (_, p2) = project(u2, c2);
    if p1 != &p2 {
        return Err(LenrekError::Rejected(
            "protected Law projection changed in WorldStep".into(),
        ));
    }
    Ok(())
}

pub fn check_law_orthogonality(delta: &[DeltaEntry], c1: &LawConfig, c2: &LawConfig) -> Result<()> {
    for d in delta {
        let allowed = d.path == CONFIG_FILE
            || (is_protected(c1, &d.path) && is_protected(c2, &d.path))
            || (is_ignored(c1, &d.path) && d.old.is_none())
            || (is_ignored(c2, &d.path) && d.new.is_none());
        if !allowed {
            return Err(LenrekError::Rejected(format!(
                "LawStep cannot modify or reclassify-and-edit `{}`",
                d.path
            )));
        }
    }
    Ok(())
}

/// P3 runtime precondition: in a LawStep, the actor must not create or modify any entry at a
/// path that was ignored under `c1` (even if the path becomes visible and/or protected under
/// `c2`). Un-ignoring a path and creating a new file on it must be separate steps.
pub fn reject_actor_newly_unignored(actor_u2: &Tree, c1: &LawConfig) -> Result<()> {
    for k in actor_u2.keys() {
        if is_ignored(c1, k) {
            return Err(LenrekError::Rejected(format!(
                "LawStep cannot create or modify newly un-ignored path `{k}` (un-ignore first, then create in a separate step)"
            )));
        }
    }
    Ok(())
}

/// P3 lock-time precondition: every `delta` entry whose path was ignored under `c1` must match an
/// already-existing live disk entry scanned under `c2` 1-to-1, and no unexpected newly un-ignored
/// live file may have appeared concurrently.
pub fn verify_newly_unignored_sources(
    delta: &[DeltaEntry],
    c1: &LawConfig,
    live_under_c2: &Tree,
) -> Result<()> {
    let mut delta_unignored = BTreeMap::new();
    for d in delta {
        if is_ignored(c1, &d.path) {
            let (None, Some(new_e)) = (&d.old, &d.new) else {
                return Err(LenrekError::Tampered(format!(
                    "invalid newly un-ignored delta entry `{}`",
                    d.path
                )));
            };
            delta_unignored.insert(d.path.as_str(), new_e);
        }
    }
    let mut live_unignored = BTreeMap::new();
    for (k, v) in live_under_c2 {
        if is_ignored(c1, k) {
            live_unignored.insert(k.as_str(), v);
        }
    }
    for (k, expected) in &delta_unignored {
        match live_unignored.get(k) {
            None => {
                return Err(LenrekError::Rejected(format!(
                    "newly un-ignored live source `{k}` no longer exists under lock"
                )));
            }
            Some(actual) if actual != expected => {
                return Err(LenrekError::Rejected(format!(
                    "newly un-ignored live source `{k}` changed under lock"
                )));
            }
            Some(_) => {}
        }
    }
    for k in live_unignored.keys() {
        if !delta_unignored.contains_key(k) {
            return Err(LenrekError::Rejected(format!(
                "concurrent newly un-ignored live file `{k}` appeared under lock"
            )));
        }
    }
    Ok(())
}

pub fn admit_genesis(
    u0: &Tree,
    auth: &AuthorizedLaw,
    after: Metrics,
    message: Option<String>,
) -> Result<AdmittedStep> {
    verify_metrics_shape(auth.spec(), &after)?;
    if !matches!(u0.get(CONFIG_FILE), Some(Entry::File { .. })) {
        return Err(LenrekError::Invalid(
            "genesis tree must contain regular lenrek.toml".into(),
        ));
    }
    for k in u0.keys() {
        if is_ignored(&auth.spec().law, k) {
            return Err(LenrekError::Invalid(format!(
                "genesis tree contains ignored path `{k}`"
            )));
        }
    }
    let (w2_t, p2_t) = project(u0, &auth.spec().law);
    let delta = diff(&Tree::new(), u0);
    let node = ProofNode {
        version: SCHEMA_VERSION,
        kind: StepKind::Genesis,
        parent: None,
        message,
        w1: hash_world(&Tree::new())?,
        w2: hash_world(&w2_t)?,
        l1: hash_law(&Tree::new())?,
        l2: hash_law(&p2_t)?,
        before: None,
        after,
        confirmation: Confirmation::LawAmend,
        delta,
        node_hash: String::new(),
    }
    .seal()?;
    Ok(AdmittedStep {
        node,
        next_tree: u0.clone(),
    })
}

pub fn admit_world_step(
    base: &VerifiedBaseline,
    u2: &Tree,
    auth: &AuthorizedLaw,
    after: Metrics,
    collapse: CollapseMode,
    confirm_zz: impl FnOnce() -> Result<bool>,
    message: Option<String>,
) -> Result<WorldOutcome> {
    if auth.spec() != &base.law {
        return Err(LenrekError::Rejected(
            "WorldStep AuthorizedLaw does not match baseline law".into(),
        ));
    }
    for k in u2.keys() {
        if is_ignored(&base.law.law, k) {
            return Err(LenrekError::Invalid(format!(
                "WorldStep tree contains ignored path `{k}`"
            )));
        }
    }
    verify_metrics_shape(auth.spec(), &after)?;
    let delta = diff(&base.tree, u2);
    let (_, p1) = project(&base.tree, &base.law.law);
    check_world_orthogonality(&delta, &base.law.law, &p1, u2, &auth.spec().law)?;

    let before = &base.head.after;
    let passed2: HashSet<&str> = after.passed.iter().map(String::as_str).collect();
    for p in &before.passed {
        if !passed2.contains(p.as_str()) {
            return Err(LenrekError::Rejected(format!("Pareto regression on `{p}`")));
        }
    }
    let confirmation = if after.energy < before.energy {
        if collapse == CollapseMode::Ask && !confirm_zz()? {
            return Err(LenrekError::Rejected("transition declined".into()));
        }
        Confirmation::None
    } else if before.energy == 0 && after.energy == 0 {
        if collapse == CollapseMode::Auto {
            return Err(LenrekError::Rejected(
                "0 -> 0 requires human confirmation (not --collapse auto)".into(),
            ));
        }
        if collapse == CollapseMode::Never {
            return Ok(WorldOutcome::DryRun {
                energy_before: before.energy,
                energy_after: after.energy,
                changed: delta.len(),
            });
        }
        if !confirm_zz()? {
            return Err(LenrekError::Rejected("0 -> 0 transition declined".into()));
        }
        Confirmation::ZeroToZero
    } else {
        return Err(LenrekError::Rejected(format!(
            "energy did not decrease ({} -> {})",
            before.energy, after.energy
        )));
    };

    if collapse == CollapseMode::Never {
        return Ok(WorldOutcome::DryRun {
            energy_before: before.energy,
            energy_after: after.energy,
            changed: delta.len(),
        });
    }

    let (w2_t, p2_t) = project(u2, &auth.spec().law);
    let node = ProofNode {
        version: SCHEMA_VERSION,
        kind: StepKind::World,
        parent: Some(base.head.node_hash.clone()),
        message,
        w1: base.world_hash.clone(),
        w2: hash_world(&w2_t)?,
        l1: base.law_hash.clone(),
        l2: hash_law(&p2_t)?,
        before: Some(before.clone()),
        after,
        confirmation,
        delta,
        node_hash: String::new(),
    }
    .seal()?;
    Ok(WorldOutcome::Admitted(Box::new(AdmittedStep {
        node,
        next_tree: u2.clone(),
    })))
}

pub fn admit_law_step(
    base: &VerifiedBaseline,
    u2: &Tree,
    auth: &AuthorizedLaw,
    after: Metrics,
    message: Option<String>,
) -> Result<AdmittedStep> {
    verify_metrics_shape(auth.spec(), &after)?;
    if !matches!(u2.get(CONFIG_FILE), Some(Entry::File { .. })) {
        return Err(LenrekError::Invalid(
            "LawStep tree must contain regular lenrek.toml".into(),
        ));
    }
    for k in u2.keys() {
        if is_ignored(&auth.spec().law, k) {
            return Err(LenrekError::Invalid(format!(
                "LawStep tree contains ignored path `{k}`"
            )));
        }
    }
    let delta = diff(&base.tree, u2);
    check_law_orthogonality(&delta, &base.law.law, &auth.spec().law)?;
    let (w2_t, p2_t) = project(u2, &auth.spec().law);
    let node = ProofNode {
        version: SCHEMA_VERSION,
        kind: StepKind::Law,
        parent: Some(base.head.node_hash.clone()),
        message,
        w1: base.world_hash.clone(),
        w2: hash_world(&w2_t)?,
        l1: base.law_hash.clone(),
        l2: hash_law(&p2_t)?,
        before: Some(base.head.after.clone()),
        after,
        confirmation: Confirmation::LawAmend,
        delta,
        node_hash: String::new(),
    }
    .seal()?;
    Ok(AdmittedStep {
        node,
        next_tree: u2.clone(),
    })
}

pub fn verify_genesis_cas(
    admitted: &AdmittedStep,
    live_u: &Tree,
    live_law: &LawSpec,
    live_head: Option<&str>,
) -> Result<()> {
    if live_head.is_some() || admitted.node.kind != StepKind::Genesis {
        return Err(LenrekError::Invalid(
            "repository already initialized or non-genesis commit".into(),
        ));
    }
    let (w_t, p_t) = project(live_u, &live_law.law);
    if live_u != &admitted.next_tree
        || hash_world(&w_t)? != admitted.node.w2
        || hash_law(&p_t)? != admitted.node.l2
    {
        return Err(LenrekError::Tampered(
            "live workspace modified concurrently before genesis commit".into(),
        ));
    }
    Ok(())
}

pub fn verify_cas(
    expected_w: &str,
    expected_l: &str,
    expected_head: &str,
    live_u: &Tree,
    live_law: &LawSpec,
    live_head: Option<&str>,
) -> Result<()> {
    if live_head != Some(expected_head) {
        return Err(LenrekError::Tampered(
            "concurrent HEAD modification under lock".into(),
        ));
    }
    let (w_t, p_t) = project(live_u, &live_law.law);
    if hash_world(&w_t)? != expected_w || hash_law(&p_t)? != expected_l {
        return Err(LenrekError::Tampered(
            "live workspace modified concurrently under lock".into(),
        ));
    }
    Ok(())
}

fn apply_in_place_checked(u: &mut Tree, delta: &[DeltaEntry]) -> Result<()> {
    validate_delta(delta)?;
    for d in delta {
        if u.get(&d.path) != d.old.as_ref() {
            return Err(LenrekError::Tampered(format!(
                "pre-image mismatch `{}`",
                d.path
            )));
        }
        match &d.new {
            Some(e) => {
                u.insert(d.path.clone(), e.clone());
            }
            None => {
                u.remove(&d.path);
            }
        }
        // Targeted unitary invariant check on touched key (invert(delta) would restore exact old state).
        let after = u.get(&d.path);
        if after != d.new.as_ref() {
            return Err(LenrekError::Tampered("post-image unitarity failure".into()));
        }
    }
    Ok(())
}

pub fn verify_chain<V, F, P>(
    nodes: &[ProofNode],
    mut verify_blob: V,
    mut load_config_blob: F,
    mut parse_law: P,
    live_u: &Tree,
    live_law: &LawSpec,
) -> Result<VerifiedChain>
where
    V: FnMut(&str) -> Result<()>,
    F: FnMut(&str) -> Result<Vec<u8>>,
    P: FnMut(&str) -> Result<LawSpec>,
{
    if nodes.is_empty() {
        return Err(LenrekError::Tampered("empty proof chain".into()));
    }
    let mut u = Tree::new();
    let mut verified_blobs = HashSet::new();
    let mut prev: Option<(&ProofNode, LawSpec, Tree, String, String)> = None;

    for (i, n) in nodes.iter().enumerate() {
        n.verify_hash().map_err(invalid_to_tampered)?;
        for d in &n.delta {
            for e in [&d.old, &d.new].into_iter().flatten() {
                if let Entry::File { sha256, .. } = e
                    && verified_blobs.insert(sha256.clone())
                {
                    verify_blob(sha256).map_err(invalid_to_tampered)?;
                }
            }
        }
        apply_in_place_checked(&mut u, &n.delta).map_err(invalid_to_tampered)?;
        let cfg_entry = u
            .get(CONFIG_FILE)
            .ok_or_else(|| LenrekError::Tampered("missing lenrek.toml".into()))?;
        let Entry::File { sha256, .. } = cfg_entry else {
            return Err(LenrekError::Tampered(
                "lenrek.toml cannot be symlink".into(),
            ));
        };
        let cfg_bytes = load_config_blob(sha256).map_err(invalid_to_tampered)?;
        let cfg_str = std::str::from_utf8(&cfg_bytes)
            .map_err(|_| LenrekError::Tampered("non-UTF-8 config".into()))?;
        let law_next = parse_law(cfg_str).map_err(invalid_to_tampered)?;
        for k in u.keys() {
            if is_ignored(&law_next.law, k) {
                return Err(LenrekError::Tampered(format!(
                    "ignored path `{k}` in historical state"
                )));
            }
        }
        verify_metrics_shape(&law_next, &n.after).map_err(invalid_to_tampered)?;
        let (w_next, p_next) = project(&u, &law_next.law);
        let (wh_next, lh_next) = (
            hash_world(&w_next).map_err(invalid_to_tampered)?,
            hash_law(&p_next).map_err(invalid_to_tampered)?,
        );
        if n.w2 != wh_next || n.l2 != lh_next {
            return Err(LenrekError::Tampered(format!(
                "post-state hash mismatch at `{}`",
                n.node_hash
            )));
        }

        match (n.kind, i, &prev) {
            (StepKind::Genesis, 0, None) => {
                if n.parent.is_some()
                    || n.before.is_some()
                    || n.confirmation != Confirmation::LawAmend
                    || n.w1 != hash_world(&Tree::new()).map_err(invalid_to_tampered)?
                    || n.l1 != hash_law(&Tree::new()).map_err(invalid_to_tampered)?
                {
                    return Err(LenrekError::Tampered("invalid genesis node".into()));
                }
            }
            (StepKind::World, _, Some((pn, plaw, p_prev, pwh, plh))) => {
                if n.parent.as_deref() != Some(&pn.node_hash)
                    || n.before.as_ref() != Some(&pn.after)
                    || &n.w1 != pwh
                    || &n.l1 != plh
                    || n.l1 != n.l2
                {
                    return Err(LenrekError::Tampered("broken WorldStep continuity".into()));
                }
                check_world_orthogonality(&n.delta, &plaw.law, p_prev, &u, &law_next.law)
                    .map_err(|e| LenrekError::Tampered(e.to_string()))?;
                let p_set: HashSet<&str> = n.after.passed.iter().map(String::as_str).collect();
                for name in &pn.after.passed {
                    if !p_set.contains(name.as_str()) {
                        return Err(LenrekError::Tampered("Pareto regression in receipt".into()));
                    }
                }
                let ok_e = (n.after.energy < pn.after.energy
                    && n.confirmation == Confirmation::None)
                    || (pn.after.energy == 0
                        && n.after.energy == 0
                        && n.confirmation == Confirmation::ZeroToZero);
                if !ok_e {
                    return Err(LenrekError::Tampered(
                        "energy/confirmation violation in receipt".into(),
                    ));
                }
            }
            (StepKind::Law, _, Some((pn, plaw, _p_prev, pwh, plh))) => {
                if n.parent.as_deref() != Some(&pn.node_hash)
                    || n.before.as_ref() != Some(&pn.after)
                    || &n.w1 != pwh
                    || &n.l1 != plh
                    || n.confirmation != Confirmation::LawAmend
                {
                    return Err(LenrekError::Tampered("broken LawStep continuity".into()));
                }
                check_law_orthogonality(&n.delta, &plaw.law, &law_next.law)
                    .map_err(|e| LenrekError::Tampered(e.to_string()))?;
            }
            _ => return Err(LenrekError::Tampered("invalid step sequence".into())),
        }

        prev = Some((n, law_next, p_next, wh_next, lh_next));
    }

    let (head, law, _p, wh, lh) = prev.unwrap();
    let (lw, lp) = project(live_u, &live_law.law);
    if live_u != &u || live_law != &law || hash_world(&lw)? != wh || hash_law(&lp)? != lh {
        let mut law_d = Vec::new();
        let mut world_d = Vec::new();
        for de in diff(&u, live_u) {
            if is_protected(&law.law, &de.path) || is_protected(&live_law.law, &de.path) {
                law_d.push(de);
            } else {
                world_d.push(de);
            }
        }
        if let Some(pos) = law_d.iter().position(|de| de.path == CONFIG_FILE) {
            let cfg_de = law_d.remove(pos);
            law_d.insert(0, cfg_de);
        }
        return Err(LenrekError::LiveDiverged {
            law: law_d,
            world: world_d,
        });
    }
    Ok(VerifiedChain {
        baseline: VerifiedBaseline {
            head: head.clone(),
            tree: u,
            law,
            world_hash: wh,
            law_hash: lh,
        },
        chain_len: nodes.len(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_law(protect: &[&str], ignore_names: &[&str]) -> LawSpec {
        validate_law(LawSpec {
            law: LawConfig {
                protect: protect.iter().map(|s| s.to_string()).collect(),
                ignore_names: ignore_names.iter().map(|s| s.to_string()).collect(),
                ..Default::default()
            },
            invariant: vec![
                InvariantSpec {
                    name: "a".into(),
                    cmd: vec!["true".into()],
                    weight: 5,
                },
                InvariantSpec {
                    name: "b".into(),
                    cmd: vec!["true".into()],
                    weight: 10,
                },
            ],
        })
        .unwrap()
    }

    #[test]
    fn orthogonal_projections_and_reclassification() {
        let l1 = mk_law(&["tests"], &["target"]);
        let mut u1 = Tree::new();
        u1.insert(
            CONFIG_FILE.into(),
            Entry::File {
                sha256: hash_blob(b"c1"),
                exec: false,
            },
        );
        u1.insert(
            "src/lib.rs".into(),
            Entry::File {
                sha256: hash_blob(b"s1"),
                exec: false,
            },
        );
        u1.insert(
            "tests/t.rs".into(),
            Entry::File {
                sha256: hash_blob(b"t1"),
                exec: false,
            },
        );
        let (w1, p1) = project(&u1, &l1.law);
        assert!(w1.contains_key("src/lib.rs") && !w1.contains_key("tests/t.rs"));
        assert!(p1.contains_key("tests/t.rs") && p1.contains_key(CONFIG_FILE));

        // Amending protect in LawStep moves tests/ into W cleanly ONLY if no bytes of tests/ change simultaneously!
        let l2 = mk_law(&[], &["target"]);
        let mut u2 = u1.clone();
        u2.insert(
            CONFIG_FILE.into(),
            Entry::File {
                sha256: hash_blob(b"c2"),
                exec: false,
            },
        );
        let d_law = diff(&u1, &u2);
        assert!(check_law_orthogonality(&d_law, &l1.law, &l2.law).is_ok());
        assert!(check_world_orthogonality(&d_law, &l1.law, &p1, &u2, &l2.law).is_err());

        // Loophole blocked: adding src/lib.rs to protect AND editing it in the same LawStep is REJECTED!
        let l_add = mk_law(&["tests", "src/lib.rs"], &["target"]);
        let mut u_backdoor = u1.clone();
        u_backdoor.insert(
            CONFIG_FILE.into(),
            Entry::File {
                sha256: hash_blob(b"c3"),
                exec: false,
            },
        );
        u_backdoor.insert(
            "src/lib.rs".into(),
            Entry::File {
                sha256: hash_blob(b"evil"),
                exec: false,
            },
        );
        assert!(check_law_orthogonality(&diff(&u1, &u_backdoor), &l1.law, &l_add.law).is_err());

        // Loophole blocked: removing tests/t.rs from protect AND editing it in the same LawStep is REJECTED!
        let mut u_unprot_edit = u1.clone();
        u_unprot_edit.insert(
            CONFIG_FILE.into(),
            Entry::File {
                sha256: hash_blob(b"c4"),
                exec: false,
            },
        );
        u_unprot_edit.insert(
            "tests/t.rs".into(),
            Entry::File {
                sha256: hash_blob(b"gutted"),
                exec: false,
            },
        );
        assert!(check_law_orthogonality(&diff(&u1, &u_unprot_edit), &l1.law, &l2.law).is_err());

        // Empty invariant list is rejected
        assert!(validate_law(LawSpec::default()).is_err());

        // WorldStep cannot sneak edits into tests/ or lenrek.toml
        let mut u_bad = u1.clone();
        u_bad.insert(
            "tests/t.rs".into(),
            Entry::File {
                sha256: hash_blob(b"t2"),
                exec: false,
            },
        );
        assert!(
            check_world_orthogonality(&diff(&u1, &u_bad), &l1.law, &p1, &u_bad, &l1.law).is_err()
        );
        assert_eq!(apply(&u_bad, &invert(&diff(&u1, &u_bad))).unwrap(), u1);
    }

    #[test]
    fn typestate_and_pareto_gates() {
        let spec = mk_law(&["tests"], &[]);
        let mut u0 = Tree::new();
        u0.insert(
            CONFIG_FILE.into(),
            Entry::File {
                sha256: hash_blob(b"c"),
                exec: false,
            },
        );
        u0.insert(
            "src/a.rs".into(),
            Entry::File {
                sha256: hash_blob(b"1"),
                exec: false,
            },
        );
        assert!(authorize_law_amend(&spec, false).is_err());
        let auth = authorize_law_amend(&spec, true).unwrap();
        let g = admit_genesis(
            &u0,
            &auth,
            compute_energy(&spec, &BTreeSet::from(["a".into()])).unwrap(),
            None,
        )
        .unwrap();
        let base = VerifiedBaseline {
            world_hash: g.node.w2.clone(),
            law_hash: g.node.l2.clone(),
            head: g.node,
            tree: u0.clone(),
            law: spec.clone(),
        };
        assert!(authorize_world_law(&base, &spec, false).is_err());
        assert!(authorize_world_law(&base, &spec, true).is_ok());
        let mut alt_spec = spec.clone();
        alt_spec.law.timeout_secs += 1;
        assert!(authorize_world_law(&base, &alt_spec, true).is_err());

        // Regression from {a} -> {b} rejected despite lower energy (10 -> 5)!
        let mut u1 = u0.clone();
        u1.insert(
            "src/a.rs".into(),
            Entry::File {
                sha256: hash_blob(b"2"),
                exec: false,
            },
        );
        let reg = admit_world_step(
            &base,
            &u1,
            &auth,
            compute_energy(&spec, &BTreeSet::from(["b".into()])).unwrap(),
            CollapseMode::Auto,
            || Ok(true),
            None,
        );
        assert!(matches!(reg, Err(LenrekError::Rejected(_))));

        // Preview/confirmation errors propagate cleanly on energy-decreasing Ask steps without admitting.
        let ask_err = admit_world_step(
            &base,
            &u1,
            &auth,
            compute_energy(&spec, &BTreeSet::from(["a".into(), "b".into()])).unwrap(),
            CollapseMode::Ask,
            || Err(LenrekError::Io("preview blob missing".into())),
            None,
        );
        assert!(matches!(
            ask_err,
            Err(LenrekError::Io(ref m)) if m == "preview blob missing"
        ));

        // Valid improvement {a} -> {a, b} (E: 10 -> 0) auto-admitted!
        let WorldOutcome::Admitted(ok) = admit_world_step(
            &base,
            &u1,
            &auth,
            compute_energy(&spec, &BTreeSet::from(["a".into(), "b".into()])).unwrap(),
            CollapseMode::Auto,
            || Ok(false),
            None,
        )
        .unwrap() else {
            panic!("expected Admitted");
        };
        assert_eq!(ok.node.after.energy, 0);
        assert_eq!(ok.node.confirmation, Confirmation::None);

        // Preview/confirmation errors also propagate cleanly on 0 -> 0 steps without admitting.
        let base_zero = VerifiedBaseline {
            world_hash: ok.node.w2.clone(),
            law_hash: ok.node.l2.clone(),
            head: ok.node,
            tree: u1.clone(),
            law: spec.clone(),
        };
        let mut u2 = u1.clone();
        u2.insert(
            "src/a.rs".into(),
            Entry::File {
                sha256: hash_blob(b"3"),
                exec: false,
            },
        );
        let zz_err = admit_world_step(
            &base_zero,
            &u2,
            &auth,
            compute_energy(&spec, &BTreeSet::from(["a".into(), "b".into()])).unwrap(),
            CollapseMode::Ask,
            || Err(LenrekError::Io("preview read failed".into())),
            None,
        );
        assert!(matches!(
            zz_err,
            Err(LenrekError::Io(ref m)) if m == "preview read failed"
        ));

        // CollapseMode::Never returns DryRun and NEVER mints AdmittedStep!
        let dry = admit_world_step(
            &base,
            &u1,
            &auth,
            compute_energy(&spec, &BTreeSet::from(["a".into(), "b".into()])).unwrap(),
            CollapseMode::Never,
            || Ok(false),
            None,
        )
        .unwrap();
        assert!(matches!(dry, WorldOutcome::DryRun { .. }));
    }

    #[test]
    fn suffix_prefix_closure_validation_and_deny_unknown_fields() {
        let mut spec = mk_law(&[], &[]);
        spec.law.ignore_suffixes = vec![".d".into()];
        let spec = validate_law(spec).unwrap();
        assert!(is_ignored(&spec.law, "foo.d"));
        assert!(is_ignored(&spec.law, "foo.d/bar.rs"));
        assert!(!is_ignored(&spec.law, "lenrek.toml"));

        let mut bad_p = spec.clone();
        bad_p.law.protect = vec![".lenrek/HEAD".into()];
        assert!(validate_law(bad_p).is_err());

        let mut bad_nul = spec.clone();
        bad_nul.invariant[0].cmd = vec!["true\0".into()];
        assert!(validate_law(bad_nul).is_err());

        let mut bad_w = spec.clone();
        bad_w.invariant[0].weight = (i64::MAX as u64) + 1;
        assert!(validate_law(bad_w).is_err());

        let mut bad_ts = spec.clone();
        bad_ts.law.timeout_secs = (i64::MAX as u64) + 1;
        assert!(validate_law(bad_ts).is_err());

        assert!(
            serde_json::from_str::<Entry>(r#"{"type":"symlink","target":"a","smuggled":1}"#)
                .is_err()
        );
        assert!(
            serde_json::from_str::<Metrics>(r#"{"energy":0,"passed":[],"smuggled":1}"#).is_err()
        );
        assert!(
            serde_json::from_str::<DeltaEntry>(
                r#"{"path":"a","old":null,"new":null,"smuggled":1}"#
            )
            .is_err()
        );
    }

    #[test]
    fn p3_newly_unignored_actor_and_source_checks() {
        let mut c1 = mk_law(&["sec"], &["target"]).law;
        c1.ignore_prefixes = vec!["sec".into()];

        let entry_a = Entry::File {
            sha256: hash_blob(b"live\n"),
            exec: false,
        };
        let entry_b = Entry::File {
            sha256: hash_blob(b"changed\n"),
            exec: false,
        };

        // Actor-created unprotected or protected path that was ignored under C1 is rejected.
        let mut actor_unprot = Tree::new();
        actor_unprot.insert("target/backdoor.rs".into(), entry_a.clone());
        assert!(matches!(
            reject_actor_newly_unignored(&actor_unprot, &c1),
            Err(LenrekError::Rejected(_))
        ));

        let mut actor_prot = Tree::new();
        actor_prot.insert("sec/key.txt".into(), entry_a.clone());
        assert!(matches!(
            reject_actor_newly_unignored(&actor_prot, &c1),
            Err(LenrekError::Rejected(_))
        ));

        let mut actor_clean = Tree::new();
        actor_clean.insert("lenrek.toml".into(), entry_a.clone());
        assert!(reject_actor_newly_unignored(&actor_clean, &c1).is_ok());

        // Lock-time 1-to-1 live source check.
        let delta = vec![DeltaEntry {
            path: "sec/key.txt".into(),
            old: None,
            new: Some(entry_a.clone()),
        }];
        let mut live_match = Tree::new();
        live_match.insert("sec/key.txt".into(), entry_a.clone());
        assert!(verify_newly_unignored_sources(&delta, &c1, &live_match).is_ok());

        // Missing source on live disk -> rejected.
        assert!(matches!(
            verify_newly_unignored_sources(&delta, &c1, &Tree::new()),
            Err(LenrekError::Rejected(_))
        ));

        // Modified source on live disk -> rejected.
        let mut live_changed = Tree::new();
        live_changed.insert("sec/key.txt".into(), entry_b);
        assert!(matches!(
            verify_newly_unignored_sources(&delta, &c1, &live_changed),
            Err(LenrekError::Rejected(_))
        ));

        // Concurrent extra newly un-ignored file on live disk -> rejected.
        let mut live_extra = live_match.clone();
        live_extra.insert("target/extra.rs".into(), entry_a);
        assert!(matches!(
            verify_newly_unignored_sources(&delta, &c1, &live_extra),
            Err(LenrekError::Rejected(_))
        ));
    }

    #[test]
    fn l1_admit_contracts_reject_missing_symlink_config_mismatched_auth_and_ignored_paths() {
        let spec = mk_law(&["tests"], &["target"]);
        let auth = authorize_law_amend(&spec, true).unwrap();
        let ok_metrics = compute_energy(&spec, &BTreeSet::from(["a".into(), "b".into()])).unwrap();

        let reg_file = |b: &[u8]| Entry::File {
            sha256: hash_blob(b),
            exec: false,
        };

        // 1. admit_genesis: missing lenrek.toml (non-empty tree) and symlinked lenrek.toml -> Invalid.
        let mut u_no_cfg = Tree::new();
        u_no_cfg.insert("src/a.rs".into(), reg_file(b"a"));
        assert!(matches!(
            admit_genesis(&u_no_cfg, &auth, ok_metrics.clone(), None),
            Err(LenrekError::Invalid(_))
        ));

        let mut u_sym_cfg = Tree::new();
        u_sym_cfg.insert(
            CONFIG_FILE.into(),
            Entry::Symlink {
                target: "other.toml".into(),
            },
        );
        u_sym_cfg.insert("src/a.rs".into(), reg_file(b"a"));
        assert!(matches!(
            admit_genesis(&u_sym_cfg, &auth, ok_metrics.clone(), None),
            Err(LenrekError::Invalid(_))
        ));

        // Valid genesis baseline.
        let mut u0 = Tree::new();
        u0.insert(CONFIG_FILE.into(), reg_file(b"cfg0"));
        u0.insert("src/a.rs".into(), reg_file(b"v1"));
        let g = admit_genesis(
            &u0,
            &auth,
            compute_energy(&spec, &BTreeSet::from(["a".into()])).unwrap(),
            None,
        )
        .unwrap();
        let base = VerifiedBaseline {
            world_hash: g.node.w2.clone(),
            law_hash: g.node.l2.clone(),
            head: g.node,
            tree: u0.clone(),
            law: spec.clone(),
        };

        // 2. admit_world_step: AuthorizedLaw with changed [[invariant]] (or [law]) -> Rejected.
        let mut alt_inv_spec = spec.clone();
        alt_inv_spec.invariant[1].cmd = vec!["false".into()];
        let alt_auth = authorize_law_amend(&alt_inv_spec, true).unwrap();
        let mut u1 = u0.clone();
        u1.insert("src/a.rs".into(), reg_file(b"v2"));
        assert!(matches!(
            admit_world_step(
                &base,
                &u1,
                &alt_auth,
                compute_energy(&alt_inv_spec, &BTreeSet::from(["a".into(), "b".into()])).unwrap(),
                CollapseMode::Auto,
                || Ok(true),
                None,
            ),
            Err(LenrekError::Rejected(_))
        ));

        let mut alt_law_spec = spec.clone();
        alt_law_spec.law.timeout_secs += 1;
        let alt_law_auth = authorize_law_amend(&alt_law_spec, true).unwrap();
        assert!(matches!(
            admit_world_step(
                &base,
                &u1,
                &alt_law_auth,
                ok_metrics.clone(),
                CollapseMode::Auto,
                || Ok(true),
                None,
            ),
            Err(LenrekError::Rejected(_))
        ));

        // 3. admit_world_step: ignored path in u2 -> Invalid.
        let mut u1_ign = u1.clone();
        u1_ign.insert("target/out.o".into(), reg_file(b"obj"));
        assert!(matches!(
            admit_world_step(
                &base,
                &u1_ign,
                &auth,
                ok_metrics.clone(),
                CollapseMode::Auto,
                || Ok(true),
                None,
            ),
            Err(LenrekError::Invalid(_))
        ));

        // 4. admit_law_step: missing lenrek.toml, symlinked lenrek.toml, and ignored path -> Invalid.
        let mut u_law_missing = u0.clone();
        u_law_missing.remove(CONFIG_FILE);
        assert!(matches!(
            admit_law_step(&base, &u_law_missing, &auth, ok_metrics.clone(), None),
            Err(LenrekError::Invalid(_))
        ));

        let mut u_law_sym = u0.clone();
        u_law_sym.insert(
            CONFIG_FILE.into(),
            Entry::Symlink {
                target: "real.toml".into(),
            },
        );
        assert!(matches!(
            admit_law_step(&base, &u_law_sym, &auth, ok_metrics.clone(), None),
            Err(LenrekError::Invalid(_))
        ));

        let mut u_law_ign = u0.clone();
        u_law_ign.insert(CONFIG_FILE.into(), reg_file(b"cfg1"));
        u_law_ign.insert("target/leak.bin".into(), reg_file(b"x"));
        assert!(matches!(
            admit_law_step(&base, &u_law_ign, &auth, ok_metrics, None),
            Err(LenrekError::Invalid(_))
        ));
    }

    #[test]
    fn l2_verify_hash_and_verify_chain_map_invalid_stored_artifacts_to_tampered() {
        let spec = mk_law(&[], &[]);
        let auth = authorize_law_amend(&spec, true).unwrap();
        let ok_metrics = compute_energy(&spec, &BTreeSet::from(["a".into(), "b".into()])).unwrap();

        let cfg_sha = hash_blob(b"cfg");
        let mut u0 = Tree::new();
        u0.insert(
            CONFIG_FILE.into(),
            Entry::File {
                sha256: cfg_sha.clone(),
                exec: false,
            },
        );
        let good = admit_genesis(&u0, &auth, ok_metrics.clone(), None).unwrap();

        // 1. Forged node with bad delta path (`../escape`) -> verify_hash & verify_chain return Tampered.
        let mut bad_path_node = good.node.clone();
        bad_path_node.delta.push(DeltaEntry {
            path: "../escape".into(),
            old: None,
            new: Some(Entry::File {
                sha256: hash_blob(b"x"),
                exec: false,
            }),
        });
        assert!(matches!(
            bad_path_node.verify_hash(),
            Err(LenrekError::Tampered(_))
        ));
        assert!(matches!(
            verify_chain(
                &[bad_path_node],
                |_| Ok(()),
                |_| Ok(b"cfg".to_vec()),
                |_| Ok(spec.clone()),
                &u0,
                &spec,
            ),
            Err(LenrekError::Tampered(_))
        ));

        // 2. Forged node with NUL in symlink target -> verify_hash & verify_chain return Tampered.
        let mut bad_sym_node = good.node.clone();
        bad_sym_node.delta.push(DeltaEntry {
            path: "link".into(),
            old: None,
            new: Some(Entry::Symlink {
                target: "a\0b".into(),
            }),
        });
        assert!(matches!(
            bad_sym_node.verify_hash(),
            Err(LenrekError::Tampered(_))
        ));
        assert!(matches!(
            verify_chain(
                &[bad_sym_node],
                |_| Ok(()),
                |_| Ok(b"cfg".to_vec()),
                |_| Ok(spec.clone()),
                &u0,
                &spec,
            ),
            Err(LenrekError::Tampered(_))
        ));

        // 3. Stored config blob failing parse_law with LenrekError::Invalid -> verify_chain returns Tampered.
        assert!(matches!(
            verify_chain(
                &[good.node],
                |_| Ok(()),
                |_| Ok(b"[[bad".to_vec()),
                |_| Err(LenrekError::Invalid("invalid lenrek.toml".into())),
                &u0,
                &spec,
            ),
            Err(LenrekError::Tampered(_))
        ));
    }
}
