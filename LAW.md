# The Four Laws of `lenrek` (Schema v1)

`lenrek` is defined backwards from the proof that holds at the end.
This document sits **above** all implementations (`src/kernel.rs` and `verify.py`).

## Primitive

- `H(x) = lowercase_hex(SHA256(x))` (64 lowercase hexadecimal ASCII characters, FIPS 180-4).
- Integers in canonical binary preimages are fixed-width unsigned **big-endian**: `u8`, `u32_be`, `u64_be`.
- `raw32(hex64)` is the 32-byte raw digest of a 64-char hex string.
- `enc_str(s) = u64_be(len(utf8(s))) || utf8(s)`.

---

## Law I — Single Tracked Map `U` & Orthogonal Projections ($W \perp L$)

### Canonical Paths & Entries
- Every tracked path is a relative UTF-8 POSIX path $p = s_1 / s_2 / \dots / s_k$:
  non-empty, no leading or trailing `/`, no `.` or `..` segments, no `\0` or `\n` or `\`.
- `Entry` is one of:
  - `File { sha256: hex64, exec: bool }` where `sha256 = H_blob(bytes)` and `exec = (st_mode & 0o111) != 0` (restored as `0o755` / `0o644` regardless of `umask`).
  - `Symlink { target: String }` (valid UTF-8, never `\0`, symlinks are never followed).
- Special files (FIFOs, sockets, device nodes) and empty directories are never tracked.
- `lenrek.toml` MUST be a regular file (`S_ISREG`, never a symlink) and is unconditionally tracked.
- **Canonical parser & store rules:**
  - `lenrek.toml` MUST be valid TOML 1.0.0 UTF-8 without a UTF-8 BOM (`\u{feff}`), using LF (`\n`) or CRLF (`\r\n`) line endings (never bare `\r`; TOML 1.1 additions including `\e`, `\xHH`, and multiline, commented, or trailing-comma inline tables are forbidden), with explicit TOML tables/arrays/strings (no positional array encodings for structs, no table-encoded enums for `collapse`). Non-blank string checks (`invariant.name`, `cmd[0]`, `read_allow`, `rw_allow`, `env_allow`) reject empty strings and strings consisting solely of Unicode `White_Space` or ASCII separators `U+001C..=U+001F`.
  - `.lenrek/HEAD` trims Unicode `White_Space` only (rejecting `U+001C..=U+001F`), and an existing empty or whitespace-only `.lenrek/HEAD` is corrupt/tampered.
  - **Metadata size caps (checked via `fstat` before allocation and enforced during streaming reads):** `.lenrek/HEAD` MUST NOT exceed `256` bytes (`MAX_HEAD_BYTES`); `lenrek.toml` (live, shadow, or CAS blob) MUST NOT exceed `1 MiB` (`1,048,576` bytes, `MAX_CONFIG_BYTES`); `nodes/<hash>.json` and `.lenrek/WAL` MUST NOT exceed `16 MiB` (`16,777,216` bytes, `MAX_METADATA_JSON_BYTES`).
  - `ProofNode` JSON MUST use strict object encodings with all required keys (`version`, `kind`, `parent`, `w1`, `w2`, `l1`, `l2`, `before`, `after`, `confirmation`, `delta`, `node_hash`; optional `message`), string enums, object `Metrics`/`DeltaEntry`/`Entry`, and non-negative unsigned integers (rejecting `-0`).
  - `.lenrek/`, `.lenrek/nodes/`, and `.lenrek/objects/` MUST be non-symlink directories on the workspace device (`root_dev`), and regular files in live `W`, `lenrek.toml`, `nodes/*.json`, and `objects/*` MUST reside on `root_dev`.

### Parser-Free 3-Set Ignore Algebra (Strictly Inside `[law]` of `lenrek.toml`)
Given path $p = s_1 / s_2 / \dots / s_k$ (`p != "lenrek.toml"`):
- Excluded iff:
  1. $s_1 = \texttt{".lenrek"}$ (unconditional axiom), OR
  2. $\exists\, i \in \{1..k\}: s_i \in L.\text{ignore\_names}$, OR
  3. $\exists\, q \in L.\text{ignore\_prefixes}: p = q \lor p \text{ starts with } q \texttt{"/"}$, OR
  4. $\exists\, i \in \{1..k\},\, \exists\, x \in L.\text{ignore\_suffixes}: s_i \text{ ends with } x$.
- Ignored subtrees are excluded during workspace scans and are absent from the clean baseline `U`. Every verifier MUST also reject any node in a proof chain (`Genesis..HEAD`) whose post-state map `U_i` contains a path satisfying `is_ignored(C_i, k)`.

### Pure Orthogonal Projections (`W ∩ P = ∅`)
Let $C = \text{parse\_toml}(U[\texttt{"lenrek.toml"}])$.
A path $k \in \text{dom}(U)$ satisfies `is_protected(C, k)` iff:
`k == "lenrek.toml"` OR $\exists\, q \in C.\text{protect}: k = q \lor k \text{ starts with } q \texttt{"/"}$.

- `P(U) = { (k, v) ∈ U | is_protected(C, k) }`
- `W(U) = { (k, v) ∈ U | ¬is_protected(C, k) }`

### Canonical Preimages
```text
H_blob(bytes) = H("lenrek:blob:v1\0" || bytes)

enc_opt_e(None)                       = 0x00
enc_opt_e(Some(File{sha256, exec}))   = 0x01 || raw32(sha256) || u8(exec ? 1 : 0)
enc_opt_e(Some(Symlink{target}))      = 0x02 || enc_str(target)

H_map(domain, M) = H(
    domain
 || u64_be(len(M))
 || concat(enc_str(k) || enc_opt_e(Some(v)) for (k, v) sorted ascending by utf8(k))
)

h(W) = H_map("lenrek:world:v1\0", W(U))
h(L) = H_map("lenrek:law:v1\0",   P(U))

H_delta(D) = H(
    "lenrek:delta:v1\0"
 || u64_be(len(D))
 || concat(enc_str(d.path) || enc_opt_e(d.old) || enc_opt_e(d.new) for d in D)
)

enc_metrics(m) =
    u64_be(m.energy)
 || u64_be(len(m.passed))
 || concat(enc_str(n) for n in sorted(m.passed))

H_node(N) = H(
    "lenrek:node:v1\0"
 || u32_be(N.version)
 || u8(kind_code)         // 0=genesis, 1=world, 2=law
 || (0x00 if parent==None else 0x01 || raw32(parent))
 || (0x00 if message==None else 0x01 || enc_str(message))
 || raw32(w1) || raw32(w2) || raw32(l1) || raw32(l2)
 || (0x00 if before==None else 0x01 || enc_metrics(before))
 || enc_metrics(after)
 || u8(confirm_code)      // 0=none, 1=zero_to_zero, 2=law_amend
 || raw32(H_delta(delta))
)
```

---

## Law II — Orthogonal Transitions & Pareto Equilibrium (No Diagonals)

A WorldStep preserves the law projection. A LawStep changes protected content or changes path membership under the reclassification rules below.
For every config $C$, invariants specify `name`, `cmd = [...]` (direct argv), and `weight >= 1` (`checked_sum`).
Metrics satisfy `passed ⊆ {inv.name}` (sorted, unique) and `energy = sum(inv.weight for inv in C.invariant if inv.name ∉ passed)`.

1. **Genesis (`lenrek init`):** `version = 1`, `kind = genesis`, `parent = None`, `w1 = H_map("lenrek:world:v1\0", ∅)`, `l1 = H_map("lenrek:law:v1\0", ∅)`, `before = None`, `confirmation = law_amend` (human-confirmed before executing probes), `delta = ∅ → U_0`, `len(C.invariant) >= 1`.
2. **WorldStep (`lenrek run`):** `kind = world`, `before == parent.after`, `l1 == l2` ($C_1 = C_2 \land P(U_1) = P(U_2)$), `delta ≠ ∅`, every `k ∈ dom(delta)` is tracked-and-unprotected under $C_1$, `before.passed ⊆ after.passed`, and either:
   - `after.energy < before.energy` (`confirmation = none`, auto-admissible), OR
   - `before.energy == 0 && after.energy == 0` (`confirmation = zero_to_zero`, explicit human confirmation).
3. **LawStep (`lenrek amend`):** `kind = law`, `before == parent.after`, `confirmation = law_amend` (human-confirmed **before** running probes, regardless of `--collapse`), and for every `k ∈ dom(delta)` at least one holds:
   `k == "lenrek.toml"` OR `(is_protected(C1, k) && is_protected(C2, k))` OR `(is_ignored(C1, k) && old == None)` OR `(is_ignored(C2, k) && new == None)`.
   (`delta = ∅` is permitted for `--reprobe` host re-anchoring.)
   - **Schema v1 receipt vs disk precondition (P3):** Offline Schema v1 receipts store only tracked maps `U_1, U_2` (never ignored live files) and therefore verify the algebraic clause above. On live disk, un-ignoring a path and creating a new file at that newly visible path MUST be separate steps (including for protected paths): `lenrek amend` rejects any actor-created entry at a path ignored under `C1`, adopts newly un-ignored entries strictly from already-existing live disk files, and under `LOCK_EX` before writing `WAL` re-verifies that every newly un-ignored source still exists unchanged on live disk (with no concurrent newly un-ignored file appearing).

---

## Law III — Unconditional Non-Disturbance (Kernel VFS Confinement)

- Candidate evaluation and replay run against shadows. Publication of admitted changes to live $W$ follows Law IV. Explicit probe allowlists may grant access to host resources, including writes to declared `rw_allow` paths.
- `status`, `run`, and `verify --replay` require per-invocation approval of probe execution through interactive confirmation or `--trust-law`. This grant leaves confinement and the transition confirmation rules in force. Offline chain verification executes no probes.
- Pathname Unix-domain sockets are outside the ABI V3 confinement contract.
- Each probe runs in a fresh disposable shadow `w_prime_i` + private `0700` `run_tmp_i` (`TMPDIR`) inside Linux namespaces:
  - Detach live `W` dentry (`chdir("/")`), `CLONE_NEWUSER | CLONE_NEWNS | [CLONE_NEWNET | CLONE_NEWPID | CLONE_NEWIPC]`, map `<uid> <uid> 1`, `mount --make-rprivate /`, `mount --bind w_prime w_live`, `chdir(w_live)`, fork target as PID 1 + `setsid` with `PR_SET_PDEATHSIG(SIGKILL)`, `PR_SET_NO_NEW_PRIVS`, then Landlock ABI V3 (`HardRequirement`, `FullyEnforced`, single-lookup `PathFd` + `fstat` for OS runtime paths and `openat2(..., O_PATH | O_CLOEXEC, RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)` + `fstat` for probe allowlists) with `w_live` + `run_tmp_i` (+ declared `rw_allow` for `Probe` only) RW and OS runtime (+ `read_allow` for `Probe` only) RO (never blanket `/`). Environment uses a strict allowlist (`PATH`, `HOME`, `USER`, `LOGNAME`, `LANG`, `TERM`, `TZ`, `LC_*`, plus `[law].env_allow` for `Probe` only). Host `/proc` remains mounted gated by Landlock `/proc/self` for unprivileged userns compatibility, and host `RLIMIT`s/tmpfs resource accounting and host-kernel/root threats lie outside this sandbox boundary so toolchains (`cargo`/`rustc`/`lld`) remain unimpaired.
  - **Probe allowlist policy (`[law].read_allow`, `[law].rw_allow`):**
    - *Permitted syntax:* explicit absolute POSIX paths (`/foo/bar`, optional single trailing `/`) or `~/...` with a non-empty relative suffix; never relative paths, never bare `~` or `~/`, never blanket `/`, never `.`/`..` or empty (`//`) segments, and never blank/NUL strings. A trailing `/` requires the resolved target to be a directory.
    - *`HOME` expansion (`~/...`):* requires `HOME` to be set, non-empty, absolute, non-root, free of NUL, and free of `.`/`..` segments (duplicate/trailing `/` normalized); missing, empty, relative, or invalid `HOME` fails closed with an explicit error before probes run (never falls back to a relative path).
    - *Workspace boundary:* expanded paths MUST lie outside canonical `w_live` (`expanded != w_live && !expanded.starts_with(w_live)`) and MUST NOT alias `w_live`'s `(st_dev, st_ino)`.
    - *Symlink & FD identity:* each entry is opened from `/` in a single `openat2(..., O_PATH | O_CLOEXEC, RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)` lookup, checked via `fstat`, and attached directly to Landlock `PathBeneath` on that exact FD. Any symlink component (leaf, dangling, or intermediate `ELOOP`) or access/path error (`EACCES`, `ENOTDIR`, etc.) fails closed before probes run; absent paths under a verified non-symlink prefix (`ENOENT`) grant no Landlock rule.
- Default `Actor` (`lenrek run` / `lenrek amend`) uses the same hostile-actor confinement (RW on `w_live` + `run_tmp_i`, OS runtime RO, baseline `SAFE_VARS`/`LC_*` env — never `Probe` `[law].read_allow`/`rw_allow`/`env_allow`). Explicit `--host-access` retains `CLONE_NEWUSER`, `CLONE_NEWNS`, `mount_bind(w_prime, w_live)` (eclipsing live `W` and `.lenrek/`), `PR_SET_PDEATHSIG(SIGKILL)`, and `PR_SET_NO_NEW_PRIVS`, while relaxing `CLONE_NEWNET`, `CLONE_NEWPID`, `CLONE_NEWIPC`, Landlock, environment scrubbing, `setsid`, and `timeout_secs` for trusted human editors and interactive shells (never weakening `Probe` confinement).

---

## Law IV — Unitary Reversibility, Lock-Time CAS, WAL & Zero Monopoly

- `delta` is strictly sorted by UTF-8 `path`, unique keys, `old != new`. `invert(D)` swaps `(old, new)`. `apply(U_1, D) = U_2` and `apply(U_2, invert(D)) = U_1`.
- Store layout: `.lenrek/{HEAD, LOCK, WAL, objects/<sha256>, nodes/<node_hash>.json, tmp/}`.
- Under `flock(LOCK_EX)`: rescan live disk, verify `verify_cas` (and for `LawStep`, verify that newly un-ignored entries match live disk sources 1-to-1) before mutating store or disk, write verified blobs + node JSON, write `WAL` (`fsync`), run 2-phase disk apply (staging temp files/symlinks in `.lenrek/tmp/`, deletes deepest-first with ignored-file/ancestor collision preflight while losslessly preserving `new == None` entries ignored under `C_target`, then creates/modifies shallowest-first while skipping physical overwrite of already-existing matching live entries reclassified from ignored under `C_source` and durably `fsync`ing regular file data plus ancestor directory links without following symlinks), flip `HEAD` (`fsync`), unlink `WAL` (`fsync`). `Genesis` does not mutate disk, so it commits blobs + node + `HEAD` without a `WAL`.
- `lenrek revert` is a unitary stack pop (`HEAD -> HEAD.parent`) across both `WorldStep` and `LawStep` (refusing `Genesis` and refusing ignored-file collisions under `C_parent`).
- Writer commands (`run`, `amend`, `revert`) recover any pre-existing `.lenrek/WAL` before interactive confirmation (except under `--collapse never`, which never writes to `.lenrek/`). Interactive confirmations read from `stdin`; EOF or any input other than `y`/`yes` declines.
- Any independent program implementing this document (e.g., `verify.py`) verifies the full chain and live disk (`W_live, L_live`) without running `lenrek`. `verify.py` uses Python 3.11+ stdlib with POSIX `dir_fd` (`O_NOFOLLOW`/`O_DIRECTORY`) traversal (avoiding `PATH_MAX` and path-based TOCTOU) and degrades safely without advisory `LOCK_SH` when `fcntl` is unavailable.
