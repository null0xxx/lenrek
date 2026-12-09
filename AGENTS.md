# lenrek

`lenrek` is built backwards from `LAW.md` — the specification sits above every implementation.

## Authoritative pointers

- **Read `LAW.md` first** before changing hashing, `W ⊥ L` projections, ignore/protect algebra, `WorldStep`/`LawStep` gates, sandbox confinement, WAL/crash recovery, or `verify.py`.
- **Zero-monopoly lockstep:** update `LAW.md`, `src/kernel.rs`, and `verify.py` together whenever preimages, `validate_law`, JSON schemas, ignore/protect rules, or transition gates change. Keep `verify.py` zero-dependency Python 3.11+ stdlib with strict parser parity (`serde_json` + TOML `i64::MAX`).

## Architecture & unwritten gotchas

- **Purity & boundaries:** keep `src/kernel.rs` zero-I/O and OS-free, `#![forbid(unsafe_code)]` crate-wide, and Linux/POSIX syscalls confined to `src/fs.rs`, `src/sandbox.rs`, and `src/store.rs`. Justify any new crate before editing `Cargo.toml`.
- **Subtractive fixes:** eliminate the failure class via a kernel primitive or by deleting redundant state; document deliberate host boundaries in `LAW.md` rather than bolting on patches.
- **Bind-mount eclipse:** after `mount_bind(w_prime, w_live)`, paths under `w_live` (including `target/`) are eclipsed — spawn `__exec-init` via `/proc/self/exe`, never `current_exe()`.
- **PID 1 semantics:** inside `CLONE_NEWPID`, `__exec-init` always sees `getppid() == 0`; run `--ppid` liveness checks only in `__exec`.
- **Landlock & `$HOME` shims:** Landlock denies `$HOME` by default; use system binaries in tests or declare toolchain directories (e.g., `~/.cargo`, `~/.rustup`, `mise`/`asdf` shims) in `[law].read_allow`.

## Verification bar

A change is complete only after directly observing all four pass:
1. `cargo fmt --check`
2. `cargo clippy --all-targets -- -D warnings`
3. `cargo test` twice consecutively (`0` failures)
4. `cargo build && ./target/debug/lenrek status --trust-law` reaching `EQUILIBRIUM (E=0)` without creating `.lenrek/`

## Maintaining this file

Add only durable cross-cutting invariants or non-obvious repo traps. Route protocol specs to `LAW.md`, architectural decisions to `docs/adr/`, and terms to `GLOSSARY.md`; delete any line that duplicates an existing file or no longer holds.

## Agent skills

### Issue tracker

Issues and specs are tracked in GitHub Issues on `null0xxx/lenrek` via `gh`. See `docs/agents/issue-tracker.md`.

### Triage labels

Five canonical triage roles (`needs-triage`, `needs-info`, `ready-for-agent`, `ready-for-human`, `wontfix`). See `docs/agents/triage-labels.md`.

### Domain docs

Single-context layout (`GLOSSARY.md` + `docs/adr/` at repo root, created lazily). See `docs/agents/domain.md`.

### Releases

Routine commits to `main` never bump versions or tag; read `docs/agents/release.md` only when cutting a versioned release.
