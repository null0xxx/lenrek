# lenrek

> **`kernel` reversed** — a sovereign, proof-carrying reality kernel for workspaces built backwards from 4 orthogonal mathematical laws.

This release is a pilot for trusted Linux workspaces with user namespaces and Landlock ABI V3. Review the repository's law, probe commands, and host allowlists before granting execution.

## The Four Laws ([LAW.md](LAW.md))

1. **Law I — Single Tree & Orthogonal Projections ($W \perp L$):** Tracked files form one finite map `U` filtered by a parser-free, prefix-closed 3-set ignore algebra (`ignore_names`, `ignore_prefixes`, `ignore_suffixes` across all segments — zero `.gitignore` dependency). `lenrek.toml` and `protect` prefixes project cleanly into Law $P(U)$ while everything else projects into World $W(U)$, with $W \cap P = \emptyset$.
2. **Law II — Orthogonal Transitions & Pareto Equilibrium:** World steps hold the law fixed. Law steps change protected content or reclassify existing files under the ignore rules:
   - `WorldStep` (`lenrek run`): $L$ fixed ($C_1 = C_2 \land P_1 = P_2$), Pareto monotonicity ($\text{Passed}_1 \subseteq \text{Passed}_2$), and $E_2 < E_1$ (or confirmed $0 \to 0$).
   - `LawStep` (`lenrek amend`): changes only `lenrek.toml`, protected paths, or ignore boundaries (no single-step reclassify-and-edit loopholes), enforced by an unforgeable compile-time typestate gate (`AuthorizedLaw`) requiring pre-execution confirmation even on `--collapse never`.
3. **Law III — Kernel VFS Non-Disturbance:** Both actors and per-invariant probes execute inside `CLONE_NEWUSER | CLONE_NEWNS | CLONE_NEWNET | CLONE_NEWPID | CLONE_NEWIPC` (live `W` detached via `chdir("/")`, shadowed via `mount_bind(w_prime, w_live)`, PID 1 + `setsid` + `PR_SET_PDEATHSIG(SIGKILL)`, unlinked `.probe.log` FD, strict env allowlist, and Landlock ABI V3 `FullyEnforced` via single-lookup `PathFd` + `fstat` for OS runtime paths and `openat2(..., RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)` + `fstat` for probe `read_allow`/`rw_allow`, scoped strictly to `Probe`, never default `Actor`). `verify --replay` and all `--collapse never` flows perform zero writes inside `.lenrek/`; explicit `--host-access` retains `CLONE_NEWUSER`, `CLONE_NEWNS`, `mount_bind(w_prime, w_live)` (eclipsing live `W` and `.lenrek/`), `PR_SET_PDEATHSIG(SIGKILL)`, and `PR_SET_NO_NEW_PRIVS` while relaxing `CLONE_NEWNET`, `CLONE_NEWPID`, `CLONE_NEWIPC`, Landlock, environment scrubbing, `setsid`, and `timeout_secs` for trusted human editors and interactive shells (never weakening probe confinement).
4. **Law IV — Unitary Reversibility, Lock-Time CAS, WAL & Zero Monopoly:** Content-addressed store (`.lenrek/objects/`), crash-atomic WAL staging temps exclusively in `.lenrek/tmp/`, lossless keep-ignored disk apply on `LawStep`/`revert`, lock-time CAS verification (`openat2(RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)`), unitary `revert`, and strict 1-to-1 independent live+chain verification by [`verify.py`](verify.py) (Python 3.11+ stdlib with POSIX `dir_fd` `O_NOFOLLOW`/`O_DIRECTORY` traversal, degrading safely when `fcntl` is unavailable).

## Quick Start

```bash
cargo build --release
./target/release/lenrek init          # create starter lenrek.toml, review, then re-run `lenrek init` to seal Genesis
./target/release/lenrek status        # verify equilibrium E=0 without creating .lenrek/
./target/release/lenrek run -- <cmd>  # execute confined actor in shadow W' -> admit/crystallize WorldStep
./target/release/lenrek amend -- <cmd>
./target/release/lenrek verify --replay
python3 verify.py                     # zero-dependency independent proof verification
```

## Probe authorization

`status`, `run`, and `verify --replay` execute commands declared by the workspace law. Review the interactive preview to approve that invocation. For trusted automation, pass `--trust-law` to each invocation, for example `lenrek status --trust-law`, `lenrek run --trust-law -- <cmd>`, or `lenrek verify --replay --trust-law`. This flag authorizes probes and leaves sandbox restrictions and WorldStep confirmation in force. Ordinary `lenrek verify` and `verify.py` check the proof chain and live tree without executing probes.

Probe allowlists can grant access to host resources, including writes to configured `rw_allow` paths. Pathname Unix-domain sockets and host resource accounting are outside the confinement contract. Use `--host-access` for trusted actor commands (such as human editors and interactive shells) only: it retains `CLONE_NEWUSER`, `CLONE_NEWNS`, `mount_bind(w_prime, w_live)` (eclipsing live `W` and `.lenrek/`), `PR_SET_PDEATHSIG(SIGKILL)`, and `PR_SET_NO_NEW_PRIVS`, while relaxing `CLONE_NEWNET`, `CLONE_NEWPID`, `CLONE_NEWIPC`, Landlock, environment scrubbing, `setsid`, and `timeout_secs` (never weakening probe confinement). Interactive confirmations read from `stdin` (EOF or any input other than `y`/`yes` declines), and writer commands recover any pre-existing `.lenrek/WAL` before confirmation (except under `--collapse never`). See [Law III](LAW.md#law-iii--unconditional-non-disturbance-kernel-vfs-confinement) for the Linux boundary.

## Architecture

- [LAW.md](LAW.md) — frozen specification *above* all code
- [AGENTS.md](AGENTS.md) — agent constitution, unwritten kernel gotchas, and skill pointers
- [src/kernel.rs](src/kernel.rs) — zero-I/O De Bruijn kernel (`#![forbid(unsafe_code)]`, only `sha2` + `serde`)
- [src/fs.rs](src/fs.rs) — FD-pinned `SafeDir` (`openat2`, O(1)-FD scans/cleanup, streaming blobs, `.lenrek/tmp/` staging)
- [src/sandbox.rs](src/sandbox.rs) — unified Linux namespace (`USER|NS|NET|PID|IPC`) + bind-mount + Landlock V3 confinement
- [src/store.rs](src/store.rs) — CAS store, WAL recovery, lock-time CAS commits, unitary revert
- [src/main.rs](src/main.rs) — thin CLI (`init`, `status`, `run`, `amend`, `log`, `show`, `verify`, `revert`)
- [verify.py](verify.py) — zero-dependency independent proof witness

## License

Copyright (C) 2026 Null.

`lenrek` is licensed under the **GNU Affero General Public License v3.0 only** (`AGPL-3.0-only`). See [`LICENSE`](LICENSE) for the full text.
