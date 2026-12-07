# Release Procedure

Cut a release only when binary behavior, confinement, CLI, or `verify.py` parity changed since the last tag — never for docs/CI/refactor-only commits.

## SemVer

- **PATCH (`0.2.x`):** backward-compatible fixes, hardening, parity, or performance.
- **MINOR (`0.x.0`):** new CLI/config surface or pre-1.0 breaking changes.
- **MAJOR (`1.0.0`):** permanent freeze of `LAW.md` Schema v1, `lenrek.toml`, and CLI.

## Steps

1. Ensure the working tree is clean on `main` and every check in `AGENTS.md`'s verification bar passes.
2. Bump `version` in `Cargo.toml` (sole version source of truth), run `cargo check --offline` so Cargo syncs `Cargo.lock`, commit as `release: vX.Y.Z`, and push to `main`. Never force-push `main` or move an existing tag.
3. Wait for `.github/workflows/ci.yml` to pass on that commit.
4. Build with `cargo build --release --locked`, stage `lenrek-vX.Y.Z-linux-x86_64`, `verify.py`, and `LAW.md` in a temporary directory outside the repo, and generate `SHA256SUMS` (`sha256sum ... > SHA256SUMS && sha256sum -c SHA256SUMS`).
5. Create an immutable annotated tag (`git tag -a vX.Y.Z -m "lenrek vX.Y.Z"`), push `vX.Y.Z`, and publish the GitHub Release via `gh release create vX.Y.Z` with the staged artifacts and concise factual notes.
