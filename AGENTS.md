# AGENTS.md

## Build and check

Run from the repo root inside `nix develop`:

```bash
nix flake check          # proofs, lint, fmt (`bolt format --check`), and lsp
ez test                  # host/integration tests (run before release for tests/bare.bend)
ez build bin/bolt.bin    # native binary
```

`git add` new files before `nix flake check`, and run `bolt format` before committing.

## Project rules

- **Proofs, not tests.** Quantified guarantees live in `laws/<Name>.bend` (prose on top, quantified laws below) with proofs in `proofs/<Name>.bend`, imported by root `LAWS.bend` and `PROOF.bend`. Shared definitions go in `laws/defs/`, shared lemmas in `proofs/lemmas/`. `closed` is an error; do not add closed laws or lower `bolt.bend` levels.
- **Changing laws.** An existing law may change when the work calls for it; name it in the PR. Do not remove or weaken a law without reason or edit one to make failing code pass.
- **Stay list for `tests/`.** Do not add `tests/`. Only `tests/bare.bend` and `src/lsp/tests/checker.bend` (plus `src/lsp/tests/spawn.js`, `tests/locate.js`) live there; fixtures live beside tests (`src/lsp/fixtures/`), not inside `tests/`.
- **No `ez` runtime/build dependency.** `bend main.bend -o bin/bolt.bin` must work with bare `bend` (verified by `tests/bare.bend`).
- **Self-linting.** Lint with the `bolt` binary built from this tree, not an older binary on `PATH`.
- **LSP specifics.** Stdin/stdout may be sockets when spawned from Node (`src/lsp/transport/fd.c` wraps fds 0 and 1; do not open `/dev/stdin`), frame bodies must read exact `Content-Length` bytes, and `bolt lsp` defaults to `+RTS --gpu off -RTS` unless a GPU flag is passed.
- **No design docs in repo.** Keep specs and plans outside the repo (`~/.superpowers/projects/bolt/`).
- **Publishing and releases.** Never run `bend --publish`, `ez publish`, merge a `release-please` PR, re-run a failed publish job, or publish the VS Code extension unasked. To test the publish path locally, set `BEND_HUB=http://127.0.0.1:1`.
