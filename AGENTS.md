# AGENTS

This is bolt: a linter, checker and language server for Bend 2, and its VS
Code extension, written in Bend (README.md). Read `bend guide` before
writing Bend. Then this.

## Hard rule

If Bend can state it as a quantified law (a `for` or `exs` binder, IO
values included), it goes in a law file under `laws/` and its proof under
`proofs/`. A law with no
binder is a unit test the checker runs, not a guarantee: `closed` (opt-in,
on in this repo's bolt.bend) reports
it, and it does not go in at all (docs/rfc/bolt-spec.md).

`tests/*.bend` and `#|` exist only for claims Bend cannot prove:
host/integration (bend, nix, node, disk, process). The stay list is
`tests/bare.bend` and `src/lsp/tests/checker.bend`, plus companions
(`src/lsp/tests/spawn.js`, `tests/locate.js`). A test
is never evidence for a guarantee: what one cannot prove is said on the
code that assumes it, not tested (the lazy branches skipping their thunk is
trusted in src/lazy/lazy.bend).

A `#|` equality for a proveable claim is a bug. The root `LAWS.bend` and
`PROOF.bend` are complete. Do not add `tests/`.

## Repo rules

- An existing law may change when the change it is part of calls for it;
  name it in the PR. Do not remove or weaken one for no good reason, or edit
  one to make a proof pass. Every law is quantified; `closed` reports one
  that is not.
- Every `PROOF.bend` in the tree is gated (`bend PROOF.bend` prints `ALL
  PROOFS CHECK`), so a fixture holding a proof meant to fail cannot live here.
- Anything under a `tests/` directory is a test, and only the stay list may
  have one; `ez test` runs each on its own and caches none. Fixtures a test
  reads are not tests, so they live beside it -- `src/lsp/fixtures/`, not
  `src/lsp/tests/fixtures/`.
- nix sees tracked files only: `git add` before `nix flake check`.
- Releases: conventional commits on main open a release-please PR. Merging it
  (squash; merge commits are off) tags `vX.Y.Z`, opens the GitHub Release and
  uploads that tag to the Bend hub, so a human merges it (see Conventions).
  Do not also run github-release for those tags. `tag.yml` is the
  workflow_dispatch escape hatch (rewrites the version files, then tags, and
  uploads nothing).
- Never publish the VS Code extension to the marketplace unasked.

## The gate

    nix flake check                the bolt package, checks.proofs (mkProofs
                                   runs `ez prove`: every PROOF.bend),
                                   checks.lint (mkLint: bolt on this tree),
                                   checks.fmt (`bolt format --check` on this
                                   tree: run `bolt format` before you
                                   commit) and
                                   checks.lsp (the packaged bolt as an editor
                                   starts it, and the server over the real
                                   checker)
    nix develop                    bend 2, bend-cc and node, with CC=bend-cc set
    ez test                        each */tests/*.bend, run by `bend <file>`
                                   against its `#|` trailer
    ez build bin/bolt.bin          the binary people run

Run all of it from the repo root. `gate.sh` used to re-exec itself under
`nix develop` when `bend-cc` was missing; nothing does that for you now, so
enter the shell first. `ez build` takes the output path because its default is
still `bin/ez.out`.

[ez](https://github.com/Emerging-Patterns/ez) is the gate. `ez prove` checks
every `PROOF.bend` in the tree, and `ez test` finds every `*/tests/*.bend` and
runs it with `bend <file>` (interpreted) against the `#|` trailer the file
ends in, each `bend` inside a memory cgroup (`EZ_CAP` gigabytes, 8 by default,
which this repo has never needed raising). The ez this flake pins has one lane
and no `--js-only`, `--unit-only` or `--full`. It replaced `gate.sh` and
`build.sh`, 299 lines of shell that did the same work worse, and nothing in
this repo is a shell script now.

ez is a separate binary built from a separate repo, so it still runs and still
reports when bolt itself is broken, which is the whole of the argument that
used to keep `gate.sh` around.

CI is that flake check. `.github/workflows/ci.yml` runs `nix flake check`:
the bolt package, checks.proofs, checks.lint, checks.fmt and checks.lsp. CI runs no
`ez test`: `tests/bare.bend` builds bolt from the hub and needs the network,
so checks.lint is where CI sees bolt lint itself (it fails on an error, not a
warning), and checks.lsp is where CI sees the language server answer:
`src/lsp/tests/spawn.js` and `tests/locate.js` against the packaged bolt, and
`src/lsp/tests/checker.bend` built as a binary. Run `ez test` by hand before a
release for `tests/bare.bend`; under it `src/lsp/tests/checker.bend` runs
interpreted and overflows the stack on this tree's larger proofs, so its
verdict is checks.lsp's. `main` requires the `check / check` job
(ruleset "main: require ci"), release-please PRs included: the release-please
workflow starts `ci.yml` on their branch.

**ez is not a prerequisite for bolt.**
`bend main.bend -o bin/bolt.bin` is the entire build: no ez, no nix.
shake, ezjson and snap are git-backed ledger deps; `BEND_LIB` must hold
those packages (the flake and `ez fetch` both do). `tests/bare.bend` still
builds with bare `bend` and no ez, laying each out from its pinned rev.

Design specs and plans are not kept in this repo; they live under
`~/.superpowers/projects/bolt/`.

## Conventions

- Each guarantee is one file, `laws/<Name>.bend`: its prose on top, its
  quantified laws under it. `proofs/<Name>.bend` fills them. `LAWS.bend` and
  `PROOF.bend` only import those files; the name is the guarantee's identity.
  Definitions several law files share go in `laws/defs/`, lemmas several
  proofs share in `proofs/lemmas/`, each named for what it holds. A guarantee
  proved only in part says so in its prose.
- New proveable behavior is a new law file, then its proof. Watch
  `bend PROOF.bend` fail, then prove.
- `bolt` (src/README.md) runs at the end of the gate at the levels the root
  bolt.bend sets: every group and `closed` an error, `coverage` a warning,
  `tail` off. Leave no errors and add no warnings. The binary the gate lints
  with is the one `tests/bare.bend` has just built from this tree, never
  whatever `bolt` happens to be on the PATH: a bolt from an older release
  answers `clean` to findings it does not implement yet, and a
  `bin/bolt.bin` left over from an older build answers `clean` to nearly
  everything.
  Every top-level def, type and law gets a comment right above it (helpers
  named `x.go` ride on x's); a parameter that is there to be ignored starts
  with `_`;
  a project with a LAWS.bend has every def named by a quantified law or
  reached from one through calls (laws/LawNamesEveryItem.bend), IO included.
  Helpers (dotted names), defs that are proofs (returning `{a == b : T}`,
  or written with no type), tests, and the law files themselves are out of
  scope.
- A module's header says whether it is pure (GPU-safe) or an effect
  (CPU event loop only). Only pure code may sit under a `!` call.
- Never `bend --publish`, and never `ez publish`: both upload to the public
  hub, and an upload is public and cannot be taken back. An agent does not
  publish bolt, in CI or on a machine, and does not ask to be allowed to. Two
  things upload it, and a human does both: merging the release-please PR
  (`release-please.yml` publishes the tag it cuts), and running
  `.github/workflows/publish.yml` from Actions on an existing tag, to retry an
  upload that failed (its `dry-run` checks everything and uploads nothing). So
  an agent does not merge a release PR, turn on auto-merge for one, or re-run
  a failed publish job. To exercise the publish path on a machine without
  publishing, point it at a dead port: `BEND_HUB=http://127.0.0.1:1`.

## Bend gotchas (each one cost a failed check here)

Bend moves, and a gotcha can stop being true. The ones about the checker were
last tried on bend 2.0.41: when one gets in your way, try it before you work
around it, and fix it here if it is wrong.

- A template cannot destructure or match on its own `~` argument ("an
  annotated term (cannot infer)"): pass it to a plain accessor def that
  destructures it.
- Argument quantities are part of a function type: a field typed
  `@+i:U32 -> U32` only takes defs declared `(+i: U32)`.
- User code may not call a law before its def is filled, so Base's mutually
  recursive arm/go lemma shape does not work here. Give the arm the induction
  hypothesis as a parameter, and erase its other arguments (`for -at`) so the
  caller can still recurse on them (see proofs/OutlineListsTopLevelItems.bend, ol.weq.arm).
- `match` takes parameters and pattern-bound variables only, in binder order;
  to branch on a computed value, pass it to a helper (see `answer.tag` in
  src/lsp/checker/answer.bend).
- No mutual recursion, and a def must be defined above its use. A loop that
  branches on a computed value either folds the branch into a non-recursive
  helper that returns the next state (json/lex.bend), or hands the helper a
  continuation closure `rest` (Base's App.loop).
- The termination check reads a self-call's arguments left to right: each is
  passed unchanged until one shrinks, and the ones after it are free. So
  `f(k, p)` passes, `f(1n+k, p)` does not, and `ack(a, ack(1n+a, b))` passes.
  Put the argument that shrinks first where you can: `send_all(replies, h)`.
- A rose tree over `List<T>` passes as one def over the list that takes the
  child apart in the same pattern (`case Con{Rose{v, kids}, t}`). A def for
  the node and another for the list is mutual recursion.
- A big `Nat` literal is fine: `100000n` checks, compiles and runs on both
  lanes (bend 2.0.25; the compiler emits `U32.to_nat` for one past `256n`).
  What overflows is the checker comparing a closed `U32.to_nat(100000)` in a
  law or proof: it expands the call in unary. Where a law must name a big
  Nat, write the literal (see `limit` in src/lint/plan.bend).
- `Bool.pick`, `Bool.and`, `Bool.or`, `&&` and `||` are defs, so every
  argument is evaluated before the call. Never put a different recursive call
  in each branch (that is exponential; `bolt`'s `pick` rule catches it), and
  do not hide a search's recursion in one branch either: it runs whatever the
  condition says, so the search never exits early (native, 100 searches over
  100k cells: 0.10 s for a hit at the head, 0.11 s at the end). Bind the one
  recursive call with `+rest = ..` and pick between values built from it. For
  a search, carry the test as a Bool into the next call and match on it
  first (`has.go(t, k, U32.is_eq(h, k))`, then `match hit` before the next
  step): the self-call stays a tail call and compiles to a `for(;;)` loop.
  Do not wrap the recursive step in a thunk (`Lazy.or_else(U32.is_eq(h, k),
  _u => has(t, k))`): it exits early, but it allocates a closure and leaves
  the loop on every miss (bend 2.0.34, 500 misses over 100k cells: JS 2.40 s
  against 0.28 s carried, native `--gpu off` 1.18 s against 0.76 s; bend's
  self-hosted compiler, PR #1207, gained 5.8 to 6.7% per site). `bolt`'s
  `thunk` rule (U015, opt-in) reports that shape, a lone thunk (a dispatch
  of two or more lambdas is left alone). The early exits of
  `src/lazy/lazy.bend` (`Lazy.stop`, `Lazy.or_else`, `Lazy.and_then`: the
  last argument is a `Unit -> T` thunk, applied only on the branch that needs
  it) stay right for expensive work that does not recurse. The same goes for
  any expensive expression in a branch: a scan of the whole token list inside
  a per-token pick runs for every token (bind's notes were 20 s that way,
  20 ms as one pass). `bolt`'s `strict` rule (pedantic) catches the Bool.and/or shape.
- A destructure or a `match` needs a variable, never a call:
  `Out{a, b} = f(x)` is "a match cannot scrutinize a computed value", and
  binding the call first is "a match cannot scrutinize a local binder". Take
  it apart in a helper that receives it as a parameter.
- `+x` on a pattern variable that a later row refines can fail with "an
  annotated term (cannot infer)": alias it, `+r = {rest : Tree.Node}`, and
  use `r`. A record literal in a `+` let may need the same: `{R{..} : R}`,
  or `+r : R = R{..}`.
- A let may carry its type anywhere (`x : T = v`), and in a do-block it must.
  A typed do-bind may be reusable: `+n : U32 <- m`.
- `Kind` is a keyword: no type of that name.
- `bend x.bend` runs main after checking. To check only, `bend <file.bend> --check-only` (or `bend x.bend -o t.js`).
- A foreign effect `def a.b(..) -> IO(T)` with `import "./x.c"` and
  `import "./x.js"` bodies registers itself on both lanes by its def name:
  `io_eff(CID(a.b), a_b_run)` in C and `io_eff(CID(a.b), a_b)` in JS
  (bend 2.0.28; `bend guide effects`, src/lsp/checker/exec.*).
- A server's stdin and stdout may be sockets (node spawns children that way),
  and no path opens a socket: wrap descriptors 0 and 1 (src/lsp/transport/fd.c),
  never `File.open("/dev/stdin")`. Test a server spawned from node
  (src/lsp/tests/spawn.js), not only through pipes.
- A *compiled* Bend binary passes its whole command line to `IO.args()`,
  flags included (2.0.16; 2.0.5 did not, which is where "a Bend binary takes
  no arguments" came from). The runtime keeps only the options between
  `+RTS` and `-RTS` (a trailing `-RTS` may be left off) and those in the
  environment's `BENDRTS`, the command line winning (2.0.38): `bolt +RTS
  --gpu off -RTS lsp` reaches the program as `lsp` (`bolt lsp` with no
  `--gpu` is that same launch), while `bolt lsp --gpu off` reaches it as
  `lsp --gpu off`. `--RTS` ends option reading and hands the rest to the
  program; `--` reaches the program and does not end it; an unknown option
  in the bracket is an error. `--help` reaches the program (2.0.29):
  bolt reads it as `help` (src/args.bend's `line`). `IO.args()` starts with
  the program as invoked, as C's argv does (2.0.32): `./bin/bolt.bin a b`
  gives `[./bin/bolt.bin, a, b]`, and src/args.bend's `args_of` drops the
  head. The *interpreted* lane gives `[f.bend, a, b]` for `bend f.bend a b`,
  but bend's own CLI rejects a flag it does not know unless it follows `--`.
- A proof prints `ALL PROOFS CHECK` only if no def it loads, imports
  included, is `@unsafe` or reaches user foreign code (2.0.32): every def of
  every imported module counts, named by a law or not. So no PROOF.bend
  imports a module holding a foreign effect: an effect is passed in as a
  service record (`Files`, `Transport`, the checker's `Checker`), and the
  foreign implementation is imported only by the entry (main.bend,
  src/lsp/run.bend). `bend main.bend --check-only` prints SOME PROOFS FAIL,
  as any entry that reaches foreign effects does.
- A pair `A & B` is not `Data`: a list of pairs is `List<&1, A & B>`, or
  `List<&2, +Sigma<A, _ => B>>` when the pairs must be reusable.
- Interpreted (`bend <file>`, which is how `ez test` runs a test), a program
  overflows its stack on long strings (~65KB) and on this tree's larger
  proofs. The ez this flake pins reads no `# lanes:` header, so such a test
  needs a flake check that builds it as a binary (checks.lsp builds
  `src/lsp/tests/checker.bend`); anything long-running ships as the native
  binary.
- `File.read_bytes(f, n)` and `File.read` fill n bytes or reach the end of the
  file (bend 2.0.40); they do not answer with what has arrived. On a pipe or
  a socket, asking for more than the peer has sent waits for ever: bolt's
  language server never answered an editor from the 2.0.40 pin (v1.28.0) to
  the fix. Ask for what the protocol says is coming (`Frame.next` in
  src/lsp/frame.bend: a header line with `File.read_line`, then the body's
  exact count).
- The GPU is on by default in a native binary: the CPU lane is `+RTS --gpu
  off -RTS`. `bolt lsp` with no `--gpu` in a bracket or in `BENDRTS` starts
  again as `+RTS --gpu off -RTS lsp` before the runtime chooses a device;
  `--gpu on` or `--gpu 4GB` is left as written. The VS Code extension and
  src/lsp/tests/spawn.js launch plain `bolt lsp`; tests/bare.bend and the
  nix wrapper pass `+RTS --gpu off -RTS`.
- Link native binaries with `bend-cc` only. The wrapped nix clang links nix's
  glibc and nvrtc then fails to load `libnvrtc-builtins`.
