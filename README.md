# bolt

A linter, checker and language server for [Bend 2](https://github.com/bendlang/bend),
written in Bend, with a VS Code extension.

- `bolt check` lints: comments on every def, unused names, the binder-vs-def trap,
  leftover holes, whitespace, double recursion under `Bool.pick`, and laws
  that reach every def (IO included). A `bolt.bend` at the project root says
  which rules, and how hard (off, warn, error), oxlint-style by group.
- `bolt format` formats the files (`--check`: list the ones it would
  change, and exit 1 if any).
- `bolt lsp` is the language server: the checker's errors on open and save,
  bolt's findings as you type, hover, go-to-definition, symbols, completion,
  references, rename and semantic tokens.
- [editors/vscode](editors/vscode/) is the VS Code extension: highlighting,
  plus everything above through `bolt lsp`.

## Install

bolt needs Bend 2.0.38 or later (its runtime options go between `+RTS` and
`-RTS`); it is built and checked on the Bend [flake.nix](flake.nix) pins.
Any install of it will do: the one
`curl -fsSL https://bend-lang.com/install.sh | sh` installs, one from nix, or
one built from source. You do not need ez or nix. Building bolt needs clang
14+ as well, since bolt is one native binary. `bolt lsp` runs
the `bend` on your PATH, so that `bend` is the one to keep at the tested
version.

With an installed `bend` and nothing else, build bolt from the Bend hub,
where every release is published. Put this in `t.bend`:

<!-- x-release-please-start-version -->
```bend
import bolt@1.93.0.0/main.bend as Bolt

def main() -> IO(Unit):
  Bolt.main()
```
<!-- x-release-please-end -->

and build it:

<!-- x-release-please-start-version -->
```
bend t.bend -o bolt                      # fetches bolt and its libraries from the hub
./bolt --version                         # bolt 1.93.0
```
<!-- x-release-please-end -->

There is no install step: `bend` fetches the package on the first build.

<!-- x-release-please-start-version -->
To pin it by content instead, import `0x<hash>/main.bend`, with the hash
<https://hub.bend-lang.com/name/bolt@1.93.0.0> answers with.
<!-- x-release-please-end -->

Or from a clone, at the head of `main`:

```
git clone https://github.com/Emerging-Patterns/bolt
cd bolt
bend main.bend -o bin/bolt.bin           # the whole build
bin/bolt.bin check                       # lints every .bend under the current directory
```

bolt imports three small libraries by hub hash (shake, ezjson and snap, see
`ez.toml`). On its first build `bend` downloads them from the Bend hub into
`~/.bend/lib`, checks their hashes, and then builds bolt. If you have no
network access to the hub, clone the pinned tags instead and point `BEND_LIB`
at them. `tests/bare.bend` does exactly that in CI.
Copy the `bin/bolt.bin` file anywhere on your PATH and name it `bolt`.

With [ez](https://github.com/Emerging-Patterns/ez), to run bolt or install it:

```
ezx Emerging-Patterns/bolt
# or
ez tool install Emerging-Patterns/bolt
bolt check
```

Or with nix, nothing else is needed: the flake takes bend 2 from its own
flake (`github:bendlang/bend`: the release archive, patched for nix) and
builds bolt from it.

```
nix profile install github:Emerging-Patterns/bolt   # bolt, with bend on its PATH
nix run github:Emerging-Patterns/bolt -- check      # or just run it, here
```

The VS Code extension, from the same checkout:

```
cd editors/vscode && npm install && npx --yes @vscode/vsce package
code --install-extension bolt-1.93.0.vsix   # x-release-please-version or: Extensions > ... > Install from VSIX
```

Over Remote-SSH, install it from the remote window, so it lands on the
machine where `bend` and `bolt` are. The extension finds `bolt` on the PATH --
`~/.nix-profile/bin`, `~/.local/bin`, `~/.bend/bin` and `~/.bun/bin` included,
since an extension host often has none of the shell's PATH -- and failing that
the `bin/bolt.bin` of a checkout it is run from; `bend.server.path` overrides
both (editors/vscode/README.md). After rebuilding bolt, run
`Bend: Restart Language Server`.

## Use

```
bolt check             every .bend file under the current directory
bolt check a.bend      the files given
bolt check --json      the findings as one line of JSON, for a program to read
bolt format            format every .bend file under the current directory
bolt format --check    list the files that would change; exit 1 if any
bolt lsp               the language server, over stdio, on the cores
bolt --version         the release, and the short commit when the build has one
bolt help              usage (`bolt` alone prints it to stderr and exits 2)
```

Each finding is one line, `path:line:col: level: CODE: message`, then
`clean` or the counts; the exit code is 1 when anything was an error.
`--json` prints the same findings, in the same order and with the same exit
code, as one JSON object:

```json
{"errors":1,"warnings":0,"findings":[{"path":"a.bend","line":9,"column":4,"length":4,"level":"error","code":"C006","rule":"escape","message":"…"}]}
```

Lines and columns count from 1, and a `length` of 0 means to the end of the
line. A later release may add keys, so skip the ones you do not know. To
count findings by rule:

```
bolt check --json | jq '.findings | group_by(.rule) | map({(.[0].rule): length}) | add'
```

Bend's own checker runs in the editor, through `bolt lsp`; at a shell, run
`bend file.bend --check-only`.

### In a project that does not use ez

bolt reads `.bend` files and nothing else. It does not need your project to
have an `ez.toml`, a flake or a `LAWS.bend`, and it does not change how you
build. A project built with a Makefile, a shell script or bare `bend` can use
it as it is:

```
cd your-project
bolt check             # every .bend under here; exit 1 on an error
bolt check src/main.bend  # or just the files you name
```

To run it from a Makefile:

```make
lint:
	bolt check
format:
	bolt format
```

A project with no `bolt.bend` gets the default levels, which make only the
`correctness` rules errors. To start with no errors at all, put a
`bolt.bend` at the root that sets every group to `"warn"` (see below), then
make each group an error once it is clean. The `laws` rules only report
anything once a project has a `LAWS.bend`. For an editor, point the VS Code
extension (or any LSP client, such as zed-bend) at `bolt lsp`.

A project sets its rules in a `bolt.bend` at its root, plain Bend a def a
setting; the nearest one above a file wins:

```
# every rule an error
def correctness() -> String:
  "error"
def style() -> String:
  "error"
# but width is advice here
def space() -> String:
  "warn"
```

A def whose body is a number sets a rule's limit: `def reach_max() -> U32:`
then `30` lets a one-character name be read 30 lines below its binder, not
the default 20 (`arity_max`, `length_max` and `depth_max` set the size
rules' limits the same way).

The groups are `correctness` (`hole`, `pick`, `arms`; error by default),
`suspicious` (`unused`), `perf` (`strings`), `style` (`doc`, `space`,
`wrap`, `reach`, `arity`, `length`, `depth`) and `laws`, the rest warn by default, and `pedantic` (`tail`,
`strict`, `index`), off by default. The laws rules, `coverage` and `closed`,
are opt-in: a project that keeps laws turns each on by name. Every rule, and the config in full, is in
[src/README.md](src/README.md).

## Develop

The [Bend 2 development skill](.agents/skills/bend2-development/SKILL.md)
walks coding agents through proof search, compiler errors and verification.

The gate is [ez](https://github.com/Emerging-Patterns/ez), a separate binary
from a separate repo:

```
ez prove                 every PROOF.bend: the proof gate
ez test                  every */tests/*.bend on both lanes
ez build bin/bolt.bin    the binary people run
```

`ez prove` passes when every `PROOF.bend` prints `ALL PROOFS CHECK`. `ez test`
runs each stay-list
host/integration test on the JS lane and the native lane against the `#|`
trailer the file ends in, caps each `bend` at `EZ_CAP` gigabytes, and caches
a lane on the content of everything it reads, so a second run over an
unchanged tree is seconds. There is no shell script in this repo. If Bend
can state a claim as a quantified law, it goes in a file under `laws/` and
its proof under `proofs/`, which `LAWS.bend` and `PROOF.bend` import; a law
with no binder is a `closed` finding. `tests/*.bend` / `#|` exist only for
claims Bend cannot prove.

ez is a convenience, not a requirement: it buys the ledger above, the cache and
the caps. bolt itself has no dependency on it, and `tests/bare.bend` proves that
on every run by building bolt with bare `bend` from the git-pinned shake
and ezjson revs.
