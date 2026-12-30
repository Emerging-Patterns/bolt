# bolt

Linter, formatter, checker, and language server for [Bend 2](https://github.com/bendlang/bend), with a [VS Code extension](editors/vscode/).

See [src/README.md](src/README.md) for lint rules and configuration.

## Install

Requires Bend 2.0.38+ and `clang` 14+.

### Bend (without ez)

Build `bolt` from the Bend hub. Create `t.bend`:

<!-- x-release-please-start-version -->
```bend
import bolt@1.93.0.0/main.bend as Bolt

def main() -> IO(Unit):
  Bolt.main()
```
<!-- x-release-please-end -->

Build it (`bend` fetches `bolt` and its dependencies on first build):

<!-- x-release-please-start-version -->
```bash
bend t.bend -o bolt
./bolt --version                         # bolt 1.93.0
```
<!-- x-release-please-end -->

<!-- x-release-please-start-version -->
Or pin by content hash using <https://hub.bend-lang.com/name/bolt@1.93.0.0>.
<!-- x-release-please-end -->

Or build from a clone:

```bash
git clone https://github.com/Emerging-Patterns/bolt
cd bolt
bend main.bend -o bin/bolt.bin
```

Put `bin/bolt.bin` on your `PATH` as `bolt`.

### With ez

Easily install with [`ez`](https://github.com/Emerging-Patterns/ez):

```bash
ez tool install Emerging-Patterns/bolt
# or run directly:
ezx Emerging-Patterns/bolt check
```

### With Nix

Provides `bolt` with `bend` on `PATH`:

```bash
nix profile install github:Emerging-Patterns/bolt
# or run directly:
nix run github:Emerging-Patterns/bolt -- check
```

### VS Code extension

From a checkout of this repository:

```bash
cd editors/vscode && npm install && npx --yes @vscode/vsce package
code --install-extension bolt-1.93.0.vsix # x-release-please-version
```

## Usage

```bash
bolt check
bolt format
bolt lsp
```

Configure rule levels (`"off"`, `"warn"`, `"error"`) in a `bolt.bend` file at your project root:

```bend
def correctness() -> String:
  "error"

def style() -> String:
  "warn"
```

Run `bolt help` for all options.
