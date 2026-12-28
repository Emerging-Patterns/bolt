# bolt

The linter, written in Bend over the `syntax/` tree and binder, and the one
binary (`main.bend`) that is also `bolt format` and `bolt lsp` ([lsp/](lsp/)).
It enforces what the checker does not: comments, unused names, the
binder-vs-def trap, leftover holes, whitespace, recursion that is strict
where it should stop early or quadratic where it should be linear, unary
`Nat` blowups, silent wrong answers (`\033`, unreachable arms),
foreign defs missing a lane, and laws that reach every def (IO included). Install:
`bend main.bend -o bin/bolt.bin` at the repo root (README.md there).

    bolt check          every .bend file under the current directory
    bolt check a.bend   the files given
    bolt check --json   the findings as one line of JSON
    bolt format         format the files (--check: list the ones it would)
    bolt lsp            the language server
    bolt help           usage (bolt alone prints it to stderr, exit 2)

Each finding is one line, `path:line:col: level: CODE: message`, with line
and column 1-based so a terminal can jump to it; then `clean` or the counts.
`CODE` is the rule's stable id (`S003` is `wrap`). In an editor the same
finding is source `bolt(style:wrap)` and code `S003`. `bolt check --json`
prints the same findings as one JSON object (`lint/report.bend`,
`laws/OutputJsonListsFindings.bend`), with the same exit code.
A path that cannot be read, a missing file or a directory named on the
command line, is a `read` finding (`Cannot read this file.`), always an
error, whatever `bolt.bend` says; so is a directory the walk is not allowed
to list. The exit code is 1 when anything was an error. `nix profile install
github:Emerging-Patterns/bolt` is what puts it on the PATH as `bolt`.

## bolt.bend

What bolt enforces, and how hard, is the project's to say, in a `bolt.bend`
at its root. Each file is graded by the nearest `bolt.bend` above it (its
directory, then each parent up to `/`), so a monorepo can set one at the top
and a project can override below. A relative path is resolved against the
working directory first, so the same file is graded the same way whether bolt
runs from the project root, a subdirectory or elsewhere. The file is plain Bend that `bend` can check: a
def a setting, its body one string, `"off"`, `"warn"` or `"error"`.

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

A def whose body is a number sets a limit, the most a rule lets by:

```
# a one-character name may be read 30 lines below its binder here
def reach_max() -> U32:
  30
```

A rule with a limit names it `<slug>_max`: `reach_max` (default 20),
`arity_max` (8), `length_max` (40) and `depth_max` (6).
The limit a file is linted at is the one in the bolt.bend that grades it,
the nearest above it, so a nested project can set its own; the editor uses
the same one. Unset, the rule's default holds. A number bolt cannot read as
a U32 is 0, so a typo shows as findings. A setting may be written on one line
(`def space() -> String: "warn"`). One that returns neither a string nor a
number (`def space() -> String: warn`, the quotes forgotten) is a typo too: the
level is error, the limit 0. A limit under a name no rule has
(`def reach_mx()`) sets nothing, so `setting` (C011) reports it.

A group sets every rule in it; a rule set by name wins over its group; an
unset group has its default. The groups:

| group         | rules                                                                  | default |
|---------------|------------------------------------------------------------------------|---------|
| `correctness` | `hole` `pick` `arms` `escape` `underflow` `setting`                    | error   |
| `suspicious`  | `unused` `idle` `spare` `program` `eager` `concat` `fromrev` `prefix` `empty` (`thunk`: opt-in) | warn |
| `perf`        | `strings`                                                              | warn    |
| `style`       | `doc` `space` `wrap` `reach` `arity` `length` `depth` `noqa` `blank` `negate` `numeral` `glyph` `rebind` `unpack` `longhand` `synonym` (`transcong`: opt-in) | warn |
| `laws`        | (`coverage`, `closed`: opt-in)                                         | warn    |
| `pedantic`    | `foreign` `strict` `fuel` `index` `rewalk` `tail`                      | off     |

The stable codes, assigned once (do not renumber):

| code | rule | code | rule | code | rule |
|------|------|------|------|------|------|
| C001 | retired | U001 | `unused` | S001 | `doc` |
| C002 | `hole` | U002 | `strict` | S002 | `space` |
| C003 | `pick` | U003 | `eager` | S003 | `wrap` |
| C004 | retired | U004 | `concat` | S004 | retired |
| C005 | `arms` | U005 | retired | S005 | `noqa` |
| C006 | `escape` | U006 | `fuel` | S006 | `transcong` |
| C007 | retired | U007 | `index` | L001 | `coverage` |
| C008 | `strings` | U008 | retired | L002 | `closed` |
| C009 | retired | U009 | retired | L003 | retired |
| C010 | `foreign` | U010 | retired | L004 | retired |
| C011 | `setting` | U011 | `rewalk` | L005 | retired |
| C012 | `underflow` | U012 | retired | P001 | `tail` |
| | | U013 | retired | S007 | `blank` |
| | | U014 | retired | | |
| | | U015 | `thunk` | S008 | `reach` |
| | | U016 | `fromrev` | S009 | `arity` |
| | | U017 | `prefix` | S010 | `length` |
| | | U018 | `empty` | S011 | `depth` |
| | | U019 | `idle` | | |
| | | U020 | `spare` | S012 | `negate` |
| | | U021 | `program` | S013 | `numeral` |
| | | | | S014 | `glyph` |
| | | | | S015 | `rebind` |
| | | | | S016 | `unpack` |
| | | | | S017 | `longhand` |
| | | | | S018 | `synonym` |

Letters: `C` correctness, `U` suspicious, `S` style, `L` laws, `P` pedantic,
for the group a rule had when its code was assigned. A code names the rule,
not its group, so a rule that moves keeps it: `strings` (C008) is `perf`,
what is slow but never wrong; `foreign` (C010), `strict` (U002), `fuel`
(U006), `index` (U007) and `rewalk` (U011) are `pedantic`, where too few of
their findings were defects, or their fix was slower, to report by default.

`pedantic` is advice that is noisy on idiomatic code: off until a project
asks for it. L004 was `quantify`, the opt-in strict mode of `closed`;
`closed` is strict itself now, and L004 is never reused. U014 was `argv`,
a check on `IO.args()` readers, retired before its first release: every
reader already drops the program, and it could not tell one that does from
one that does not. U014 is never reused either; `program` (U021) asks for evidence, a
head that is parsed or compared as an argument. L005 was `trace`, which
held a SPEC.md table (now docs/SPEC.md) and the laws' ID tags to each other; a guarantee is
named by its law file now, and L005 is never reused. U008 `table`, U009
`hoist`, U010 `ring`, U012 `unit` and U013 `scan` were retired when an audit
of public Bend found none or few of their findings real (`index` still
leaves a get on a fixed table alone, src/rules/table.bend). L003 `unsafe`
was retired since bend 2.0.32 itself fails a proof that reaches an
`@unsafe` or foreign def. C007 `twice`, a list pattern opening with the same
literal twice in a def that calls itself (`case 10 <> 10 <> ..`), was
retired when the hang it guarded against was gone: bend 2.0.28 still hangs
on it, bend 2.0.38, the oldest bolt runs on, and 2.0.40 check it at once and
run it right on both lanes. S004 `param`, a two-character minimum on
parameter names, was retired when the names written under it were measured:
the rule was met by writing the letter twice (see "Style" below), and
`reach` (S008) took its place. C004 `put`, a call of Base's internal helper
`Map.put`, which overwrote another key's entry, was retired when Base
dropped the def: bend 2.0.41 reports the call itself, as an unknown name.
Bend 2.0.38 to 2.0.40 still have it and still take the call, but no public
repo made one outside a copy of Base. C009 `chars`, a `match` with more than
eight character-literal arms, was retired when the build memory it saved was
gone: on bend 2.0.41 bolt builds in 1.10 GB and 40 s with its lexer's
eighteen arms or without them, and lints as fast. None of these codes is
reused. A bolt.bend that
still sets one of them gets a `setting` finding (C011); delete the def.

`thunk` and `transcong` are opt-in: they are in their groups, but no group
setting reaches them; only `def thunk()` or `def transcong()` turns each on.
So are `coverage` and `closed`: what every def must be named by a law, and
whether a law with no binder is allowed, are a project's policy, not a
defect, so a project that keeps laws turns them on by name (`def
coverage() -> String: "warn"`). An unknown level word grades as an error, so a typo shows. A `bolt.bend` is
read, never linted. A setting whose name is no rule's slug, no group and no
limit's sets nothing, so `setting` (C011) reports it. Without one, the defaults apply. This repo's
[bolt.bend](../bolt.bend) sets every group to error and turns the opt-in
laws rules on: the gate must see `clean`.

## Suppressing a finding

A comment on a finding's own line that names its code silences it, as in
ruff:

```
def run(args: List<String>) -> IO(Unit):  # noqa: L001 IO entry point
```

The comment is `#`, any spaces, `noqa:`, then one or more codes split by
commas (spaces around them allowed), then any text. Codes are the stable
ids above, case-sensitive, and a comment may name several
(`# noqa: U002, U003`). Only a real comment counts, as the lexer reads it:
`noqa` inside a string literal is text. The filter runs once every rule has
run, the project rules (`coverage`, `spare`) included, and a
silenced finding is neither printed nor counted, so it changes neither the
summary nor the exit code. No rule reads the comments: what each rule finds
is the same with or without them. The editor applies the same filter.

A noqa comment that silences nothing is itself a finding, `noqa` (S005): a
bare `# noqa`, which names no code, and each code that silences nothing on
its line, an unknown code included. A project rule's code is judged only
when bolt lints the whole tree; over files named on the line, and in the
editor, those rules see only part of the laws, so their silence proves
nothing. `noqa` runs last, and no comment silences it (`# noqa: S005` is
itself reported). Like any rule, `def noqa() -> String: "off"` in a
bolt.bend turns it off.

## Rules

Each rule is a module under `rules/<group>/` with `check(src) -> List<Finding>`,
listed in `rules.bend`: the directory a rule sits in is the group it belongs
to. Adding a rule is adding a file, a line in `rules.bend`, and a row in
`codes.bend` (the stable code). A project rule has
`check(ds) -> List<Finding>` instead and sees many files at once, as
digests (`rules.bend`'s `project`).

The project rules run per package (laws/PackagesScoped.bend). Over the
whole tree, a package root is `.` and every other directory the walk reads
that holds a `main.bend`, and a file belongs to the nearest root at or above
it. `coverage` runs on one package's files at a time. Over files named on the line, `.` is the only package. So a repo with
nested packages, each with its own laws, lints in one run from the top, and
a law covers only defs of its own package. `spare` reads the imports of
every file of the run at once: an import may cross packages.

Rules read a file's role from the imports, never from where it sits. A law
file is a `LAWS.bend` or a file one reaches through relative imports; a
proof file is a `PROOF.bend` or a file only a `PROOF.bend` reaches. A file a
package's `main.bend` reaches, or one no `LAWS.bend` or `PROOF.bend`
reaches, is code, even when a law imports it to state laws about it. So a
`LAWS.bend` of nothing but `import ./laws/<Name>.bend` lines makes those
files law files, and a proof may state lemma laws of its own.

A library has no `main.bend`, so there the imports cannot tell its source
from its laws. In a run with none, a file a `LAWS.bend` reaches that states no
`law` is code too, and every rule reads it. That is judged file by file: a
file that only imports law files is code, and the law files it imports are
still law files. Over 89 such public repos, 494 files of source were read as
law files before this.

The walk is over the whole tree under the working directory, even over files
named on the line: bolt reads every `.bend` file there for its imports
(lexed, never parsed), and each named file the walk does not find (one
outside the working directory), each file once, and lints only the files
named. A path is matched to its file however it is spelled (`a.bend`,
`./a.bend`, or absolute under the working directory). So a file named beside
a `LAWS.bend` that imports it is still code when a `main.bend` the run does
not name imports it, and a file under `laws/` named without its `LAWS.bend`
is still a law file. The editor reads the same graph as `bolt <path>` when a
document is opened or saved, from the directory it runs in, and keeps those
roles for the edits in between (laws/LspKeepsRoleMarks.bend), so a change
that adds or drops an import changes a file's role at the next save.

A rule is handed a [`Src`](src.bend), not the text: the path, the text, and
the file's tokens, tree, binder and outline, each read once for the whole
set. A tree parse of a 156 KB file costs 1.5 s here, so twenty rules that
each parsed the text made the linter twenty times slower than it is now.
A project rule is handed one [`Digest`](rules/digest.bend) a file instead:
its phases use the whole list several times, and a `+` reuse copies what it
is given, so handing them the parsed `Src` duplicated every tree (100 files
cost 362 s, growing faster than the count; 28 s now). The digest carries
only what those rules ask: the paths, the top-level defs and types, what the
laws name, the imports, the laws, and what the file's imports are to it
(rules/links.bend: the ones it never names, and whether it loads).
What the rules share, `rules/calls.bend` (the recursion rules),
`rules/tokens.bend`, `rules/imports.bend` and `rules/digest.bend`, sits
beside the groups. The cost rules built on `rules/calls.bend` (`pick`,
`strict`, `eager`, `tail`, `concat`, `index`, `rewalk`, `thunk`) skip what never runs: a law file, a proof file, and a def
that is a proof wherever it is, one that returns a proof (`-> {a == b : T}`)
or one written with no type at all (`def f(x, y):`, no `:` among its
parameters and no `->`), which is how Bend fills the law named `f`. A def's
signature is its whole header, through the `:` that ends it: one wrapped
outside a bracket (`def lemma(xs: A)` then `-> {a == b : T}:`, or the `->`
ending the first line and the type on the next) is read the same as one
written on a line, so a wrapped proof is a proof to these rules and to
`coverage`, and a wrapped return type is never read as the body's first
statement.

- `doc` — every top-level def, type and law has a comment block right above
  it: column-0 `#` lines with no blank line before the item, or before a run
  of column-0 `@` lines (`@unsafe`) right above it. A block of bare `#` lines
  counts. Helpers (dotted names like `show.go`) ride on their
  parent's, `main` needs none, a proof file fills laws that a law file
  documents, and a test (under `tests/`) is documented by its header and its
  check names.
- `unused` — a name bound by a let, a do-bind, a lambda or as a parameter is
  never used. A typed step `Unit <- m` or `Result<..> <- m` (a type led by a
  capitalized or dotted name, then `<-`, with no `:` before it) binds
  nothing: bend reads it as the type m runs at. An array
  write `a[i] <- v` reads a (and every name in it) and keeps a's name, so it
  binds nothing either, and nor do writes chained in one term,
  `(a[i] <- v)[j] <- w`. A named rewrite `%h@e : P` reads e as the proof it
  is, never as the `@e:` of a dependent arrow. A let whose value is on the
  lines under it (its own line ends in `=` or `<-`) reads them with the
  names outside the let, so `st =` then `step(st)` uses the old st; under a
  let that ends in `=>` they are the lambda's body and use its parameters.
  Exempt: pattern binders
  (naming every field of `Tok{k, t, l, c}` reads better than `_`), names
  starting with `_` (renaming an unread `done : Unit <- m` to `_done` only
  trades this finding for `longhand`'s: write the bare step `m`), erased
  parameters (`-x`),
  a law's `for` names, every parameter of a def written with no type
  (`def f(x, y):`), which fills the law named f (the law says how many there
  are, so one the proof does not need cannot be dropped), and every parameter
  of a foreign def, one whose body's first statement is `import` (its C and
  JS read them), wherever its header's `->` and return type fall. A name read in a dependent arrow's
  types (`@+x: U32 -> S`) is a use.
- `idle` — a parameter a def only hands back to itself: in a def that calls
  itself, a parameter the body reads, every reading of it in the
  parameter's own argument of a self-call. One finding, on the parameter's
  name.

  ```bend
  def loop(+left: Nat, +count: Nat, +rows: Rows) -> IO(Unit):
    match left:
      case 0n:
        IO.write(done())
      case 1n+rest:
        do IO<Unit>:
          IO.write(frame(rows))
          loop(rest, Nat.add(count, 1n), step(rows))
  ```

  `count` goes round the recursion and reaches nothing: no result depends
  on it. `bend` accepts it, since passing a value on is a use, and so does
  `unused`. Delete the parameter with its argument at each call, or read it
  where it was meant to count: an accumulator a base arm forgot to return
  (`case Nil{}: 0` under `sum(t, (acc + h : U32))`), a bound never compared
  and a counter nobody prints all have this shape. A reading is a name
  leaf spelled as the parameter, or as it then a dot. A self-call is the
  def's name and then a `(` group, its arguments the group's kids split at
  their commas, and the own argument the one at the parameter's place
  among the def's parameters. A reading is in it at any depth
  (`Nat.add(count, 1n)`, a lambda's body), unless a self-call nested there
  takes it in another place: `go(t, go(u, acc, 0))` reads acc. Any other
  reading is a use and the parameter is left alone: a `match` on it, an
  argument of another call or in another place (two parameters a def swaps
  each step), a base arm that returns it, a pattern or a let that binds the
  name again (the spelling is read, never the scope). Left alone as well: a
  parameter with no type, an erased one (`-x`) or a template (`~f`), one
  whose name is not lowercase or starts with `_`, one the signature names
  again (a later type depends on it), a def that does not call itself, a
  def that is a proof, and a law file or a proof file. Measured over 82
  public repos: 78 findings in 8 of them, every one a parameter no result
  depends on. 6 are in ordinary code, in 5 repos (a frame counter, a width
  and a height a renderer carries and never applies, a length only the
  caller needed); 16 are loops a compiler's own tests write on purpose; and
  56 are in one benchmark's files of seeded bugs (a base arm that answers
  a constant, a step that drops its bound), 56 of its 2,660. Twelve trees
  that prove their defs have none.
- `program` — the program's own name read as its first argument. `IO.args()`
  starts with the program as invoked (`./tool 5` gives `[./tool, 5]`), so a
  reader that takes the head for the first argument parses the program's
  path, falls back to its default and ignores what was typed. Nothing fails.

  ```bend
  def size(xs: List<String>, d: U32) -> U32:
    match xs:
      case Nil{}:
        d
      case h <> _rest:
        Maybe.default(&2, U32, U32.read(h), d)
  ```

  Reported where a def binds `v : T <- IO.args()` and hands v whole to a call
  as its first argument, and the def called, of the same file, opens with a
  `match` on that parameter alone and in an arm takes the head for data:
  `U32.read(h)`, `Nat.read(h)`, or a `String.eq` with a string literal. One
  finding for each such def, on the head's name. Drop the program first, or
  match `_program <> h <> ..`. Left alone: a head read in any other way (a
  program that prints its own name, a path opened), a def that calls itself (a
  search for a flag passes the name by), and a reader in another file. A law
  file, a proof file and a def that is a proof are exempt. Measured over 425
  public repos: 40 findings in 11 of them; every one of more than 30 read by
  hand takes the program's path for an argument.
- `spare` (project) — an import the file never names, of a file imported
  for its names alone. In a file that is neither a law file nor a proof
  file, `import ./ops.bend as O` when no dotted name of the file outside
  its import lines starts with `O.`. One finding, on the import's line. The
  file says it depends on a module it does not use, `bend` checks that
  module for nothing, and a published package carries it: delete the line.

  An import in Bend also does something: `bend` checks the imported file
  with its importer, and links a foreign def only when the entry reaches
  its file. So some imports are made for that and name nothing: a module
  that imports the file holding its proofs, a check that imports the entry
  to keep the native effects registered. Deleting one of those would
  silence the finding and drop a check nobody then notices, so the rule
  reads the target and reports only when all of these hold:

  - the import is of a file by a relative path, under an alias of its own
    (`import Base`, and a hub package such as `shake@0.6.0.0/main.bend`,
    are left alone: nothing is known of what a package holds);
  - the file names the alias of another import of its own. A file that
    names none of its imports loads them, it does not use them: an entry
    that lists what a package publishes, a harness, a file of 59 imports
    that exists to type-check a library;
  - the imported file was read in the run;
  - neither it nor any file it reaches by relative imports loads: states a
    law, holds a def that is a proof (`-> {..}`, or no type), or holds a
    foreign def (one whose body opens with `import`).

  A name in a comment or a string is no naming, and nor is an import
  line's own path (`import ./Wal.bend as Wal` does not name `Wal`). Any
  dotted name that starts with the alias and a dot counts, wherever it
  stands: a call, a type, a constructor in a pattern, `def O.lemma(..)`.
  It needs every file, so it runs in `bolt` over a tree and never in the
  editor; over files named on the line it sees only those, and reports an
  import only when its target is among them. Measured over 82 public
  repos: 35 findings in 7 of them. With each reported line deleted, `bend`
  says of the file what it said before (in one, which fails either way, a
  different one of its errors comes first); most of those files already
  fail on bend 2.0.40 for other reasons, so the same was done on 19 more
  findings in trees that check, with the same result, and `bend` refuses a
  name of an imported file written without its alias. A reading by text
  alone, without the target, found 1,610 unnamed aliases there, most of
  them the imports of law and proof files and of harnesses.
- `hole` — a TODO hole left in code, the one bend counts in "1 TODO found." /
  "N TODOs found." (under `SOME PROOFS FAIL`, exit 1):
  `?` and then `TODO`, with spaces, newlines or comments allowed between
  (`?TODO`, `? TODO`). `?todo` and `?TODO_later` are other names, a type
  error to bend, and are not reported. A law file is exempt: its laws are open
  claims by convention, filled by a proof file.
- `space` — trailing whitespace, a tab, or a line over 120 wide. Width counts
  a string literal as two characters: a long fixture or message does not make
  a line hard to read, code does. A comment counts at its full width. `#|`
  trailers are data and exempt from the width only: trailing whitespace on a
  `#|` line is still reported. A tab is reported anywhere, inside a string
  literal too.
- `wrap` — a def header's shape. A one-line header over 120 wide must break,
  counted the same way as `space` (a string literal is two characters), except
  that a comment counts nothing. The header is the text through its `:`; a
  comment after it is not part of it, so `def u(aa: U32) -> U32: # note` is a
  one-line header. A header breaks when a line break of its own is in it; one
  inside a string literal belongs to the string. A one-line header
  that fits stays one line however many parameters it has. A header that
  breaks puts `(` at the end of the first line and one parameter on each
  following line, then `)` and the return type on a line of their own after
  the last parameter. Several parameters on a line, a parameter left on the
  `(` line, a parameter split across lines, a `)` on the last parameter's
  line (`bb: U32) -> U32:`), a `)` with no `->` right after it on its line
  (the return type on a line of its own; a def that fills a law has no
  return type, so `):` ends it), or a parameter list across lines with no
  parameter in it (`def none(` then `) -> U32:`: join it onto one line), is
  a finding.
- `reach` — a one-character name read more than 20 lines below the line
  that binds it (or more than `def reach_max() -> U32` in the bolt.bend
  says): a parameter, a let, do-bind or lambda name, or a pattern
  name, one finding on the binder. Within a few lines the binder is in sight
  and a letter is enough; forty lines down the reader has only the letter.
  A name is one character when, its `_` aside, it is one letter or digit
  however many times it is written: `n`, `nn`, `n_` and `ttt` are one
  character each, `xs`, `n2` and `c0` are two. The fix is a name that says
  what the value is, or a def short enough that the binder stays in sight.
  Left alone: a single uppercase letter (a type parameter, `A`, `T`), a bare
  parameter or one typed `Quant` (a quantity), a law's `for` names, and
  every name of a def that is a proof (`def f(x):`, or one that returns
  `-> {..}`), whose names are the law's. A proof file is exempt. The 20 is
  measured: in public Bend 2 code a one-character name is read a median of
  1 line below its binder and 99 in 100 within 19 (parameters; lets within
  12, patterns within 9), so the rule reports about 1 in 200 of them (312
  findings in 82 repos, 31 of them with any). A machine cannot tell a
  letter that is a convention from one that is a shrug: of 30 findings
  read by hand, about 6 in 10 were names a word plainly helps (`k`, `c`
  and `m` of an interpreter's state, the `b` and `t` among eight Bool
  flags) and the rest were letters a reader knows (`x` and `y` of a
  position, the `a` to `h` of a hash round, a proof's variables in a def
  that returns no `{..}`). It is on with `style` all the same: a house
  style asks that a name carried this far be a word, and where the letter
  is the word, a `# noqa: S008` says so.
- `arity`, `length`, `depth` — a def that holds more than a reader can, one
  finding on the def's name, each against its limit:
  `arity`, a def's parameters, type parameters aside (`-A: Type`, `~A:
  Data`), over 8; `length`, its lines from the `def` line to the line of its
  last token, over 40, a table aside (below); `depth`, how deep its
  statements nest, over 6. The
  statements right under a def are level 1, and one that opens a block
  (`match x:`, `case A:`) puts those under it one level down, so 7 is a
  third `match` inside two. A line an expression wraps onto is no level,
  and a block inside brackets is not read. A bolt.bend sets another limit
  with `def arity_max() -> U32`, `def length_max()` or `def depth_max()`.
  The fixes are structural: parameters that travel together become one value
  of a type, and a step of a long def or the inner match of a deep one
  becomes a helper. A let in place of a match with one arm also saves two
  levels, and `unpack` reports a stack of such matches. A law file, a proof
  file and a def that is a proof are left alone. `length` does not measure a
  table: a def whose body is one `match` with nothing under it but `case`
  arms, each holding at most one statement, which opens no block (an
  opcode dispatch, a glyph for each character), or whose body is one `[..]`
  list of data and nothing else: numbers, strings, chars, capitalized and
  dotted names and `[..]` and `{..}` groups of them, with no plain name (so
  no variable and no call), no operator and no `(..)` (a generated list of
  records, such as the HTML Standard's named character references). A
  table has no step to
  move into a helper; the one way to shorten it is to cut it in two at some
  line, which helps no reader. The limits sit where public
  Bend 2 code stops (99 in 100 defs have 9 parameters or fewer, 19 lines or
  fewer, 6 levels or fewer); over 82 public repos `arity` reports 646 defs
  in 34 of them, `length` 94 in 28 (22 more were tables) and `depth` 285 in
  26, of about 77,000.
- `noqa` — a noqa comment that silences nothing (see "Suppressing a
  finding"): a bare `# noqa`, or a code it names that no finding of its file
  on its line has, an unknown code included, one finding per code, at the
  comment. It reads the other rules' graded findings, so it runs after them
  and after the filter, and nothing silences it. A project rule's code is
  judged only over the whole tree.
- `pick` — a def calls itself in a branch of a `Bool.pick`. Bool.pick is a
  function: both branches run whatever the condition. In both branches, two
  recursive calls a step is 2^n work (a per-token scan took 20 s this way and
  20 ms as one pass); in one branch, the call runs even when the condition
  says stop, so a search never exits early. A branch that is a lambda
  (`Bool.pick(Unit -> T, hit, _u => x, _u => go(rest))(Unit{})`) is left
  alone: the pick hands back a value and only the one applied runs (bend
  2.0.41, native: 200,000 such searches of a list whose head is the answer
  finish at once). Bind the call once above the pick
  (`+more = go(rest)`) and pick between `x <> more` and `more`, or hand a
  helper that matches on the Bool. A self-call is the def's name followed by
  `(..)`, so a parameter named like the def is not one. A pick nested in a
  branch of one already reported is not reported again. A search that binds
  its recursion above the pick (`+more = go(rest)`, then
  `Bool.pick(T, hit, x, more)`) is reported too, at the let: the walk runs
  even when the head is the answer (ez's `text.at`: native 8.81 s, 4.15 s
  once it stopped). That is a let `x = name(..)` or `+x = name(..)` of the
  self-call alone, where the first statement after it in the same chain that
  reads x is a `Bool.pick(..)` alone whose condition and then branch do not
  read x and whose else branch does. A filter reads x in both branches and
  is not reported; nor is a do-bind (`x <- ..`), a let and a pick in
  different case arms, or a self-call that holds a `Bool.pick` on the pick's
  own condition (it makes the call cheap on purpose). When the else branch
  is x alone, carry the test as a Bool into the next call
  (`go(rest, k, test(h))`) and `match hit` first, as `strict` says; else
  match on the condition in a helper that takes it as a parameter. A `Lazy`
  thunk (`Lazy.stop(T, hit, x, _u => go(rest))`) stops early but leaves the
  loop on every step, and measured slower. Law files, proof files and defs
  that are proofs (they return a proof, or have no type) are exempt.
- `strict` (pedantic) — a self-call inside `Bool.and`/`Bool.or`, or either side of
  `&&`/`||`, matched by exactly those texts (a qualified `Base.Bool.or` is not
  seen). They are functions too: both sides always run, so there is no
  short-circuit (a game's overlap test went 31 -> 55 fps once the call moved
  out). Match on the first Bool in a helper. A self-call in a
  lambda body (`_u => go(rest)`, a `Unit -> T` thunk) is not counted: the thunk
  does not run eagerly, unless its own body holds `&&`/`||`.
- `eager` — a branch of a `Bool.pick` holds a call to another def of the
  same file that loops (it calls itself, or reaches a def that does).
  Bool.pick is a def too, so the branch runs whatever the condition says (a
  game's overlap test in a branch went 31 -> 55 fps once it moved out; one
  `gaps(..)` in a branch here cost 88 s of a 100 s run). `pick` sees only the
  self-call and `strict` only Bool.and/or, so the call to a neighbour is this
  rule's. Branch with `match` on the condition, in a helper that takes it as a
  parameter. (Bound above the pick, the call is out of this rule's sight and
  still runs every time.)
  For a search that recurses, carry the test as a Bool into the next call
  (`go(rest, k, test(h))`) and match on it first, so the step stays a loop;
  a `Unit -> T` thunk around the recursive call leaves the loop on every step
  (`thunk`). `src/lazy/lazy.bend`, which matches on the Bool and applies a
  thunk in one branch, stays right for work that does not recurse. A call
  into Base is not counted: a def of the file is the cheap proxy for work the
  file itself wrote. Nor is a call in a lambda's body (from `=>` to the next comma of
  its group), which the pick does not run; an argument after that comma
  counts again.
- `concat` — a self-call whose argument grows a carried parameter by
  appending (`acc ++ x`, `List.append(&2, T, acc, ..)`) in that parameter's
  own position: each step copies the accumulator, so the walk is quadratic.
  Prepend with `<>` and reverse once. A parameter appended into another slot
  is not counted. The append may sit inside parentheses (`(acc ++ x)`), or
  be bound by a let first (`+q = acc ++ x`, then `go(t, q)`): a lone name
  reads the nearest `q = ..` / `+q = ..` before the call in its block or an
  enclosing one, so a later let of the name shadows it and a let in another
  case arm is not seen. Typed and destructuring lets, do-binds and pattern
  binders are not followed. The same append passed through a continuation
  is reported too: an argument of a call of a function-typed parameter
  (`rest(file, List.append(&2, U32, acc, b <> t))`, where `rest` is
  `fl => a => slurp(f, fl, a)`) that appends onto any parameter of the def,
  read the same way. A `+` parameter the body reads more than once is left
  alone (`path ++ "/" ++ name` builds a value used elsewhere, not an
  accumulator). Prepend each chunk and reverse once at the end (ez's slurp,
  native: 14.75 s -> 0.36 s at 16 MB).
- `index` (pedantic) — `List.get`/`String.get` at a computed index inside a def that
  calls itself: the list is walked again each step. Walk the cells instead
  (one sort phase went 39 s -> 0.9 s). A get anywhere in the def is
  reported, one in a base arm that runs once included. A literal index of
  any size is exempt, and so is a `List.get` on a fixed table (a literal, a
  sized array, or `List.replicate` / `Array.new` / `List.range` with a
  constant count: src/rules/table.bend); a `String.get` always stays here. A get that is the def's own self-call (the
  step of a def named `List.get` or `String.get`, as Base's are) is exempt.
- `rewalk` (pedantic) — one straight piece of a def calls the same walk twice on the
  same argument, and one result is used only for a single value (one index,
  one field, or a let read only that way) while the other result is kept
  whole. Take the value from that other result. A let of a name the
  argument uses between the two calls makes them different walks, and so
  does a different case arm.
- `thunk` (opt-in) — a lambda whose body is exactly a self-call and whose
  parameter the call does not read, passed as the one lambda of a call: a
  `Unit -> T` thunk such as `Lazy.or_else(hit, _u => go(rest, k))`. The
  closure is allocated on every step and the call in it is not a tail call of
  the def, so the search leaves the loop each time round (bend 2.0.34, 500
  misses over 100k cells: JS 2.40 s against 0.28 s, native 1.18 s against
  0.76 s; bend 2.0.41, 300 over 10k: 0.109 s against 0.042 s and 0.037 s
  against 0.006 s). Carry the test as a Bool into the next call, `go(rest, k,
  test(h))`, and match on it first: the step is then a tail call and compiles
  to a loop. `Lazy.*` stays right for guarding work that does not recurse.
  A dispatch, a call given two or more lambdas (`Lazy.either(T, c, _u =>
  go(a), _v => go(b))`), is left alone: one carried Bool does not replace it.
  Exactly: in the kids of a `(` group whose arguments (split at their commas)
  hold exactly one with a `=>` leaf of its own (not inside a bracket), a name
  leaf (the parameter), `=>`, the def's name and its `(` group, with the kids
  ending there or going on with a comma, and no name leaf in the group
  spelling the parameter or the parameter then a dot. A body that does more
  than the call (`_u => Some{go(t)}`), a continuation that reads its
  parameter (`a => go(f, a)`), or a lambda that is no call's argument
  (`x = _u => go(t)`) is left alone; `_ => loop(n)` is not, since the rule
  reads the shape and not the type.
- `fromrev` — `String.from_list(List.reverse(..))`: among the significant
  tokens, `String.from_list`, `(`, `List.reverse` and `(` right after one
  another, one finding on the first. A buffer of chars consed on the front
  and then reversed and read into a String walks the buffer twice and builds
  a list only to throw it away; `String.from_list` is not a tail call either,
  so a long buffer runs the JS lane out of stack. Fold the buffer onto a
  String with `SCon` in one pass (`src/rchars.bend`, bolt's own):

  ```bend
  def text.go(buf: List<&2, Char>, acc: String) -> String:
    match buf:
      case Nil{}:
        acc
      case Con{h, t}:
        text.go(t, SCon{h, acc})
  ```

  Called as `text.go(buf, SNil{})` (bend 2.0.34, a 100k-char buffer 200
  times: native 0.35 s against 0.17 s; JS at 20k chars 4.6 s against 3.1 s,
  and at 50k the two-pass form overflows; bend 2.0.41, 5k chars 6,000 times:
  native 0.47 s against 0.37 s, JS 0.58 s against 0.30 s). Anything between the four tokens,
  another `(` included, is not the shape, and neither is `List.reverse.go`.
  A law file or a proof file is exempt.
- `prefix` — `String.eq(String.take(s, 4n), "ERR ")`, either argument order:
  among the significant tokens, a dotted `String.eq`, `(`, `String.take`,
  `(`, the argument `s` (every token up to the first comma outside the
  brackets it opens, so a call such as `String.drop(m, 4n)` is one
  argument), a Nat literal `k`, `)`, `,`, a string literal and `)` (or
  `String.eq`, `(`, the literal, `,`, then the take and `)`), one finding on
  `String.eq`, and only when `k` is the literal's length (an escape, `\n`
  or `\u{1B}`, counts as one char), written as decimal digits and `n`. The
  take copies `k` chars into a new String only to compare them;
  `String.starts_with(s, "ERR ")` (Base) walks `s` in place and gives the
  same answer for every `s`, `False` when `s` is shorter (bend 2.0.28, 1M
  calls: native 1.14 s against 1.00 s, JS 1.68 s against 1.40 s; bend
  2.0.41, whose JS compares strings with `===`, 5M calls: native 0.138 s
  against 0.030 s, JS 0.47 s against 0.35 s). A take of
  another length is a different bug and is left alone, and so is a
  qualified or aliased name and a non-literal on the other side. A law file
  or a proof file is exempt.
- `empty` — `Nat.is_eq(List.length(.., x), 0n)` or
  `Nat.is_eq(String.length(x), 0n)` as an argument (right after a `(`, `[`,
  `{` or `,`), x a plain name read again after it in the same group: among
  the significant tokens, a dotted `Nat.is_eq`, `(`, then a dotted
  `List.length`, `(`, tokens up to its matching `)` whose last two are `,`
  and x, or a dotted `String.length`, `(`, x and `)`; then `,`, `0n` and
  `)`; then x as a plain name before the bracket that closes the group.
  One finding on `Nat.is_eq`. Base's lengths count every cell (and are not
  tail calls); `List.is_empty(.., x)` and `String.is_empty(x)` take the same
  arguments, look at one cell and give the same Bool. Only a kept x is
  reported, because only then does the fix pay on both lanes: the native
  lane frees a list the program never walked more slowly than it walks one,
  so where the test is x's last use the walk is the cheaper way to free it
  (bend 2.0.38, a 0-1000 char String: kept 1.57x faster native and 1.31x
  JS; dropped 0.27x native, 1.65x JS; bend 2.0.41, 480 chars or none, kept:
  0.285 s against 0.001 s native, 0.35 s against 0.04 s JS). A test whose group reads no x after
  it, one that reads x only before it, and one outside any group (`v =
  Nat.is_eq(..)`) are left alone. A law file or a proof file is exempt, and
  so is a `law` and a def that is a proof (`def f(x):`, or one that returns
  `-> {..}`) in any file: from its keyword to the next `def`, `type` or
  `import`.
- `blank` — `String.eq(x, "")` or `String.eq("", x)`, x a plain name:
  among the significant tokens, a dotted `String.eq`, `(`, x, `,`, the
  string literal `""` and `)` (or the two arguments the other way round),
  right after one another. One finding on `String.eq`. The test asks
  whether x is empty; `String.is_empty(x)` (Base) says so and gives the
  same Bool for every x. Its case is the plainer word, not speed (bend
  2.0.40, 2M tests: the same on the native lane, and 0.136 s against
  0.094 s on JS when the test is x's only use; no case slower, nor on
  2.0.41). Only a
  plain name is read: where the other argument is a call
  (`String.eq(lines(""), "")`), the `""` is as often the value a test
  expects, beside rows that expect `"a"`, as a question of emptiness. A
  literal of anything else (`String.eq(x, " ")`) and a qualified or
  aliased `eq` are left alone too. A law file or a proof file is exempt,
  and so is a `law` and a def that is a proof (`def f(x):`, or one that
  returns `-> {..}`) in any file: a law states the test as it means it.
- `negate` — a `U32` or `Nat` comparison negated: among the significant
  tokens, a dotted `Bool.not`, `(`, a dotted `U32.is_eq`, `is_ne`, `is_lt`,
  `is_le`, `is_gt` or `is_ge` (or the same six of `Nat`), `(`, any tokens
  up to the `)` that closes that bracket, and `)` right after it. One
  finding on `Bool.not`. Base has all six for both types, and each one
  negated is another of the six with the same Bool for every pair of
  arguments (laws/NegateReportsNegatedComparisons.bend proves it of each):
  `Bool.not(U32.is_eq(a, b))` is `U32.is_ne(a, b)`,
  `Bool.not(Nat.is_lt(a, b))` is `Nat.is_ge(a, b)`. The message names the
  word. Left alone: a `Bool.not` whose argument goes on past the
  comparison (`Bool.not(U32.is_eq(a, b) && c)`); `F32`, where
  `Bool.not(F32.is_lt(a, b))` is not `F32.is_ge(a, b)` when either side is
  NaN; `Char` and `Cmp`, which have no `is_ne` to suggest; a qualified or
  aliased name; and the shape inside a string or a comment. A law file or
  a proof file is exempt, and so is a `law` and a def that is a proof in
  any file: a law states the test as it means it. Measured over 82 public
  repos: 65 findings in 14 of them, 53 of them `U32.is_ne`; of 30 read by
  hand, every one is the exact rewrite.
- `numeral` — a `Nat` written as a conversion of a `U32` literal: among the
  significant tokens, a dotted `U32.to_nat`, `(`, a number in decimal
  digits alone and `)`, right after one another. One finding on
  `U32.to_nat`. `U32.to_nat(1024)` is the `Nat` literal `1024n`, the same
  value wherever a term may stand, for every number a `U32` literal holds
  (a `Nat` literal runs to `4294967295n` too; built and run on both lanes
  at `16777215`, `16777217` and `4294967295`, the same numbers come out).
  The literal says the number once; and where a law's statement reaches
  the def, the checker keeps a literal as it is and has to run the
  conversion (bend 2.0.40, one comparison of two such numbers: 0.43 s and
  164 MB as literals, 0.88 s and 225 MB as conversions). Left alone: a
  conversion of anything but digits (`U32.to_nat(n)`, `U32.to_nat(5n)`), a
  qualified or aliased name, and the shape in a string or a comment. A law
  file or a proof file is exempt, and so is a `law` and a def that is a
  proof in any file: a proof holds the shape its lemma was stated in,
  `U32.to_nat(0)` where the lemma says `U32.to_nat(x)`. Measured over 82
  public repos: 388 findings in 19 of them; of 30 read by hand, every one
  is the exact rewrite.
- `glyph` — a `Char` written as its number where a literal says it: among the
  significant tokens, `Chr`, `{`, a number in decimal digits alone and `}`,
  right after one another, the number a printable ASCII char (32 to 126), a
  tab, a newline or a carriage return. One finding on `Chr`. `Chr{10}` is
  `'\n'` and `Chr{65}` is `'A'`, in a term and in a pattern
  (`case Chr{10}:` is `case '\n':`); all 98 were checked equal both ways on
  bend 2.0.41. The number makes the reader look the char up. Left alone: any
  other number (`Chr{0}`, `Chr{27}`, `Chr{233}`), a `Chr` of anything but
  digits (`Chr{n}`), a qualified name, and the shape in a string or a
  comment. Exempt as `numeral` is: a law file, a proof file, a `law` and a
  def that is a proof. Measured over 167 public repos: 1,145 findings in 26
  of them; of 30 read by hand, every one is the exact rewrite.
- `rebind` — a do block that ends by binding a step's result and giving it
  straight back: `x : T <- m` (or `+x : T <- m`), then `return x`,
  `IO.pure(T, x)` (`Result.pure`'s and `Maybe.pure`'s too), `Some{x}` or
  `Done{x}`, as the last two statements of a `do IO`, `do Result` or
  `do Maybe`. One finding, on x. The two lines say `m`: end the block with it.
  Where m is the def's own call, the call is then the last thing the def does
  (bend 2.0.41 on JS, an IO loop of 1,000,000 steps: 1.65 s and 690 MB with
  the name, 0.15 s and 63 MB without). Left alone: any other monad (its bind
  may do more than pass the value on), a let, a step with no type or a
  pattern, a step wrapped over lines outside its brackets, and a do block
  inside brackets. A law file or a proof file is exempt. Measured over 419
  public repos: 186 findings in 24 of them; of 30 read by hand, every one is
  the exact rewrite.
- `unpack` — a stack of matches with one arm: a `match x:` whose only arm
  takes x apart, by a constructor (`case P{..}:`) or as a tuple
  (`case (a, b):`), and opens with another match like it, wherever the lines
  break. One finding for the whole stack, on its outermost `match`.

  ```bend
  def total(t: Tally) -> U32:
    match t:
      case Tally{votes, spare}:
        match votes:
          case Votes{yes, no}:
            (yes + no + spare : U32)
  ```

  A match asks its reader to look for the other cases, and here there are
  none. Write lets, `Tally{votes, spare} = t` and `Votes{yes, no} = votes`
  under it: each saves a line and two levels. They are the same term, since
  bend reads a destructuring let as a match with one arm (bend 2.0.41 emits
  the same JS and C for both). Whose arm a `case` is its column says, as it
  does to bend, so `case A{x}: 1 case B{y}: 2` on one line is two arms. Left
  alone: a match with one arm by itself, which more repos write than the let;
  a match with two arms or more, with none (on a type with no values) or on
  several values; an arm that only names the value (`case n:`) or opens with
  anything else; a name in brackets of its own (`match (x):`), which nobody
  writes; and what stands inside brackets. A law file, a proof file and a def
  that is a proof are exempt. Measured over 539 public repos, leaving out
  their tests, generated files, proofs and copies of a file: 1,391 findings in
  105 of them; of 30 read by hand, every one only takes values apart. Public
  code takes one value after another apart in three ways, and the stack is the
  least used (one `match a b:` with one case is in the most repos); Bend's own
  demos hold some 490 destructuring lets and 4 matches with one arm.
- `longhand` — a line of a do block that spells out what the block does by
  itself. Under any `do M<..>:` with two statements or more, it reports two
  kinds of line, on the line's first token. A step that binds nothing:
  `Unit <- m`, `_ : Unit <- m`, or `_x : Unit <- m` for any name that starts
  with `_`, anywhere but last. The block runs m and hands nothing on: write
  `m`. A pure that ends the block: `M.pure(T, v)` as the last line under
  `do M<T>:`, the header's own types before v. Write `return v`. Each is the
  same term as the short line, in every monad (bend 2.0.41 compiles both to
  the same JS, and `{==}` proves them equal), and the short line has no
  binder and no type for the reader to check against the header. This is a
  choice of house style, not a defect: Bend's own demos still write
  `Unit <- m` more often than the bare step (71 times against 6), and its
  guide shows both ends of a block. Left alone: a step whose name does not
  start with `_` (`unused` reports one that nobody reads) or whose type is
  not Unit, a step whose `_x` comes again further down in its block (a line
  there may read it), the last line of a block that `rebind` reports, a pure
  at other types than the header's, a block of one statement, and a do block
  inside brackets. A law file or a proof file is exempt. Measured over 539
  public repos, leaving out their tests, generated files, proofs and copies
  of a file: 6,434 findings in 102 of them; of 30 read by hand, every one is
  the exact rewrite.
- `synonym` — a call of a `String` def that Base has a shorter name for:
  `String.split(x, '\n')` is `String.lines(x)`, and `String.join(xs, "")` is
  `String.concat(xs)`. The newline may be written `Chr{10}` too, and the empty
  text `SNil{}`; the first argument may be anything. One finding, on the call's
  name. `String.lines` is defined as that split, so it keeps a last empty line
  and a `"\r"`, as the split does. `String.concat` gives the join's text for
  every list, but bend does not see the two as one term: a proof that computes
  through the join on unknown strings may stop checking, and so may a type
  inside a body that holds the call, which tokens cannot tell from other code.
  None was found in public code, where 7 of the 96 law and proof files that
  reach such a call could be checked. The case for both is the plainer word,
  not speed. Left alone: any other last argument, a name for the newline too; a
  file that imports a module as `String` or does not import Base; the shape in
  a string or a comment; a def's header, through the `:` that ends it, where a
  call stands in a type; what `underflow` leaves alone in any def,
  `{a == b : T}`, a `%` rewrite and the arguments of `Equal.*` and
  `Empty.absurd`; and replacements in one another.
  `String.join(String.split(x, c), r)` is x with every c replaced by r, and
  where x opens with such a replacement too the calls read as steps that are
  alike. A replacement alone is reported: `String.join(String.lines(s), " ")`
  reads well. `glyph` reports the `Chr{10}` in some of these calls as well, and
  the shorter name settles both. Exempt as `numeral` is: a law file, a proof
  file, a `law` and a def that is a proof. Measured over 539 public repos,
  leaving out their tests, generated files, proofs and copies of a file: 312
  findings in 53 of them. Of 110 read by hand the rewrite is exact at every
  one; at four, what is split is not the lines of a text but parts the program
  had joined itself.
- `escape` — `\0` then a digit in a literal (`"\033"`). Bend has no octal
  escape: that is NUL followed by the digits. Write `\u{1B}`.
- `underflow` — a U32 difference floored at 0, or tested against 0, after it
  has wrapped. A U32 is never below 0: where a is below b, `(a - b : U32)`
  wraps, and `(3 - 5 : U32)` is 4294967294. So `U32.max((a - b : U32), 0)` is
  only the difference again, and `(a - b < 0 : U32)` is False for every a and
  b. A difference is `a - b` or `U32.sub(a, b)`, in any brackets, a and b one
  operand each and not both numbers. The floor is `U32.max` of a difference d
  and 0, in either order; the tests are `U32.is_lt(d, 0)`, `U32.is_ge(d, 0)`,
  `U32.is_gt(0, d)` and `U32.is_le(0, d)`, by name or by sign, a sign only in
  brackets that say `: U32`. One finding, on the word or the sign, with the
  line that was meant. Floor first: `(U32.max(a, b) - b : U32)`, which reads b
  twice, so where b is no number bind it with `+` on a line above (a `+` on a
  parameter would change the type of the def); when only a is a number,
  `(a - U32.min(b, a) : U32)`. Or test the two: `U32.is_lt(a, b)`. Deleting the
  floor silences the finding and keeps the wrong number. Left alone: a test the
  other way round (`(a - b > 0 : U32)` can fail), any other limit, a floor on a
  value that is no difference, `a - b - c`, an operand in brackets that say no
  type (`((x + 1) - b : U32)`), a test beside an `&&`, a `Nat`, whose
  difference stops at 0, and a 0 or a difference behind a name. Exempt: a law
  file, a proof file, a `law`, a def that is a proof, and in any def
  `{a == b : T}`, a `%` rewrite and the arguments of `Equal.*` and
  `Empty.absurd`. Measured over 539 public repos, leaving out their tests,
  generated files, proofs and copies of a file: 6 findings in 3 of them, all
  read by hand, each a check that comes too late.
- `strings` (perf) — a `match` over string-literal arms totalling more than 64
  characters: the time and memory of a check and of a build grow with the
  characters (bend 2.0.40, a native build: 45 chars cost 0.9 s and 0.20 GB,
  100 cost 1.3 s and 0.28 GB, 480 cost 7.8 s and 1.1 GB, 1,000 cost 13.7 s
  and 1.8 GB; the same strings compared with `String.eq` cost 0.6 to 0.7 s
  and 0.13 GB at every size; bend 2.0.41: 12.6 s and 1.6 GB at 1,000 against
  1.2 s and 0.15 GB). Map the string to a sum type once. Only the
  first match column is read, and a literal with no closing quote is not
  counted.
- `arms` — a case arm that an arm above it in the same match already
  matches, so it never runs. The checker takes it silently and the match
  answers with the arm above: put the narrow arms first, or delete the one
  that cannot run. Two checks, one finding an arm. The Nat check: a later
  `Nat` arm that an earlier `kn+p` already matches (`Succ{p}` and `Succ{_}`
  count as `1n+p`), in a single-scrutinee match. The cover check, in a
  match of any number of scrutinees: an arm whose pattern an earlier one
  covers, reading both part for part, where a binder of the earlier (a
  plain name or `_`, a `+` before it dropped) stands for a whole item of
  the later (a binder, a literal, a constructor with its `{..}`, a group,
  `kn+p`) and, when no `<>` follows the binder, for every `<> item` after
  it too. So it reports any arm under a lone binder (`case other:` then
  `case Con{h, t}:`), the same literal or constructor twice (`case 139:`
  in a table of opcodes, `case True{}:`), one shape under other names
  (`case Some{x}:` then `case Some{y}:`; two six-item `a <> .. <> Nil{}`
  patterns, each meant for its own mode), and `case h <> t:` above a
  longer list pattern. The message names the line of the arm above. An
  inline body (`case 139: 1`) is not part of the pattern. What it cannot
  read is not judged: a string literal is never the same as another, so
  `case "ab":` twice is not reported (what a string says changes no
  finding), a pattern holding any other operator (`"GET " ++ rest`) or an
  angle bracket covers nothing, `[a, b]` and `a <> b <> Nil{}` are
  different shapes, and a redundant `(x)` is not a binder. It never asks
  whether the arms above together cover an arm, only whether one of them
  does.
- `foreign` (pedantic) — a foreign def with a `.c` body and no `.js` body, or the
  reverse: the missing lane cannot run it. A foreign def is one whose body
  is only imports, wherever its header's `->` and return type fall. A file headed `# lanes: native`
  needs no `.js`: that exact line must be one of the comment lines before the
  file's first non-comment line.
- `setting` — a setting in a bolt.bend whose name is no rule's slug, no
  group and no limit's (`def wrp() -> String: "off"`, `def reach_mx() ->
  U32: 30`, or a retired name such as `quantify` or `shadow`): grading only looks names up, so it sets nothing, and the
  typo fails open. It is reported once for each bolt.bend that grades a
  file of the run, at that bolt.bend's path and the setting's `def` line,
  after the per-file findings and before `coverage`'s.
  It is graded by that bolt.bend like any rule (`def setting() -> String:
  "off"` there turns it off). A bolt.bend is read, not linted, so a noqa
  comment in one silences nothing. bolt runs it; the editor does not.
- `fuel` (pedantic) — a `Nat` literal (digits, then `n`), or `U32.to_nat` of a U32
  literal (`U32.to_nat(100000)`), passed in a call, `name(..)`, to a fuel
  parameter of a def of the same file. A fuel parameter is known by its name
  alone, the one before its colon: `fuel`, `gas`, `steps` or `budget`, or
  any name starting with `fuel`. Input past it is cut short with no error:
  derive the fuel from the input. In a law it is worse: a lemma proved over
  every fuel, used at a big fixed one against a goal written another way,
  overflows the checker's stack (bend 2.0.33/2.0.34). A literal of any size
  counts, `3n` included. Only an argument that is the literal alone, or
  `U32.to_nat(` it `)`, counts, so a let-bound literal and `(7n)` are not
  seen. A def's own calls are exempt, and so is a def that returns an
  effect: a header with `->` then the name `IO` (`-> IO(Unit):`), however
  the header is wrapped over lines. Its fuel bounds reads,
  frames or retries the outside world sets (a drain of 256 datagrams a
  tick, a read of 100000 chunks), not the size of an input it was given.
- `tail` (pedantic) — a self-call that is not a tail call, in a def whose
  first live parameter is a `List` or a `String`. On a long one the JS lane
  overflows its stack (a 48 KB header crashed a server; ~4,900 entries and
  ~64K elements elsewhere). Carry an accumulator. The test is on that
  parameter's type alone, never on whether the self-call shrinks it.
  Everything inside a `Bool.pick(..)` is skipped, and an arm on one line
  (`case h <> t: go(t)`) is a tail call as it is on two.
- `closed` (opt-in) — a law in a law file with no `for`/`exs` binder. A closed law,
  an equality (`{lhs == rhs : T}`, including `IO(T)`) or not, holds for the
  one input it names: a unit test the checker runs, not a guarantee.
  Nothing exempts one: quantify it, or delete it.
- `coverage` (project, opt-in) — in a package that states laws (a LAWS.bend among its
  files), a def or a type that no law of the package reaches. It is `coverage`, not `law`,
  because `law` is a Bend keyword: `def law()` is no def, so a bolt.bend
  could never set it by name. IO is no exemption: a def that
  returns `IO(..)` is graded like any other (a law can state an IO equality
  or quantify over an IO value), and so is every pure def in a module that
  also does IO, or that says "IO" in a comment. What is out of scope is
  decided by the def's name, its signature and the file's path, never by
  the file's text.
  A law names a def when
  it is a quantified law in a law file and its binders or statement use the
  def, through the law file's import alias (`Nav.text_of` in a law file that
  imports `src/lsp/nav.bend` as `Nav` names its `text_of`) or in the law's own
  file. A closed law, a law's own name, and a law outside a law file (a proof
  file's lemmas included) name nothing. A law reaches a def it names, and every def
  a reached def calls: a use on that def's lines, in its file or behind an
  import alias of a file in the run, so a helper that a law exercises only
  through its caller is covered, and one no law reaches is not. A type is
  covered when such a law or a reached def names it or one of its
  constructors (`M.Sq{nn}` covers `type Shape` with `Sq{..}`); naming
  another def of its module does not cover it, and a type reaches nothing.
  Out of scope: helper defs (dotted names; they still carry the reach to
  what they call), defs that are proofs (one whose signature returns a
  proof, `-> {a == b : T}`, or one written with no type, which is how Bend
  fills the law of its name: the law states its property; such a def is not
  graded and carries no reach), tests, and the law files (their defs carry
  the reach); a dotted type is graded. `main` is a def: a law that names it covers it. A
  project without a LAWS.bend is not under law.

## Proposing a rule

A new rule, or a widening of one (judged on the hits it adds), is measured
against public Bend 2 code other than bolt's own tree, such as the repos
[awesome-bend](https://github.com/777genius/awesome-bend) lists. It ships
when it meets all of these:

1. **Seen.** The shape occurs at 5 or more sites across 2 or more
   independent repos. The issue's own example does not count.
2. **Precise.** A prototype matcher over that code, every hit (or 30 at
   random) read by hand, is 95% or more true positives, and each
   false-positive class has an exclusion bolt can test from tokens. A rule
   that needs types or data sizes bolt does not have fails here.
3. **Legal fix.** The suggested fix is mechanical, type-checks and keeps
   behavior on every true positive, and the message names it, not just the
   smell. Where bolt cannot tell from tokens that the fix is legal, the rule
   does not suggest it.
4. **Faster, only for a perf-shaped rule.** A rule is perf-shaped when
   its message says the code is slow or costly, in time or memory, at run
   or at build, whatever group it sits in (`concat`, `prefix` and `empty`
   are, though they are `suspicious`). For such a rule the fix, applied to
   a real hit on a realistic input, is clearly faster on at least one lane
   (JS or native), repeatably and beyond noise, and no measured hit is
   slower on either. No other rule is measured: one whose case is a wrong
   answer, a failure, or the same thing said more plainly stands on the
   other four, and is not turned down for being no faster.
5. **New.** Neither the Bend checker nor another rule already reports it.

A public commit that rewrites a real instance into the fix strengthens the
case, but its absence is not held against a rule: most Bend code is written
with agents, and a shape nobody's agent flags stays unfixed whether or not
it is a defect.

A guard is the one exception to **Seen**: a rule whose shape is rare but
whose miss is a silently wrong result that `bend` never reports (`arms`,
`escape`, `setting`) may ship on fewer sites, as long as it is **Precise**,
its fix is legal, and it is **New**.

6. **Honest fix.** The cheapest edit that silences the finding leaves the
   code better. A rule states a measure, and a writer in a hurry (most Bend
   is written by agents) meets the measure, not the intent: where the two
   can part, they will. So before a rule ships, write the least edit that
   passes it and ask whether that is the code the rule wanted; and after it
   ships, measure what was written under it against what is written
   without it. A rule that fails this is reworked or retired, not kept as
   advice (see `param` under "Style").

A rule is on by default only at near-zero false positives; anything less
certain starts opt-in or in `pedantic`. A `style` rule is held to the house
style instead (see "Style"): it may report what a careful writer would
sometimes keep, so long as its fix is honest. A shipped rule that projects often
`# noqa` is demoted or reworked.

## Style

The `style` rules are for the next reader of the code. Each one names
something that reader pays for and reports only what a machine can judge of
it; taste is left to review. Together they are a house style: a project
that sets `style` asks to read one way throughout, so a style rule is
judged by whether its fix is honest and its findings rare in code that
keeps the style, not by whether every finding is a defect. What they cover, and what they do not yet:

| a reader pays to | rules | honest fix |
|------------------|-------|------------|
| find where things are | `space` `wrap`, and `bolt format` | mechanical: one layout, a bounded width |
| learn what an item is for | `doc` | a comment; measured, they are real ones |
| carry a name in their head | `reach` | a name, or a shorter def |
| decode a roundabout spelling | `blank` `negate` `numeral` `glyph` `rebind` `unpack` `longhand` `synonym` (`transcong`: opt-in) | the plain word, the same value |
| trust a suppression | `noqa` | delete the stale comment |
| hold a whole def in their head | `arity` `length` `depth` | a type for what travels together; a helper |

**What was measured (2026-11), linted trees against public code.** Public
code is 82 repos that do not run bolt; linted trees are six that set
`style` to error.

- `doc`: 87% of public top-level defs and types have no comment; in the
  linted trees under 1% have none, the median comment is 8 to 12 words, and
  about 1% only restate the item's name. The rule is met in its spirit.
- `param`, retired: it asked for parameter names of 2 characters or more.
  In public code 30% of parameters are one letter and 0.2% a doubled
  letter; in the linted trees 0 to 2% were one letter and 22 to 33% a
  doubled one (`nn`, `ss`, `kk`), a quarter of bolt's own. The rule turned
  `n` into `nn` and bought no reader anything; where a project set it to
  warn it was left unanswered. Length was the wrong measure: a one-letter
  name is read a median of 1 line from its binder, where it needs no more.
  `reach` measures the distance, and counts a repeated letter once.

**Size.** Bend defs are short (public code: a median of 2 lines, 99 in 100
within 19), so `arity`, `length` and `depth` touch little ordinary code,
and what they report is not a matter of taste: a def of 17 parameters, of
320 lines, of 17 levels. A linted tree can still hold a long tail (in one,
5.5% of defs took more than 8 parameters; in another, 8% ran over 40
lines), and bolt's own had 22 such defs when the rules landed.

Not planned, because no machine judges them: whether a name is a good
word, and lists of names nobody may use.

## bolt format

`bolt format [file..]` formats the files `bolt` would lint: the ones named, or
every `.bend` file under the current directory (a bolt.bend is not among
them). It changes blank space and nothing else:

- a comma has a space after it, unless what comes right after it is a
  closing bracket or the line's end (`f(a,b)` becomes `f(a, b)`; `[a, b,]`
  stays), and a run of spaces or tabs between two tokens of a line is one
  space (laws/FmtSetsLineSpaces.bend). The spaces a line opens with are its
  indentation and stay, and so do the spaces before a comment, which may be
  lined up with the comments around it;
- a def header that breaks across lines, or is wider than 120 on one, is
  written in the shape `wrap` asks for: `(` ends the first line, each
  parameter has a line of its own, indented two, and `)` opens the last
  line with the return type after it. A return type that would make that
  line wider than 120 keeps the line breaks it was written with
  (laws/FmtMeasuresReturnType.bend). A header on one line that fits is
  left as it is, and a parameter list with nothing in it is closed where it
  opens. A comment on the `def` line (`def run(  # noqa: L001`) stays on
  it;
- no blank before a line's end: trailing spaces and tabs go, a comment's
  included;
- no two blank lines in a row, and none at the top of a file;
- one newline at the end of a file. An empty file stays empty, and a file
  that ends inside a string that never closes is left as it ends: the
  string holds the file's last line break.

Indentation under a header and where any other line breaks are left as
they are, and so is whether two tokens of a line have a space between them,
a comma and what follows it aside: `f(x)` and `f (x)` both stay, and so
does `1n+p`. A tab and a line over 120 wide that is no def header are still
yours to fix (a line can grow past 120 by the spaces its commas gain), and
so are a return type written on one line that is too wide for it, a
parameter that is, and a header `wrap` reports that has no parameter to put
on a line of its own. Indentation has no pass because it would have nothing to do: of 9,320
public Bend 2 files, 9,302 indent by two spaces, and 99.5% of the steps
inward are two wide; the rest are lines an expression wraps onto, where the
language has no one shape to ask for. A header is a `def` at column
0 through its first `:` outside every bracket, so one behind `@unsafe` on
its line is not read. Every token of code is kept as it is, in order
(laws/FmtChangesOnlyBlankSpace.bend), so a formatted file is the same
program.

It prints `formatted <path>` for each file it rewrites, or `clean`.
`bolt format --check` writes nothing: it prints `would format <path>` for each
file that would change and exits 1 when there is one, which is the form for
a gate. A path that cannot be read is `cannot read <path>` and exit 1
either way. A write that fails is `cannot write <path>` and exit 1, and the
other files are still written (laws/FmtNamesFailedWrites.bend). A file
formatting would change that is not UTF-8 is `skipped (not UTF-8) <path>`
and never written: bolt reads a byte that is no UTF-8 as U+FFFD, and writing
that back would change the file beyond its blank space
(laws/FmtPlansEdits.bend).

Over 83 public repos (10,158 files) it rewrote 2,114 files and skipped 28;
a second run changed nothing, and no file changed but in its blank space.
The spaces inside a line account for 745 of those files and 17,350 lines,
nine in ten of them a comma. Over sixteen of the repos `wrap`'s findings
fell from 8,920 to 215, of which 194 sit in the skipped files.

## One binary

The one binary is `bolt check`, `bolt format` and `bolt lsp` (the [language server](lsp/), over stdio, which also runs Bend's
checker, `bend`, on each open file; a file bend could not be run on is an
error there, never clean). `main.bend` parses the command
line with [shake](https://github.com/Emerging-Patterns/shake)
(`import shake@0.6.0.0/main.bend`, shake v0.6.0, its
interface only) and dispatches on
the selected command, ruff's way: `bolt` with no command prints the usage
to stderr and exits 2, `bolt check a.bend b.bend` lints those files, and
with no files `bolt check` lints every `.bend` file under the current directory (the walk in
`lint/plan.bend`, which never descends into a hidden directory or
`node_modules`). The lint is a pure planner, `lint/plan.bend`, over a
World of answers, `lint/world.bend`, and a thin interpreter, `lint.bend`,
that answers the planner's questions (a directory listed through
`walk/disk.bend`, a foreign effect in `dir.c` and `dir.js`; a file read
through `lsp/files/`) until it asks for nothing more, then prints the
plan's lines and exits with its status. `bolt help` prints usage. A run
that found errors exits 1. Bend's runtime takes its own flags out of the
line before the program sees it, so `bolt lsp` reaches `main` as `lsp`.
With no `--gpu` that launch is `--gpu off` (the cores); `--gpu on` or
`--gpu 4GB` asks for the device.

## In the editor

[lsp](lsp/) runs the per-file rules on each edit and publishes the
findings at the levels the nearest `bolt.bend` gives them: errors red,
warnings yellow, off ones not at all, less what the file's noqa comments
silence, then `noqa`'s own (never on a project rule's code). A finding's code is its stable id
(`S003`) and its source is `bolt(group:slug)` (`bolt(style:wrap)`). The project rules (`coverage`, `spare`) need every
file, so they run in bolt alone.

## In the gate

Proveable claims (including IO equalities) are laws in `LAWS.bend` /
`PROOF.bend`, not `#|` tests. `tests/bare.bend` is host/integration: it
ends by running bolt over the whole repo and must see `clean`. The binary
it lints with is the one it has just built from the tree under test, never
whatever `bolt` is on the PATH: a bolt from an older release answers
`clean` to every rule it does not implement yet, which reads exactly like
a repo with nothing wrong in it.
