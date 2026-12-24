# src/role: what a file of the run is to the laws -- a law file, a proof
# file, or neither. A LAWS.bend is a law file and a PROOF.bend a proof file,
# by name, as Bend reads them. Any other file is on the laws' side when a
# LAWS.bend or a PROOF.bend reaches it by relative imports and the code does
# not: the code is every package's main.bend and every file the laws do not
# reach, and all they import. On the laws' side, a file a LAWS.bend reaches is
# a law file and any other a proof file, one only a PROOF.bend reaches, so a
# proof may state laws of its own. So `LAWS.bend` can be nothing but
# `import ./laws/x.bend as X` lines, the files it reaches are held to what a
# law file is held to, and the code they state laws about, which main.bend
# imports, is still code. A library has no main.bend, so there the imports
# cannot tell its source from its laws: in a run with none, a file a
# LAWS.bend reaches that states no `law` is code. Pure.
import Base
import ./paths.bend as Paths
import ./src.bend as Src
import ./lazy/lazy.bend as Lazy
import ./rules/imports.bend as Imports
import ./syntax/lex.bend as Lex
import ./syntax/outline.bend as Outline
import ./finding.bend as F
import ./syntax/bind.bend as Bind

# what a file is to the laws
type Role is Data:
  Plain{}
  Laws{}
  Proof{}

# a file's role by its name alone: a LAWS.bend, a PROOF.bend, or neither
def of_path(+path: String) -> Role:
  Bool.pick(Role, Paths.is_laws(path), Laws{}, Bool.pick(Role, Paths.is_proof(path), Proof{}, Plain{}))

# is it a law file?
def is_laws(r: Role) -> Bool:
  match r:
    case Laws{}:
      True{}
    case other:
      False{}

# is it a proof file?
def is_proof(r: Role) -> Bool:
  match r:
    case Proof{}:
      True{}
    case other:
      False{}

# is it a law file or a proof file?
def is_law_file(r: Role) -> Bool:
  match r:
    case Plain{}:
      False{}
    case other:
      True{}

# a rule that has nothing to say of a law or proof file: its findings on a
# file told its role, none on one of those
def skip(+r: Role, run: Unit -> List<&2, F.Finding>) -> List<&2, F.Finding>:
  Lazy.stop(List<&2, F.Finding>, is_law_file(r), [], run)

# reading a file
# --------------

# what a file on the laws' side is: a law file when a LAWS.bend reaches it,
# else a proof file
def reached(laws: Bool) -> Role:
  Bool.pick(Role, laws, Laws{}, Proof{})

# one file as the walk reads it: its normalized path, what it imports, its
# role by name, whether it is a package's entry (a main.bend), and whether it
# states a law
type Fact is Data:
  Fact{norm: String, deps: List<&2, String>, named: Role, entry: Bool, states: Bool}

# is an item a `law`?
def is_law(k: Outline.ItemKind) -> Bool:
  match k:
    case Outline.ILaw{}:
      True{}
    case other:
      False{}

# does a file state a law: is one of its items a `law`?
def states(items: List<&2, Outline.Item>) -> Bool:
  match items:
    case Nil{}:
      False{}
    case Con{Outline.Item{kind, _name, _line, _sig, _doc, _path}, rest}:
      Lazy.or_else(is_law(kind), _u => states(rest))

# a parsed file read down to its fact
def fact(s: Src.Src) -> Fact:
  Src.Src{+path, _text, _toks, _tree, _bound, +items} = s
  +n = Imports.norm(path)
  Fact{n, Imports.targets(items, n), of_path(path), String.eq(Paths.base(path), "main.bend"), states(items)}

# a file's fact read from its text alone: lexed and outlined for its imports,
# never parsed, so a file read only for its place in the graph costs little
def fact.text(+path: String, +text: String) -> Fact:
  +n = Imports.norm(path)
  +items = Outline.of_tokens(text, Lex.tokens(text))
  Fact{n, Imports.targets(items, n), of_path(path), String.eq(Paths.base(path), "main.bend"), states(items)}

# every file's fact, in order
def facts(ss: List<&2, Src.Src>) -> List<&2, Fact>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{s, rest}:
      fact(s) <> facts(rest)

# the walks
# ---------

# a file (normalized) and its role
type Mark is Data:
  Mark{norm: String, role: Role}

# the import graph of the files
def edges(fs: List<&2, Fact>) -> List<&2, Imports.Edge>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Fact{norm, deps, _named, _entry, _states}, rest}:
      Imports.Edge{norm, deps} <> edges(rest)

# the paths of the files
def paths(fs: List<&2, Fact>) -> List<&2, String>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Fact{norm, _deps, _named, _entry, _states}, rest}:
      norm <> paths(rest)

# the roots of the laws: every LAWS.bend and PROOF.bend
def roots(fs: List<&2, Fact>) -> List<&2, String>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Fact{norm, _deps, +named, _entry, _states}, rest}:
      +more = roots(rest)
      Bool.pick(List<&2, String>, is_law_file(named), norm <> more, more)

# the roots of the law files: every LAWS.bend
def lawful(fs: List<&2, Fact>) -> List<&2, String>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Fact{norm, _deps, +named, _entry, _states}, rest}:
      +more = lawful(rest)
      Bool.pick(List<&2, String>, is_laws(named), norm <> more, more)

# what the walk from some files reaches, through every file of the run
def reach(+fs: List<&2, Fact>, +from: List<&2, String>) -> List<&2, String>:
  Imports.walk(List.length(&2, Fact, fs), from, from, edges(fs), paths(fs))

def code.fast(fs: List<&2, Fact>, +lx: Bind.Index) -> List<&2, String>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Fact{+norm, _deps, _named, entry, _states}, rest}:
      +more = code.fast(rest, lx)
      Bool.pick(List<&2, String>, Bool.or(entry, Bool.not(Bind.indexed(lx, norm))), norm <> more, more)

# the roots of the code: every package's main.bend, and every file the laws
# do not reach. Each file asks the binder's index (src/syntax/bind.bend) of
# what the laws reach: a scan of that list for every file is the files
# squared
def code(fs: List<&2, Fact>, +laws: List<&2, String>) -> List<&2, String>:
  code.fast(fs, Bind.index(laws))

# a file's role: its role by name, or else its role on the laws' side
def role.of(+named: Role, reach: Role) -> Role:
  Bool.pick(Role, is_law_file(named), named, reach)

# is there a main.bend among the files?
def entered(fs: List<&2, Fact>) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{Fact{_norm, _deps, _named, entry, _states}, rest}:
      Lazy.or_else(entry, _u => entered(rest))

# is a file on the laws' side a library's own source: no main.bend in the
# run, a LAWS.bend reaches it, it is not one itself, and it states no law?
def source(lib: Bool, lawful: Bool, named: Role, states: Bool) -> Bool:
  Bool.and(Bool.and(lib, lawful), Bool.not(Bool.or(is_law_file(named), states)))

def marks.fast(
  fs: List<&2, Fact>,
  +lib: Bool,
  +lx: Bind.Index,
  +fx: Bind.Index,
  +cx: Bind.Index
) -> List<&2, Mark>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Fact{+norm, _deps, +named, _entry, states}, rest}:
      +more = marks.fast(rest, lib, lx, fx, cx)
      +lw = Bind.indexed(fx, norm)
      Bool.pick(List<&2, Mark>,
        Bool.and(Bool.and(Bind.indexed(lx, norm), Bool.not(Bind.indexed(cx, norm))),
          Bool.not(source(lib, lw, named, states))),
        Mark{norm, role.of(named, reached(lw))} <> more, more)

# the marks of the files the laws reach and the code does not, in the run's
# order, a library's own source left out: a law file when a LAWS.bend
# reaches it. What each walk reaches is
# put in the binder's index once, and each file asks the three indexes,
# where three scans for every file were the files squared (1.7 s of the 5 s
# the marks took on a project of 4,062 files)
def marks.of(
  fs: List<&2, Fact>,
  +lib: Bool,
  +laws: List<&2, String>,
  +lawful: List<&2, String>,
  +code: List<&2, String>
) -> List<&2, Mark>:
  marks.fast(fs, lib, Bind.index(laws), Bind.index(lawful), Bind.index(code))

# the role of every file on the laws' side of a graph given as facts
def marks.facts(+fs: List<&2, Fact>) -> List<&2, Mark>:
  +ls = reach(fs, roots(fs))
  marks.of(fs, Bool.not(entered(fs)), ls, reach(fs, lawful(fs)), reach(fs, code(fs, ls)))

# the role of every file on the laws' side. Both walks are the one every
# project rule takes over imports (src/rules/imports.bend), each from all its
# roots at once
def marks(s: List<&2, Src.Src>) -> List<&2, Mark>:
  marks.facts(facts(s))

# a normalized path's role among the marks: neither when it is not marked
def of.norm(ms: List<&2, Mark>, +n: String) -> Role:
  match ms:
    case Nil{}:
      Plain{}
    case Con{Mark{+norm, role}, rest}:
      Lazy.either(Role, String.eq(norm, n), _u => role, _v => of.norm(rest, n))

# a file's role among the marks: a LAWS.bend or PROOF.bend by its name, any
# other file as marked, and neither when it is not marked
def of(ms: List<&2, Mark>, +path: String) -> Role:
  role.of(of_path(path), of.norm(ms, Imports.norm(path)))
