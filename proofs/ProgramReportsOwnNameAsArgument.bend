# proofs of laws/ProgramReportsOwnNameAsArgument.bend
import Base
import ../src/finding.bend as F
import ../src/paths.bend as Paths
import ../src/role.bend as Role
import ../src/lazy/lazy.bend as Lazy
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree
import ../src/rules/calls.bend as Calls
import ../src/rules/suspicious/program.bend as Program
import ../laws/ProgramReportsOwnNameAsArgument.bend as Laws
import ../laws/RoleLawFileNamed.bend as L1

# program: the walk adds a def's one finding to the rest's, and every other
# law turns on one test, read from its hypothesis.

# a finding is added exactly when there is a head
law pg.hit:
  for m: Maybe<&2, Lex.Tok>
  for -path: String
  for -more: List<&2, F.Finding>
  for -n: Nat
  for ih: {List.length(&2, F.Finding, more) == n : Nat}
  {List.length(&2, F.Finding, Program.hit(m, path, more)) == Nat.add(Laws.one(m), n) : Nat}

def pg.hit(m, _path, more, n, ih):
  match m:
    case None{}:
      ih
    case Some{Lex.Tok{k, h, l, c}}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, F.Finding, more), n, ih)

def Laws.program_counts(ds, fs, path):
  match ds:
    case Nil{}:
      {==}
    case Con{Calls.Def{+name, +sig, +body}, +rest}:
      pg.hit(Program.found(fs, name, sig, body), path, Program.walk(rest, fs, path), Laws.readers(rest, fs),
        Laws.program_counts(rest, fs, path))

def Laws.program_cites_head(_k, _h, _l, _c, _path, _more):
  {==}

def Laws.program_reads_defs(path, _text, _toks, tree, _bound, _items, e):
  Equal.cong(Bool, List<&2, F.Finding>,
    z => Lazy.stop(List<&2, F.Finding>, z, [], _u => Program.over(Calls.defs(tree), path)), Paths.is_law_file(path),
    False{}, e)

def Laws.program_exempt(path, _text, _toks, tree, _bound, _items, e):
  Equal.cong(Bool, List<&2, F.Finding>,
    z => Lazy.stop(List<&2, F.Finding>, z, [], _u => Program.over(Calls.defs(tree), path)), Paths.is_law_file(path),
    True{}, e)

def Laws.role_program(path, _text, _toks, tree, _bound, _items):
  Equal.cong(Bool, List<&2, F.Finding>,
    z => Lazy.stop(List<&2, F.Finding>, z, [], _u => Program.over(Calls.defs(tree), path)),
    Role.is_law_file(Role.of_path(path)), Paths.is_law_file(path), L1.role_law_file_named(path))

def Laws.role_program_exempt(r, e, path, _text, _toks, tree, _bound, _items):
  Equal.cong(Bool, List<&2, F.Finding>,
    z => Lazy.stop(List<&2, F.Finding>, z, [], _u => Program.over(Calls.defs(tree), path)), Role.is_law_file(r),
    True{}, e)

def Laws.found_needs_feed(_name, _sig, _body):
  {==}

# a def that calls itself is no reader, whatever it is handed
law pg.loops:
  for f: Bool
  for p: Bool
  {Lazy.and_then(f, _u => Bool.not(Bool.or(p, True{}))) == False{} : Bool}

def pg.loops(f, p):
  match f p:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def Laws.found_leaves_loops(fs, name, sig, body, e):
  +f = Program.fed(fs, name)
  +p = Calls.proof(sig)
  Equal.cong(Bool, Maybe<&2, Lex.Tok>, z => Program.found.go(z, sig, body), Program.reader(fs, name, sig, body),
    False{},
    Equal.trans(Bool, Program.reader(fs, name, sig, body), Lazy.and_then(f, _u => Bool.not(Bool.or(p, True{}))),
      False{},
      Equal.cong(Bool, Bool, z => Lazy.and_then(f, _u => Bool.not(Bool.or(p, z))), Calls.calls(body, name), True{}, e),
      pg.loops(f, p)))

# an or that stops at a True is the or
law pg.or:
  for a: Bool
  for -b: Bool
  {Lazy.or_else(a, _u => b) == Bool.or(a, b) : Bool}

def pg.or(a, _b):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.fed_reads_each(v, body, rest, g):
  pg.or(Program.hands(body, v, g), Program.fed(rest, g))

def Laws.arm_needs_head(_kids, _body, _next):
  {==}

def Laws.arm_takes_data(k, h, l, c, kids, body, next, e):
  Equal.cong(Bool, Maybe<&2, Lex.Tok>, z => Program.arm.go(z, Lex.Tok{k, h, l, c}, next),
    Bool.or(Program.taken(kids, h), Program.taken(body, h)), True{}, e)

def Laws.arm_leaves_other_reads(k, h, l, c, kids, body, next, e):
  Equal.cong(Bool, Maybe<&2, Lex.Tok>, z => Program.arm.go(z, Lex.Tok{k, h, l, c}, next),
    Bool.or(Program.taken(kids, h), Program.taken(body, h)), False{}, e)

def Laws.parses_needs_name(f, args, h, e):
  +r = Bool.or(Bool.or(Program.word(f, "U32.read"), Program.word(f, "Nat.read")),
    Bool.and(Program.word(f, "String.eq"), Program.quotes(args)))
  Equal.cong(Bool, Bool, z => Lazy.and_then(z, _u => r), Program.among(args, h), False{}, e)

def Laws.parses_reads_or_compares(f, args, h, e):
  +r = Bool.or(Bool.or(Program.word(f, "U32.read"), Program.word(f, "Nat.read")),
    Bool.and(Program.word(f, "String.eq"), Program.quotes(args)))
  Equal.cong(Bool, Bool, z => Lazy.and_then(z, _u => r), Program.among(args, h), True{}, e)
