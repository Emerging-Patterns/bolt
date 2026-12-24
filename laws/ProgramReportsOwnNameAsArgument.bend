# `program` reports exactly one finding for each def that reads the program's
# own name as its first argument, on the name it gives it, and none for
# anything else; in a law file or a proof file none at all, so told a file's
# role by its name it finds what it finds.
#
# The shape, over a file's defs. A def binds `v : T <- IO.args()` and hands v
# whole to a call as its first argument; the def called is one of the file,
# is no proof, does not call itself, and its body opens with a `match` on its
# first parameter alone; and the first arm to do so names the head of the list
# (`h <> t`, `Con{h, t}`) and takes it for data: in `U32.read(..)`,
# `Nat.read(..)`, or a `String.eq(..)` that holds a string literal.
#
# Not a law here: that `IO.args()` starts with the program as invoked. That is
# bend's runtime (2.0.32 on), and the rule rests on it.
import Base
import ../src/finding.bend as F
import ../src/paths.bend as Paths
import ../src/role.bend as Role
import ../src/src.bend as Src
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree
import ../src/syntax/bind.bend as Bind
import ../src/syntax/outline.bend as Outline
import ../src/rules/calls.bend as Calls
import ../src/rules/suspicious/program.bend as Program

# one when there is a name, none when not
def one(m: Maybe<&2, Lex.Tok>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{_t}:
      1n

# how many defs take the program's name for data, handed the arguments by one
# of fs
def readers(ds: List<&2, Calls.Def>, +fs: List<&2, Program.Feed>) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{Calls.Def{+name, +sig, +body}, rest}:
      Nat.add(one(Program.found(fs, name, sig, body)), readers(rest, fs))

# LAW: over any defs, the rule reports one finding for each that takes the
# program's name for data, and none for any other
law program_counts:
  for ds: List<&2, Calls.Def>
  for +fs: List<&2, Program.Feed>
  for +path: String
  {List.length(&2, F.Finding, Program.walk(ds, fs, path)) == readers(ds, fs) : Nat}

# LAW: the finding sits on the name given to the head, over its length
law program_cites_head:
  for k: Lex.TokKind
  for +h: String
  for l: U32
  for c: U32
  for path: String
  for more: List<&2, F.Finding>
  {Program.hit(Some{Lex.Tok{k, h, l, c}}, path, more)
    == F.Finding{path, l, c, U32.from_nat(String.length(h)), "program", Program.say(h)} <> more : List<&2, F.Finding>}

# LAW: outside a LAWS.bend and a PROOF.bend the rule reads the source's defs
law program_reads_defs:
  for +path: String
  for +text: String
  for +toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for +bound: Bind.Bound
  for +items: List<&2, Outline.Item>
  for e: {Paths.is_law_file(path) == False{} : Bool}
  {Program.check(Src.Src{path, text, toks, tree, bound, items}) == Program.over(Calls.defs(tree), path)
    : List<&2, F.Finding>}

# LAW: the rule reports nothing in a LAWS.bend or a PROOF.bend, whatever the
# source holds
law program_exempt:
  for +path: String
  for +text: String
  for +toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for +bound: Bind.Bound
  for +items: List<&2, Outline.Item>
  for e: {Paths.is_law_file(path) == True{} : Bool}
  {Program.check(Src.Src{path, text, toks, tree, bound, items}) == Nil{} : List<&2, F.Finding>}

# LAW: told a file's role by its name, the rule finds what it finds
law role_program:
  for +path: String
  for +text: String
  for +toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for +bound: Bind.Bound
  for +items: List<&2, Outline.Item>
  {Program.check.role(Role.of_path(path), Src.Src{path, text, toks, tree, bound, items})
    == Program.check(Src.Src{path, text, toks, tree, bound, items}) : List<&2, F.Finding>}

# LAW: told a law file's or a proof file's role, it reports nothing
law role_program_exempt:
  for r: Role.Role
  for e: {Role.is_law_file(r) == True{} : Bool}
  for +path: String
  for +text: String
  for +toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for +bound: Bind.Bound
  for +items: List<&2, Outline.Item>
  {Program.check.role(r, Src.Src{path, text, toks, tree, bound, items}) == Nil{} : List<&2, F.Finding>}

# LAW: where no def binds the arguments, no def reads them
law found_needs_feed:
  for name: String
  for sig: Tree.Node
  for body: Tree.Node
  {Program.found([], name, sig, body) == None{} : Maybe<&2, Lex.Tok>}

# LAW: nor does one that calls itself: a search passes the name by
law found_leaves_loops:
  for +fs: List<&2, Program.Feed>
  for +name: String
  for +sig: Tree.Node
  for +body: Tree.Node
  for e: {Calls.calls(body, name) == True{} : Bool}
  {Program.found(fs, name, sig, body) == None{} : Maybe<&2, Lex.Tok>}

# LAW: a def is handed the arguments when one of the bodies that bind them
# calls it with their name first
law fed_reads_each:
  for v: String
  for body: Tree.Node
  for rest: List<&2, Program.Feed>
  for +g: String
  {Program.fed(Program.Feed{v, body} <> rest, g) == Bool.or(Program.hands(body, v, g), Program.fed(rest, g)) : Bool}

# LAW: an arm whose pattern names no head is passed over
law arm_needs_head:
  for kids: Tree.Node
  for body: Tree.Node
  for next: Maybe<&2, Lex.Tok>
  {Program.arm(None{}, kids, body, next) == next : Maybe<&2, Lex.Tok>}

# LAW: one that names a head and takes it for data gives that head
law arm_takes_data:
  for k: Lex.TokKind
  for +h: String
  for l: U32
  for c: U32
  for +kids: Tree.Node
  for +body: Tree.Node
  for next: Maybe<&2, Lex.Tok>
  for e: {Bool.or(Program.taken(kids, h), Program.taken(body, h)) == True{} : Bool}
  {Program.arm(Some{Lex.Tok{k, h, l, c}}, kids, body, next) == Some{Lex.Tok{k, h, l, c}} : Maybe<&2, Lex.Tok>}

# LAW: and one that names it for anything else is passed over
law arm_leaves_other_reads:
  for k: Lex.TokKind
  for +h: String
  for l: U32
  for c: U32
  for +kids: Tree.Node
  for +body: Tree.Node
  for next: Maybe<&2, Lex.Tok>
  for e: {Bool.or(Program.taken(kids, h), Program.taken(body, h)) == False{} : Bool}
  {Program.arm(Some{Lex.Tok{k, h, l, c}}, kids, body, next) == next : Maybe<&2, Lex.Tok>}

# LAW: a call that does not hold the name does not take it
law parses_needs_name:
  for +f: Tree.Node
  for +args: Tree.Node
  for +h: String
  for e: {Program.among(args, h) == False{} : Bool}
  {Program.parses(f, args, h) == False{} : Bool}

# LAW: one that does takes it when it reads a number, or is a String.eq with a
# string literal
law parses_reads_or_compares:
  for +f: Tree.Node
  for +args: Tree.Node
  for +h: String
  for e: {Program.among(args, h) == True{} : Bool}
  {Program.parses(f, args, h)
    == Bool.or(Bool.or(Program.word(f, "U32.read"), Program.word(f, "Nat.read")),
      Bool.and(Program.word(f, "String.eq"), Program.quotes(args))) : Bool}
