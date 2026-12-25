# A constructor is a constructor whatever its name. Bend lets one be
# capitalized (`Some{..}`), start small (`edges{..}`, `_packed{..}`) or be
# dotted (`Shape.dot{}`); in a pattern it is the `{` after the name that tells
# it from a binder. So its declaration is recorded as one, a pattern that
# applies it uses it and binds nothing by its name, and the outline lists its
# line. What the editor and the rules read follows: a rename edits the
# declaration with the uses (laws/RenameKeepsMeanings.bend), and `unused` does
# not take the constructor in `case edges{l, r}:` for a name.
#
# Read as before: a small name in a pattern with a `(..)` after it is a binder
# and then another pattern.
import Base
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree
import ../src/syntax/bind.bend as Bind
import ../src/syntax/outline.bend as Outline

# Law vocabulary, down to the LAWs: bolt never calls any of it.

# the three kinds of name a constructor can have
type Case is Data:
  Small{}
  Capital{}
  Dotted{}

# a leaf of that kind
def kind(k: Case) -> Lex.TokKind:
  match k:
    case Small{}:
      Lex.TName{}
    case Capital{}:
      Lex.TUpper{}
    case Dotted{}:
      Lex.TDotted{}

# LAW: whatever the name and wherever it stands, the name that opens a line of
# a type block is recorded as a constructor's, and what follows it is read as
# its fields
law declared:
  for k: Case
  for +t: String
  for +l: U32
  for +c: U32
  for +rest: Tree.Node
  for +env: List<&2, Bind.Bind>
  for +ns: Bind.Names
  for binds: List<&2, Bind.Bind>
  for uses: List<&2, Bind.Use>
  for scopes: List<&2, Bind.Scope>
  {Bind.walk(Tree.NCons{Tree.Leaf{Lex.Tok{kind(k), t, l, c}}, rest}, Bind.MCtor{}, env, ns,
    Bind.Out{binds, uses, scopes})
    == Bind.walk(rest, Bind.MSig{}, env, ns, Bind.Out{Bind.Bind{t, l, c, Bind.KCtor{}, ""} <> binds, uses, scopes})
    : Bind.W}

# LAW: whatever the name, a name with a `{..}` after it in a pattern is a use
# of it, resolved like any other; it binds nothing, and its fields bind as
# pattern names
law matched:
  for k: Case
  for +t: String
  for +l: U32
  for +c: U32
  for +gk: Lex.TokKind
  for +gl: U32
  for +gc: U32
  for +fields: Tree.Node
  for +close: Maybe<&2, Lex.Tok>
  for +rest: Tree.Node
  for +outer: List<&2, Bind.Bind>
  for +bk: Bind.BindKind
  for +env: List<&2, Bind.Bind>
  for +ns: Bind.Names
  for binds: List<&2, Bind.Bind>
  for uses: List<&2, Bind.Use>
  for scopes: List<&2, Bind.Scope>
  {Bind.walk(Tree.NCons{Tree.Leaf{Lex.Tok{kind(k), t, l, c}},
      Tree.NCons{Tree.Group{Lex.Tok{gk, "{", gl, gc}, fields, close}, rest}},
    Bind.MLhs{outer, bk}, env, ns, Bind.Out{binds, uses, scopes})
    == Bind.walk(Tree.NCons{Tree.Group{Lex.Tok{gk, "{", gl, gc}, fields, close}, rest},
      Bind.MLhs{outer, Bind.KPat{}}, env, ns,
      Bind.Out{binds, Bind.Use{t, l, c, Bind.resolve(env, t, ns)} <> uses, scopes}) : Bind.W}

# are these all chars of a name: none ends it?
def in_name(cs: List<&2, Char>) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{h, t}:
      Bool.and(Bool.not(Outline.name.stop(h)), in_name(t))

# a name's chars, k spaces, and what comes after them
def line(name: List<&2, Char>, k: Nat, more: List<&2, Char>) -> List<&2, Char>:
  match name k:
    case Con{h, t} n:
      h <> line(t, n, more)
    case Nil{} 0n:
      more
    case Nil{} 1n+p:
      ' ' <> line([], p, more)

# LAW: a line of a type block that is a name, any spaces, and a `{` opens a
# constructor, whatever the name's chars
law outlined:
  for h: Char
  for t: List<&2, Char>
  for k: Nat
  for +rest: List<&2, Char>
  for e: {in_name(h <> t) == True{} : Bool}
  {Outline.ctor.opens(line(h <> t, k, '{' <> rest), Outline.HStart{}) == True{} : Bool}

# LAW: one that is a name, any spaces, and a `:` does not: it is a field of a
# constructor written over several lines
law field_is_none:
  for h: Char
  for t: List<&2, Char>
  for k: Nat
  for +rest: List<&2, Char>
  for e: {in_name(h <> t) == True{} : Bool}
  {Outline.ctor.opens(line(h <> t, k, ':' <> rest), Outline.HStart{}) == False{} : Bool}

# LAW: a line that opens a constructor is listed as one, by its name; any
# other as nothing
law listed:
  for +t: String
  for n: U32
  {Outline.ctor.of(t, n)
    == Bool.pick(Maybe<&2, Outline.Item>, Outline.ctor.opens(String.to_list(t), Outline.HStart{}),
      Some{Outline.Item{Outline.ICtor{}, Outline.name(t), n, t, "", ""}}, None{}) : Maybe<&2, Outline.Item>}
