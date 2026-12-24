# rule program: the program's own name read as its first argument. `IO.args()`
# starts with the program as invoked (`./tool 5` gives `[./tool, 5]`), so a
# reader that takes the head of that list for the first argument parses the
# program's path, falls back to its default, and ignores what the user typed.
# Nothing fails and bend says nothing.
#
# Over the tree of one file: a def binds the arguments, `v : T <- IO.args()`,
# and hands them on whole as the first argument of a call, `g(v, ..)`; g is a
# def of the file that does not call itself and whose body opens with a
# `match` on its first parameter alone; and an arm of it names the head
# (`case h <> t:` or `case Con{h, t}:`, a `+` before h or not) and takes it
# for data: `U32.read(h)`, `Nat.read(h)`, or a `String.eq` of h and a string
# literal. One finding for each such reader, on the h of its first such arm.
#
# Left alone: a head that is not read, or read in any other way
# (`case program <> rest:` that prints its own name, a path opened), a reader
# that calls itself (a search for a flag passes the name by), one in another
# file, and one handed anything but the whole list. A law file, a proof file
# and a def that is a proof are exempt.
import Base
import ../../src.bend as Src
import ../../paths.bend as Paths
import ../../role.bend as Role
import ../../lazy/lazy.bend as Lazy
import ../../finding.bend as F
import ../../syntax/lex.bend as Lex
import ../../syntax/tree.bend as Tree
import ../calls.bend as Calls

# a leaf of this text that is no string and no comment?
def word(n: Tree.Node, +t: String) -> Bool:
  match n:
    case Tree.Leaf{Lex.Tok{Lex.TName{}, x, _l, _c}}:
      String.eq(x, t)
    case Tree.Leaf{Lex.Tok{Lex.TDotted{}, x, _l, _c}}:
      String.eq(x, t)
    case Tree.Leaf{Lex.Tok{Lex.TKey{}, x, _l, _c}}:
      String.eq(x, t)
    case _other:
      False{}

# does a chain hold a leaf of this text among its own nodes?
def among(n: Tree.Node, +t: String) -> Bool:
  match n:
    case Tree.NCons{h, rest}:
      Lazy.or_else(word(h, t), _u => among(rest, t))
    case _other:
      False{}

# does a chain hold a string among its own nodes?
def quotes(n: Tree.Node) -> Bool:
  match n:
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TStr{}, _t, _l, _c}}, _rest}:
      True{}
    case Tree.NCons{_h, rest}:
      quotes(rest)
    case _other:
      False{}

# is a call of f with these arguments one that takes h for data?
def parses(+f: Tree.Node, +args: Tree.Node, +h: String) -> Bool:
  +num = Bool.or(word(f, "U32.read"), word(f, "Nat.read"))
  Lazy.and_then(among(args, h), _u => Bool.or(num, Bool.and(word(f, "String.eq"), quotes(args))))

# is h taken for data anywhere in a tree?
def taken(n: Tree.Node, +h: String) -> Bool:
  match n:
    case Tree.NCons{+f, Tree.NCons{Tree.Group{_o, +args, _e}, +rest}}:
      +here = parses(f, args, h)
      +deep = taken(args, h)
      +more = taken(rest, h)
      Bool.or(here, Bool.or(deep, more))
    case Tree.NCons{x, rest}:
      +head = taken(x, h)
      +more = taken(rest, h)
      Bool.or(head, more)
    case Tree.Group{_o, kids, _e}:
      taken(kids, h)
    case Tree.Stmt{_k, kids, body}:
      +head = taken(kids, h)
      +more = taken(body, h)
      Bool.or(head, more)
    case _other:
      False{}

# the name a chain opens with, a `+` before it or not
def lead(n: Tree.Node) -> Maybe<&2, Lex.Tok>:
  match n:
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TName{}, t, l, c}}, _rest}:
      Some{Lex.Tok{Lex.TName{}, t, l, c}}
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TOp{}, "+", _l, _c}},
      Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TName{}, t, l, c}}, _r}}:
      Some{Lex.Tok{Lex.TName{}, t, l, c}}
    case _other:
      None{}

# does the first operator of a chain that is no `+` read `<>`?
def consed(n: Tree.Node) -> Bool:
  match n:
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TOp{}, "+", _l, _c}}, rest}:
      consed(rest)
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TName{}, _t, _l, _c}}, Tree.NCons{Tree.Leaf{Lex.Tok{_k, o, _m, _d}}, _r}}:
      String.eq(o, "<>")
    case _other:
      False{}

# what a pattern gives `Con` in braces; nothing for any other
def con(pat: Tree.Node) -> Tree.Node:
  match pat:
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TUpper{}, "Con", _l, _c}}, Tree.NCons{Tree.Group{_o, args, _e}, _rest}}:
      args
    case _other:
      Tree.NNil{}

# the name a pattern gives the head of a list: h of `h <> t` or `Con{h, t}`
def head(+pat: Tree.Node) -> Maybe<&2, Lex.Tok>:
  lead(Bool.pick(Tree.Node, consed(pat), pat, con(pat)))

# what a finding says
def say(+h: String) -> String:
  h ++ " is the program's own name, not its first argument: IO.args() starts with the program as invoked. Drop it"
    ++ " before this match, or match `_program <> " ++ h ++ " <> ..`."

# the finding on a head, over its name
def cite(+h: String, l: U32, c: U32, path: String) -> F.Finding:
  F.Finding{path, l, c, U32.from_nat(String.length(h)), "program", say(h)}

# the head an arm takes for data, when it does; else what the later arms say
def arm.go(ok: Bool, x: Lex.Tok, next: Maybe<&2, Lex.Tok>) -> Maybe<&2, Lex.Tok>:
  match ok:
    case True{}:
      Some{x}
    case False{}:
      next

# the same, given the head its pattern names and all the arm holds
def arm(m: Maybe<&2, Lex.Tok>, +kids: Tree.Node, +body: Tree.Node, next: Maybe<&2, Lex.Tok>) -> Maybe<&2, Lex.Tok>:
  match m:
    case None{}:
      next
    case Some{Lex.Tok{k, +h, l, c}}:
      arm.go(Bool.or(taken(kids, h), taken(body, h)), Lex.Tok{k, h, l, c}, next)

# the head the first arm of a match takes for data that takes one
def arms(n: Tree.Node) -> Maybe<&2, Lex.Tok>:
  match n:
    case Tree.NCons{Tree.Stmt{Tree.SCase{}, Tree.NCons{_case, +kids}, +body}, rest}:
      arm(head(kids), kids, body, arms(rest))
    case Tree.NCons{_h, rest}:
      arms(rest)
    case _other:
      None{}

# a finding when there is such a head, before the rest
def hit(m: Maybe<&2, Lex.Tok>, path: String, more: List<&2, F.Finding>) -> List<&2, F.Finding>:
  match m:
    case None{}:
      more
    case Some{Lex.Tok{_k, h, l, c}}:
      cite(h, l, c, path) <> more

# a match's arms, when it matches the parameter alone
def opens.go(ok: Bool, under: Tree.Node) -> Tree.Node:
  match ok:
    case True{}:
      under
    case False{}:
      Tree.NNil{}

# the arms of the `match p:` a body opens with; none for any other body
def opens(body: Tree.Node, p: String) -> Tree.Node:
  match body:
    case Tree.NCons{Tree.Stmt{_k, Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TKey{}, m, _l, _c}},
      Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TName{}, t, _q, _d}},
        Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TColon{}, _x, _y, _z}}, Tree.NNil{}}}}, under}, _rest}:
      opens.go(Bool.and(String.eq(m, "match"), String.eq(t, p)), under)
    case _other:
      Tree.NNil{}

# do the tokens after a step's name end in `<- IO.args()`?
def asks(n: Tree.Node) -> Bool:
  match n:
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TBind{}, _b, _l, _c}},
      Tree.NCons{+f, Tree.NCons{Tree.Group{_o, Tree.NNil{}, _e}, Tree.NNil{}}}}:
      word(f, "IO.args")
    case Tree.NCons{_h, rest}:
      asks(rest)
    case _other:
      False{}

# a name's text when there is one and the test holds; "" when not
def text(ok: Bool, m: Maybe<&2, Lex.Tok>) -> String:
  match ok m:
    case True{} Some{Lex.Tok{_k, t, _l, _c}}:
      t
    case _x _y:
      ""

# the first of two texts that is not empty
def either(+a: String, b: String) -> String:
  Bool.pick(String, String.is_empty(a), b, a)

# the name a tree's first `v : T <- IO.args()` binds; "" when it holds none
def bound(n: Tree.Node) -> String:
  match n:
    case Tree.NCons{h, rest}:
      either(bound(h), bound(rest))
    case Tree.Stmt{_k, +kids, body}:
      either(text(asks(kids), lead(kids)), bound(body))
    case _other:
      ""

# is a call's first argument the name alone?
def first(args: Tree.Node, v: String) -> Bool:
  match args:
    case Tree.NCons{+h, Tree.NNil{}}:
      word(h, v)
    case Tree.NCons{+h, Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TComma{}, _t, _l, _c}}, _rest}}:
      word(h, v)
    case _other:
      False{}

# does a tree call g with the name as its first argument?
def hands(n: Tree.Node, +v: String, +g: String) -> Bool:
  match n:
    case Tree.NCons{+f, Tree.NCons{Tree.Group{_o, +args, _e}, rest}}:
      +here = Bool.and(word(f, g), first(args, v))
      +deep = hands(args, v, g)
      +more = hands(rest, v, g)
      Bool.or(here, Bool.or(deep, more))
    case Tree.NCons{x, rest}:
      +head = hands(x, v, g)
      +more = hands(rest, v, g)
      Bool.or(head, more)
    case Tree.Group{_o, kids, _e}:
      hands(kids, v, g)
    case Tree.Stmt{_k, kids, body}:
      +head = hands(kids, v, g)
      +more = hands(body, v, g)
      Bool.or(head, more)
    case _other:
      False{}

# a def's body that binds the program's arguments, and the name it gives them
type Feed is Data:
  Feed{name: String, body: Tree.Node}

# a feed when there is a name, before the rest
def feeds.go(none: Bool, v: String, body: Tree.Node, more: List<&2, Feed>) -> List<&2, Feed>:
  match none:
    case True{}:
      more
    case False{}:
      Feed{v, body} <> more

# every def of a file that binds the arguments, in order
def feeds(ds: List<&2, Calls.Def>) -> List<&2, Feed>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Calls.Def{_name, _sig, +body}, rest}:
      +v = bound(body)
      feeds.go(String.is_empty(v), v, body, feeds(rest))

# does one of them hand the arguments whole to g?
def fed(fs: List<&2, Feed>, +g: String) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{Feed{v, body}, rest}:
      Lazy.or_else(hands(body, v, g), _u => fed(rest, g))

# is a def one that reads the arguments once: handed them whole, no proof,
# and not calling itself?
def reader(+fs: List<&2, Feed>, +name: String, +sig: Tree.Node, +body: Tree.Node) -> Bool:
  Lazy.and_then(fed(fs, name), _u => Bool.not(Bool.or(Calls.proof(sig), Calls.calls(body, name))))

# the head a reader takes for data; none when the def is no reader
def found.go(ok: Bool, sig: Tree.Node, body: Tree.Node) -> Maybe<&2, Lex.Tok>:
  match ok:
    case True{}:
      arms(opens(body, Calls.param_name(Calls.arg(Calls.params(sig), 0n))))
    case False{}:
      None{}

# the head a def takes for data, handed the arguments whole by one of fs
def found(+fs: List<&2, Feed>, +name: String, +sig: Tree.Node, +body: Tree.Node) -> Maybe<&2, Lex.Tok>:
  found.go(reader(fs, name, sig, body), sig, body)

# every reader among the defs, in order
def walk(ds: List<&2, Calls.Def>, +fs: List<&2, Feed>, +path: String) -> List<&2, F.Finding>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Calls.Def{+name, +sig, +body}, rest}:
      hit(found(fs, name, sig, body), path, walk(rest, fs, path))

# over a file's defs
def over(+ds: List<&2, Calls.Def>, path: String) -> List<&2, F.Finding>:
  walk(ds, feeds(ds), path)

# the rule
def check(s: Src.Src) -> List<&2, F.Finding>:
  Src.Src{+path, _text, _toks, tree, _bound, _items} = s
  Lazy.stop(List<&2, F.Finding>, Paths.is_law_file(path), [], _u => over(Calls.defs(tree), path))

# the rule, told the file's role (src/role.bend): a law or proof file is
# skipped
def check.role(r: Role.Role, s: Src.Src) -> List<&2, F.Finding>:
  Src.Src{path, _text, _toks, tree, _bound, _items} = s
  Lazy.stop(List<&2, F.Finding>, Role.is_law_file(r), [], _u => over(Calls.defs(tree), path))
