# rule longhand: a line of a do block that spells out what the block does by
# itself. Over the tree: the statements right under one whose own tokens end
# in `do M<..>:`, M any name, two or more of them. Two kinds of line:
#   - a step that binds nothing: a statement before the last that starts
#     `Unit <-`, or `_x : Unit <-` for any name that starts with `_` (`_`
#     itself too). The block runs a step that gives Unit and hands nothing
#     on, so `Unit <- m` is `m`. One finding, on the statement's first token.
#   - a pure that ends the block: under `do M<xs.., R>:` the last statement is
#     `M.pure(xs.., R, v)` and nothing else. That is what `return v` says. One
#     finding, on `M.pure`.
# Each is the same term as the plain line, in every monad, so no proof about
# the def can tell the two apart. The plain line shows the step or the value
# and nothing that has to be checked against the header.
#
# Left alone: a step with a name that does not start with `_` (`unused`
# reports it when nobody reads it) or with a type other than Unit; a step
# whose `_x` a statement after it in the block says again, for it may read
# it (`_` alone is not looked for: bend lets nobody read it); the last line
# of a block that `rebind` reports; a pure at other types than the header's
# or of another monad; a block of one statement; and a do block written
# inside brackets, which the tree keeps as one chain. A law file and a proof
# file are exempt.
import Base
import ../../src.bend as Src
import ../../paths.bend as Paths
import ../../role.bend as Role
import ../../lazy/lazy.bend as Lazy
import ../../finding.bend as F
import ../../syntax/lex.bend as Lex
import ../../syntax/tree.bend as Tree
import ../calls.bend as Calls
import ../correctness/pick.bend as Pick
import ./rebind.bend as Rebind

# the text of a chain's nth node when it is a leaf, "" for anything else
def word(n: Tree.Node, i: Nat) -> String:
  match n i:
    case Tree.NCons{h, _rest} 0n:
      Calls.leaf.text(h)
    case Tree.NCons{_h, rest} 1n+p:
      word(rest, p)
    case _n _i:
      ""

# the tokens of a tree, back to back
def flat(n: Tree.Node) -> String:
  Lex.text(Tree.leaves(n))

# may a step that gives Unit go without this name? One that starts with `_`,
# when no statement after it says the name again (`step`)
def nameless(name: String) -> Bool:
  String.starts_with(name, "_")

# does a statement start as a step that binds nothing: `Unit <-`, or such a
# name and `: Unit <-`?
def idle(+kids: Tree.Node) -> Bool:
  +a = word(kids, 0n)
  +b = word(kids, 1n)
  +typed = Bool.and(String.eq(word(kids, 2n), "Unit"), String.eq(word(kids, 3n), "<-"))
  Bool.or(Bool.and(String.eq(a, "Unit"), String.eq(b, "<-")), Bool.and(nameless(a), Bool.and(String.eq(b, ":"), typed)))

# how a pure of its own starts in a block `do M<..>:`, given the last four
# nodes of the statement that opens it: `M.pure(`, the header's types and a
# comma. The bracket's first token may hold a mark of the first type (`<&`),
# so the types are what is left past one char
def lead.at(a: Tree.Node, b: Tree.Node, c: Tree.Node, d: Tree.Node) -> Maybe<&2, String>:
  match c:
    case Tree.Group{o, types, _e}:
      Lazy.stop(Maybe<&2, String>,
        Bool.not(Bool.and(String.eq(Calls.leaf.text(a), "do"), String.eq(Calls.leaf.text(d), ":"))), None{},
        _u => Some{Calls.leaf.text(b) ++ ".pure(" ++ String.drop(flat(Tree.Group{o, types, None{}}), 1n) ++ ","})
    case _other:
      None{}

# the same, given all of the statement's own tokens; none when it opens no
# block
def lead(kids: Tree.Node) -> Maybe<&2, String>:
  match kids:
    case Tree.NCons{a, Tree.NCons{b, Tree.NCons{c, Tree.NCons{d, Tree.NNil{}}}}}:
      lead.at(a, b, c, d)
    case Tree.NCons{_h, rest}:
      lead(rest)
    case _other:
      None{}

# is a statement one name and one bracket, nothing under it, and does its
# text start so?
def starts(s: Tree.Node, start: String) -> Bool:
  match s:
    case Tree.Stmt{_k, Tree.NCons{f, Tree.NCons{Tree.Group{o, args, e}, Tree.NNil{}}}, Tree.NNil{}}:
      String.starts_with(flat(Tree.NCons{f, Tree.NCons{Tree.Group{o, args, e}, Tree.NNil{}}}), start)
    case _other:
      False{}

# the last statement of a chain when another stands above it, else none
def last(body: Tree.Node) -> Tree.Node:
  match body:
    case Tree.NCons{_a, Tree.NCons{b, Tree.NNil{}}}:
      b
    case Tree.NCons{_a, rest}:
      last(rest)
    case _other:
      Tree.NNil{}

# a node's first token, when ok
def mark(ok: Bool, n: Tree.Node) -> Maybe<&2, Lex.Tok>:
  match ok:
    case True{}:
      Tree.first(n)
    case False{}:
      None{}

# could a statement read a step's first word as a name? Not `Unit`, and not
# `_`, which bend lets nobody read
def readable(+x: String) -> Bool:
  Bool.and(nameless(x), Bool.not(String.eq(x, "_")))

# an idle step's first token, but none when its name is a readable one that
# the statements after it say again. Only then are they searched
def step.go(idle: Bool, named: Bool, +kids: Tree.Node, rest: Tree.Node) -> Maybe<&2, Lex.Tok>:
  match idle named:
    case True{} True{}:
      mark(Bool.not(Pick.search.reads(rest, word(kids, 0n))), kids)
    case True{} False{}:
      Tree.first(kids)
    case False{} _named:
      None{}

# the first token of a statement of a block that binds nothing, given the
# statements after it
def step(block: Bool, s: Tree.Node, rest: Tree.Node) -> Maybe<&2, Lex.Tok>:
  match block s rest:
    case True{} Tree.Stmt{_k, +kids, _under} Tree.NCons{next, more}:
      step.go(idle(kids), readable(word(kids, 0n)), kids, Tree.NCons{next, more})
    case _b _s _r:
      None{}

# the first token of a block's last statement when it is a pure of the
# block's own, `given` saying that `rebind` reports the block's end
def end.go(start: Maybe<&2, String>, given: Bool, +s: Tree.Node) -> Maybe<&2, Lex.Tok>:
  match start given:
    case Some{t} False{}:
      mark(starts(s, t), s)
    case _t _g:
      None{}

# the same, given how that pure starts, the tokens of the statement that
# opens the block and the statements under it
def end(start: Maybe<&2, String>, kids: Tree.Node, +body: Tree.Node) -> Maybe<&2, Lex.Tok>:
  end.go(start, Maybe.is_some(&2, Lex.Tok, Rebind.found(kids, body)), last(body))

# what a finding on a step that binds nothing says
def say.step() -> String:
  "This step binds nothing; write only what is right of its `<-`."

# what a finding on a pure that ends its block says
def say.pure() -> String:
  "This is what the block gives; write `return` and the call's last argument."

# the finding on a token, if there is one, before the rest
def hit(m: Maybe<&2, Lex.Tok>, msg: String, path: String, more: List<&2, F.Finding>) -> List<&2, F.Finding>:
  match m:
    case None{}:
      more
    case Some{Lex.Tok{_k, +t, l, c}}:
      F.Finding{path, l, c, U32.from_nat(String.length(t)), "longhand", msg} <> more

# the findings in a tree as they are read, before the rest; `block` says
# that a chain is the statements of a block
def walk(n: Tree.Node, +block: Bool, +path: String, more: List<&2, F.Finding>) -> List<&2, F.Finding>:
  match n:
    case Tree.NCons{+h, +rest}:
      hit(step(block, h, rest), say.step(), path, walk(h, False{}, path, walk(rest, block, path, more)))
    case Tree.Stmt{_k, +kids, +body}:
      +start = lead(kids)
      walk(body, Maybe.is_some(&2, String, start), path, hit(end(start, kids, body), say.pure(), path, more))
    case _other:
      more

# the rule
def check(s: Src.Src) -> List<&2, F.Finding>:
  Src.Src{+path, _text, _toks, tree, _bound, _items} = s
  Lazy.stop(List<&2, F.Finding>, Paths.is_law_file(path), [], _u => walk(tree, False{}, path, []))

# the rule, told the file's role (src/role.bend): a law or proof file is
# skipped
def check.role(r: Role.Role, s: Src.Src) -> List<&2, F.Finding>:
  Src.Src{path, _text, _toks, tree, _bound, _items} = s
  Lazy.stop(List<&2, F.Finding>, Role.is_law_file(r), [], _u => walk(tree, False{}, path, []))
