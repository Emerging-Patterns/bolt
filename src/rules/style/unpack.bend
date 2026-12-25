# rule unpack: a stack of matches with one arm. Over the tokens of a def in
# order, a bracket group as one: `match x:` whose one arm takes x apart
# (`case P{..}:` or `case (a, b):`) and opens with another match like it. One
# finding for the whole stack, on its outermost `match`.
#
# A match with one arm decides nothing: it names the parts of a value, which
# a let does in one line, `P{..} = x`, for the same term (bend reads a
# destructuring let as a match with one arm). Each match of a stack puts what
# follows two levels further in and says nothing by it:
#
#     match t:                    Tally{v, w} = t
#       case Tally{v, w}:         Votes{yes, no} = v
#         match v:                (yes + no + w : U32)
#           case Votes{yes, no}:
#             (yes + no + w : U32)
#
# Where the lines break does not count: bend takes a stack in almost any
# layout, and one moved line break makes no better code. Whose arm a `case` is
# its column says, as it does to bend (`second`).
#
# Left alone: a match with one arm by itself, which more repos write than the
# let; a match with two arms or more, with none (on a type with no values), or
# on several values; an arm that only names the value (`case n:`, or
# `case (n):`, which bend takes though it refuses the let `(n) = x`); a name or
# a pattern in brackets of its own (`match (x):`, `case (P{a}):`), which nobody
# writes; and what stands inside brackets. A law file, a proof file and a def
# that is a proof are exempt.
import Base
import ../../src.bend as Src
import ../../lazy/lazy.bend as Lazy
import ../../finding.bend as F
import ../../syntax/lex.bend as Lex
import ../../syntax/tree.bend as Tree
import ../../syntax/bind.bend as Bind
import ../calls.bend as Calls

# is a node this keyword? A name and a string are not, whatever they spell
def says(+n: Tree.Node, w: String) -> Bool:
  Bool.and(Bind.declared.key(n), String.eq(Calls.leaf.text(n), w))

# does an arm start at a node, or the next def? The tree reads a file whose
# defs are indented as one def with the others under it
def starts(+n: Tree.Node) -> Bool:
  Bool.or(says(n, "case"), says(n, "def"))

# the column where it starts: a `def` is left of every arm, `@unsafe` or not
def place(+n: Tree.Node) -> U32:
  Bool.pick(U32, says(n, "def"), 0, Tree.col(n))

# is it a `:`?
def ends(n: Tree.Node) -> Bool:
  Calls.kind.leaf(~Calls.kind.colon, n)

# a tree's tokens in one chain, in order, a bracket group as one, before more
def flat(n: Tree.Node, more: Tree.Node) -> Tree.Node:
  match n:
    case Tree.NNil{}:
      more
    case Tree.NCons{h, rest}:
      flat(h, flat(rest, more))
    case Tree.Stmt{_k, kids, body}:
      flat(kids, flat(body, more))
    case one:
      Tree.NCons{one, more}

# what a chain holds past its first `:`
def after(ts: Tree.Node) -> Tree.Node:
  match ts:
    case Tree.NCons{h, +rest}:
      Lazy.either(Tree.Node, ends(h), _u => rest, _v => after(rest))
    case _other:
      Tree.NNil{}

# does a chain open with a `:`?
def colon(n: Tree.Node) -> Bool:
  match n:
    case Tree.NCons{h, _rest}:
      ends(h)
    case _other:
      False{}

# does it open with one token and a `:`, as `match x:` goes on past its word?
def on_one(ts: Tree.Node) -> Bool:
  match ts:
    case Tree.NCons{Tree.Leaf{_x}, rest}:
      colon(rest)
    case _other:
      False{}

# is a node a tuple, a `(..)` group in two parts or more?
def tuple(n: Tree.Node) -> Bool:
  match n:
    case Tree.Group{Lex.Tok{_k, o, _l, _c}, kids, _close}:
      Bool.and(String.eq(o, "("), Nat.is_gt(List.length(&2, Tree.Node, Calls.args(kids)), 1n))
    case _other:
      False{}

# does a chain open with a constructor's fields, `{..}:`?
def fields(n: Tree.Node) -> Bool:
  match n:
    case Tree.NCons{g, rest}:
      Bool.and(Tree.opens(g, "{"), colon(rest))
    case _other:
      False{}

# does it open with a case that takes the value apart: `case P{..}:` or
# `case (a, b):`?
def apart(ts: Tree.Node) -> Bool:
  match ts:
    case Tree.NCons{w, Tree.NCons{p, +rest}}:
      Bool.and(says(w, "case"), Bool.or(Bool.and(tuple(p), colon(rest)), fields(rest)))
    case _other:
      False{}

# the column where the next arm starts, 0 when none does
def next(ts: Tree.Node) -> U32:
  match ts:
    case Tree.NCons{+t, rest}:
      Lazy.either(U32, starts(t), _u => place(t), _v => next(rest))
    case _other:
      0

# does the next arm to start left of column inner start at column own, or
# right of it?
def between(ts: Tree.Node, +own: U32, +inner: U32) -> Bool:
  match ts:
    case Tree.NCons{+t, rest}:
      Lazy.either(Bool, Bool.and(starts(t), U32.is_lt(place(t), inner)), _u => U32.is_ge(place(t), own),
        _v => between(rest, own, inner))
    case _other:
      False{}

# has a match a second arm, given what follows its first `case`, which stands
# at column own? The next arm to start is one unless it starts left of own,
# where it is an arm of a match further out. Once a match opens in between, the
# arms at the column of its first and right of it are its own, and the next one
# left of them says
def second(ts: Tree.Node, +own: U32) -> Bool:
  match ts:
    case Tree.NCons{+t, +rest}:
      Lazy.either(Bool, starts(t), _u => U32.is_ge(place(t), own),
        _v => Lazy.either(Bool, says(t, "match"),
          _x => between(rest, own, U32.max(next(rest), (own + 1 : U32))), _y => second(rest, own)))
    case _other:
      False{}

# is a match one with one arm that takes the value apart, given what follows
# its word? under is the column of the `case` it stands in the arm of, 0 for
# none: a `case` no further right is not its own
def lone(+ts: Tree.Node, +under: U32) -> Bool:
  +arm = after(ts)
  +own = Tree.col(arm)
  Lazy.and_then(Bool.and(Bool.and(on_one(ts), apart(arm)), U32.is_gt(own, under)),
    _u => Bool.not(second(after(arm), own)))

# does an arm open with such a match? own is the column of the arm's `case`
def opens(ts: Tree.Node, +own: U32) -> Bool:
  match ts:
    case Tree.NCons{w, rest}:
      Lazy.and_then(says(w, "match"), _u => lone(rest, own))
    case _other:
      False{}

# is it such a match, and the one that opens its arm as well?
def stacked(+ts: Tree.Node, +under: U32) -> Bool:
  +arm = after(ts)
  Lazy.and_then(lone(ts, under), _u => opens(after(arm), Tree.col(arm)))

# the pattern of a case, its parts left out
def pattern(ts: Tree.Node) -> String:
  match ts:
    case Tree.NCons{_case, Tree.NCons{Tree.Leaf{Lex.Tok{_k, p, _l, _c}}, _rest}}:
      p ++ "{..}"
    case _other:
      "(..)"

# the name a match is on, given what follows its word
def value(ts: Tree.Node) -> String:
  match ts:
    case Tree.NCons{x, _rest}:
      Calls.leaf.text(x)
    case _other:
      ""

# what a finding says, given what follows the word `match`
def say(+ts: Tree.Node) -> String:
  "This match has one arm, and so has the match in it; write them as lets, one under the other: `" ++ pattern(after(ts))
    ++ " = " ++ value(ts) ++ "` first."

# the finding on a `match` that starts a stack, before the rest
def hit(ok: Bool, +t: Tree.Node, ts: Tree.Node, path: String, more: List<&2, F.Finding>) -> List<&2, F.Finding>:
  match ok:
    case True{}:
      F.Finding{path, Tree.line(t), Tree.col(t), 5, "unpack", say(ts)} <> more
    case False{}:
      more

# every stack in a def's tokens, in order, before the rest. under is the
# column where the last arm started, and held says that the last `match` is
# stacked with the next one, which then starts no stack
def walk(ts: Tree.Node, +path: String, +under: U32, +held: Bool, more: List<&2, F.Finding>) -> List<&2, F.Finding>:
  match ts:
    case Tree.NCons{+t, +rest}:
      +m = says(t, "match")
      +s = Lazy.and_then(m, _u => stacked(rest, under))
      hit(Bool.and(s, Bool.not(held)), t, rest, path,
        walk(rest, path, Bool.pick(U32, starts(t), place(t), under), Bool.pick(Bool, m, s, held), more))
    case _other:
      more

# every stack in the defs, in order; an exempt def is not read
def check.go(ds: List<&2, Calls.Def>, +path: String) -> List<&2, F.Finding>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Calls.Def{_name, +sig, body}, rest}:
      +more = check.go(rest, path)
      Lazy.stop(List<&2, F.Finding>, Calls.exempt(path, sig), more,
        _u => walk(flat(sig, flat(body, Tree.NNil{})), path, 0, False{}, more))

# the rule
def check(s: Src.Src) -> List<&2, F.Finding>:
  Src.Src{path, _text, _toks, tree, _bound, _items} = s
  check.go(Calls.defs(tree), path)
