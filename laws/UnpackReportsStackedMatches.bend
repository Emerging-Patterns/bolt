# `unpack` reports exactly one finding, on the outermost `match`, for each
# stack of matches with one arm in a def that is not exempt (a law file, a
# proof file, a def that is a proof: src/rules/calls.bend's `exempt`), and
# none for anything else; in a LAWS.bend or a PROOF.bend none at all, so told
# a file's role by its name it finds what it finds.
#
# A def is read as its tokens in order, a bracket group as one. Where its
# lines break does not count, since bend takes a stack in almost any layout.
#
# A match with one arm is the run `match x: case P{..}:` or
# `match x: case (a, b):`, on one token (bend takes only a name there) and with
# a tuple of two parts or more, when that `case` is its first arm and it has no
# second. A stack is such a match whose arm opens with another one, right after
# the `:`. However deep it goes it is reported once: a match that opens the arm
# of a match with one arm is part of the stack around it.
#
# Whose arm a `case` is, its column says, as it does to bend:
# - the next `case` after a `match` is its first arm when it stands right of
#   the `case` the match is in the arm of. When not, that match has no arm (it
#   is on a type with no values), and the `case` belongs further out;
# - a later `case` at the column of the first, or right of it, is a second arm,
#   but not one at the column of the arms of a match that opened in between, or
#   right of those, which belongs to that match;
# - a `case` left of the first ends the match. So does a `def`, wherever it
#   stands on its line: bolt's tree reads a file whose defs are indented as one
#   def with the others under it.
#
# So these are none: a match with two arms or more, or with none, one on
# several values, one whose arm only names the value (`case n:`, `case _:`,
# `case (n):`; bend takes no let for the last), and one whose arm opens with
# anything else.
#
# Not a law here: that a let, `P{..} = x`, means the same as the match. It
# rests on how bend reads a destructuring let, as a match with one arm.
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
import ../src/rules/style/unpack.bend as Unpack

# is a node the keyword w?
def token(+n: Tree.Node, w: String) -> Bool:
  Bool.and(Bind.declared.key(n), String.eq(Calls.leaf.text(n), w))

# an arm starts at a node, or the next def
def begins(+n: Tree.Node) -> Bool:
  Bool.or(token(n, "case"), token(n, "def"))

# the column where it starts, a `def` left of every arm
def starts_at(+n: Tree.Node) -> U32:
  Bool.pick(U32, token(n, "def"), 0, Tree.col(n))

# is it a `:`?
def is_colon(n: Tree.Node) -> Bool:
  Calls.kind.leaf(~Calls.kind.colon, n)

# a tree's tokens in order, a bracket group as one, and then more
def in_order(n: Tree.Node, more: Tree.Node) -> Tree.Node:
  match n:
    case Tree.NNil{}:
      more
    case Tree.NCons{h, rest}:
      in_order(h, in_order(rest, more))
    case Tree.Stmt{_k, kids, body}:
      in_order(kids, in_order(body, more))
    case one:
      Tree.NCons{one, more}

# what follows the first `:`
def past(ts: Tree.Node) -> Tree.Node:
  match ts:
    case Tree.NCons{h, +rest}:
      Bool.pick(Tree.Node, is_colon(h), rest, past(rest))
    case _other:
      Tree.NNil{}

# a `:` first
def colon_first(n: Tree.Node) -> Bool:
  match n:
    case Tree.NCons{h, _rest}:
      is_colon(h)
    case _other:
      False{}

# `x:` first, x one token
def name_first(ts: Tree.Node) -> Bool:
  match ts:
    case Tree.NCons{Tree.Leaf{_x}, rest}:
      colon_first(rest)
    case _other:
      False{}

# `(a, b)`: a `(..)` group in two parts or more
def tuple_part(n: Tree.Node) -> Bool:
  match n:
    case Tree.Group{Lex.Tok{_k, o, _l, _c}, parts, _close}:
      Bool.and(String.eq(o, "("), Nat.is_gt(List.length(&2, Tree.Node, Calls.args(parts)), 1n))
    case _other:
      False{}

# `{..}` and a `:` first
def fields_first(n: Tree.Node) -> Bool:
  match n:
    case Tree.NCons{b, rest}:
      Bool.and(Tree.opens(b, "{"), colon_first(rest))
    case _other:
      False{}

# `case (a, b):` first, or `case P{..}:` whatever P is
def case_first(ts: Tree.Node) -> Bool:
  match ts:
    case Tree.NCons{a, Tree.NCons{p, +rest}}:
      Bool.and(token(a, "case"), Bool.or(Bool.and(tuple_part(p), colon_first(rest)), fields_first(rest)))
    case _other:
      False{}

# the column where the next arm starts, 0 when none does
def next_column(ts: Tree.Node) -> U32:
  match ts:
    case Tree.NCons{+t, rest}:
      Bool.pick(U32, begins(t), starts_at(t), next_column(rest))
    case _other:
      0

# the next arm to start left of column inner starts at column own or right of it
def back_to(ts: Tree.Node, +own: U32, +inner: U32) -> Bool:
  match ts:
    case Tree.NCons{+t, rest}:
      Bool.pick(Bool, Bool.and(begins(t), U32.is_lt(starts_at(t), inner)), U32.is_ge(starts_at(t), own),
        back_to(rest, own, inner))
    case _other:
      False{}

# a second arm comes after a first whose `case` stands at column own: the next
# arm to start, or past a match that opens before it the next one left of that
# match's arms, when it does not start left of own. A match whose next `case`
# is no further right than own has no arms to pass
def second_arm(ts: Tree.Node, +own: U32) -> Bool:
  match ts:
    case Tree.NCons{+t, +rest}:
      Bool.pick(Bool, begins(t), U32.is_ge(starts_at(t), own),
        Bool.pick(Bool, token(t, "match"), back_to(rest, own, U32.max(next_column(rest), (own + 1 : U32))),
          second_arm(rest, own)))
    case _other:
      False{}

# past the word `match`, a match with one arm: `x:`, such a case, right of
# column under, where the `case` around it stands, and no second arm
def one_arm(+ts: Tree.Node, +under: U32) -> Bool:
  +arm = past(ts)
  +own = Tree.col(arm)
  Bool.and(Bool.and(Bool.and(name_first(ts), case_first(arm)), U32.is_gt(own, under)),
    Bool.not(second_arm(past(arm), own)))

# an arm whose `case` stands at column own opens with a match with one arm
def arm_opens(ts: Tree.Node, +own: U32) -> Bool:
  match ts:
    case Tree.NCons{a, rest}:
      Bool.and(token(a, "match"), one_arm(rest, own))
    case _other:
      False{}

# past the word `match`, a match with one arm that opens with another
def stack(+ts: Tree.Node, +under: U32) -> Bool:
  +arm = past(ts)
  Bool.and(one_arm(ts, under), arm_opens(past(arm), Tree.col(arm)))

# the pattern of a case as the message shows it, its parts left out
def shown(ts: Tree.Node) -> String:
  match ts:
    case Tree.NCons{_case, Tree.NCons{Tree.Leaf{Lex.Tok{_k, p, _l, _c}}, _rest}}:
      p ++ "{..}"
    case _other:
      "(..)"

# the name a match is on, past the word `match`
def matched(ts: Tree.Node) -> String:
  match ts:
    case Tree.NCons{x, _rest}:
      Calls.leaf.text(x)
    case _other:
      ""

# the finding at a `match`, over the word's five chars, with the first let to
# write
def told(path: String, l: U32, c: U32, p: String, x: String) -> F.Finding:
  F.Finding{path, l, c, 5, "unpack",
    "This match has one arm, and so has the match in it; write them as lets, one under the other: `" ++ p ++ " = " ++ x
      ++ "` first."}

# a match that starts a stack is reported, before the rest
def reported(b: Bool, +t: Tree.Node, +ts: Tree.Node, path: String, more: List<&2, F.Finding>) -> List<&2, F.Finding>:
  match b:
    case True{}:
      told(path, Tree.line(t), Tree.col(t), shown(past(ts)), matched(ts)) <> more
    case False{}:
      more

# the findings of the stacks that start among these tokens, in order, before
# more. under is the column where the last arm started, and held says that the
# last `match` is a stack with the next, which then starts none
def stacks(ts: Tree.Node, +path: String, +under: U32, +held: Bool, more: List<&2, F.Finding>) -> List<&2, F.Finding>:
  match ts:
    case Tree.NCons{+t, +rest}:
      +m = token(t, "match")
      +s = Bool.and(m, stack(rest, under))
      reported(Bool.and(s, Bool.not(held)), t, rest, path,
        stacks(rest, path, Bool.pick(U32, begins(t), starts_at(t), under), Bool.pick(Bool, m, s, held), more))
    case _other:
      more

# the findings of the defs that are not exempt, each read whole, its header
# first
def stacks.defs(ds: List<&2, Calls.Def>, +path: String) -> List<&2, F.Finding>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Calls.Def{_name, +sig, body}, rest}:
      +more = stacks.defs(rest, path)
      Bool.pick(List<&2, F.Finding>, Calls.exempt(path, sig), more,
        stacks(in_order(sig, in_order(body, Tree.NNil{})), path, 0, False{}, more))

# a name before the rest of a line; its place does not matter here
def word(t: String, rest: Tree.Node) -> Tree.Node:
  Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TName{}, t, 0, 0}}, rest}

# a `:` before the rest of a line
def colon(rest: Tree.Node) -> Tree.Node:
  Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TColon{}, ":", 0, 0}}, rest}

# a group this bracket opens, before the rest of a line
def group(open: String, kids: Tree.Node, rest: Tree.Node) -> Tree.Node:
  Tree.NCons{Tree.Group{Lex.Tok{Lex.TOpen{}, open, 0, 0}, kids, None{}}, rest}

# `match x:` before the rest of its line, the word `match` at a place
def written.match(x: String, l: U32, c: U32, rest: Tree.Node) -> Tree.Node:
  Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TKey{}, "match", l, c}}, word(x, colon(rest))}

# `case P{..}:` before the rest of its line, the word `case` at a column
def written.case(c: U32, p: String, fields: Tree.Node, rest: Tree.Node) -> Tree.Node:
  Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TKey{}, "case", 0, c}}, word(p, group("{", fields, colon(rest)))}

# a line, what stands under it, and the lines after it
def line(k: Tree.StmtKind, kids: Tree.Node, body: Tree.Node, rest: Tree.Node) -> Tree.Node:
  Tree.NCons{Tree.Stmt{k, kids, body}, rest}

# a value in brackets, the end of a line
def result(v: Tree.Node) -> Tree.Node:
  group("(", v, Tree.NNil{})

# what the rule finds in a tree, before more
def found(n: Tree.Node, +path: String, more: List<&2, F.Finding>) -> List<&2, F.Finding>:
  Unpack.walk(Unpack.flat(n, Tree.NNil{}), path, 0, False{}, more)

# LAW: over a file the rule reports each stack in a def that is not exempt, on
# its outermost `match` and with the first let to write, and nothing else
law unpack_reports:
  for +path: String
  for text: String
  for toks: List<&2, Lex.Tok>
  for tree: Tree.Node
  for bound: Bind.Bound
  for items: List<&2, Outline.Item>
  {Unpack.check(Src.Src{path, text, toks, tree, bound, items}) == stacks.defs(Calls.defs(tree), path)
    : List<&2, F.Finding>}

# LAW: `match x:`, `case P{..}:`, `match y:` and `case Q{..}:`, each on a line
# under the one before, are reported once, on the outer `match`
law unpack_cites_match:
  for +x: String
  for +p: String
  for y: String
  for q: String
  for +l: U32
  for +c: U32
  for ly: U32
  for cy: U32
  for fields: Tree.Node
  for parts: Tree.Node
  for v: Tree.Node
  for +path: String
  for +more: List<&2, F.Finding>
  {found(
      line(Tree.STerm{}, written.match(x, l, c, Tree.NNil{}),
        line(Tree.SCase{}, written.case(5, p, fields, Tree.NNil{}),
          line(Tree.STerm{}, written.match(y, ly, cy, Tree.NNil{}),
            line(Tree.SCase{}, written.case(9, q, parts, Tree.NNil{}), result(v), Tree.NNil{}), Tree.NNil{}),
          Tree.NNil{}), Tree.NNil{}), path, more)
    == told(path, l, c, p ++ "{..}", x) <> more : List<&2, F.Finding>}

# LAW: so they are when all of it stands on one line, the first with a tuple,
# `case (a, b):`, which the let to write says
law unpack_cites_one_line:
  for +x: String
  for a: String
  for b: String
  for y: String
  for q: String
  for +l: U32
  for +c: U32
  for ly: U32
  for cy: U32
  for parts: Tree.Node
  for v: Tree.Node
  for +path: String
  for +more: List<&2, F.Finding>
  {found(
      written.match(x, l, c,
        Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TKey{}, "case", 0, 12}},
          group("(", word(a, Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TComma{}, ",", 0, 0}}, word(b, Tree.NNil{})}),
            colon(written.match(y, ly, cy, written.case(34, q, parts, result(v)))))}), path, more)
    == told(path, l, c, "(..)", x) <> more : List<&2, F.Finding>}

# LAW: a second arm on the line of the first, `case Q{..}: (..) case R{..}:
# (..)`, makes two arms, so there is no stack
law unpack_leaves_second_arm:
  for +x: String
  for +p: String
  for y: String
  for q: String
  for r: String
  for l: U32
  for c: U32
  for ly: U32
  for cy: U32
  for fields: Tree.Node
  for parts: Tree.Node
  for others: Tree.Node
  for v: Tree.Node
  for w: Tree.Node
  for +path: String
  for +more: List<&2, F.Finding>
  {found(
      written.match(x, l, c,
        written.case(5, p, fields,
          written.match(y, ly, cy,
            written.case(9, q, parts, group("(", v, written.case(24, r, others, result(w))))))), path, more)
    == more : List<&2, F.Finding>}

# LAW: nor is there one when the outer match has the second arm, wherever the
# lines break
law unpack_leaves_outer_arm:
  for +x: String
  for +p: String
  for y: String
  for q: String
  for r: String
  for l: U32
  for c: U32
  for ly: U32
  for cy: U32
  for fields: Tree.Node
  for parts: Tree.Node
  for others: Tree.Node
  for v: Tree.Node
  for w: Tree.Node
  for +path: String
  for +more: List<&2, F.Finding>
  {found(
      written.match(x, l, c,
        written.case(5, p, fields,
          written.match(y, ly, cy,
            written.case(9, q, parts, group("(", v, written.case(5, r, others, result(w))))))), path, more)
    == more : List<&2, F.Finding>}

# LAW: the rule reports nothing in a LAWS.bend or a PROOF.bend, whatever the
# source holds
law unpack_exempt:
  for +path: String
  for text: String
  for toks: List<&2, Lex.Tok>
  for tree: Tree.Node
  for bound: Bind.Bound
  for items: List<&2, Outline.Item>
  for +e: {Paths.is_law_file(path) == True{} : Bool}
  {Unpack.check(Src.Src{path, text, toks, tree, bound, items}) == Nil{} : List<&2, F.Finding>}

# LAW: the rule, which reports nothing in a law or proof file, told a file's
# role by its name finds what it finds
law role_unpack:
  for +path: String
  for +text: String
  for +toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for +bound: Bind.Bound
  for +items: List<&2, Outline.Item>
  {Role.skip(Role.of_path(path), _u => Unpack.check(Src.Src{path, text, toks, tree, bound, items}))
    == Unpack.check(Src.Src{path, text, toks, tree, bound, items}) : List<&2, F.Finding>}
