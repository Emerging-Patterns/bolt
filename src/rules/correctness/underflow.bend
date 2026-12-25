# rule underflow: a U32 difference floored at 0, or tested against 0, after it
# has wrapped. A U32 is never below 0: where a is below b, `(a - b : U32)`
# wraps, and `(3 - 5 : U32)` is 4294967294. So `U32.max((a - b : U32), 0)` is
# only the difference again, and `(a - b < 0 : U32)` is False for every a and
# b. The check comes too late, and bend says nothing.
#
# Over the tree of each def. A difference is `a - b` or `U32.sub(a, b)`, in
# any brackets, their `: U32` written or not, where a and b are one operand
# each (a number, a name, a call, or brackets that say their type) and not
# both numbers. One finding for each of these, on the word or the sign:
#   - `U32.max` of a difference and 0, in either order. It names the floor
#     that was meant, `(U32.max(a, b) - b : U32)`, or, where a is a number and
#     b is not, `(a - U32.min(b, a) : U32)`, which reads b once;
#   - `U32.is_lt` or `U32.is_ge` of a difference and 0, `U32.is_gt` or
#     `U32.is_le` of 0 and a difference; and the signs `<`, `>=`, `>` and
#     `<=` the same way round, where the test and its `: U32` are all that
#     the brackets hold. It names the test of a and b, `U32.is_lt(a, b)`.
#
# Left alone: a test the other way round (`(a - b > 0 : U32)` can fail), a
# limit other than the number 0, a floor on a value that is no difference,
# more than two operands (`a - b - c`), an operand in brackets that say no
# type (the line would need one there), a sign in brackets that say another
# type or none, or beside an `&&`, a `Nat`, whose difference stops at 0, and
# a 0 or a difference behind a name. A LAWS.bend or a PROOF.bend is exempt,
# and so is a `law`, a def that is a proof, and in any def what states or
# proves: `{a == b : T}`, a chain that opens with `%`, and the arguments of
# `Equal.*` and of `Empty.absurd`.
import Base
import ../../src.bend as Src
import ../../paths.bend as Paths
import ../../role.bend as Role
import ../../lazy/lazy.bend as Lazy
import ../../finding.bend as F
import ../../syntax/lex.bend as Lex
import ../../syntax/tree.bend as Tree
import ../tokens.bend as T
import ../calls.bend as Calls
import ../suspicious/empty.bend as Empty

# an operand, and the chain after it
type One is Data:
  One{side: Tree.Node, rest: Tree.Node}

# the two operands of a difference
type Diff is Data:
  Diff{a: Tree.Node, b: Tree.Node}

# does a chain end here, with its `: U32` or without?
def ended(n: Tree.Node) -> Bool:
  match n:
    case Tree.NNil{}:
      True{}
    case Tree.NCons{Tree.Leaf{Lex.Tok{_k, s, _l, _c}}, Tree.NCons{Tree.Leaf{Lex.Tok{_j, t, _m, _d}}, Tree.NNil{}}}:
      Bool.and(String.eq(s, ":"), String.eq(t, "U32"))
    case _other:
      False{}

# is an operand a number?
def number(n: Tree.Node) -> Bool:
  match n:
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TNum{}, _t, _l, _c}}, _rest}:
      True{}
    case _other:
      False{}

# a name's operand: the brackets a chain opens with join what stands before
# them (front, last first)
def side.call(n: Tree.Node, front: Tree.Node) -> One:
  match n:
    case Tree.NCons{Tree.Group{o, kids, c}, rest}:
      side.call(rest, Tree.NCons{Tree.Group{o, kids, c}, front})
    case other:
      One{Tree.reverse(front, Tree.NNil{}), other}

# the operand a chain opens with: a number, a name, a call, or brackets that
# say their type; none for anything else
def side(+n: Tree.Node) -> Maybe<&2, One>:
  match n:
    case Tree.NCons{Tree.Leaf{Lex.Tok{+k, t, l, c}}, rest}:
      Lazy.stop(Maybe<&2, One>, Bool.not(Bool.or(Lex.is_name(k), number(n))), None{},
        _u => Some{side.call(rest, Tree.NCons{Tree.Leaf{Lex.Tok{k, t, l, c}}, Tree.NNil{}})})
    case Tree.NCons{Tree.Group{o, +kids, c}, rest}:
      Bool.pick(Maybe<&2, One>, Calls.has_colon(kids),
        Some{One{Tree.NCons{Tree.Group{o, kids, c}, Tree.NNil{}}, rest}}, None{})
    case _other:
      None{}

# the second operand, when the chain ends after it
def two.last(a: Tree.Node, m: Maybe<&2, One>) -> Maybe<&2, Diff>:
  match m:
    case None{}:
      None{}
    case Some{One{b, rest}}:
      Bool.pick(Maybe<&2, Diff>, ended(rest), Some{Diff{a, b}}, None{})

# the second operand, when the separator follows the first
def two.next(m: Maybe<&2, One>, sep: String) -> Maybe<&2, Diff>:
  match m:
    case Some{One{a, Tree.NCons{Tree.Leaf{Lex.Tok{_k, t, _l, _c}}, rest}}}:
      Lazy.stop(Maybe<&2, Diff>, Bool.not(String.eq(t, sep)), None{}, _u => two.last(a, side(rest)))
    case _other:
      None{}

# the two operands of a chain that is `a sep b`
def two(n: Tree.Node, sep: String) -> Maybe<&2, Diff>:
  two.next(side(n), sep)

# the operands of a chain that is a difference, the brackets round it looked
# through
def diff(+n: Tree.Node) -> Maybe<&2, Diff>:
  match n:
    case Tree.NCons{Tree.Group{_o, kids, _c}, rest}:
      +inner = diff(kids)
      Maybe.or(&2, Diff, two(n, "-"), Bool.pick(Maybe<&2, Diff>, ended(rest), inner, None{}))
    case Tree.NCons{Tree.Leaf{Lex.Tok{_k, t, _l, _c}}, Tree.NCons{Tree.Group{_o, args, _e}, rest}}:
      Maybe.or(&2, Diff, two(n, "-"), Lazy.stop(Maybe<&2, Diff>,
        Bool.not(Bool.and(String.eq(t, "U32.sub"), ended(rest))), None{}, _u => two(args, ",")))
    case _other:
      two(n, "-")

# is a chain the number 0?
def zero(n: Tree.Node) -> Bool:
  match n:
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TNum{}, t, _l, _c}}, rest}:
      Bool.and(ended(rest), String.eq(t, "0"))
    case _other:
      False{}

# tokens as the source has them, the blanks between two as one: line and col
# are where the token before them ends
def text.go(toks: List<&2, Lex.Tok>, +line: U32, +col: U32) -> String:
  match toks:
    case Nil{}:
      ""
    case Con{Lex.Tok{_k, +t, +l, +c}, rest}:
      Bool.pick(String, Bool.and(U32.is_eq(l, line), U32.is_eq(c, col)), "", " ") ++ t
        ++ text.go(rest, l, (c + T.width(t) : U32))

# an operand's tokens as the source has them
def text(toks: List<&2, Lex.Tok>) -> String:
  match toks:
    case Nil{}:
      ""
    case Con{Lex.Tok{_k, t, _l, _c}, Nil{}}:
      t
    case Con{Lex.Tok{_k, +t, +l, +c}, rest}:
      t ++ text.go(rest, l, (c + T.width(t) : U32))

# the floor that was meant, by whether a and b are numbers
def floor(na: Bool, nb: Bool, +a: String, +b: String) -> String:
  match na nb:
    case True{} _:
      "`(" ++ a ++ " - U32.min(" ++ b ++ ", " ++ a ++ ") : U32)`."
    case False{} True{}:
      "`(U32.max(" ++ a ++ ", " ++ b ++ ") - " ++ b ++ " : U32)`."
    case False{} False{}:
      "`(U32.max(" ++ a ++ ", " ++ b ++ ") - " ++ b ++ " : U32)`. That reads " ++ b
        ++ " twice: bind it with `+` on a line above first."

# the one answer a test gives a difference and 0, when the 0 stands second or
# first; "" when it can give either, and for any other word
def answer(+w: String, first: Bool) -> String:
  match first:
    case False{}:
      Bool.pick(String, String.eq(w, "U32.is_lt"), "False", Bool.pick(String, String.eq(w, "U32.is_ge"), "True", ""))
    case True{}:
      Bool.pick(String, String.eq(w, "U32.is_gt"), "False", Bool.pick(String, String.eq(w, "U32.is_le"), "True", ""))

# what a finding on a test says: its answer, and the test that was meant, x
# and y in the places of the two it has; "" when it has no one answer
def say.test(+ans: String, w: String, x: String, y: String) -> String:
  Bool.pick(String, String.is_empty(ans), "",
    "this is always " ++ ans ++ ": a U32 difference wraps, it is never below 0. Compare the two: `" ++ w ++ "(" ++ x
      ++ ", " ++ y ++ ")`.")

# what is said of a word that is given a difference and 0, first when the 0
# stands first
def say.diff(+w: String, +first: Bool, m: Maybe<&2, Diff>) -> String:
  match m:
    case None{}:
      ""
    case Some{Diff{+na, +nb}}:
      +a = text(Tree.leaves(na))
      +b = text(Tree.leaves(nb))
      Bool.pick(String, Bool.and(number(na), number(nb)), "",
        Bool.pick(String, String.eq(w, "U32.max"),
          "this floor comes too late: below 0 the difference has already wrapped to a huge number. Floor it first: "
            ++ floor(number(na), number(nb), a, b),
          say.test(answer(w, first), w, Bool.pick(String, first, b, a), Bool.pick(String, first, a, b))))

# what is said of a word and its two sides; "" for nothing
def say(+w: String, sides: List<&2, Tree.Node>) -> String:
  match sides:
    case [+l, +r]:
      Lazy.either(String, zero(r), _u => say.diff(w, False{}, diff(l)),
        _v => Lazy.either(String, zero(l), _u => say.diff(w, True{}, diff(r)), _v => ""))
    case _other:
      ""

# a floor or a test, by its name?
def named(+t: String) -> Bool:
  Bool.or(String.eq(t, "U32.max"), Bool.or(String.eq(t, "U32.is_lt"), Bool.or(String.eq(t, "U32.is_ge"),
    Bool.or(String.eq(t, "U32.is_gt"), String.eq(t, "U32.is_le")))))

# the test a sign is over U32; "" for any other token
def sign(+t: String) -> String:
  Bool.pick(String, String.eq(t, "<"), "U32.is_lt", Bool.pick(String, String.eq(t, ">="), "U32.is_ge",
    Bool.pick(String, String.eq(t, ">"), "U32.is_gt", Bool.pick(String, String.eq(t, "<="), "U32.is_le", ""))))

# the floor or the test a token is, by its name or its sign; "" for neither
def word(+k: Lex.TokKind, +t: String) -> String:
  Lazy.stop(String, Bool.not(Bool.or(Empty.dotted(k), Calls.kind.oper(k))), "",
    _u => Bool.pick(String, named(t), t, sign(t)))

# the arguments of the brackets a chain opens with
def sides.call(rest: Tree.Node) -> List<&2, Tree.Node>:
  match rest:
    case Tree.NCons{Tree.Group{_o, kids, _c}, _more}:
      Calls.args(kids)
    case _other:
      []

# the two sides of a word: a call's arguments, or all that stands before a
# sign (front, last first) and after it, where the brackets say a type
def sides(call: Bool, front: Tree.Node, +rest: Tree.Node) -> List<&2, Tree.Node>:
  match call:
    case True{}:
      sides.call(rest)
    case False{}:
      Bool.pick(List<&2, Tree.Node>, Calls.has_colon(rest), [Tree.reverse(front, Tree.NNil{}), rest], [])

# what is said of a node, given what stands before it in its chain (last
# first) and after it; "" for nothing
def at(h: Tree.Node, front: Tree.Node, rest: Tree.Node) -> String:
  match h:
    case Tree.Leaf{Lex.Tok{+k, +t, _l, _c}}:
      +w = word(k, t)
      Lazy.stop(String, String.is_empty(w), "", _u => say(w, sides(Empty.dotted(k), front, rest)))
    case _other:
      ""

# the finding on a node, when something is said of it, before the rest
def hit.go(none: Bool, +h: Tree.Node, msg: String, path: String, more: List<&2, F.Finding>) -> List<&2, F.Finding>:
  match none:
    case True{}:
      more
    case False{}:
      F.Finding{path, Tree.line(h), Tree.col(h), T.width(Calls.leaf.text(h)), "underflow", msg} <> more

# the finding a node makes, if any, before the rest
def hit(h: Tree.Node, +msg: String, path: String, more: List<&2, F.Finding>) -> List<&2, F.Finding>:
  hit.go(String.is_empty(msg), h, msg, path, more)

# is a node the `%` of a rewrite, the first of its chain? After an operand it
# divides
def rewrites(h: Tree.Node, front: Tree.Node) -> Bool:
  match h front:
    case Tree.Leaf{Lex.Tok{k, t, _l, _c}} Tree.NNil{}:
      Bool.and(Calls.kind.oper(k), String.eq(t, "%"))
    case _other _some:
      False{}

# is the node before brackets a name whose arguments are proofs?
def lemma(front: Tree.Node) -> Bool:
  match front:
    case Tree.NCons{h, _rest}:
      +t = Calls.leaf.text(h)
      Bool.or(String.starts_with(t, "Equal."), String.eq(t, "Empty.absurd"))
    case _other:
      False{}

# does a chain hold an `==` among its own nodes?
def equates(n: Tree.Node) -> Bool:
  match n:
    case Tree.NCons{h, rest}:
      Lazy.or_else(String.eq(Calls.leaf.text(h), "=="), _u => equates(rest))
    case _other:
      False{}

# do brackets hold a proof or a statement, given what stands before them?
def proves(front: Tree.Node, o: Lex.Tok, kids: Tree.Node) -> Bool:
  Lex.Tok{_k, t, _l, _c} = o
  Bool.or(lemma(front), Lazy.and_then(String.eq(t, "{"), _u => equates(kids)))

# every such check of a tree, in order, before the rest; front is what stands
# before the node in its chain, last first
def walk(n: Tree.Node, +front: Tree.Node, +path: String, +more: List<&2, F.Finding>) -> List<&2, F.Finding>:
  match n:
    case Tree.NCons{+h, +rest}:
      Lazy.stop(List<&2, F.Finding>, rewrites(h, front), more,
        _u => hit(h, at(h, front, rest), path, walk(h, front, path, walk(rest, Tree.NCons{h, front}, path, more))))
    case Tree.Group{o, +kids, _c}:
      Lazy.stop(List<&2, F.Finding>, proves(front, o, kids), more, _u => walk(kids, Tree.NNil{}, path, more))
    case Tree.Stmt{_k, kids, body}:
      walk(kids, Tree.NNil{}, path, walk(body, Tree.NNil{}, path, more))
    case _other:
      more

# every such check among a file's defs, in order; a def that is a proof is
# passed over
def over(ds: List<&2, Calls.Def>, +path: String) -> List<&2, F.Finding>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Calls.Def{_name, +sig, +body}, rest}:
      +more = over(rest, path)
      Lazy.stop(List<&2, F.Finding>, Calls.proof(sig), more,
        _u => walk(sig, Tree.NNil{}, path, walk(body, Tree.NNil{}, path, more)))

# the rule
def check(s: Src.Src) -> List<&2, F.Finding>:
  Src.Src{+path, _text, _toks, tree, _bound, _items} = s
  Lazy.stop(List<&2, F.Finding>, Paths.is_law_file(path), [], _u => over(Calls.defs(tree), path))

# the rule, told the file's role (src/role.bend): a law or proof file is
# skipped
def check.role(r: Role.Role, s: Src.Src) -> List<&2, F.Finding>:
  Src.Src{path, _text, _toks, tree, _bound, _items} = s
  Lazy.stop(List<&2, F.Finding>, Role.is_law_file(r), [], _u => over(Calls.defs(tree), path))
