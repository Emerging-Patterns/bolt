# `underflow` reports exactly one finding for each floor or test of 0 that is
# put on a U32 difference, on its word or its sign, and none for anything
# else; in a law file or a proof file none at all, so told a file's role by
# its name it finds what it finds.
#
# The shapes. A difference is `a - b` or `U32.sub(a, b)`, in any brackets, a
# and b one operand each (a number, a name, a call, or brackets that say their
# type) and not both numbers. The floor is `U32.max` of a difference and 0, in
# either order. The tests are `U32.is_lt` and `U32.is_ge` of a difference and
# 0, `U32.is_gt` and `U32.is_le` of 0 and a difference, and their signs `<`,
# `>=`, `>` and `<=` where the brackets round them say `: U32`. The finding
# names the line that was meant, with the source's own a and b.
#
# Proved in part. That each shape is reported is proved where a and b are two
# names, the difference written `(a - b : U32)` (`a - b` under a sign),
# `U32.sub(a, b)`, `((a - b) : U32)` or `((a - b : U32))`, and where one of
# them is a number, written the first way. Not proved for more brackets than
# those. Of a longer operand it is proved that it is read whole, and that the
# finding on a floor shows it. That nothing else is reported is proved for a
# tree that holds none of the five words and four signs, for whatever states
# or proves, and for the near misses below, not for every tree that holds one
# of the nine.
#
# Not a law here: that such a test has the one answer the finding gives, and
# that the floor it names is the difference where there is one and 0 where
# there is none. Those are facts about Base's U32, proved for every a and b
# when the rule was written (bend 2.0.41). Not proved either: that no comment
# or string changes a finding. The rule reads the tree, which holds no
# comment, and prints a string that stands in an operand with the rest of it
# (laws/CodeRulesIgnoreCommentsAndStrings.bend leaves the rule out).
import Base
import ../src/finding.bend as F
import ../src/paths.bend as Paths
import ../src/role.bend as Role
import ../src/src.bend as Src
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree
import ../src/syntax/bind.bend as Bind
import ../src/syntax/outline.bend as Outline
import ../src/rules/tokens.bend as T
import ../src/rules/calls.bend as Calls
import ../src/rules/correctness/underflow.bend as Underflow

# a token at no place in particular
def tok(k: Lex.TokKind, t: String) -> Lex.Tok:
  Lex.Tok{k, t, 0, 0}

# a name
def name(t: String) -> List<&2, Lex.Tok>:
  [tok(Lex.TName{}, t)]

# a number
def num(t: String) -> List<&2, Lex.Tok>:
  [tok(Lex.TNum{}, t)]

# `x op y`, the sign at a place
def signed(x: List<&2, Lex.Tok>, op: String, l: U32, c: U32, y: List<&2, Lex.Tok>) -> List<&2, Lex.Tok>:
  List.append(&2, Lex.Tok, x, tok(Lex.TSpace{}, " ") <> Lex.Tok{Lex.TOp{}, op, l, c} <> tok(Lex.TSpace{}, " ") <> y)

# `x - y`
def minus(x: List<&2, Lex.Tok>, y: List<&2, Lex.Tok>) -> List<&2, Lex.Tok>:
  signed(x, "-", 0, 0, y)

# `(x)`
def wrap(x: List<&2, Lex.Tok>) -> List<&2, Lex.Tok>:
  tok(Lex.TOpen{}, "(") <> List.append(&2, Lex.Tok, x, [tok(Lex.TClose{}, ")")])

# `(x : ty)`
def typed(x: List<&2, Lex.Tok>, ty: String) -> List<&2, Lex.Tok>:
  wrap(List.append(&2, Lex.Tok, x, [tok(Lex.TColon{}, ":"), tok(Lex.TUpper{}, ty)]))

# `f(x, y)`, the name at a place
def call(f: String, l: U32, c: U32, x: List<&2, Lex.Tok>, y: List<&2, Lex.Tok>) -> List<&2, Lex.Tok>:
  Lex.Tok{Lex.TDotted{}, f, l, c} <> wrap(List.append(&2, Lex.Tok, x, tok(Lex.TComma{}, ",") <> y))

# what the rule adds to more for a line of a def that reads as the tokens
def found(x: List<&2, Lex.Tok>, path: String, more: List<&2, F.Finding>) -> List<&2, F.Finding>:
  Underflow.walk(Tree.of_tokens(x), Tree.NNil{}, path, more)

# two operands that are not both numbers
type Two is Data:
  NameNum{a: String, b: String}
  NumName{a: String, b: String}
  NameName{a: String, b: String}

# their difference, `a - b`
def differ(t: Two) -> List<&2, Lex.Tok>:
  match t:
    case NameNum{a, b}:
      minus(name(a), num(b))
    case NumName{a, b}:
      minus(num(a), name(b))
    case NameName{a, b}:
      minus(name(a), name(b))

# the floor a finding names for them: b is read twice, but for a number a,
# where the line that reads it once will do
def floor(t: Two) -> String:
  match t:
    case NameNum{+a, +b}:
      "`(U32.max(" ++ a ++ ", " ++ b ++ ") - " ++ b ++ " : U32)`."
    case NumName{+a, +b}:
      "`(" ++ a ++ " - U32.min(" ++ b ++ ", " ++ a ++ ") : U32)`."
    case NameName{+a, +b}:
      "`(U32.max(" ++ a ++ ", " ++ b ++ ") - " ++ b ++ " : U32)`. That reads " ++ b
        ++ " twice: bind it with `+` on a line above first."

# what a finding on a floor of their difference says
def late(t: Two) -> String:
  "this floor comes too late: below 0 the difference has already wrapped to a huge number. Floor it first: " ++ floor(t)

# `U32.max` of a value and a limit, the limit first or second
def floored(first: Bool, x: List<&2, Lex.Tok>, limit: String, l: U32, c: U32) -> List<&2, Lex.Tok>:
  match first:
    case True{}:
      call("U32.max", l, c, num(limit), x)
    case False{}:
      call("U32.max", l, c, x, num(limit))

# LAW: a floor of 0 on a difference makes one finding, on the word, that
# names the floor taken first
law floor_reported:
  for first: Bool
  for t: Two
  for l: U32
  for c: U32
  for path: String
  for more: List<&2, F.Finding>
  {found(floored(first, typed(differ(t), "U32"), "0", l, c), path, more)
    == F.Finding{path, l, c, 7, "underflow", late(t)} <> more : List<&2, F.Finding>}

# the four tests of 0
type Test is Data:
  Lt{}
  Ge{}
  Gt{}
  Le{}

# a test's name, or its sign
def word(t: Test, sign: Bool) -> String:
  match t sign:
    case Lt{} False{}:
      "U32.is_lt"
    case Lt{} True{}:
      "<"
    case Ge{} False{}:
      "U32.is_ge"
    case Ge{} True{}:
      ">="
    case Gt{} False{}:
      "U32.is_gt"
    case Gt{} True{}:
      ">"
    case Le{} False{}:
      "U32.is_le"
    case Le{} True{}:
      "<="

# does the 0 stand first where the test has one answer? `0 > x` and `0 <= x`
def zero_first(t: Test) -> Bool:
  match t:
    case Lt{}:
      False{}
    case Ge{}:
      False{}
    case Gt{}:
      True{}
    case Le{}:
      True{}

# a test of x and a limit by its sign, the limit first or second
def bare(t: Test, first: Bool, x: List<&2, Lex.Tok>, limit: String, l: U32, c: U32) -> List<&2, Lex.Tok>:
  match first:
    case True{}:
      signed(num(limit), word(t, True{}), l, c, x)
    case False{}:
      signed(x, word(t, True{}), l, c, num(limit))

# the same by its sign, in brackets that say `: U32`, or by its name
def test(t: Test, sign: Bool, first: Bool, x: List<&2, Lex.Tok>, limit: String, l: U32, c: U32) -> List<&2, Lex.Tok>:
  match sign first:
    case True{} _:
      typed(bare(t, first, x, limit, l, c), "U32")
    case False{} True{}:
      call(word(t, False{}), l, c, num(limit), x)
    case False{} False{}:
      call(word(t, False{}), l, c, x, num(limit))

# a value as it stands under a test: bare by a sign, in brackets of its own
# that say `: U32` by a name
def under(sign: Bool, x: List<&2, Lex.Tok>) -> List<&2, Lex.Tok>:
  match sign:
    case True{}:
      x
    case False{}:
      typed(x, "U32")

# what a finding says of a test with one answer: the answer, and the test of
# x and y that was meant
def fixed(answer: String, w: String, x: String, y: String) -> String:
  "this is always " ++ answer ++ ": a U32 difference wraps, it is never below 0. Compare the two: `" ++ w ++ "(" ++ x
    ++ ", " ++ y ++ ")`."

# what a finding on a test of `a - b` says
def says(t: Test, a: String, b: String) -> String:
  match t:
    case Lt{}:
      fixed("False", "U32.is_lt", a, b)
    case Ge{}:
      fixed("True", "U32.is_ge", a, b)
    case Gt{}:
      fixed("False", "U32.is_gt", b, a)
    case Le{}:
      fixed("True", "U32.is_le", b, a)

# what a finding on a test of their difference says
def says.two(t: Test, d: Two) -> String:
  match d:
    case NameNum{a, b}:
      says(t, a, b)
    case NumName{a, b}:
      says(t, a, b)
    case NameName{a, b}:
      says(t, a, b)

# LAW: a test of a difference and 0 that has one answer makes one finding, on
# its name or its sign, that gives the answer and names the test of the two
law test_reported:
  for t: Test
  for sign: Bool
  for d: Two
  for l: U32
  for c: U32
  for path: String
  for more: List<&2, F.Finding>
  {found(test(t, sign, zero_first(t), under(sign, differ(d)), "0", l, c), path, more)
    == F.Finding{path, l, c, U32.from_nat(String.length(word(t, sign))), "underflow", says.two(t, d)} <> more
    : List<&2, F.Finding>}

# LAW: with its two sides the other way round a test can go either way
# (`a - b > 0`), and makes none
law turned_test_left:
  for t: Test
  for sign: Bool
  for a: String
  for b: String
  for l: U32
  for c: U32
  for path: String
  for more: List<&2, F.Finding>
  {found(test(t, sign, Bool.not(zero_first(t)), under(sign, minus(name(a), name(b))), "0", l, c), path, more) == more
    : List<&2, F.Finding>}

# brackets that say another type than U32, or none
def otherwise(nat: Bool, x: List<&2, Lex.Tok>) -> List<&2, Lex.Tok>:
  match nat:
    case True{}:
      typed(x, "Nat")
    case False{}:
      wrap(x)

# LAW: in such brackets a sign makes none: it may not be a U32's
law sign_needs_type:
  for t: Test
  for nat: Bool
  for a: String
  for b: String
  for l: U32
  for c: U32
  for path: String
  for more: List<&2, F.Finding>
  {found(otherwise(nat, bare(t, zero_first(t), minus(name(a), name(b)), "0", l, c)), path, more) == more
    : List<&2, F.Finding>}

# LAW: a limit other than the number 0 makes none, on a floor
law floor_needs_0:
  for first: Bool
  for t: Two
  for n: String
  for l: U32
  for c: U32
  for path: String
  for more: List<&2, F.Finding>
  for e: {String.eq(n, "0") == False{} : Bool}
  {found(floored(first, typed(differ(t), "U32"), n, l, c), path, more) == more : List<&2, F.Finding>}

# LAW: or in a test
law test_needs_0:
  for t: Test
  for sign: Bool
  for a: String
  for b: String
  for n: String
  for l: U32
  for c: U32
  for path: String
  for more: List<&2, F.Finding>
  for e: {String.eq(n, "0") == False{} : Bool}
  {found(test(t, sign, zero_first(t), under(sign, minus(name(a), name(b))), n, l, c), path, more) == more
    : List<&2, F.Finding>}

# the other ways to write a difference: `U32.sub(a, b)`, `((a - b) : U32)`,
# `((a - b : U32))`
type Spelled is Data:
  Called{}
  Inner{}
  Outer{}

# `a - b` written one of those ways
def spell(s: Spelled, a: String, b: String) -> List<&2, Lex.Tok>:
  match s:
    case Called{}:
      call("U32.sub", 0, 0, name(a), name(b))
    case Inner{}:
      typed(wrap(minus(name(a), name(b))), "U32")
    case Outer{}:
      wrap(typed(minus(name(a), name(b)), "U32"))

# LAW: however it is written, a floor reads a difference as `(a - b : U32)`
law difference_read:
  for first: Bool
  for s: Spelled
  for a: String
  for b: String
  for l: U32
  for c: U32
  for path: String
  for more: List<&2, F.Finding>
  {found(floored(first, spell(s, a, b), "0", l, c), path, more)
    == found(floored(first, typed(minus(name(a), name(b)), "U32"), "0", l, c), path, more) : List<&2, F.Finding>}

# LAW: and so does a test
law test_difference_read:
  for t: Test
  for sign: Bool
  for s: Spelled
  for a: String
  for b: String
  for l: U32
  for c: U32
  for path: String
  for more: List<&2, F.Finding>
  {found(test(t, sign, zero_first(t), spell(s, a, b), "0", l, c), path, more)
    == found(test(t, sign, zero_first(t), under(sign, minus(name(a), name(b))), "0", l, c), path, more)
    : List<&2, F.Finding>}

# what reads like one of the shapes and is none
type Miss is Data:
  Value{x: String}  # U32.max(x, 0)
  NamedLimit{a: String, b: String, x: String}  # U32.max((a - b : U32), x)
  Numbers{a: String, b: String}  # U32.max((5 - 3 : U32), 0)
  Sum{a: String, b: String}  # U32.max((a + b : U32), 0)
  CalledSum{a: String, b: String}  # U32.max(U32.add(a, b), 0)
  Three{a: String, b: String, d: String}  # U32.max((a - b - d : U32), 0)
  MoreAfter{a: String, b: String, d: String}  # U32.max((U32.sub(a, b) + d : U32), 0)
  MoreOutside{a: String, b: String, d: String}  # U32.max(((a - b : U32) + d : U32), 0)
  MoreLimit{a: String, b: String, d: String}  # (a - b < 0 + d : U32)
  Untyped{a: String, b: String, d: String}  # U32.max(((a + b) - d : U32), 0)
  BesideAnd{a: String, b: String, d: String}  # (a - b < 0 && d : U32)
  Uncalled{a: String, b: String}  # f(U32.max, (a - b : U32), 0)

# its tokens
def miss(m: Miss) -> List<&2, Lex.Tok>:
  match m:
    case Value{x}:
      floored(False{}, name(x), "0", 0, 0)
    case NamedLimit{a, b, x}:
      call("U32.max", 0, 0, typed(minus(name(a), name(b)), "U32"), name(x))
    case Numbers{a, b}:
      floored(False{}, typed(minus(num(a), num(b)), "U32"), "0", 0, 0)
    case Sum{a, b}:
      floored(False{}, typed(signed(name(a), "+", 0, 0, name(b)), "U32"), "0", 0, 0)
    case CalledSum{a, b}:
      floored(False{}, call("U32.add", 0, 0, name(a), name(b)), "0", 0, 0)
    case Three{a, b, d}:
      floored(False{}, typed(minus(minus(name(a), name(b)), name(d)), "U32"), "0", 0, 0)
    case MoreAfter{a, b, d}:
      floored(False{}, typed(signed(call("U32.sub", 0, 0, name(a), name(b)), "+", 0, 0, name(d)), "U32"), "0", 0, 0)
    case MoreOutside{a, b, d}:
      floored(False{}, typed(signed(typed(minus(name(a), name(b)), "U32"), "+", 0, 0, name(d)), "U32"), "0", 0, 0)
    case MoreLimit{a, b, d}:
      typed(signed(minus(name(a), name(b)), "<", 0, 0, signed(num("0"), "+", 0, 0, name(d))), "U32")
    case Untyped{a, b, d}:
      floored(False{}, typed(minus(wrap(signed(name(a), "+", 0, 0, name(b))), name(d)), "U32"), "0", 0, 0)
    case BesideAnd{a, b, d}:
      typed(signed(signed(minus(name(a), name(b)), "<", 0, 0, num("0")), "&&", 0, 0, name(d)), "U32")
    case Uncalled{a, b}:
      call("f", 0, 0, [tok(Lex.TDotted{}, "U32.max")],
        List.append(&2, Lex.Tok, typed(minus(name(a), name(b)), "U32"), tok(Lex.TComma{}, ",") <> num("0")))

# LAW: none of them makes a finding
law near_miss_left:
  for m: Miss
  for path: String
  for more: List<&2, F.Finding>
  {found(miss(m), path, more) == more : List<&2, F.Finding>}

# LAW: nor does a test of a sum, or of the difference of two numbers
law test_near_miss_left:
  for t: Test
  for sign: Bool
  for numbers: Bool
  for a: String
  for b: String
  for path: String
  for more: List<&2, F.Finding>
  {found(test(t, sign, zero_first(t), under(sign, Bool.pick(List<&2, Lex.Tok>, numbers, minus(num(a), num(b)),
    signed(name(a), "+", 0, 0, name(b)))), "0", 0, 0), path, more) == more : List<&2, F.Finding>}

# LAW: two checks beside each other make two findings, in order
law both_reported:
  for a: String
  for b: String
  for l: U32
  for c: U32
  for m: U32
  for d: U32
  for path: String
  for more: List<&2, F.Finding>
  {found(typed(signed(floored(False{}, typed(minus(name(a), num(b)), "U32"), "0", l, c), "+", 0, 0,
    floored(False{}, typed(minus(num(b), name(a)), "U32"), "0", m, d)), "U32"), path, more)
    == F.Finding{path, l, c, 7, "underflow", late(NameNum{a, b})}
      <> F.Finding{path, m, d, 7, "underflow", late(NumName{b, a})} <> more : List<&2, F.Finding>}

# a pair of brackets and what they hold
type Bracket is Data:
  Bracket{open: Lex.Tok, kids: Tree.Node, close: Maybe<&2, Lex.Tok>}

# brackets one after another, then the rest of a chain
def brackets(ps: List<&2, Bracket>, rest: Tree.Node) -> Tree.Node:
  match ps:
    case Nil{}:
      rest
    case Con{Bracket{o, kids, z}, more}:
      Tree.NCons{Tree.Group{o, kids, z}, brackets(more, rest)}

# LAW: a name and all the brackets after it are one operand, whatever they
# hold
law side_reads_call:
  for f: String
  for l: U32
  for c: U32
  for +ps: List<&2, Bracket>
  for next: Lex.Tok
  for rest: Tree.Node
  {Underflow.side(Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TDotted{}, f, l, c}},
    brackets(ps, Tree.NCons{Tree.Leaf{next}, rest})})
    == Some{Underflow.One{Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TDotted{}, f, l, c}}, brackets(ps, Tree.NNil{})},
      Tree.NCons{Tree.Leaf{next}, rest}}} : Maybe<&2, Underflow.One>}

# LAW: and so are brackets that say their type
law side_reads_typed_brackets:
  for o: Lex.Tok
  for +kids: Tree.Node
  for z: Maybe<&2, Lex.Tok>
  for rest: Tree.Node
  for e: {Calls.has_colon(kids) == True{} : Bool}
  {Underflow.side(Tree.NCons{Tree.Group{o, kids, z}, rest})
    == Some{Underflow.One{Tree.NCons{Tree.Group{o, kids, z}, Tree.NNil{}}, rest}} : Maybe<&2, Underflow.One>}

# an operand of several tokens: `f(x)`, or `(x : U32)`
type Long is Data:
  Call{x: String}
  Typed{x: String}

# its tokens
def long(o: Long) -> List<&2, Lex.Tok>:
  match o:
    case Call{x}:
      List.append(&2, Lex.Tok, name("f"), wrap(name(x)))
    case Typed{x}:
      typed(name(x), "U32")

# LAW: on either side of the `-` such an operand is read whole, and the
# finding shows it as `text` gives its tokens
law long_operand_shown:
  for first: Bool
  for o: Long
  for n: String
  for l: U32
  for c: U32
  for path: String
  for more: List<&2, F.Finding>
  {found(floored(False{}, typed(Bool.pick(List<&2, Lex.Tok>, first, minus(long(o), num(n)), minus(num(n), long(o))),
    "U32"), "0", l, c), path, more)
    == F.Finding{path, l, c, 7, "underflow", late(Bool.pick(Two, first, NameNum{Underflow.text(long(o)), n},
      NumName{n, Underflow.text(long(o))}))} <> more : List<&2, F.Finding>}

# LAW: the first token's text comes first
law text_shows_first:
  for k: Lex.TokKind
  for t: String
  for l: U32
  for c: U32
  for next: Lex.Tok
  for rest: List<&2, Lex.Tok>
  {Underflow.text(Lex.Tok{k, t, l, c} <> next <> rest)
    == t ++ Underflow.text.go(next <> rest, l, (c + T.width(t) : U32)) : String}

# LAW: a token that stands where the one before it ends follows it at once
law text_keeps_joined:
  for k: Lex.TokKind
  for t: String
  for l: U32
  for c: U32
  for rest: List<&2, Lex.Tok>
  for line: U32
  for col: U32
  for e: {Bool.and(U32.is_eq(l, line), U32.is_eq(c, col)) == True{} : Bool}
  {Underflow.text.go(Lex.Tok{k, t, l, c} <> rest, line, col) == t ++ Underflow.text.go(rest, l, (c + T.width(t) : U32))
    : String}

# LAW: and any other after one blank
law text_keeps_apart:
  for k: Lex.TokKind
  for t: String
  for l: U32
  for c: U32
  for rest: List<&2, Lex.Tok>
  for line: U32
  for col: U32
  for e: {Bool.and(U32.is_eq(l, line), U32.is_eq(c, col)) == False{} : Bool}
  {Underflow.text.go(Lex.Tok{k, t, l, c} <> rest, line, col)
    == " " ++ t ++ Underflow.text.go(rest, l, (c + T.width(t) : U32)) : String}

# LAW: the last token ends the text
law text_ends:
  for line: U32
  for col: U32
  {Underflow.text.go([], line, col) == "" : String}

# is a text one of the nine words and signs a finding can stand on?
def nine(+t: String) -> Bool:
  Bool.or(String.eq(t, "U32.max"), Bool.or(String.eq(t, "U32.is_lt"), Bool.or(String.eq(t, "U32.is_ge"),
    Bool.or(String.eq(t, "U32.is_gt"), Bool.or(String.eq(t, "U32.is_le"), Bool.or(String.eq(t, "<"),
      Bool.or(String.eq(t, ">="), Bool.or(String.eq(t, ">"), String.eq(t, "<=")))))))))

# does a tree hold a token that is?
def holds(n: Tree.Node) -> Bool:
  match n:
    case Tree.Leaf{Lex.Tok{_k, t, _l, _c}}:
      nine(t)
    case Tree.Group{_o, kids, _c}:
      holds(kids)
    case Tree.Stmt{_k, kids, body}:
      Bool.or(holds(kids), holds(body))
    case Tree.NCons{h, rest}:
      Bool.or(holds(h), holds(rest))
    case Tree.NNil{}:
      False{}

# LAW: a tree that holds none of the nine has no finding, whatever else it
# holds
law no_word_no_finding:
  for +n: Tree.Node
  for +e: {holds(n) == False{} : Bool}
  for +front: Tree.Node
  for +path: String
  for +more: List<&2, F.Finding>
  {Underflow.walk(n, front, path, more) == more : List<&2, F.Finding>}

# LAW: the brackets in a chain are each read, before what stands after them
law walk_reads_brackets:
  for o: Lex.Tok
  for kids: Tree.Node
  for z: Maybe<&2, Lex.Tok>
  for rest: Tree.Node
  for front: Tree.Node
  for path: String
  for more: List<&2, F.Finding>
  {Underflow.walk(Tree.NCons{Tree.Group{o, kids, z}, rest}, front, path, more)
    == Underflow.walk(Tree.Group{o, kids, z}, front, path, Underflow.walk(rest, Tree.NCons{Tree.Group{o, kids, z},
      front}, path, more)) : List<&2, F.Finding>}

# LAW: and so are the statements of a def, their own tokens before the lines
# under them
law walk_reads_statement:
  for k: Tree.StmtKind
  for kids: Tree.Node
  for body: Tree.Node
  for rest: Tree.Node
  for front: Tree.Node
  for path: String
  for more: List<&2, F.Finding>
  {Underflow.walk(Tree.NCons{Tree.Stmt{k, kids, body}, rest}, front, path, more)
    == Underflow.walk(kids, Tree.NNil{}, path, Underflow.walk(body, Tree.NNil{}, path,
      Underflow.walk(rest, Tree.NCons{Tree.Stmt{k, kids, body}, front}, path, more))) : List<&2, F.Finding>}

# LAW: a token that is none of the nine adds nothing and hides nothing: what
# stands after it is read. Only a `%` can hide it
law walk_passes_token:
  for +k: Lex.TokKind
  for +t: String
  for +l: U32
  for +c: U32
  for +rest: Tree.Node
  for +front: Tree.Node
  for +path: String
  for +more: List<&2, F.Finding>
  for e: {nine(t) == False{} : Bool}
  for d: {String.eq(t, "%") == False{} : Bool}
  {Underflow.walk(Tree.NCons{Tree.Leaf{Lex.Tok{k, t, l, c}}, rest}, front, path, more)
    == Underflow.walk(rest, Tree.NCons{Tree.Leaf{Lex.Tok{k, t, l, c}}, front}, path, more) : List<&2, F.Finding>}

# LAW: a `%` that opens a chain is a rewrite: nothing in the chain is reported
law rewrite_left:
  for l: U32
  for c: U32
  for rest: Tree.Node
  for path: String
  for more: List<&2, F.Finding>
  {Underflow.walk(Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TOp{}, "%", l, c}}, rest}, Tree.NNil{}, path, more) == more
    : List<&2, F.Finding>}

# LAW: after an operand it divides, and is passed like any other token
law walk_passes_remainder:
  for l: U32
  for c: U32
  for rest: Tree.Node
  for a: Tree.Node
  for front: Tree.Node
  for path: String
  for more: List<&2, F.Finding>
  {Underflow.walk(Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TOp{}, "%", l, c}}, rest}, Tree.NCons{a, front}, path, more)
    == Underflow.walk(rest, Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TOp{}, "%", l, c}}, Tree.NCons{a, front}}, path, more)
    : List<&2, F.Finding>}

# does a chain hold an `==` among its own nodes?
def equation(n: Tree.Node) -> Bool:
  match n:
    case Tree.NCons{h, rest}:
      Bool.or(String.eq(Calls.leaf.text(h), "=="), equation(rest))
    case _other:
      False{}

# the text that stands before brackets in their chain; "" where they open it
def before(front: Tree.Node) -> String:
  match front:
    case Tree.NCons{h, _rest}:
      Calls.leaf.text(h)
    case _other:
      ""

# do brackets hold a statement or a proof: `{.. == ..}`, or the arguments of
# an `Equal.` name or of `Empty.absurd`, the text before them?
def proof(+before: String, open: String, kids: Tree.Node) -> Bool:
  Bool.or(Bool.or(String.starts_with(before, "Equal."), String.eq(before, "Empty.absurd")),
    Bool.and(String.eq(open, "{"), equation(kids)))

# LAW: nothing in such brackets is reported: a proof means the term as it is
law proof_left:
  for o: Lex.TokKind
  for open: String
  for l: U32
  for c: U32
  for +kids: Tree.Node
  for z: Maybe<&2, Lex.Tok>
  for front: Tree.Node
  for path: String
  for more: List<&2, F.Finding>
  for e: {proof(before(front), open, kids) == True{} : Bool}
  {Underflow.walk(Tree.Group{Lex.Tok{o, open, l, c}, kids, z}, front, path, more) == more : List<&2, F.Finding>}

# LAW: what any others hold is read, as a chain of its own
law brackets_read:
  for o: Lex.TokKind
  for open: String
  for l: U32
  for c: U32
  for +kids: Tree.Node
  for z: Maybe<&2, Lex.Tok>
  for front: Tree.Node
  for path: String
  for more: List<&2, F.Finding>
  for e: {proof(before(front), open, kids) == False{} : Bool}
  {Underflow.walk(Tree.Group{Lex.Tok{o, open, l, c}, kids, z}, front, path, more)
    == Underflow.walk(kids, Tree.NNil{}, path, more) : List<&2, F.Finding>}

# LAW: a def that is a proof is passed over
law proof_def_left:
  for name: String
  for +sig: Tree.Node
  for body: Tree.Node
  for rest: List<&2, Calls.Def>
  for path: String
  for e: {Calls.proof(sig) == True{} : Bool}
  {Underflow.over(Calls.Def{name, sig, body} <> rest, path) == Underflow.over(rest, path) : List<&2, F.Finding>}

# LAW: any other is read whole, its header (which holds a body written on the
# same line) and the lines under it
law def_read:
  for name: String
  for +sig: Tree.Node
  for body: Tree.Node
  for rest: List<&2, Calls.Def>
  for path: String
  for e: {Calls.proof(sig) == False{} : Bool}
  {Underflow.over(Calls.Def{name, sig, body} <> rest, path)
    == Underflow.walk(sig, Tree.NNil{}, path, Underflow.walk(body, Tree.NNil{}, path, Underflow.over(rest, path)))
    : List<&2, F.Finding>}

# LAW: outside a LAWS.bend and a PROOF.bend the rule reads the source's defs
law check_reads_defs:
  for +path: String
  for text: String
  for toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for bound: Bind.Bound
  for items: List<&2, Outline.Item>
  for e: {Paths.is_law_file(path) == False{} : Bool}
  {Underflow.check(Src.Src{path, text, toks, tree, bound, items}) == Underflow.over(Calls.defs(tree), path)
    : List<&2, F.Finding>}

# LAW: the rule reports nothing in a LAWS.bend or a PROOF.bend, whatever the
# source holds
law underflow_exempt:
  for +path: String
  for text: String
  for toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for bound: Bind.Bound
  for items: List<&2, Outline.Item>
  for e: {Paths.is_law_file(path) == True{} : Bool}
  {Underflow.check(Src.Src{path, text, toks, tree, bound, items}) == Nil{} : List<&2, F.Finding>}

# LAW: told a file's role by its name, the rule finds what it finds
law role_underflow:
  for +path: String
  for +text: String
  for +toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for +bound: Bind.Bound
  for +items: List<&2, Outline.Item>
  {Underflow.check.role(Role.of_path(path), Src.Src{path, text, toks, tree, bound, items})
    == Underflow.check(Src.Src{path, text, toks, tree, bound, items}) : List<&2, F.Finding>}

# LAW: told a law file's or a proof file's role, it reports nothing
law role_underflow_exempt:
  for r: Role.Role
  for e: {Role.is_law_file(r) == True{} : Bool}
  for +path: String
  for +text: String
  for +toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for +bound: Bind.Bound
  for +items: List<&2, Outline.Item>
  {Underflow.check.role(r, Src.Src{path, text, toks, tree, bound, items}) == Nil{} : List<&2, F.Finding>}

# LAW: after the last def there is nothing more to find
law no_def_no_finding:
  for path: String
  {Underflow.over(Nil{}, path) == Nil{} : List<&2, F.Finding>}
