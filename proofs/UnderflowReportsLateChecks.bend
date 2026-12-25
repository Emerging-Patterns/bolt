# proofs of laws/UnderflowReportsLateChecks.bend
import Base
import ../src/finding.bend as F
import ../src/paths.bend as Paths
import ../src/role.bend as Role
import ../src/lazy/lazy.bend as Lazy
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree
import ../src/rules/tokens.bend as T
import ../src/rules/calls.bend as Calls
import ../src/rules/suspicious/empty.bend as Empty
import ../src/rules/correctness/underflow.bend as Underflow
import ../laws/UnderflowReportsLateChecks.bend as Laws
import ../laws/RoleLawFileNamed.bend as L1
import ./lemmas/BoolEmptiness.bend as M1

# underflow: a shape is read by evaluation, or from the one test it turns on.
# For the rest, a node that is none of the nine words has no message, so by
# induction a tree without one hands on what it is given.

# a node nothing is said of adds nothing
law uf.hit:
  for -h: Tree.Node
  for msg: String
  for -path: String
  for -more: List<&2, F.Finding>
  for e: {msg == "" : String}
  {Underflow.hit(h, msg, path, more) == more : List<&2, F.Finding>}

def uf.hit(h, msg, path, more, e):
  %Equal.sym(String, msg, "", e) : {Underflow.hit(h, _, path, more) == more : List<&2, F.Finding>}
  {==}

# a floor's or a test's name at a place
def uf.name(t: String, l: U32, c: U32) -> Tree.Node:
  Tree.Leaf{Lex.Tok{Lex.TDotted{}, t, l, c}}

# a test's sign at a place
def uf.sign(t: String, l: U32, c: U32) -> Tree.Node:
  Tree.Leaf{Lex.Tok{Lex.TOp{}, t, l, c}}

# nor does one whose message turns on a test that fails
law uf.limit:
  for -h: Tree.Node
  for z: Bool
  for -msg: String
  for -path: String
  for -more: List<&2, F.Finding>
  for e: {z == False{} : Bool}
  {Underflow.hit(h, Lazy.either(String, z, _u => msg, _v => ""), path, more) == more : List<&2, F.Finding>}

def uf.limit(h, z, msg, path, more, e):
  %Equal.sym(Bool, z, False{}, e) : {Underflow.hit(h, Lazy.either(String, _, _u => msg, _v => ""), path, more) == more
    : List<&2, F.Finding>}
  {==}

# a stop is what both of its branches are
law uf.stop:
  for c: Bool
  for -T: Data
  for -a: T
  for -x: T
  for e: {x == a : T}
  {Lazy.stop(T, c, a, _u => x) == a : T}

def uf.stop(c, _T, _a, _x, e):
  match c:
    case True{}:
      {==}
    case False{}:
      e

# neither side of a False `or` is True: the left
law uf.or_l:
  for a: Bool
  for -b: Bool
  for e: {Bool.or(a, b) == False{} : Bool}
  {a == False{} : Bool}

def uf.or_l(a, _b, e):
  match a:
    case False{}:
      {==}
    case True{}:
      e

# and the right
law uf.or_r:
  for a: Bool
  for -b: Bool
  for e: {Bool.or(a, b) == False{} : Bool}
  {b == False{} : Bool}

def uf.or_r(a, b, e):
  match a:
    case False{}:
      e
    case True{}:
      Empty.absurd({b == False{} : Bool}, M1.true_false(e))

# the nine tests of a text, all False: it names no floor and no test
law uf.nine:
  for a: Bool
  for b: Bool
  for c: Bool
  for d: Bool
  for f: Bool
  for g: Bool
  for h: Bool
  for i: Bool
  for j: Bool
  for -t: String
  for e: {Bool.or(a, Bool.or(b, Bool.or(c, Bool.or(d, Bool.or(f, Bool.or(g, Bool.or(h, Bool.or(i, j)))))))) == False{}
    : Bool}
  {Bool.pick(String, Bool.or(a, Bool.or(b, Bool.or(c, Bool.or(d, f)))), t,
    Bool.pick(String, g, "U32.is_lt", Bool.pick(String, h, "U32.is_ge", Bool.pick(String, i, "U32.is_gt",
      Bool.pick(String, j, "U32.is_le", ""))))) == "" : String}

def uf.nine(a, b, c, d, f, g, h, i, j, t, e):
  match a b c d f g h i j:
    case True{} _ _ _ _ _ _ _ _:
      Empty.absurd({t == "" : String}, M1.true_false(e))
    case False{} True{} _ _ _ _ _ _ _:
      Empty.absurd({t == "" : String}, M1.true_false(e))
    case False{} False{} True{} _ _ _ _ _ _:
      Empty.absurd({t == "" : String}, M1.true_false(e))
    case False{} False{} False{} True{} _ _ _ _ _:
      Empty.absurd({t == "" : String}, M1.true_false(e))
    case False{} False{} False{} False{} True{} _ _ _ _:
      Empty.absurd({t == "" : String}, M1.true_false(e))
    case False{} False{} False{} False{} False{} True{} _ _ _:
      Empty.absurd({"U32.is_lt" == "" : String}, M1.true_false(e))
    case False{} False{} False{} False{} False{} False{} True{} _ _:
      Empty.absurd({"U32.is_ge" == "" : String}, M1.true_false(e))
    case False{} False{} False{} False{} False{} False{} False{} True{} _:
      Empty.absurd({"U32.is_gt" == "" : String}, M1.true_false(e))
    case False{} False{} False{} False{} False{} False{} False{} False{} True{}:
      Empty.absurd({"U32.is_le" == "" : String}, M1.true_false(e))
    case False{} False{} False{} False{} False{} False{} False{} False{} False{}:
      {==}

# a text that is none of the nine is no floor and no test
law uf.word:
  for +k: Lex.TokKind
  for +t: String
  for e: {Laws.nine(t) == False{} : Bool}
  {Underflow.word(k, t) == "" : String}

def uf.word(k, t, e):
  uf.stop(Bool.not(Bool.or(Empty.dotted(k), Calls.kind.oper(k))), String, "",
    Bool.pick(String, Underflow.named(t), t, Underflow.sign(t)),
    uf.nine(String.eq(t, "U32.max"), String.eq(t, "U32.is_lt"), String.eq(t, "U32.is_ge"), String.eq(t, "U32.is_gt"),
      String.eq(t, "U32.is_le"), String.eq(t, "<"), String.eq(t, ">="), String.eq(t, ">"), String.eq(t, "<="), t, e))

# so nothing is said of a node that is none of them
law uf.at:
  for h: Tree.Node
  for -front: Tree.Node
  for -rest: Tree.Node
  for e: {Laws.holds(h) == False{} : Bool}
  {Underflow.at(h, front, rest) == "" : String}

def uf.at(h, front, rest, e):
  match h:
    case Tree.Leaf{Lex.Tok{+k, +t, l, c}}:
      %Equal.sym(String, Underflow.word(k, t), "", uf.word(k, t, e)) : {Lazy.stop(String, String.is_empty(_), "",
        _u => Underflow.say(_, Underflow.sides(Empty.dotted(k), front, rest))) == "" : String}
      {==}
    case Tree.Group{o, kids, c}:
      {==}
    case Tree.Stmt{k, kids, body}:
      {==}
    case Tree.NNil{}:
      {==}
    case Tree.NCons{x, y}:
      {==}

# an `and` is False when its right side is
law uf.and:
  for a: Bool
  for -b: Bool
  for e: {b == False{} : Bool}
  {Bool.and(a, b) == False{} : Bool}

def uf.and(a, _b, e):
  match a:
    case False{}:
      {==}
    case True{}:
      e

# a token that is no `%` opens no rewrite
law uf.rewrites:
  for k: Lex.TokKind
  for t: String
  for -l: U32
  for -c: U32
  for front: Tree.Node
  for e: {String.eq(t, "%") == False{} : Bool}
  {Underflow.rewrites(Tree.Leaf{Lex.Tok{k, t, l, c}}, front) == False{} : Bool}

def uf.rewrites(k, t, _l, _c, front, e):
  match front:
    case Tree.NNil{}:
      uf.and(Calls.kind.oper(k), String.eq(t, "%"), e)
    case Tree.Leaf{x}:
      {==}
    case Tree.Group{o, kids, z}:
      {==}
    case Tree.Stmt{j, kids, body}:
      {==}
    case Tree.NCons{x, y}:
      {==}

# an `or` that stops early is the plain one
law uf.or:
  for a: Bool
  for -b: Bool
  for -c: Bool
  for e: {b == c : Bool}
  {Lazy.or_else(a, _u => b) == Bool.or(a, c) : Bool}

def uf.or(a, _b, _c, e):
  match a:
    case True{}:
      {==}
    case False{}:
      e

# the rule's `==` search is the law's
law uf.equates:
  for n: Tree.Node
  {Underflow.equates(n) == Laws.equation(n) : Bool}

def uf.equates(n):
  match n:
    case Tree.NCons{h, +rest}:
      uf.or(String.eq(Calls.leaf.text(h), "=="), Underflow.equates(rest), Laws.equation(rest), uf.equates(rest))
    case Tree.Leaf{t}:
      {==}
    case Tree.Group{o, kids, z}:
      {==}
    case Tree.Stmt{k, kids, body}:
      {==}
    case Tree.NNil{}:
      {==}

# nor does an `and` that stops early differ
law uf.then:
  for a: Bool
  for -b: Bool
  for -c: Bool
  for e: {b == c : Bool}
  {Lazy.and_then(a, _u => b) == Bool.and(a, c) : Bool}

def uf.then(a, _b, _c, e):
  match a:
    case True{}:
      e
    case False{}:
      {==}

# nor do the two on what stands in curly brackets
law uf.braces:
  for open: String
  for +kids: Tree.Node
  {Lazy.and_then(String.eq(open, "{"), _u => Underflow.equates(kids))
    == Bool.and(String.eq(open, "{"), Laws.equation(kids)) : Bool}

def uf.braces(open, kids):
  uf.then(String.eq(open, "{"), Underflow.equates(kids), Laws.equation(kids), uf.equates(kids))

# the brackets the rule leaves alone are the law's
law uf.proves:
  for front: Tree.Node
  for -o: Lex.TokKind
  for +open: String
  for -l: U32
  for -c: U32
  for +kids: Tree.Node
  {Underflow.proves(front, Lex.Tok{o, open, l, c}, kids) == Laws.proof(Laws.before(front), open, kids) : Bool}

def uf.proves(front, _o, open, _l, _c, kids):
  match front:
    case Tree.NCons{+h, rest}:
      Equal.cong(Bool, Bool, z => Bool.or(Bool.or(String.starts_with(Calls.leaf.text(h), "Equal."),
        String.eq(Calls.leaf.text(h), "Empty.absurd")), z),
        Lazy.and_then(String.eq(open, "{"), _u => Underflow.equates(kids)),
        Bool.and(String.eq(open, "{"), Laws.equation(kids)), uf.braces(open, kids))
    case Tree.Leaf{t}:
      uf.braces(open, kids)
    case Tree.Group{p, inner, z}:
      uf.braces(open, kids)
    case Tree.Stmt{k, inner, body}:
      uf.braces(open, kids)
    case Tree.NNil{}:
      uf.braces(open, kids)

# the brackets after an operand's name join it, one by one
law uf.call:
  for ps: List<&2, Laws.Bracket>
  for -front: Tree.Node
  for -next: Lex.Tok
  for -rest: Tree.Node
  {Underflow.side.call(Laws.brackets(ps, Tree.NCons{Tree.Leaf{next}, rest}), front)
    == Underflow.One{Tree.reverse(front, Laws.brackets(ps, Tree.NNil{})), Tree.NCons{Tree.Leaf{next}, rest}}
    : Underflow.One}

def uf.call(ps, front, next, rest):
  match ps:
    case Nil{}:
      {==}
    case Con{Laws.Bracket{o, kids, z}, more}:
      uf.call(more, Tree.NCons{Tree.Group{o, kids, z}, front}, next, rest)

def Laws.floor_reported(first, t, _l, _c, _path, _more):
  match first t:
    case True{} Laws.NameNum{a, b}:
      {==}
    case True{} Laws.NumName{a, b}:
      {==}
    case True{} Laws.NameName{a, b}:
      {==}
    case False{} Laws.NameNum{a, b}:
      {==}
    case False{} Laws.NumName{a, b}:
      {==}
    case False{} Laws.NameName{a, b}:
      {==}

def Laws.test_reported(t, sign, d, _l, _c, _path, _more):
  match t sign d:
    case Laws.Lt{} True{} Laws.NameNum{a, b}:
      {==}
    case Laws.Lt{} True{} Laws.NumName{a, b}:
      {==}
    case Laws.Lt{} True{} Laws.NameName{a, b}:
      {==}
    case Laws.Lt{} False{} Laws.NameNum{a, b}:
      {==}
    case Laws.Lt{} False{} Laws.NumName{a, b}:
      {==}
    case Laws.Lt{} False{} Laws.NameName{a, b}:
      {==}
    case Laws.Ge{} True{} Laws.NameNum{a, b}:
      {==}
    case Laws.Ge{} True{} Laws.NumName{a, b}:
      {==}
    case Laws.Ge{} True{} Laws.NameName{a, b}:
      {==}
    case Laws.Ge{} False{} Laws.NameNum{a, b}:
      {==}
    case Laws.Ge{} False{} Laws.NumName{a, b}:
      {==}
    case Laws.Ge{} False{} Laws.NameName{a, b}:
      {==}
    case Laws.Gt{} True{} Laws.NameNum{a, b}:
      {==}
    case Laws.Gt{} True{} Laws.NumName{a, b}:
      {==}
    case Laws.Gt{} True{} Laws.NameName{a, b}:
      {==}
    case Laws.Gt{} False{} Laws.NameNum{a, b}:
      {==}
    case Laws.Gt{} False{} Laws.NumName{a, b}:
      {==}
    case Laws.Gt{} False{} Laws.NameName{a, b}:
      {==}
    case Laws.Le{} True{} Laws.NameNum{a, b}:
      {==}
    case Laws.Le{} True{} Laws.NumName{a, b}:
      {==}
    case Laws.Le{} True{} Laws.NameName{a, b}:
      {==}
    case Laws.Le{} False{} Laws.NameNum{a, b}:
      {==}
    case Laws.Le{} False{} Laws.NumName{a, b}:
      {==}
    case Laws.Le{} False{} Laws.NameName{a, b}:
      {==}

def Laws.turned_test_left(t, sign, _a, _b, _l, _c, _path, _more):
  match t sign:
    case Laws.Lt{} True{}:
      {==}
    case Laws.Lt{} False{}:
      {==}
    case Laws.Ge{} True{}:
      {==}
    case Laws.Ge{} False{}:
      {==}
    case Laws.Gt{} True{}:
      {==}
    case Laws.Gt{} False{}:
      {==}
    case Laws.Le{} True{}:
      {==}
    case Laws.Le{} False{}:
      {==}

def Laws.sign_needs_type(t, nat, _a, _b, _l, _c, _path, _more):
  match t nat:
    case Laws.Lt{} True{}:
      {==}
    case Laws.Lt{} False{}:
      {==}
    case Laws.Ge{} True{}:
      {==}
    case Laws.Ge{} False{}:
      {==}
    case Laws.Gt{} True{}:
      {==}
    case Laws.Gt{} False{}:
      {==}
    case Laws.Le{} True{}:
      {==}
    case Laws.Le{} False{}:
      {==}

def Laws.difference_read(first, s, _a, _b, _l, _c, _path, _more):
  match first s:
    case True{} Laws.Called{}:
      {==}
    case True{} Laws.Inner{}:
      {==}
    case True{} Laws.Outer{}:
      {==}
    case False{} Laws.Called{}:
      {==}
    case False{} Laws.Inner{}:
      {==}
    case False{} Laws.Outer{}:
      {==}

def Laws.test_difference_read(t, sign, s, _a, _b, _l, _c, _path, _more):
  match t sign s:
    case Laws.Lt{} True{} Laws.Called{}:
      {==}
    case Laws.Lt{} True{} Laws.Inner{}:
      {==}
    case Laws.Lt{} True{} Laws.Outer{}:
      {==}
    case Laws.Lt{} False{} Laws.Called{}:
      {==}
    case Laws.Lt{} False{} Laws.Inner{}:
      {==}
    case Laws.Lt{} False{} Laws.Outer{}:
      {==}
    case Laws.Ge{} True{} Laws.Called{}:
      {==}
    case Laws.Ge{} True{} Laws.Inner{}:
      {==}
    case Laws.Ge{} True{} Laws.Outer{}:
      {==}
    case Laws.Ge{} False{} Laws.Called{}:
      {==}
    case Laws.Ge{} False{} Laws.Inner{}:
      {==}
    case Laws.Ge{} False{} Laws.Outer{}:
      {==}
    case Laws.Gt{} True{} Laws.Called{}:
      {==}
    case Laws.Gt{} True{} Laws.Inner{}:
      {==}
    case Laws.Gt{} True{} Laws.Outer{}:
      {==}
    case Laws.Gt{} False{} Laws.Called{}:
      {==}
    case Laws.Gt{} False{} Laws.Inner{}:
      {==}
    case Laws.Gt{} False{} Laws.Outer{}:
      {==}
    case Laws.Le{} True{} Laws.Called{}:
      {==}
    case Laws.Le{} True{} Laws.Inner{}:
      {==}
    case Laws.Le{} True{} Laws.Outer{}:
      {==}
    case Laws.Le{} False{} Laws.Called{}:
      {==}
    case Laws.Le{} False{} Laws.Inner{}:
      {==}
    case Laws.Le{} False{} Laws.Outer{}:
      {==}

def Laws.near_miss_left(m, _path, _more):
  match m:
    case Laws.Value{x}:
      {==}
    case Laws.NamedLimit{a, b, x}:
      {==}
    case Laws.Numbers{a, b}:
      {==}
    case Laws.Sum{a, b}:
      {==}
    case Laws.CalledSum{a, b}:
      {==}
    case Laws.Three{a, b, d}:
      {==}
    case Laws.MoreAfter{a, b, d}:
      {==}
    case Laws.MoreOutside{a, b, d}:
      {==}
    case Laws.MoreLimit{a, b, d}:
      {==}
    case Laws.Untyped{a, b, d}:
      {==}
    case Laws.BesideAnd{a, b, d}:
      {==}
    case Laws.Uncalled{a, b}:
      {==}

def Laws.test_near_miss_left(t, sign, numbers, _a, _b, _path, _more):
  match t sign numbers:
    case Laws.Lt{} True{} True{}:
      {==}
    case Laws.Lt{} True{} False{}:
      {==}
    case Laws.Lt{} False{} True{}:
      {==}
    case Laws.Lt{} False{} False{}:
      {==}
    case Laws.Ge{} True{} True{}:
      {==}
    case Laws.Ge{} True{} False{}:
      {==}
    case Laws.Ge{} False{} True{}:
      {==}
    case Laws.Ge{} False{} False{}:
      {==}
    case Laws.Gt{} True{} True{}:
      {==}
    case Laws.Gt{} True{} False{}:
      {==}
    case Laws.Gt{} False{} True{}:
      {==}
    case Laws.Gt{} False{} False{}:
      {==}
    case Laws.Le{} True{} True{}:
      {==}
    case Laws.Le{} True{} False{}:
      {==}
    case Laws.Le{} False{} True{}:
      {==}
    case Laws.Le{} False{} False{}:
      {==}

def Laws.both_reported(_a, _b, _l, _c, _m, _d, _path, _more):
  {==}

def Laws.side_reads_call(f, l, c, ps, next, rest):
  Equal.cong(Underflow.One, Maybe<&2, Underflow.One>, z => Some{z},
    Underflow.side.call(Laws.brackets(ps, Tree.NCons{Tree.Leaf{next}, rest}),
      Tree.NCons{uf.name(f, l, c), Tree.NNil{}}),
    Underflow.One{Tree.NCons{uf.name(f, l, c), Laws.brackets(ps, Tree.NNil{})}, Tree.NCons{Tree.Leaf{next}, rest}},
    uf.call(ps, Tree.NCons{uf.name(f, l, c), Tree.NNil{}}, next, rest))

def Laws.long_operand_shown(first, o, _n, _l, _c, _path, _more):
  match first o:
    case True{} Laws.Call{x}:
      {==}
    case True{} Laws.Typed{x}:
      {==}
    case False{} Laws.Call{x}:
      {==}
    case False{} Laws.Typed{x}:
      {==}

def Laws.text_shows_first(_k, _t, _l, _c, _next, _rest):
  {==}

def Laws.text_ends(_line, _col):
  {==}

def Laws.walk_reads_brackets(_o, _kids, _z, _rest, _front, _path, _more):
  {==}

def Laws.walk_reads_statement(_k, _kids, _body, _rest, _front, _path, _more):
  {==}

def Laws.rewrite_left(_l, _c, _rest, _path, _more):
  {==}

def Laws.walk_passes_remainder(_l, _c, _rest, _a, _front, _path, _more):
  {==}

def Laws.floor_needs_0(first, t, n, l, c, path, more, e):
  match first t:
    case True{} Laws.NameNum{a, b}:
      uf.limit(uf.name("U32.max", l, c), String.eq(n, "0"), Laws.late(Laws.NameNum{a, b}), path, more, e)
    case True{} Laws.NumName{a, b}:
      uf.limit(uf.name("U32.max", l, c), String.eq(n, "0"), Laws.late(Laws.NumName{a, b}), path, more, e)
    case True{} Laws.NameName{a, b}:
      uf.limit(uf.name("U32.max", l, c), String.eq(n, "0"), Laws.late(Laws.NameName{a, b}), path, more, e)
    case False{} Laws.NameNum{a, b}:
      uf.limit(uf.name("U32.max", l, c), String.eq(n, "0"), Laws.late(Laws.NameNum{a, b}), path, more, e)
    case False{} Laws.NumName{a, b}:
      uf.limit(uf.name("U32.max", l, c), String.eq(n, "0"), Laws.late(Laws.NumName{a, b}), path, more, e)
    case False{} Laws.NameName{a, b}:
      uf.limit(uf.name("U32.max", l, c), String.eq(n, "0"), Laws.late(Laws.NameName{a, b}), path, more, e)

def Laws.test_needs_0(t, sign, a, b, n, l, c, path, more, e):
  match t sign:
    case Laws.Lt{} True{}:
      uf.limit(uf.sign("<", l, c), String.eq(n, "0"), Laws.says(Laws.Lt{}, a, b), path, more, e)
    case Laws.Lt{} False{}:
      uf.limit(uf.name("U32.is_lt", l, c), String.eq(n, "0"), Laws.says(Laws.Lt{}, a, b), path, more, e)
    case Laws.Ge{} True{}:
      uf.limit(uf.sign(">=", l, c), String.eq(n, "0"), Laws.says(Laws.Ge{}, a, b), path, more, e)
    case Laws.Ge{} False{}:
      uf.limit(uf.name("U32.is_ge", l, c), String.eq(n, "0"), Laws.says(Laws.Ge{}, a, b), path, more, e)
    case Laws.Gt{} True{}:
      uf.limit(uf.sign(">", l, c), String.eq(n, "0"), Laws.says(Laws.Gt{}, a, b), path, more, e)
    case Laws.Gt{} False{}:
      uf.limit(uf.name("U32.is_gt", l, c), String.eq(n, "0"), Laws.says(Laws.Gt{}, a, b), path, more, e)
    case Laws.Le{} True{}:
      uf.limit(uf.sign("<=", l, c), String.eq(n, "0"), Laws.says(Laws.Le{}, a, b), path, more, e)
    case Laws.Le{} False{}:
      uf.limit(uf.name("U32.is_le", l, c), String.eq(n, "0"), Laws.says(Laws.Le{}, a, b), path, more, e)

def Laws.side_reads_typed_brackets(o, kids, z, rest, e):
  Equal.cong(Bool, Maybe<&2, Underflow.One>, y => Bool.pick(Maybe<&2, Underflow.One>, y,
    Some{Underflow.One{Tree.NCons{Tree.Group{o, kids, z}, Tree.NNil{}}, rest}}, None{}), Calls.has_colon(kids), True{},
    e)

def Laws.text_keeps_joined(_k, t, l, c, rest, line, col, e):
  Equal.cong(Bool, String,
    z => Bool.pick(String, z, "", " ") ++ t ++ Underflow.text.go(rest, l, (c + T.width(t) : U32)),
    Bool.and(U32.is_eq(l, line), U32.is_eq(c, col)), True{}, e)

def Laws.text_keeps_apart(_k, t, l, c, rest, line, col, e):
  Equal.cong(Bool, String,
    z => Bool.pick(String, z, "", " ") ++ t ++ Underflow.text.go(rest, l, (c + T.width(t) : U32)),
    Bool.and(U32.is_eq(l, line), U32.is_eq(c, col)), False{}, e)

def Laws.no_word_no_finding(n, e, front, path, more):
  match n:
    case Tree.Leaf{t}:
      {==}
    case Tree.Group{+o, +kids, z}:
      +under = Underflow.walk(kids, Tree.NNil{}, path, more)
      uf.stop(Underflow.proves(front, o, kids), List<&2, F.Finding>, more, under,
        Laws.no_word_no_finding(kids, e, Tree.NNil{}, path, more))
    case Tree.Stmt{k, +kids, +body}:
      +under = Underflow.walk(body, Tree.NNil{}, path, more)
      Equal.trans(List<&2, F.Finding>, Underflow.walk(kids, Tree.NNil{}, path, under), under, more,
        Laws.no_word_no_finding(kids, uf.or_l(Laws.holds(kids), Laws.holds(body), e), Tree.NNil{}, path, under),
        Laws.no_word_no_finding(body, uf.or_r(Laws.holds(kids), Laws.holds(body), e), Tree.NNil{}, path, more))
    case Tree.NNil{}:
      {==}
    case Tree.NCons{+h, +rest}:
      +after = Underflow.walk(rest, Tree.NCons{h, front}, path, more)
      +here = Underflow.walk(h, front, path, after)
      +at = Underflow.at(h, front, rest)
      +el = uf.or_l(Laws.holds(h), Laws.holds(rest), e)
      uf.stop(Underflow.rewrites(h, front), List<&2, F.Finding>, more, Underflow.hit(h, at, path, here),
        Equal.trans(List<&2, F.Finding>, Underflow.hit(h, at, path, here), here, more,
          uf.hit(h, at, path, here, uf.at(h, front, rest, el)),
          Equal.trans(List<&2, F.Finding>, here, after, more, Laws.no_word_no_finding(h, el, front, path, after),
            Laws.no_word_no_finding(rest, uf.or_r(Laws.holds(h), Laws.holds(rest), e), Tree.NCons{h, front}, path,
              more))))

def Laws.walk_passes_token(k, t, l, c, rest, front, path, more, e, d):
  +h : Tree.Node = Tree.Leaf{Lex.Tok{k, t, l, c}}
  +after = Underflow.walk(rest, Tree.NCons{h, front}, path, more)
  +here = Underflow.hit(h, Underflow.at(h, front, rest), path, after)
  Equal.trans(List<&2, F.Finding>, Underflow.walk(Tree.NCons{h, rest}, front, path, more), here, after,
    Equal.cong(Bool, List<&2, F.Finding>, z => Lazy.stop(List<&2, F.Finding>, z, more, _u => here),
      Underflow.rewrites(h, front), False{}, uf.rewrites(k, t, l, c, front, d)),
    uf.hit(h, Underflow.at(h, front, rest), path, after, uf.at(h, front, rest, e)))

def Laws.proof_left(o, open, l, c, kids, _z, front, path, more, e):
  Equal.cong(Bool, List<&2, F.Finding>,
    y => Lazy.stop(List<&2, F.Finding>, y, more, _u => Underflow.walk(kids, Tree.NNil{}, path, more)),
    Underflow.proves(front, Lex.Tok{o, open, l, c}, kids), True{},
    Equal.trans(Bool, Underflow.proves(front, Lex.Tok{o, open, l, c}, kids),
      Laws.proof(Laws.before(front), open, kids), True{}, uf.proves(front, o, open, l, c, kids), e))

def Laws.brackets_read(o, open, l, c, kids, _z, front, path, more, e):
  Equal.cong(Bool, List<&2, F.Finding>,
    y => Lazy.stop(List<&2, F.Finding>, y, more, _u => Underflow.walk(kids, Tree.NNil{}, path, more)),
    Underflow.proves(front, Lex.Tok{o, open, l, c}, kids), False{},
    Equal.trans(Bool, Underflow.proves(front, Lex.Tok{o, open, l, c}, kids),
      Laws.proof(Laws.before(front), open, kids), False{}, uf.proves(front, o, open, l, c, kids), e))

def Laws.proof_def_left(_name, sig, body, rest, path, e):
  Equal.cong(Bool, List<&2, F.Finding>, z => Lazy.stop(List<&2, F.Finding>, z, Underflow.over(rest, path),
    _u => Underflow.walk(sig, Tree.NNil{}, path, Underflow.walk(body, Tree.NNil{}, path, Underflow.over(rest, path)))),
    Calls.proof(sig), True{}, e)

def Laws.def_read(_name, sig, body, rest, path, e):
  Equal.cong(Bool, List<&2, F.Finding>, z => Lazy.stop(List<&2, F.Finding>, z, Underflow.over(rest, path),
    _u => Underflow.walk(sig, Tree.NNil{}, path, Underflow.walk(body, Tree.NNil{}, path, Underflow.over(rest, path)))),
    Calls.proof(sig), False{}, e)

def Laws.check_reads_defs(path, _text, _toks, tree, _bound, _items, e):
  Equal.cong(Bool, List<&2, F.Finding>,
    z => Lazy.stop(List<&2, F.Finding>, z, [], _u => Underflow.over(Calls.defs(tree), path)),
    Paths.is_law_file(path), False{}, e)

def Laws.underflow_exempt(path, _text, _toks, tree, _bound, _items, e):
  Equal.cong(Bool, List<&2, F.Finding>,
    z => Lazy.stop(List<&2, F.Finding>, z, [], _u => Underflow.over(Calls.defs(tree), path)),
    Paths.is_law_file(path), True{}, e)

def Laws.role_underflow(path, _text, _toks, tree, _bound, _items):
  Equal.cong(Bool, List<&2, F.Finding>,
    z => Lazy.stop(List<&2, F.Finding>, z, [], _u => Underflow.over(Calls.defs(tree), path)),
    Role.is_law_file(Role.of_path(path)), Paths.is_law_file(path), L1.role_law_file_named(path))

def Laws.role_underflow_exempt(r, e, path, _text, _toks, tree, _bound, _items):
  Equal.cong(Bool, List<&2, F.Finding>,
    z => Lazy.stop(List<&2, F.Finding>, z, [], _u => Underflow.over(Calls.defs(tree), path)),
    Role.is_law_file(r), True{}, e)

def Laws.no_def_no_finding(_path):
  {==}
