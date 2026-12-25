# proofs of laws/UnpackReportsStackedMatches.bend
import Base
import ../src/finding.bend as F
import ../src/paths.bend as Paths
import ../src/src.bend as Src
import ../src/lazy/lazy.bend as Lazy
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree
import ../src/rules/calls.bend as Calls
import ../src/rules/style/unpack.bend as Unpack
import ../laws/UnpackReportsStackedMatches.bend as Laws
import ./lemmas/HoleEarlyAnd.bend as M2
import ./lemmas/LawFileExemptions.bend as M1

# unpack: the law spells the shape out again, so each of the rule's tests is
# first shown to answer as the law's does, a constructor at a time; then the
# walk gives the law's findings, token by token.

# an early choice is the plain one, when what each branch gives is
law un.turn:
  for -A: Type
  for b: Bool
  for -x: A
  for -y: A
  for -v: A
  for -w: A
  for ex: {x == v : A}
  for ey: {y == w : A}
  {Lazy.either(A, b, _u => x, _u => y) == Bool.pick(A, b, v, w) : A}

def un.turn(_A, b, _x, _y, _v, _w, ex, ey):
  match b:
    case True{}:
      ex
    case False{}:
      ey

# one tree before another: the second is the law's, then the first is
law un.flat.two:
  for +a: Tree.Node
  for +x: Tree.Node
  for +y: Tree.Node
  for e: {x == y : Tree.Node}
  for f: {Unpack.flat(a, y) == Laws.in_order(a, y) : Tree.Node}
  {Unpack.flat(a, x) == Laws.in_order(a, y) : Tree.Node}

def un.flat.two(a, x, y, e, f):
  Equal.trans(Tree.Node, Unpack.flat(a, x), Unpack.flat(a, y), Laws.in_order(a, y),
    Equal.cong(Tree.Node, Tree.Node, z => Unpack.flat(a, z), x, y, e), f)

# the tokens in order are the law's
law un.flat:
  for n: Tree.Node
  for +more: Tree.Node
  {Unpack.flat(n, more) == Laws.in_order(n, more) : Tree.Node}

def un.flat(n, more):
  match n:
    case Tree.Leaf{_t}:
      {==}
    case Tree.Group{_o, _g, _e}:
      {==}
    case Tree.NNil{}:
      {==}
    case Tree.NCons{+h, +rest}:
      un.flat.two(h, Unpack.flat(rest, more), Laws.in_order(rest, more), un.flat(rest, more),
        un.flat(h, Laws.in_order(rest, more)))
    case Tree.Stmt{_k, +kids, +body}:
      un.flat.two(kids, Unpack.flat(body, more), Laws.in_order(body, more), un.flat(body, more),
        un.flat(kids, Laws.in_order(body, more)))

# what follows the first `:` is the law's
law un.past:
  for ts: Tree.Node
  {Unpack.after(ts) == Laws.past(ts) : Tree.Node}

def un.past(ts):
  match ts:
    case Tree.Leaf{_t}:
      {==}
    case Tree.Group{_o, _g, _e}:
      {==}
    case Tree.Stmt{_k, _s, _b}:
      {==}
    case Tree.NNil{}:
      {==}
    case Tree.NCons{+h, +rest}:
      un.turn(Tree.Node, Laws.is_colon(h), rest, Unpack.after(rest), rest, Laws.past(rest), {==}, un.past(rest))

# and the `:` a chain opens with
law un.colon:
  for n: Tree.Node
  {Unpack.colon(n) == Laws.colon_first(n) : Bool}

def un.colon(n):
  match n:
    case Tree.Leaf{_t}:
      {==}
    case Tree.Group{_o, _g, _e}:
      {==}
    case Tree.Stmt{_k, _s, _b}:
      {==}
    case Tree.NNil{}:
      {==}
    case Tree.NCons{_h, _r}:
      {==}

# and `x:`
law un.name:
  for ts: Tree.Node
  {Unpack.on_one(ts) == Laws.name_first(ts) : Bool}

def un.name(ts):
  match ts:
    case Tree.Leaf{_t}:
      {==}
    case Tree.Group{_o, _g, _e}:
      {==}
    case Tree.Stmt{_k, _s, _b}:
      {==}
    case Tree.NNil{}:
      {==}
    case Tree.NCons{Tree.Leaf{_x}, +rest}:
      un.colon(rest)
    case Tree.NCons{Tree.Group{_o, _g, _e}, _r}:
      {==}
    case Tree.NCons{Tree.Stmt{_k, _s, _b}, _r}:
      {==}
    case Tree.NCons{Tree.NNil{}, _r}:
      {==}
    case Tree.NCons{Tree.NCons{_h, _t}, _r}:
      {==}

# and a tuple
law un.tuple:
  for n: Tree.Node
  {Unpack.tuple(n) == Laws.tuple_part(n) : Bool}

def un.tuple(n):
  match n:
    case Tree.Leaf{_t}:
      {==}
    case Tree.Group{Lex.Tok{_k, _o, _l, _c}, _g, _e}:
      {==}
    case Tree.Stmt{_k, _s, _b}:
      {==}
    case Tree.NNil{}:
      {==}
    case Tree.NCons{_h, _r}:
      {==}

# and a constructor's fields
law un.fields:
  for n: Tree.Node
  {Unpack.fields(n) == Laws.fields_first(n) : Bool}

def un.fields(n):
  match n:
    case Tree.Leaf{_t}:
      {==}
    case Tree.Group{_o, _g, _e}:
      {==}
    case Tree.Stmt{_k, _s, _b}:
      {==}
    case Tree.NNil{}:
      {==}
    case Tree.NCons{+g, +rest}:
      Equal.cong(Bool, Bool, z => Bool.and(Tree.opens(g, "{"), z), Unpack.colon(rest), Laws.colon_first(rest),
        un.colon(rest))

# and a case that takes a value apart: its two shapes and the `:` one by one
law un.case:
  for line: Tree.Node
  {Unpack.apart(line) == Laws.case_first(line) : Bool}

def un.case(line):
  match line:
    case Tree.Leaf{_t}:
      {==}
    case Tree.Group{_o, _g, _e}:
      {==}
    case Tree.Stmt{_k, _s, _b}:
      {==}
    case Tree.NNil{}:
      {==}
    case Tree.NCons{_w, Tree.Leaf{_t}}:
      {==}
    case Tree.NCons{_w, Tree.Group{_o, _g, _e}}:
      {==}
    case Tree.NCons{_w, Tree.Stmt{_k, _s, _b}}:
      {==}
    case Tree.NCons{_w, Tree.NNil{}}:
      {==}
    case Tree.NCons{+w, Tree.NCons{+p, +rest}}:
      +t = Laws.token(w, "case")
      +a = Unpack.tuple(p)
      +b = Unpack.colon(rest)
      +c = Unpack.fields(rest)
      +la = Laws.tuple_part(p)
      +lb = Laws.colon_first(rest)
      +lc = Laws.fields_first(rest)
      Equal.trans(Bool, Bool.and(t, Bool.or(Bool.and(a, b), c)), Bool.and(t, Bool.or(Bool.and(la, b), c)),
        Bool.and(t, Bool.or(Bool.and(la, lb), lc)),
        Equal.cong(Bool, Bool, z => Bool.and(t, Bool.or(Bool.and(z, b), c)), a, la, un.tuple(p)),
        Equal.trans(Bool, Bool.and(t, Bool.or(Bool.and(la, b), c)), Bool.and(t, Bool.or(Bool.and(la, lb), c)),
          Bool.and(t, Bool.or(Bool.and(la, lb), lc)),
          Equal.cong(Bool, Bool, z => Bool.and(t, Bool.or(Bool.and(la, z), c)), b, lb, un.colon(rest)),
          Equal.cong(Bool, Bool, z => Bool.and(t, Bool.or(Bool.and(la, lb), z)), c, lc, un.fields(rest))))

# and the column of the next `case`
law un.next:
  for ts: Tree.Node
  {Unpack.next(ts) == Laws.next_column(ts) : U32}

def un.next(ts):
  match ts:
    case Tree.Leaf{_t}:
      {==}
    case Tree.Group{_o, _g, _e}:
      {==}
    case Tree.Stmt{_k, _s, _b}:
      {==}
    case Tree.NNil{}:
      {==}
    case Tree.NCons{+t, +rest}:
      +at = Laws.starts_at(t)
      un.turn(U32, Laws.begins(t), at, Unpack.next(rest), at, Laws.next_column(rest), {==},
        un.next(rest))

# and the next one left of a column
law un.back:
  for ts: Tree.Node
  for +own: U32
  for +inner: U32
  {Unpack.between(ts, own, inner) == Laws.back_to(ts, own, inner) : Bool}

def un.back(ts, own, inner):
  match ts:
    case Tree.Leaf{_t}:
      {==}
    case Tree.Group{_o, _g, _e}:
      {==}
    case Tree.Stmt{_k, _s, _b}:
      {==}
    case Tree.NNil{}:
      {==}
    case Tree.NCons{+t, +rest}:
      +at = Laws.starts_at(t)
      un.turn(Bool, Bool.and(Laws.begins(t), U32.is_lt(at, inner)), U32.is_ge(at, own),
        Unpack.between(rest, own, inner), U32.is_ge(at, own), Laws.back_to(rest, own, inner), {==},
        un.back(rest, own, inner))

# and a second arm
law un.second:
  for ts: Tree.Node
  for +own: U32
  {Unpack.second(ts, own) == Laws.second_arm(ts, own) : Bool}

def un.second(ts, own):
  match ts:
    case Tree.Leaf{_t}:
      {==}
    case Tree.Group{_o, _g, _e}:
      {==}
    case Tree.Stmt{_k, _s, _b}:
      {==}
    case Tree.NNil{}:
      {==}
    case Tree.NCons{+t, +rest}:
      +i = U32.max(Unpack.next(rest), (own + 1 : U32))
      +j = U32.max(Laws.next_column(rest), (own + 1 : U32))
      +ge = U32.is_ge(Laws.starts_at(t), own)
      +opened = Lazy.either(Bool, Laws.token(t, "match"), _u => Unpack.between(rest, own, i),
        _u => Unpack.second(rest, own))
      un.turn(Bool, Laws.begins(t), ge, opened, ge,
        Bool.pick(Bool, Laws.token(t, "match"), Laws.back_to(rest, own, j), Laws.second_arm(rest, own)), {==},
        un.turn(Bool, Laws.token(t, "match"), Unpack.between(rest, own, i), Unpack.second(rest, own),
          Laws.back_to(rest, own, j), Laws.second_arm(rest, own),
          Equal.trans(Bool, Unpack.between(rest, own, i), Unpack.between(rest, own, j), Laws.back_to(rest, own, j),
            Equal.cong(U32, Bool, z => Unpack.between(rest, own, U32.max(z, (own + 1 : U32))), Unpack.next(rest),
              Laws.next_column(rest), un.next(rest)), un.back(rest, own, j)), un.second(rest, own)))

# four tests in a row, three of them the law's one by one
law un.tests:
  for +a: Bool
  for +b: Bool
  for +c: Bool
  for +d: Bool
  for +g: Bool
  for +s: Bool
  for +t: Bool
  for ea: {a == b : Bool}
  for ec: {c == d : Bool}
  for es: {s == t : Bool}
  {Lazy.and_then(Bool.and(Bool.and(a, c), g), _u => Bool.not(s))
    == Bool.and(Bool.and(Bool.and(b, d), g), Bool.not(t)) : Bool}

def un.tests(a, b, c, d, g, s, t, ea, ec, es):
  +r = Bool.not(t)
  Equal.trans(Bool, Lazy.and_then(Bool.and(Bool.and(a, c), g), _u => Bool.not(s)),
    Bool.and(Bool.and(Bool.and(a, c), g), r), Bool.and(Bool.and(Bool.and(b, d), g), r),
    M2.hole.and(Bool.and(Bool.and(a, c), g), Bool.not(s), r, Equal.cong(Bool, Bool, z => Bool.not(z), s, t, es)),
    Equal.trans(Bool, Bool.and(Bool.and(Bool.and(a, c), g), r), Bool.and(Bool.and(Bool.and(b, c), g), r),
      Bool.and(Bool.and(Bool.and(b, d), g), r),
      Equal.cong(Bool, Bool, z => Bool.and(Bool.and(Bool.and(z, c), g), r), a, b, ea),
      Equal.cong(Bool, Bool, z => Bool.and(Bool.and(Bool.and(b, z), g), r), c, d, ec)))

# the rule's test for one arm, what follows the `:` of the `match` given
def un.lone(ts: Tree.Node, +arm: Tree.Node, under: U32) -> Bool:
  Lazy.and_then(Bool.and(Bool.and(Unpack.on_one(ts), Unpack.apart(arm)), U32.is_gt(Tree.col(arm), under)),
    _u => Bool.not(Unpack.second(Unpack.after(arm), Tree.col(arm))))

# and a match with one arm: what follows its `:` first, then each test
law un.one:
  for +ts: Tree.Node
  for +under: U32
  {Unpack.lone(ts, under) == Laws.one_arm(ts, under) : Bool}

def un.one(ts, under):
  +a = Laws.past(ts)
  +own = Tree.col(a)
  +g = U32.is_gt(own, under)
  +n = Laws.name_first(ts)
  +s = Laws.second_arm(Laws.past(a), own)
  Equal.trans(Bool, Unpack.lone(ts, under), un.lone(ts, a, under), Laws.one_arm(ts, under),
    Equal.cong(Tree.Node, Bool, z => un.lone(ts, z, under), Unpack.after(ts), a, un.past(ts)),
    un.tests(Unpack.on_one(ts), n, Unpack.apart(a), Laws.case_first(a), g, Unpack.second(Unpack.after(a), own), s,
      un.name(ts), un.case(a),
      Equal.trans(Bool, Unpack.second(Unpack.after(a), own), Unpack.second(Laws.past(a), own), s,
        Equal.cong(Tree.Node, Bool, z => Unpack.second(z, own), Unpack.after(a), Laws.past(a), un.past(a)),
        un.second(Laws.past(a), own))))

# and an arm that opens with one
law un.opens:
  for ts: Tree.Node
  for +own: U32
  {Unpack.opens(ts, own) == Laws.arm_opens(ts, own) : Bool}

def un.opens(ts, own):
  match ts:
    case Tree.Leaf{_t}:
      {==}
    case Tree.Group{_o, _g, _e}:
      {==}
    case Tree.Stmt{_k, _s, _b}:
      {==}
    case Tree.NNil{}:
      {==}
    case Tree.NCons{+w, +rest}:
      M2.hole.and(Laws.token(w, "match"), Unpack.lone(rest, own), Laws.one_arm(rest, own), un.one(rest, own))

# the rule's test for a stack, what follows the `:` of the `match` given
def un.far(ts: Tree.Node, +arm: Tree.Node, under: U32) -> Bool:
  Lazy.and_then(Unpack.lone(ts, under), _u => Unpack.opens(Unpack.after(arm), Tree.col(arm)))

# and a stack
law un.stack:
  for +ts: Tree.Node
  for +under: U32
  {Unpack.stacked(ts, under) == Laws.stack(ts, under) : Bool}

def un.stack(ts, under):
  +a = Laws.past(ts)
  +own = Tree.col(a)
  +one = Laws.one_arm(ts, under)
  +last = Laws.arm_opens(Laws.past(a), own)
  Equal.trans(Bool, Unpack.stacked(ts, under), un.far(ts, a, under), Laws.stack(ts, under),
    Equal.cong(Tree.Node, Bool, z => un.far(ts, z, under), Unpack.after(ts), a, un.past(ts)),
    Equal.trans(Bool, un.far(ts, a, under), Bool.and(Unpack.lone(ts, under), last), Bool.and(one, last),
      M2.hole.and(Unpack.lone(ts, under), Unpack.opens(Unpack.after(a), own), last,
        Equal.trans(Bool, Unpack.opens(Unpack.after(a), own), Unpack.opens(Laws.past(a), own), last,
          Equal.cong(Tree.Node, Bool, z => Unpack.opens(z, own), Unpack.after(a), Laws.past(a), un.past(a)),
          un.opens(Laws.past(a), own))),
      Equal.cong(Bool, Bool, z => Bool.and(z, last), Unpack.lone(ts, under), one, un.one(ts, under))))

# the pattern a finding shows is the law's
law un.pattern:
  for ts: Tree.Node
  {Unpack.pattern(ts) == Laws.shown(ts) : String}

def un.pattern(ts):
  match ts:
    case Tree.Leaf{_t}:
      {==}
    case Tree.Group{_o, _g, _e}:
      {==}
    case Tree.Stmt{_k, _s, _b}:
      {==}
    case Tree.NNil{}:
      {==}
    case Tree.NCons{_w, Tree.Leaf{_t}}:
      {==}
    case Tree.NCons{_w, Tree.Group{_o, _g, _e}}:
      {==}
    case Tree.NCons{_w, Tree.Stmt{_k, _s, _b}}:
      {==}
    case Tree.NCons{_w, Tree.NNil{}}:
      {==}
    case Tree.NCons{_w, Tree.NCons{Tree.Leaf{Lex.Tok{_k, _p, _l, _c}}, _r}}:
      {==}
    case Tree.NCons{_w, Tree.NCons{Tree.Group{_o, _g, _e}, _r}}:
      {==}
    case Tree.NCons{_w, Tree.NCons{Tree.Stmt{_k, _s, _b}, _r}}:
      {==}
    case Tree.NCons{_w, Tree.NCons{Tree.NNil{}, _r}}:
      {==}
    case Tree.NCons{_w, Tree.NCons{Tree.NCons{_h, _t}, _r}}:
      {==}

# and the name
law un.value:
  for ts: Tree.Node
  {Unpack.value(ts) == Laws.matched(ts) : String}

def un.value(ts):
  match ts:
    case Tree.Leaf{_t}:
      {==}
    case Tree.Group{_o, _g, _e}:
      {==}
    case Tree.Stmt{_k, _s, _b}:
      {==}
    case Tree.NNil{}:
      {==}
    case Tree.NCons{_h, _r}:
      {==}

# so a match that starts a stack is reported as the law says
law un.hit:
  for ok: Bool
  for +t: Tree.Node
  for +ts: Tree.Node
  for +path: String
  for +more: List<&2, F.Finding>
  {Unpack.hit(ok, t, ts, path, more) == Laws.reported(ok, t, ts, path, more) : List<&2, F.Finding>}

def un.hit(ok, t, ts, path, more):
  match ok:
    case True{}:
      +l = Tree.line(t)
      +c = Tree.col(t)
      +p = Unpack.pattern(Unpack.after(ts))
      +q = Laws.shown(Laws.past(ts))
      +x = Unpack.value(ts)
      +y = Laws.matched(ts)
      Equal.trans(List<&2, F.Finding>, Laws.told(path, l, c, p, x) <> more, Laws.told(path, l, c, q, x) <> more,
        Laws.told(path, l, c, q, y) <> more,
        Equal.cong(String, List<&2, F.Finding>, z => Laws.told(path, l, c, z, x) <> more, p, q,
          Equal.trans(String, p, Unpack.pattern(Laws.past(ts)), q,
            Equal.cong(Tree.Node, String, z => Unpack.pattern(z), Unpack.after(ts), Laws.past(ts), un.past(ts)),
            un.pattern(Laws.past(ts)))),
        Equal.cong(String, List<&2, F.Finding>, z => Laws.told(path, l, c, q, z) <> more, x, y, un.value(ts)))
    case False{}:
      {==}

# what one `match` adds before what follows it, s saying whether it is a stack
def un.told(
  +s: Bool,
  +held: Bool,
  m: Bool,
  +t: Tree.Node,
  +ts: Tree.Node,
  +path: String,
  under: U32,
  more: List<&2, F.Finding>
) -> List<&2, F.Finding>:
  Laws.reported(Bool.and(s, Bool.not(held)), t, ts, path,
    Laws.stacks(ts, path, under, Bool.pick(Bool, m, s, held), more))

# over any tokens, the walk gives the law's findings
law un.walk:
  for ts: Tree.Node
  for +path: String
  for +under: U32
  for +held: Bool
  for +more: List<&2, F.Finding>
  {Unpack.walk(ts, path, under, held, more) == Laws.stacks(ts, path, under, held, more) : List<&2, F.Finding>}

def un.walk(ts, path, under, held, more):
  match ts:
    case Tree.Leaf{_t}:
      {==}
    case Tree.Group{_o, _g, _e}:
      {==}
    case Tree.Stmt{_k, _s, _b}:
      {==}
    case Tree.NNil{}:
      {==}
    case Tree.NCons{+t, +rest}:
      +m = Laws.token(t, "match")
      +s = Lazy.and_then(m, _u => Unpack.stacked(rest, under))
      +r = Bool.and(m, Laws.stack(rest, under))
      +u = Bool.pick(U32, Laws.begins(t), Laws.starts_at(t), under)
      +h = Bool.pick(Bool, m, s, held)
      +ok = Bool.and(s, Bool.not(held))
      +tl = Unpack.walk(rest, path, u, h, more)
      +sl = Laws.stacks(rest, path, u, h, more)
      Equal.trans(List<&2, F.Finding>, Unpack.hit(ok, t, rest, path, tl), un.told(s, held, m, t, rest, path, u, more),
        un.told(r, held, m, t, rest, path, u, more),
        Equal.trans(List<&2, F.Finding>, Unpack.hit(ok, t, rest, path, tl), Unpack.hit(ok, t, rest, path, sl),
          un.told(s, held, m, t, rest, path, u, more),
          Equal.cong(List<&2, F.Finding>, List<&2, F.Finding>, z => Unpack.hit(ok, t, rest, path, z), tl, sl,
            un.walk(rest, path, u, h, more)), un.hit(ok, t, rest, path, sl)),
        Equal.cong(Bool, List<&2, F.Finding>, z => un.told(z, held, m, t, rest, path, u, more), s, r,
          M2.hole.and(m, Unpack.stacked(rest, under), Laws.stack(rest, under), un.stack(rest, under))))

# a def that is exempt adds nothing, any other the findings in its tokens
law un.step:
  for x: Bool
  for +sig: Tree.Node
  for +body: Tree.Node
  for +path: String
  for +more: List<&2, F.Finding>
  for +m: List<&2, F.Finding>
  for ih: {more == m : List<&2, F.Finding>}
  {Lazy.stop(List<&2, F.Finding>, x, more,
      _u => Unpack.walk(Unpack.flat(sig, Unpack.flat(body, Tree.NNil{})), path, 0, False{}, more))
    == Bool.pick(List<&2, F.Finding>, x, m,
      Laws.stacks(Laws.in_order(sig, Laws.in_order(body, Tree.NNil{})), path, 0, False{}, m)) : List<&2, F.Finding>}

def un.step(x, sig, body, path, more, m, ih):
  match x:
    case True{}:
      ih
    case False{}:
      +ts = Unpack.flat(sig, Unpack.flat(body, Tree.NNil{}))
      +rs = Laws.in_order(sig, Laws.in_order(body, Tree.NNil{}))
      Equal.trans(List<&2, F.Finding>, Unpack.walk(ts, path, 0, False{}, more), Laws.stacks(ts, path, 0, False{}, more),
        Laws.stacks(rs, path, 0, False{}, m), un.walk(ts, path, 0, False{}, more),
        Equal.trans(List<&2, F.Finding>, Laws.stacks(ts, path, 0, False{}, more),
          Laws.stacks(rs, path, 0, False{}, more), Laws.stacks(rs, path, 0, False{}, m),
          Equal.cong(Tree.Node, List<&2, F.Finding>, z => Laws.stacks(z, path, 0, False{}, more), ts, rs,
            un.flat.two(sig, Unpack.flat(body, Tree.NNil{}), Laws.in_order(body, Tree.NNil{}),
              un.flat(body, Tree.NNil{}), un.flat(sig, Laws.in_order(body, Tree.NNil{})))),
          Equal.cong(List<&2, F.Finding>, List<&2, F.Finding>, z => Laws.stacks(rs, path, 0, False{}, z), more, m, ih)))

# over any defs, the rule gives the law's findings
law un.defs:
  for ds: List<&2, Calls.Def>
  for +path: String
  {Unpack.check.go(ds, path) == Laws.stacks.defs(ds, path) : List<&2, F.Finding>}

def un.defs(ds, path):
  match ds:
    case Nil{}:
      {==}
    case Con{Calls.Def{_name, +sig, +body}, +rest}:
      un.step(Calls.exempt(path, sig), sig, body, path, Unpack.check.go(rest, path), Laws.stacks.defs(rest, path),
        un.defs(rest, path))

def Laws.unpack_reports(path, _text, _toks, tree, _bound, _items):
  un.defs(Calls.defs(tree), path)

def Laws.unpack_cites_match(_x, _p, _y, _q, _l, _c, _ly, _cy, _fields, _parts, _v, _path, _more):
  {==}

def Laws.unpack_cites_one_line(_x, _a, _b, _y, _q, _l, _c, _ly, _cy, _parts, _v, _path, _more):
  {==}

def Laws.unpack_leaves_second_arm(_x, _p, _y, _q, _r, _l, _c, _ly, _cy, _fields, _parts, _others, _v, _w, _path, _more):
  {==}

def Laws.unpack_leaves_outer_arm(_x, _p, _y, _q, _r, _l, _c, _ly, _cy, _fields, _parts, _others, _v, _w, _path, _more):
  {==}

# the walk gathers nothing in a law file
law un.none:
  for ds: List<&2, Calls.Def>
  for +path: String
  for +e: {Paths.is_law_file(path) == True{} : Bool}
  {Unpack.check.go(ds, path) == Nil{} : List<&2, F.Finding>}

def un.none(ds, path, e):
  match ds:
    case Nil{}:
      {==}
    case Con{Calls.Def{_name, +sig, +body}, +rest}:
      s = Equal.sym(Bool, Calls.exempt(path, sig), True{}, M1.ex.calls(path, sig, e))
      %s : {Lazy.stop(List<&2, F.Finding>, _, Unpack.check.go(rest, path),
          _u => Unpack.walk(Unpack.flat(sig, Unpack.flat(body, Tree.NNil{})), path, 0, False{},
            Unpack.check.go(rest, path)))
        == Nil{} : List<&2, F.Finding>}
      un.none(rest, path, e)

def Laws.unpack_exempt(path, _text, _toks, tree, _bound, _items, e):
  un.none(Calls.defs(tree), path, e)

def Laws.role_unpack(path, text, toks, tree, bound, items):
  M1.role.skip_named(path, _u => Unpack.check(Src.Src{path, text, toks, tree, bound, items}),
    e => Laws.unpack_exempt(path, text, toks, tree, bound, items, e))
