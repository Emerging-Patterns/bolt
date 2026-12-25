# proofs of laws/SynonymReportsNamedStringCalls.bend
import Base
import ../src/finding.bend as F
import ../src/paths.bend as Paths
import ../src/role.bend as Role
import ../src/lazy/lazy.bend as Lazy
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree
import ../src/rules/calls.bend as Calls
import ../src/rules/suspicious/empty.bend as Empty
import ../src/rules/correctness/underflow.bend as Underflow
import ../src/rules/style/synonym.bend as Synonym
import ../laws/SynonymReportsNamedStringCalls.bend as Laws
import ../laws/RoleLawFileNamed.bend as L1
import ./lemmas/BoolEmptiness.bend as M1

# synonym: a call spelled out is read by evaluation. For any call, what the
# rule asks of its arguments is first shown to be what the law asks of them;
# then the walk is one step of evaluation. A tree that holds neither name
# hands on what it is given, by induction.

# the call a chain opens with is the one the law reads
law sy.opens:
  for n: Tree.Node
  for -f: String
  {Synonym.opens(n, f) == Laws.within(f, n) : Tree.Node}

def sy.opens(n, _f):
  match n:
    case Tree.NCons{Tree.Leaf{Lex.Tok{_k, _t, _l, _c}}, Tree.NCons{Tree.Group{_o, _kids, _z}, _r}}:
      {==}
    case Tree.NCons{Tree.Leaf{Lex.Tok{_k, _t, _l, _c}}, Tree.NCons{Tree.Leaf{_u}, _r}}:
      {==}
    case Tree.NCons{Tree.Leaf{Lex.Tok{_k, _t, _l, _c}}, Tree.NCons{Tree.Stmt{_j, _kids, _body}, _r}}:
      {==}
    case Tree.NCons{Tree.Leaf{Lex.Tok{_k, _t, _l, _c}}, Tree.NCons{Tree.NNil{}, _r}}:
      {==}
    case Tree.NCons{Tree.Leaf{Lex.Tok{_k, _t, _l, _c}}, Tree.NCons{Tree.NCons{_x, _y}, _r}}:
      {==}
    case Tree.NCons{Tree.Leaf{Lex.Tok{_k, _t, _l, _c}}, Tree.Leaf{_u}}:
      {==}
    case Tree.NCons{Tree.Leaf{Lex.Tok{_k, _t, _l, _c}}, Tree.Group{_o, _kids, _z}}:
      {==}
    case Tree.NCons{Tree.Leaf{Lex.Tok{_k, _t, _l, _c}}, Tree.Stmt{_j, _kids, _body}}:
      {==}
    case Tree.NCons{Tree.Leaf{Lex.Tok{_k, _t, _l, _c}}, Tree.NNil{}}:
      {==}
    case Tree.NCons{Tree.Group{_o, _kids, _z}, _r}:
      {==}
    case Tree.NCons{Tree.Stmt{_j, _kids, _body}, _r}:
      {==}
    case Tree.NCons{Tree.NNil{}, _r}:
      {==}
    case Tree.NCons{Tree.NCons{_x, _y}, _r}:
      {==}
    case Tree.Leaf{_u}:
      {==}
    case Tree.Group{_o, _kids, _z}:
      {==}
    case Tree.Stmt{_j, _kids, _body}:
      {==}
    case Tree.NNil{}:
      {==}

# a chain holds something when the law says so
law sy.some:
  for n: Tree.Node
  {Synonym.some(n) == Laws.filled(n) : Bool}

def sy.some(n):
  match n:
    case Tree.NCons{_h, _r}:
      {==}
    case Tree.Leaf{_u}:
      {==}
    case Tree.Group{_o, _kids, _z}:
      {==}
    case Tree.Stmt{_j, _kids, _body}:
      {==}
    case Tree.NNil{}:
      {==}

# a chain opens with a replacement when the law says so
law sy.swaps:
  for +n: Tree.Node
  {Synonym.swaps(n) == Laws.replaces(n) : Bool}

def sy.swaps(n):
  +j = Synonym.opens(n, "String.join")
  Equal.trans(Bool, Synonym.swaps(n), Laws.filled(Synonym.opens(j, "String.split")), Laws.replaces(n),
    sy.some(Synonym.opens(j, "String.split")),
    Equal.trans(Bool, Laws.filled(Synonym.opens(j, "String.split")), Laws.filled(Laws.within("String.split", j)),
      Laws.replaces(n),
      Equal.cong(Tree.Node, Bool, z => Laws.filled(z), Synonym.opens(j, "String.split"),
        Laws.within("String.split", j), sy.opens(j, "String.split")),
      Equal.cong(Tree.Node, Bool, z => Laws.filled(Laws.within("String.split", z)), j,
        Laws.within("String.join", n), sy.opens(n, "String.join"))))

# a call is a replacement whose x opens with another when the law says so
law sy.nests:
  for w: Laws.Short
  for +kids: Tree.Node
  {Synonym.stacks(Laws.longer(w), kids) == Laws.nests(w, kids) : Bool}

def sy.nests(w, kids):
  match w:
    case Laws.Lines{}:
      {==}
    case Laws.Concat{}:
      Equal.trans(Bool, Synonym.swaps(Synonym.opens(kids, "String.split")),
        Laws.replaces(Synonym.opens(kids, "String.split")), Laws.replaces(Laws.within("String.split", kids)),
        sy.swaps(Synonym.opens(kids, "String.split")),
        Equal.cong(Tree.Node, Bool, z => Laws.replaces(z), Synonym.opens(kids, "String.split"),
          Laws.within("String.split", kids), sy.opens(kids, "String.split")))

# a first argument is shown as the law shows it
law sy.shown:
  for x: Tree.Node
  {Synonym.shown(x) == Laws.seen(x) : String}

def sy.shown(x):
  match x:
    case Tree.NCons{Tree.Leaf{Lex.Tok{_k, _t, _l, _c}}, Tree.NNil{}}:
      {==}
    case Tree.NCons{Tree.Leaf{Lex.Tok{_k, _t, _l, _c}}, Tree.Leaf{_u}}:
      {==}
    case Tree.NCons{Tree.Leaf{Lex.Tok{_k, _t, _l, _c}}, Tree.Group{_o, _kids, _z}}:
      {==}
    case Tree.NCons{Tree.Leaf{Lex.Tok{_k, _t, _l, _c}}, Tree.Stmt{_j, _kids, _body}}:
      {==}
    case Tree.NCons{Tree.Leaf{Lex.Tok{_k, _t, _l, _c}}, Tree.NCons{_x, _y}}:
      {==}
    case Tree.NCons{Tree.Group{_o, _kids, _z}, _r}:
      {==}
    case Tree.NCons{Tree.Stmt{_j, _kids, _body}, _r}:
      {==}
    case Tree.NCons{Tree.NNil{}, _r}:
      {==}
    case Tree.NCons{Tree.NCons{_x, _y}, _r}:
      {==}
    case Tree.Leaf{_u}:
      {==}
    case Tree.Group{_o, _kids, _z}:
      {==}
    case Tree.Stmt{_j, _kids, _body}:
      {==}
    case Tree.NNil{}:
      {==}

# an `or` that stops early is the plain one
law sy.or:
  for a: Bool
  for -b: Bool
  for -c: Bool
  for e: {b == c : Bool}
  {Lazy.or_else(a, _u => b) == Bool.or(a, c) : Bool}

def sy.or(a, _b, _c, e):
  match a:
    case True{}:
      {==}
    case False{}:
      e

# the `==` looked for in brackets is the law's
law sy.equates:
  for n: Tree.Node
  {Underflow.equates(n) == Laws.equation(n) : Bool}

def sy.equates(n):
  match n:
    case Tree.NCons{h, +rest}:
      sy.or(String.eq(Calls.leaf.text(h), "=="), Underflow.equates(rest), Laws.equation(rest), sy.equates(rest))
    case Tree.Leaf{_u}:
      {==}
    case Tree.Group{_o, _kids, _z}:
      {==}
    case Tree.Stmt{_j, _kids, _body}:
      {==}
    case Tree.NNil{}:
      {==}

# nor does an `and` that stops early differ from the plain one
law sy.then:
  for a: Bool
  for -b: Bool
  for -c: Bool
  for e: {b == c : Bool}
  {Lazy.and_then(a, _u => b) == Bool.and(a, c) : Bool}

def sy.then(a, _b, _c, e):
  match a:
    case True{}:
      e
    case False{}:
      {==}

# a chain is a rewrite when the law says so
law sy.rewrites:
  for n: Tree.Node
  {Synonym.rewrites(n) == Laws.rewrite(n) : Bool}

def sy.rewrites(n):
  match n:
    case Tree.NCons{Tree.Leaf{Lex.Tok{_k, _t, _l, _c}}, _r}:
      {==}
    case Tree.NCons{Tree.Group{_o, _kids, _z}, _r}:
      {==}
    case Tree.NCons{Tree.Stmt{_j, _kids, _body}, _r}:
      {==}
    case Tree.NCons{Tree.NNil{}, _r}:
      {==}
    case Tree.NCons{Tree.NCons{_x, _y}, _r}:
      {==}
    case Tree.Leaf{_u}:
      {==}
    case Tree.Group{_o, _kids, _z}:
      {==}
    case Tree.Stmt{_j, _kids, _body}:
      {==}
    case Tree.NNil{}:
      {==}

# brackets hold a statement or a proof when the law says so
law sy.proves:
  for +t: String
  for o: Lex.Tok
  for +kids: Tree.Node
  {Synonym.proves(t, o, kids) == Laws.proof(t, o, kids) : Bool}

def sy.proves(t, o, kids):
  match o:
    case Lex.Tok{_k, +open, _l, _c}:
      +a = Lazy.and_then(String.eq(open, "{"), _u => Underflow.equates(kids))
      +b = Bool.and(String.eq(open, "{"), Laws.equation(kids))
      Equal.trans(Bool, Bool.or(Bool.or(Laws.lemma(t), a), Synonym.rewrites(kids)),
        Bool.or(Bool.or(Laws.lemma(t), b), Synonym.rewrites(kids)),
        Bool.or(Bool.or(Laws.lemma(t), b), Laws.rewrite(kids)),
        Equal.cong(Bool, Bool, z => Bool.or(Bool.or(Laws.lemma(t), z), Synonym.rewrites(kids)), a, b,
          sy.then(String.eq(open, "{"), Underflow.equates(kids), Laws.equation(kids), sy.equates(kids))),
        Equal.cong(Bool, Bool, z => Bool.or(Bool.or(Laws.lemma(t), b), z), Synonym.rewrites(kids), Laws.rewrite(kids),
          sy.rewrites(kids)))

# a token that is no lemma changes nothing about the brackets after it
law sy.same:
  for +t: String
  for o: Lex.Tok
  for +kids: Tree.Node
  for e: {Laws.lemma(t) == False{} : Bool}
  {Synonym.proves(t, o, kids) == Synonym.proves("", o, kids) : Bool}

def sy.same(t, o, kids, e):
  match o:
    case Lex.Tok{_k, +open, _l, _c}:
      Equal.cong(Bool, Bool, z => Bool.or(Bool.or(z, Lazy.and_then(String.eq(open, "{"),
        _u => Underflow.equates(kids))), Synonym.rewrites(kids)), Laws.lemma(t), False{}, e)

# what the call of f with these arguments makes, before the rest; on says
# whether it is one of nested replacements
def sy.made(
  +f: String,
  l: U32,
  c: U32,
  +kids: Tree.Node,
  +on: Bool,
  +path: String,
  after: List<&2, F.Finding>
) -> List<&2, F.Finding>:
  Synonym.hit(f, l, c, Lazy.stop(String, Bool.or(Bool.not(Synonym.named(f)), on), "",
    _u => Synonym.said(f, Calls.args(kids))), path, Synonym.walk(kids, Synonym.inner(on, f, kids), path, after))

# a token with brackets after it: the rest alone when they hold a proof, else
# what the call makes
law sy.step:
  for -b: Bool
  for -k: Lex.TokKind
  for +f: String
  for -l: U32
  for -c: U32
  for o: Lex.Tok
  for +kids: Tree.Node
  for -z: Maybe<&2, Lex.Tok>
  for -rest: Tree.Node
  for -nested: Bool
  for -path: String
  for -more: List<&2, F.Finding>
  for e: {Laws.proof(f, o, kids) == b : Bool}
  {Synonym.walk(Laws.front(Lex.Tok{k, f, l, c}, o, kids, z, rest), nested, path, more)
    == Lazy.stop(List<&2, F.Finding>, b, Synonym.walk(rest, False{}, path, more),
      _u => sy.made(f, l, c, kids, Bool.or(nested, Synonym.stacks(f, kids)), path,
        Synonym.walk(rest, False{}, path, more))) : List<&2, F.Finding>}

def sy.step(b, _k, f, l, c, o, kids, _z, rest, nested, path, more, e):
  Equal.cong(Bool, List<&2, F.Finding>, y => Lazy.stop(List<&2, F.Finding>, y, Synonym.walk(rest, False{}, path, more),
    _u => sy.made(f, l, c, kids, Bool.or(nested, Synonym.stacks(f, kids)), path,
      Synonym.walk(rest, False{}, path, more))), Synonym.proves(f, o, kids), b,
    Equal.trans(Bool, Synonym.proves(f, o, kids), Laws.proof(f, o, kids), b, sy.proves(f, o, kids), e))

# brackets with no token before them: what they hold is read unless it is a
# proof
law sy.brackets:
  for -b: Bool
  for o: Lex.Tok
  for +kids: Tree.Node
  for -z: Maybe<&2, Lex.Tok>
  for -path: String
  for -more: List<&2, F.Finding>
  for e: {Laws.proof("", o, kids) == b : Bool}
  {Synonym.walk(Tree.Group{o, kids, z}, False{}, path, more)
    == Lazy.stop(List<&2, F.Finding>, b, more, _u => Synonym.walk(kids, False{}, path, more)) : List<&2, F.Finding>}

def sy.brackets(b, o, kids, _z, path, more, e):
  Equal.cong(Bool, List<&2, F.Finding>,
    y => Lazy.stop(List<&2, F.Finding>, y, more, _u => Synonym.walk(kids, False{}, path, more)),
    Synonym.proves("", o, kids), b,
    Equal.trans(Bool, Synonym.proves("", o, kids), Laws.proof("", o, kids), b, sy.proves("", o, kids), e))

# a line of a def: its own tokens are read unless it is a rewrite
law sy.line:
  for -b: Bool
  for -k: Tree.StmtKind
  for +kids: Tree.Node
  for -body: Tree.Node
  for -path: String
  for -more: List<&2, F.Finding>
  for e: {Laws.rewrite(kids) == b : Bool}
  {Synonym.walk(Tree.Stmt{k, kids, body}, False{}, path, more)
    == Lazy.stop(List<&2, F.Finding>, b, Synonym.walk(body, False{}, path, more),
      _u => Synonym.walk(kids, False{}, path, Synonym.walk(body, False{}, path, more))) : List<&2, F.Finding>}

def sy.line(b, _k, kids, body, path, more, e):
  Equal.cong(Bool, List<&2, F.Finding>, y => Lazy.stop(List<&2, F.Finding>, y, Synonym.walk(body, False{}, path, more),
    _u => Synonym.walk(kids, False{}, path, Synonym.walk(body, False{}, path, more))), Synonym.rewrites(kids), b,
    Equal.trans(Bool, Synonym.rewrites(kids), Laws.rewrite(kids), b, sy.rewrites(kids), e))

# a choice that runs one of its branches is the plain one
law sy.either:
  for a: Bool
  for +b: Tree.Node
  for -c: Tree.Node
  for -d: Tree.Node
  for e: {c == d : Tree.Node}
  {Lazy.either(Tree.Node, a, _u => b, _v => c) == Bool.pick(Tree.Node, a, b, d) : Tree.Node}

def sy.either(a, _b, _c, _d, e):
  match a:
    case True{}:
      {==}
    case False{}:
      e

# the rule and the law take the header to end at the same `:`
law sy.past:
  for n: Tree.Node
  for +a: String
  for +b: String
  for +c: String
  {Synonym.past_header(n, a, b, c) == Laws.past_colon(n, a, b, c) : Tree.Node}

def sy.past(n, a, b, c):
  match n:
    case Tree.NCons{+h, +rest}:
      sy.either(Bool.and(Calls.kind.leaf(~Calls.kind.colon, h), Bool.not(Laws.bound(a, b))), rest,
        Synonym.past_header(rest, b, c, Calls.leaf.text(h)), Laws.past_colon(rest, b, c, Calls.leaf.text(h)),
        sy.past(rest, b, c, Calls.leaf.text(h)))
    case Tree.Leaf{_u}:
      {==}
    case Tree.Group{_o, _kids, _z}:
      {==}
    case Tree.Stmt{_j, _kids, _body}:
      {==}
    case Tree.NNil{}:
      {==}

# a stop is what both of its branches are
law sy.stop:
  for c: Bool
  for -a: List<&2, F.Finding>
  for -x: List<&2, F.Finding>
  for e: {x == a : List<&2, F.Finding>}
  {Lazy.stop(List<&2, F.Finding>, c, a, _u => x) == a : List<&2, F.Finding>}

def sy.stop(c, _a, _x, e):
  match c:
    case True{}:
      {==}
    case False{}:
      e

# for a name and a last argument spelled out, by evaluation
law sy.spelled:
  for w: Laws.Short
  for plain: Bool
  for -x: Tree.Node
  {Synonym.say(Synonym.word(Laws.longer(w), Laws.written(w, plain)), Laws.longer(w), Laws.written(w, plain),
    Synonym.shown(x)) == Laws.says(w, plain, Synonym.shown(x)) : String}

def sy.spelled(w, plain, _x):
  match w plain:
    case Laws.Lines{} True{}:
      {==}
    case Laws.Lines{} False{}:
      {==}
    case Laws.Concat{} True{}:
      {==}
    case Laws.Concat{} False{}:
      {==}

# two arguments, the last written so, are said to be what the law spells
law sy.said:
  for +w: Laws.Short
  for +plain: Bool
  for +x: Tree.Node
  for +y: Tree.Node
  for b: {Lex.text(Tree.leaves(y)) == Laws.written(w, plain) : String}
  {Synonym.said(Laws.longer(w), [x, y]) == Laws.says(w, plain, Laws.seen(x)) : String}

def sy.said(w, plain, x, y, b):
  +f = Laws.longer(w)
  Equal.trans(String, Synonym.said(f, [x, y]),
    Synonym.say(Synonym.word(f, Laws.written(w, plain)), f, Laws.written(w, plain), Synonym.shown(x)),
    Laws.says(w, plain, Laws.seen(x)),
    Equal.cong(String, String, z => Synonym.say(Synonym.word(f, z), f, z, Synonym.shown(x)),
      Lex.text(Tree.leaves(y)), Laws.written(w, plain), b),
    Equal.trans(String,
      Synonym.say(Synonym.word(f, Laws.written(w, plain)), f, Laws.written(w, plain), Synonym.shown(x)),
      Laws.says(w, plain, Synonym.shown(x)), Laws.says(w, plain, Laws.seen(x)), sy.spelled(w, plain, x),
      Equal.cong(String, String, z => Laws.says(w, plain, z), Synonym.shown(x), Laws.seen(x), sy.shown(x))))

# a call has no word when its last argument is neither of two texts
law sy.wordless:
  for a: Bool
  for b: Bool
  for -w: String
  for -f: String
  for -t: String
  for -x: String
  for e: {a == False{} : Bool}
  for d: {b == False{} : Bool}
  {Synonym.say(Bool.pick(String, Bool.or(a, b), w, ""), f, t, x) == "" : String}

def sy.wordless(a, b, w, f, t, x, e, d):
  %Equal.sym(Bool, a, False{}, e) : {Synonym.say(Bool.pick(String, Bool.or(_, b), w, ""), f, t, x) == "" : String}
  %Equal.sym(Bool, b, False{}, d) : {Synonym.say(Bool.pick(String, _, w, ""), f, t, x) == "" : String}
  {==}

# a call of a name that is neither of the two adds nothing
law sy.hit:
  for f: String
  for -l: U32
  for -c: U32
  for -on: Bool
  for -msg: String
  for -path: String
  for -more: List<&2, F.Finding>
  for e: {Laws.either(f) == False{} : Bool}
  {Synonym.hit(f, l, c, Lazy.stop(String, Bool.or(Bool.not(Synonym.named(f)), on), "", _u => msg), path, more) == more
    : List<&2, F.Finding>}

def sy.hit(f, l, c, on, msg, path, more, e):
  %Equal.sym(Bool, Synonym.named(f), False{}, e) : {Synonym.hit(f, l, c, Lazy.stop(String, Bool.or(Bool.not(_), on), "",
    _u => msg), path, more) == more : List<&2, F.Finding>}
  {==}

# neither side of a False `or` is True: the left
law sy.or_l:
  for a: Bool
  for -b: Bool
  for e: {Bool.or(a, b) == False{} : Bool}
  {a == False{} : Bool}

def sy.or_l(a, _b, e):
  match a:
    case False{}:
      {==}
    case True{}:
      e

# and the right
law sy.or_r:
  for a: Bool
  for -b: Bool
  for e: {Bool.or(a, b) == False{} : Bool}
  {b == False{} : Bool}

def sy.or_r(a, b, e):
  match a:
    case False{}:
      e
    case True{}:
      Empty.absurd({b == False{} : Bool}, M1.true_false(e))

# two parts of a chain that each hand on what they are given do so together
law sy.pair:
  for -h: Tree.Node
  for -rest: Tree.Node
  for -path: String
  for -more: List<&2, F.Finding>
  for e: {Synonym.walk(h, False{}, path, Synonym.walk(rest, False{}, path, more))
    == Synonym.walk(rest, False{}, path, more) : List<&2, F.Finding>}
  for d: {Synonym.walk(rest, False{}, path, more) == more : List<&2, F.Finding>}
  {Synonym.walk(h, False{}, path, Synonym.walk(rest, False{}, path, more)) == more : List<&2, F.Finding>}

def sy.pair(h, rest, path, more, e, d):
  Equal.trans(List<&2, F.Finding>, Synonym.walk(h, False{}, path, Synonym.walk(rest, False{}, path, more)),
    Synonym.walk(rest, False{}, path, more), more, e, d)

def Laws.spelled_call_reported(w, plain, _x, _l, _c, _path, _more):
  match w plain:
    case Laws.Lines{} True{}:
      {==}
    case Laws.Lines{} False{}:
      {==}
    case Laws.Concat{} True{}:
      {==}
    case Laws.Concat{} False{}:
      {==}

# a call of either name that is no part of nested replacements adds what is
# said of its arguments, and they are read next
law sy.alone:
  for w: Laws.Short
  for -k: Lex.TokKind
  for -l: U32
  for -c: U32
  for o: Lex.Tok
  for +kids: Tree.Node
  for -z: Maybe<&2, Lex.Tok>
  for +rest: Tree.Node
  for +path: String
  for +more: List<&2, F.Finding>
  for e: {Laws.nests(w, kids) == False{} : Bool}
  for s: {Laws.proof(Laws.longer(w), o, kids) == False{} : Bool}
  {Synonym.walk(Laws.front(Lex.Tok{k, Laws.longer(w), l, c}, o, kids, z, rest), False{}, path, more)
    == Synonym.hit(Laws.longer(w), l, c, Synonym.said(Laws.longer(w), Calls.args(kids)), path,
      Synonym.walk(kids, False{}, path, Synonym.walk(rest, False{}, path, more))) : List<&2, F.Finding>}

def sy.alone(w, k, l, c, o, kids, z, rest, path, more, e, s):
  match w:
    case Laws.Lines{}:
      sy.step(False{}, k, "String.split", l, c, o, kids, z, rest, False{}, path, more, s)
    case Laws.Concat{}:
      +after = Synonym.walk(rest, False{}, path, more)
      Equal.trans(List<&2, F.Finding>,
        Synonym.walk(Laws.front(Lex.Tok{k, "String.join", l, c}, o, kids, z, rest), False{}, path, more),
        sy.made("String.join", l, c, kids, Synonym.stacks("String.join", kids), path, after),
        sy.made("String.join", l, c, kids, False{}, path, after),
        sy.step(False{}, k, "String.join", l, c, o, kids, z, rest, False{}, path, more, s),
        Equal.cong(Bool, List<&2, F.Finding>, y => sy.made("String.join", l, c, kids, y, path, after),
          Synonym.stacks("String.join", kids), False{},
          Equal.trans(Bool, Synonym.stacks("String.join", kids), Laws.nests(Laws.Concat{}, kids), False{},
            sy.nests(Laws.Concat{}, kids), e)))

# what the law says of such a call is a finding on its name
law sy.found:
  for w: Laws.Short
  for plain: Bool
  for -x: String
  for -l: U32
  for -c: U32
  for -path: String
  for -more: List<&2, F.Finding>
  {Synonym.hit(Laws.longer(w), l, c, Laws.says(w, plain, x), path, more)
    == F.Finding{path, l, c, Laws.wide(w), "synonym", Laws.says(w, plain, x)} <> more : List<&2, F.Finding>}

def sy.found(w, plain, _x, _l, _c, _path, _more):
  match w plain:
    case Laws.Lines{} True{}:
      {==}
    case Laws.Lines{} False{}:
      {==}
    case Laws.Concat{} True{}:
      {==}
    case Laws.Concat{} False{}:
      {==}

# nothing is said of any other arguments
law sy.unsaid:
  for w: Laws.Short
  for as: List<&2, Tree.Node>
  for +e: {Laws.apt(w, as) == False{} : Bool}
  {Synonym.said(Laws.longer(w), as) == "" : String}

def sy.unsaid(w, as, e):
  match w as:
    case _ Nil{}:
      {==}
    case _ Con{_a, Nil{}}:
      {==}
    case Laws.Lines{} Con{x, Con{y, Nil{}}}:
      +t = Lex.text(Tree.leaves(y))
      sy.wordless(String.eq(t, "'\\n'"), String.eq(t, "Chr{10}"), "String.lines", "String.split", t,
        Synonym.shown(x), sy.or_l(String.eq(t, "'\\n'"), String.eq(t, "Chr{10}"), e),
        sy.or_r(String.eq(t, "'\\n'"), String.eq(t, "Chr{10}"), e))
    case Laws.Concat{} Con{x, Con{y, Nil{}}}:
      +t = Lex.text(Tree.leaves(y))
      sy.wordless(String.eq(t, "\"\""), String.eq(t, "SNil{}"), "String.concat", "String.join", t, Synonym.shown(x),
        sy.or_l(String.eq(t, "\"\""), String.eq(t, "SNil{}"), e),
        sy.or_r(String.eq(t, "\"\""), String.eq(t, "SNil{}"), e))
    case _ Con{_a, Con{_b, Con{_c, _rest}}}:
      {==}

def Laws.call_reported(w, plain, k, l, c, o, kids, z, rest, x, y, path, more, a, b, e, s):
  +f = Laws.longer(w)
  +after = Synonym.walk(kids, False{}, path, Synonym.walk(rest, False{}, path, more))
  +says = Laws.says(w, plain, Laws.seen(x))
  Equal.trans(List<&2, F.Finding>,
    Synonym.walk(Laws.front(Lex.Tok{k, f, l, c}, o, kids, z, rest), False{}, path, more),
    Synonym.hit(f, l, c, Synonym.said(f, Calls.args(kids)), path, after),
    F.Finding{path, l, c, Laws.wide(w), "synonym", says} <> after,
    sy.alone(w, k, l, c, o, kids, z, rest, path, more, e, s),
    Equal.trans(List<&2, F.Finding>, Synonym.hit(f, l, c, Synonym.said(f, Calls.args(kids)), path, after),
      Synonym.hit(f, l, c, Synonym.said(f, [x, y]), path, after),
      F.Finding{path, l, c, Laws.wide(w), "synonym", says} <> after,
      Equal.cong(List<&2, Tree.Node>, List<&2, F.Finding>,
        v => Synonym.hit(f, l, c, Synonym.said(f, v), path, after), Calls.args(kids), [x, y], a),
      Equal.trans(List<&2, F.Finding>, Synonym.hit(f, l, c, Synonym.said(f, [x, y]), path, after),
        Synonym.hit(f, l, c, says, path, after), F.Finding{path, l, c, Laws.wide(w), "synonym", says} <> after,
        Equal.cong(String, List<&2, F.Finding>, v => Synonym.hit(f, l, c, v, path, after),
          Synonym.said(f, [x, y]), says, sy.said(w, plain, x, y, b)),
        sy.found(w, plain, Laws.seen(x), l, c, path, after))))

def Laws.call_left(w, k, l, c, o, kids, z, rest, path, more, a, e, s):
  +f = Laws.longer(w)
  +after = Synonym.walk(kids, False{}, path, Synonym.walk(rest, False{}, path, more))
  Equal.trans(List<&2, F.Finding>,
    Synonym.walk(Laws.front(Lex.Tok{k, f, l, c}, o, kids, z, rest), False{}, path, more),
    Synonym.hit(f, l, c, Synonym.said(f, Calls.args(kids)), path, after), after,
    sy.alone(w, k, l, c, o, kids, z, rest, path, more, e, s),
    Equal.cong(String, List<&2, F.Finding>, v => Synonym.hit(f, l, c, v, path, after),
      Synonym.said(f, Calls.args(kids)), "", sy.unsaid(w, Calls.args(kids), a)))

def Laws.nest_left(k, l, c, o, kids, z, rest, path, more, e, s):
  +after = Synonym.walk(rest, False{}, path, more)
  Equal.trans(List<&2, F.Finding>,
    Synonym.walk(Laws.front(Lex.Tok{k, "String.join", l, c}, o, kids, z, rest), False{}, path, more),
    sy.made("String.join", l, c, kids, Synonym.stacks("String.join", kids), path, after),
    sy.made("String.join", l, c, kids, True{}, path, after),
    sy.step(False{}, k, "String.join", l, c, o, kids, z, rest, False{}, path, more, s),
    Equal.cong(Bool, List<&2, F.Finding>, y => sy.made("String.join", l, c, kids, y, path, after),
      Synonym.stacks("String.join", kids), True{},
      Equal.trans(Bool, Synonym.stacks("String.join", kids), Laws.nests(Laws.Concat{}, kids), True{},
        sy.nests(Laws.Concat{}, kids), e)))

def Laws.nested_left(w, k, l, c, o, kids, z, rest, path, more, s):
  match w:
    case Laws.Lines{}:
      +after = Synonym.walk(rest, False{}, path, more)
      Equal.trans(List<&2, F.Finding>,
        Synonym.walk(Laws.front(Lex.Tok{k, "String.split", l, c}, o, kids, z, rest), True{}, path, more),
        Synonym.walk(kids, Synonym.swaps(kids), path, after), Synonym.walk(kids, Laws.replaces(kids), path, after),
        sy.step(False{}, k, "String.split", l, c, o, kids, z, rest, True{}, path, more, s),
        Equal.cong(Bool, List<&2, F.Finding>, y => Synonym.walk(kids, y, path, after), Synonym.swaps(kids),
          Laws.replaces(kids), sy.swaps(kids)))
    case Laws.Concat{}:
      sy.step(False{}, k, "String.join", l, c, o, kids, z, rest, True{}, path, more, s)

def Laws.proof_left(k, t, l, c, o, kids, z, rest, nested, path, more, e):
  sy.step(True{}, k, t, l, c, o, kids, z, rest, nested, path, more, e)

def Laws.proof_alone_left(o, kids, z, rest, path, more, e):
  sy.brackets(True{}, o, kids, z, path, Synonym.walk(rest, False{}, path, more), e)

def Laws.token_left(t, rest, path, more, e):
  match t rest:
    case Lex.Tok{k, f, l, c} Tree.NCons{Tree.Group{o, kids, z}, r}:
      Empty.absurd({Synonym.walk(Laws.front(Lex.Tok{k, f, l, c}, o, kids, z, r), False{}, path, more)
        == Synonym.walk(Tree.NCons{Tree.Group{o, kids, z}, r}, False{}, path, more) : List<&2, F.Finding>},
        M1.true_false(e))
    case Lex.Tok{_k, _t, _l, _c} Tree.NCons{Tree.Leaf{_u}, _r}:
      {==}
    case Lex.Tok{_k, _t, _l, _c} Tree.NCons{Tree.Stmt{_j, _kids, _body}, _r}:
      {==}
    case Lex.Tok{_k, _t, _l, _c} Tree.NCons{Tree.NNil{}, _r}:
      {==}
    case Lex.Tok{_k, _t, _l, _c} Tree.NCons{Tree.NCons{_x, _y}, _r}:
      {==}
    case Lex.Tok{_k, _t, _l, _c} Tree.Leaf{_u}:
      {==}
    case Lex.Tok{_k, _t, _l, _c} Tree.Group{_o, _kids, _z}:
      {==}
    case Lex.Tok{_k, _t, _l, _c} Tree.Stmt{_j, _kids, _body}:
      {==}
    case Lex.Tok{_k, _t, _l, _c} Tree.NNil{}:
      {==}

def Laws.one_swap_reported(_x, _l, _m, _path, _more):
  {==}

def Laws.two_swaps_left(_x, _c, _r, _d, _s, _path, _more):
  {==}

def Laws.swaps_read(_xs, _c, _r, _d, _ys, _l, _m, _path, _more):
  {==}

def Laws.walk_reads_brackets(o, kids, z, rest, path, more, e):
  sy.brackets(False{}, o, kids, z, path, Synonym.walk(rest, False{}, path, more), e)

def Laws.walk_reads_statement(k, kids, body, rest, path, more, e):
  sy.line(False{}, k, kids, body, path, Synonym.walk(rest, False{}, path, more), e)

def Laws.rewrite_left(k, kids, body, rest, path, more, e):
  sy.line(True{}, k, kids, body, path, Synonym.walk(rest, False{}, path, more), e)

def Laws.no_def_no_finding(_path):
  {==}

def Laws.proof_def_left(_f, sig, body, rest, path, e):
  Equal.cong(Bool, List<&2, F.Finding>, z => Lazy.stop(List<&2, F.Finding>, z, Synonym.over(rest, path),
    _u => Synonym.walk(Synonym.past_header(sig, "", "", ""), False{}, path, Synonym.walk(body, False{}, path,
      Synonym.over(rest, path)))), Calls.proof(sig), True{}, e)

def Laws.def_read(f, sig, body, rest, path, e):
  Equal.trans(List<&2, F.Finding>, Synonym.over(Calls.Def{f, sig, body} <> rest, path),
    Synonym.walk(Synonym.past_header(sig, "", "", ""), False{}, path,
      Synonym.walk(body, False{}, path, Synonym.over(rest, path))),
    Synonym.walk(Laws.past_colon(sig, "", "", ""), False{}, path,
      Synonym.walk(body, False{}, path, Synonym.over(rest, path))),
    Equal.cong(Bool, List<&2, F.Finding>, z => Lazy.stop(List<&2, F.Finding>, z, Synonym.over(rest, path),
      _u => Synonym.walk(Synonym.past_header(sig, "", "", ""), False{}, path, Synonym.walk(body, False{}, path,
        Synonym.over(rest, path)))), Calls.proof(sig), False{}, e),
    Equal.cong(Tree.Node, List<&2, F.Finding>,
      z => Synonym.walk(z, False{}, path, Synonym.walk(body, False{}, path, Synonym.over(rest, path))),
      Synonym.past_header(sig, "", "", ""), Laws.past_colon(sig, "", "", ""), sy.past(sig, "", "", "")))

def Laws.no_name_no_finding(n, e, nested, path, more):
  match n:
    case Tree.Leaf{t}:
      {==}
    case Tree.Group{o, +kids, z}:
      sy.stop(Synonym.proves("", o, kids), more, Synonym.walk(kids, False{}, path, more),
        Laws.no_name_no_finding(kids, e, False{}, path, more))
    case Tree.Stmt{k, +kids, +body}:
      +after = Synonym.walk(body, False{}, path, more)
      Equal.trans(List<&2, F.Finding>, Synonym.walk(Tree.Stmt{k, kids, body}, nested, path, more), after, more,
        sy.stop(Synonym.rewrites(kids), after, Synonym.walk(kids, False{}, path, after),
          Laws.no_name_no_finding(kids, sy.or_l(Laws.holds(kids), Laws.holds(body), e), False{}, path, after)),
        Laws.no_name_no_finding(body, sy.or_r(Laws.holds(kids), Laws.holds(body), e), False{}, path, more))
    case Tree.NNil{}:
      {==}
    case Tree.NCons{+h, +rest}:
      match h rest:
        case Tree.Leaf{Lex.Tok{k, +f, +l, +c}} Tree.NCons{Tree.Group{+o, +kids, z}, +r}:
          +on = Bool.or(nested, Synonym.stacks(f, kids))
          +after = Synonym.walk(r, False{}, path, more)
          +under = Synonym.walk(kids, Synonym.inner(on, f, kids), path, after)
          +made = sy.made(f, l, c, kids, on, path, after)
          +both = sy.or_r(Laws.either(f), Bool.or(Laws.holds(kids), Laws.holds(r)), e)
          Equal.trans(List<&2, F.Finding>,
            Lazy.stop(List<&2, F.Finding>, Synonym.proves(f, o, kids), after, _u => made), after, more,
            sy.stop(Synonym.proves(f, o, kids), after, made,
              Equal.trans(List<&2, F.Finding>, made, under, after,
                sy.hit(f, l, c, on, Synonym.said(f, Calls.args(kids)), path, under,
                  sy.or_l(Laws.either(f), Bool.or(Laws.holds(kids), Laws.holds(r)), e)),
                Laws.no_name_no_finding(kids, sy.or_l(Laws.holds(kids), Laws.holds(r), both),
                  Synonym.inner(on, f, kids), path, after))),
            Laws.no_name_no_finding(r, sy.or_r(Laws.holds(kids), Laws.holds(r), both), False{}, path, more))
        case Tree.Leaf{Lex.Tok{k, t, l, c}} Tree.Leaf{u}:
          {==}
        case Tree.Leaf{Lex.Tok{k, t, l, c}} Tree.Group{o, kids, z}:
          Laws.no_name_no_finding(rest, sy.or_r(Laws.holds(h), Laws.holds(rest), e), False{}, path, more)
        case Tree.Leaf{Lex.Tok{k, t, l, c}} Tree.Stmt{j, kids, body}:
          Laws.no_name_no_finding(rest, sy.or_r(Laws.holds(h), Laws.holds(rest), e), False{}, path, more)
        case Tree.Leaf{Lex.Tok{k, t, l, c}} Tree.NNil{}:
          {==}
        case Tree.Leaf{Lex.Tok{k, t, l, c}} Tree.NCons{Tree.Leaf{u}, y}:
          Laws.no_name_no_finding(rest, sy.or_r(Laws.holds(h), Laws.holds(rest), e), False{}, path, more)
        case Tree.Leaf{Lex.Tok{k, t, l, c}} Tree.NCons{Tree.Stmt{j, kids, body}, y}:
          Laws.no_name_no_finding(rest, sy.or_r(Laws.holds(h), Laws.holds(rest), e), False{}, path, more)
        case Tree.Leaf{Lex.Tok{k, t, l, c}} Tree.NCons{Tree.NNil{}, y}:
          Laws.no_name_no_finding(rest, sy.or_r(Laws.holds(h), Laws.holds(rest), e), False{}, path, more)
        case Tree.Leaf{Lex.Tok{k, t, l, c}} Tree.NCons{Tree.NCons{u, v}, y}:
          Laws.no_name_no_finding(rest, sy.or_r(Laws.holds(h), Laws.holds(rest), e), False{}, path, more)
        case Tree.Group{o, kids, z} _:
          sy.pair(h, rest, path, more,
            Laws.no_name_no_finding(h, sy.or_l(Laws.holds(h), Laws.holds(rest), e), False{}, path,
              Synonym.walk(rest, False{}, path, more)),
            Laws.no_name_no_finding(rest, sy.or_r(Laws.holds(h), Laws.holds(rest), e), False{}, path, more))
        case Tree.Stmt{j, kids, body} _:
          sy.pair(h, rest, path, more,
            Laws.no_name_no_finding(h, sy.or_l(Laws.holds(h), Laws.holds(rest), e), False{}, path,
              Synonym.walk(rest, False{}, path, more)),
            Laws.no_name_no_finding(rest, sy.or_r(Laws.holds(h), Laws.holds(rest), e), False{}, path, more))
        case Tree.NNil{} _:
          Laws.no_name_no_finding(rest, sy.or_r(Laws.holds(h), Laws.holds(rest), e), False{}, path, more)
        case Tree.NCons{x, y} _:
          sy.pair(h, rest, path, more,
            Laws.no_name_no_finding(h, sy.or_l(Laws.holds(h), Laws.holds(rest), e), False{}, path,
              Synonym.walk(rest, False{}, path, more)),
            Laws.no_name_no_finding(rest, sy.or_r(Laws.holds(h), Laws.holds(rest), e), False{}, path, more))

# a call that is no join is none of nested replacements by itself, so its
# arguments open with none
law sy.out:
  for -t: String
  for -kids: Tree.Node
  for e: {String.eq(t, "String.join") == False{} : Bool}
  {Synonym.inner(Synonym.stacks(t, kids), t, kids) == False{} : Bool}

def sy.out(t, kids, e):
  %Equal.sym(Bool, String.eq(t, "String.join"), False{}, e) : {Bool.and(Bool.and(_,
    Synonym.swaps(Synonym.opens(kids, "String.split"))), Bool.or(String.eq(t, "String.join"), Synonym.swaps(kids)))
    == False{} : Bool}
  {==}

def Laws.walk_passes_token(_k, t, l, c, rest, path, more, e, s):
  match rest:
    case Tree.NCons{Tree.Group{+o, +kids, _z}, +r}:
      +on = Synonym.stacks(t, kids)
      +after = Synonym.walk(r, False{}, path, more)
      +under = Synonym.walk(kids, Synonym.inner(on, t, kids), path, after)
      +made = sy.made(t, l, c, kids, on, path, after)
      +next = Synonym.walk(kids, False{}, path, after)
      Equal.trans(List<&2, F.Finding>,
        Lazy.stop(List<&2, F.Finding>, Synonym.proves(t, o, kids), after, _u => made),
        Lazy.stop(List<&2, F.Finding>, Synonym.proves("", o, kids), after, _u => made),
        Lazy.stop(List<&2, F.Finding>, Synonym.proves("", o, kids), after, _u => next),
        Equal.cong(Bool, List<&2, F.Finding>, z => Lazy.stop(List<&2, F.Finding>, z, after, _u => made),
          Synonym.proves(t, o, kids), Synonym.proves("", o, kids), sy.same(t, o, kids, s)),
        Equal.cong(List<&2, F.Finding>, List<&2, F.Finding>,
          z => Lazy.stop(List<&2, F.Finding>, Synonym.proves("", o, kids), after, _u => z), made, next,
          Equal.trans(List<&2, F.Finding>, made, under, next,
            sy.hit(t, l, c, on, Synonym.said(t, Calls.args(kids)), path, under, e),
            Equal.cong(Bool, List<&2, F.Finding>, z => Synonym.walk(kids, z, path, after), Synonym.inner(on, t, kids),
              False{}, sy.out(t, kids, sy.or_r(String.eq(t, "String.split"), String.eq(t, "String.join"), e))))))
    case Tree.NCons{Tree.Leaf{_u}, _r}:
      {==}
    case Tree.NCons{Tree.Stmt{_j, _kids, _body}, _r}:
      {==}
    case Tree.NCons{Tree.NNil{}, _r}:
      {==}
    case Tree.NCons{Tree.NCons{_x, _y}, _r}:
      {==}
    case Tree.Leaf{_u}:
      {==}
    case Tree.Group{_o, _kids, _z}:
      {==}
    case Tree.Stmt{_j, _kids, _body}:
      {==}
    case Tree.NNil{}:
      {==}

# an `or` is True when its right side is
law sy.or_true:
  for a: Bool
  for -b: Bool
  for e: {b == True{} : Bool}
  {Bool.or(a, b) == True{} : Bool}

def sy.or_true(a, _b, e):
  match a:
    case True{}:
      {==}
    case False{}:
      e

# an `and` with False is not True
law sy.and_false:
  for a: Bool
  {Bool.not(Bool.and(a, False{})) == True{} : Bool}

def sy.and_false(a):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# a file whose `String` is not Base's has no finding
law sy.closed:
  for -path: String
  for -tree: Tree.Node
  for a: Bool
  for -b: Bool
  for e: {Bool.not(b) == True{} : Bool}
  {Lazy.stop(List<&2, F.Finding>, Bool.or(a, Bool.not(b)), [], _u => Synonym.over(Calls.defs(tree), path)) == Nil{}
    : List<&2, F.Finding>}

def sy.closed(path, tree, a, b, e):
  Equal.cong(Bool, List<&2, F.Finding>,
    z => Lazy.stop(List<&2, F.Finding>, z, [], _u => Synonym.over(Calls.defs(tree), path)), Bool.or(a, Bool.not(b)),
    True{}, sy.or_true(a, Bool.not(b), e))

def Laws.check_reads_defs(path, _text, _toks, tree, _bound, items, e, b, s):
  %Equal.sym(Bool, Paths.is_law_file(path), False{}, e) : {Lazy.stop(List<&2, F.Finding>,
    Bool.or(_, Bool.not(Synonym.based(items))), [], _u => Synonym.over(Calls.defs(tree), path))
    == Synonym.over(Calls.defs(tree), path) : List<&2, F.Finding>}
  %Equal.sym(Bool, Laws.imports(items, "Base"), True{}, b) : {Lazy.stop(List<&2, F.Finding>,
    Bool.not(Bool.and(_, Bool.not(Laws.imports(items, "String")))), [], _u => Synonym.over(Calls.defs(tree), path))
    == Synonym.over(Calls.defs(tree), path) : List<&2, F.Finding>}
  %Equal.sym(Bool, Laws.imports(items, "String"), False{}, s) : {Lazy.stop(List<&2, F.Finding>,
    Bool.not(Bool.not(_)), [], _u => Synonym.over(Calls.defs(tree), path))
    == Synonym.over(Calls.defs(tree), path) : List<&2, F.Finding>}
  {==}

def Laws.check_needs_base(path, _text, _toks, tree, _bound, items, b):
  sy.closed(path, tree, Paths.is_law_file(path), Synonym.based(items),
    Equal.cong(Bool, Bool, z => Bool.not(Bool.and(z, Bool.not(Laws.imports(items, "String")))),
      Laws.imports(items, "Base"), False{}, b))

def Laws.check_leaves_alias(path, _text, _toks, tree, _bound, items, s):
  sy.closed(path, tree, Paths.is_law_file(path), Synonym.based(items),
    Equal.trans(Bool, Bool.not(Synonym.based(items)), Bool.not(Bool.and(Laws.imports(items, "Base"), False{})), True{},
      Equal.cong(Bool, Bool, z => Bool.not(Bool.and(Laws.imports(items, "Base"), Bool.not(z))),
        Laws.imports(items, "String"), True{}, s),
      sy.and_false(Laws.imports(items, "Base"))))

def Laws.synonym_exempt(path, _text, _toks, tree, _bound, items, e):
  Equal.cong(Bool, List<&2, F.Finding>, z => Lazy.stop(List<&2, F.Finding>, Bool.or(z, Bool.not(Synonym.based(items))),
    [], _u => Synonym.over(Calls.defs(tree), path)), Paths.is_law_file(path), True{}, e)

def Laws.role_synonym(path, _text, _toks, tree, _bound, items):
  Equal.cong(Bool, List<&2, F.Finding>, z => Lazy.stop(List<&2, F.Finding>, Bool.or(z, Bool.not(Synonym.based(items))),
    [], _u => Synonym.over(Calls.defs(tree), path)), Role.is_law_file(Role.of_path(path)), Paths.is_law_file(path),
    L1.role_law_file_named(path))

def Laws.role_synonym_exempt(r, e, path, _text, _toks, tree, _bound, items):
  Equal.cong(Bool, List<&2, F.Finding>, z => Lazy.stop(List<&2, F.Finding>, Bool.or(z, Bool.not(Synonym.based(items))),
    [], _u => Synonym.over(Calls.defs(tree), path)), Role.is_law_file(r), True{}, e)
