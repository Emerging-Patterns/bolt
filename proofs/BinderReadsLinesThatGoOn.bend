# proofs of laws/BinderReadsLinesThatGoOn.bend: the tokens are followed
# through each way of joining, and the rest is one step of the join, with the
# test a law assumes put in its place
import Base
import ../src/syntax/bind.bend as Bind
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree
import ../src/lazy/lazy.bend as Lazy
import ../laws/BinderReadsLinesThatGoOn.bend as Laws
import ../laws/defs/ChainTokens.bend as D1
import ./lemmas/BoolEmptiness.bend as M0
import ./lemmas/ChainTokens.bend as M1

# the tokens of a statement and of what follows it
def told(kids: List<&2, Lex.Tok>, body: List<&2, Lex.Tok>, rest: List<&2, Lex.Tok>) -> List<&2, Lex.Tok>:
  M1.app(M1.app(kids, body), rest)

# a line put after others is a line put before what follows it
law glue:
  for +a: List<&2, Lex.Tok>
  for +b: List<&2, Lex.Tok>
  for +c: List<&2, Lex.Tok>
  for +d: List<&2, Lex.Tok>
  {told(M1.app(a, b), c, d) == M1.app(a, told(b, c, d)) : List<&2, Lex.Tok>}

def glue(a, b, c, d):
  Equal.trans(List<&2, Lex.Tok>, told(M1.app(a, b), c, d), told(a, M1.app(b, c), d), M1.app(a, told(b, c, d)),
    Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(z, d), M1.app(M1.app(a, b), c),
      M1.app(a, M1.app(b, c)), M1.assoc(a, b, c)),
    M1.assoc(a, M1.app(b, c), d))

# the tokens of the lines a case goes on to, or these when it goes on to none
def held(found: Maybe<&2, Bind.More>, none: List<&2, Lex.Tok>) -> List<&2, Lex.Tok>:
  match found:
    case None{}:
      none
    case Some{Bind.More{kids, body, rest}}:
      told(D1.written(kids), D1.written(body), D1.written(rest))

# joined kids hold the one's tokens and then the other's, whatever follows
law kids_join:
  for +kids: Tree.Node
  for +more: Tree.Node
  for +c: List<&2, Lex.Tok>
  for +d: List<&2, Lex.Tok>
  {told(D1.written(Bind.scopes.join(kids, more)), c, d)
    == M1.app(D1.written(kids), told(D1.written(more), c, d)) : List<&2, Lex.Tok>}

def kids_join(kids, more, c, d):
  Equal.trans(List<&2, Lex.Tok>, told(D1.written(Bind.scopes.join(kids, more)), c, d),
    told(M1.app(D1.written(kids), D1.written(more)), c, d), M1.app(D1.written(kids), told(D1.written(more), c, d)),
    Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => told(z, c, d), D1.written(Bind.scopes.join(kids, more)),
      M1.app(D1.written(kids), D1.written(more)), M1.join(kids, more)),
    glue(D1.written(kids), D1.written(more), c, d))

# the same, when nothing is under the first line and the tokens after it are
# known
law kids_join_to:
  for +kids: Tree.Node
  for +more: Tree.Node
  for +c: List<&2, Lex.Tok>
  for +d: List<&2, Lex.Tok>
  for +w: List<&2, Lex.Tok>
  for e: {told(D1.written(more), c, d) == w : List<&2, Lex.Tok>}
  {told(D1.written(Bind.scopes.join(kids, more)), c, d) == told(D1.written(kids), [], w) : List<&2, Lex.Tok>}

def kids_join_to(kids, more, c, d, w, e):
  +k = D1.written(kids)
  Equal.trans(List<&2, Lex.Tok>, told(D1.written(Bind.scopes.join(kids, more)), c, d),
    M1.app(k, told(D1.written(more), c, d)), told(k, [], w), kids_join(kids, more, c, d),
    Equal.trans(List<&2, Lex.Tok>, M1.app(k, told(D1.written(more), c, d)), M1.app(k, w), told(k, [], w),
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(k, z), told(D1.written(more), c, d), w, e),
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(z, w), k, M1.app(k, []),
        Equal.sym(List<&2, Lex.Tok>, M1.app(k, []), k, M1.nil(k)))))

# a line put before the lines found after it keeps the tokens
law before_keeps:
  for under: Tree.Node
  for +kids: Tree.Node
  for found: Maybe<&2, Bind.More>
  for +w: List<&2, Lex.Tok>
  for e: {held(found, w) == w : List<&2, Lex.Tok>}
  {held(Bind.joined.before(under, kids, found), told(D1.written(kids), D1.written(under), w))
    == told(D1.written(kids), D1.written(under), w) : List<&2, Lex.Tok>}

def before_keeps(under, kids, found, w, e):
  match under found:
    case Tree.NNil{} Some{Bind.More{+more, +body, +rest}}:
      kids_join_to(kids, more, D1.written(body), D1.written(rest), w, e)
    case Tree.NNil{} None{}:
      {==}
    case Tree.Leaf{_t} _f:
      {==}
    case Tree.Group{_o, _k, _c} _f:
      {==}
    case Tree.Stmt{_k, _ks, _b} _f:
      {==}
    case Tree.NCons{_h, _t} _f:
      {==}

# the lines found hold the tokens of the ones looked through
law pats_step:
  for b: Bool
  for +kids: Tree.Node
  for +body: Tree.Node
  for +rest: Tree.Node
  for e: {held(Bind.joined.pats(rest), D1.written(rest)) == D1.written(rest) : List<&2, Lex.Tok>}
  {held(Lazy.stop(Maybe<&2, Bind.More>, b, Some{Bind.More{kids, body, rest}},
      _u => Bind.joined.before(body, kids, Bind.joined.pats(rest))),
      told(D1.written(kids), D1.written(body), D1.written(rest)))
    == told(D1.written(kids), D1.written(body), D1.written(rest)) : List<&2, Lex.Tok>}

def pats_step(b, kids, body, rest, e):
  match b:
    case True{}:
      {==}
    case False{}:
      before_keeps(body, kids, Bind.joined.pats(rest), D1.written(rest), e)

# the lines a case goes on to hold the tokens of the ones looked through
law pats_keeps:
  for n: Tree.Node
  {held(Bind.joined.pats(n), D1.written(n)) == D1.written(n) : List<&2, Lex.Tok>}

def pats_keeps(n):
  match n:
    case Tree.NCons{Tree.Stmt{k, +kids, +body}, +rest}:
      match k:
        case Tree.STerm{}:
          pats_step(Bind.joined.colon(kids), kids, body, rest, pats_keeps(rest))
        case Tree.SDef{}:
          {==}
        case Tree.SType{}:
          {==}
        case Tree.SLaw{}:
          {==}
        case Tree.SImport{}:
          {==}
        case Tree.SCase{}:
          {==}
        case Tree.SFor{}:
          {==}
        case Tree.SLet{}:
          {==}
    case Tree.NCons{Tree.Leaf{_t}, _r}:
      {==}
    case Tree.NCons{Tree.Group{_o, _k, _c}, _r}:
      {==}
    case Tree.NCons{Tree.NNil{}, _r}:
      {==}
    case Tree.NCons{Tree.NCons{_h, _t}, _r}:
      {==}
    case Tree.Leaf{_t}:
      {==}
    case Tree.Group{_o, _k, _c}:
      {==}
    case Tree.Stmt{_k, _ks, _b}:
      {==}
    case Tree.NNil{}:
      {==}

# a term made one with the one after it keeps the tokens of both
law term_keeps:
  for +kids: Tree.Node
  for body: Tree.Node
  for rest: Tree.Node
  {D1.written(Bind.joined.term(kids, body, rest)) == told(D1.written(kids), D1.written(body), D1.written(rest))
    : List<&2, Lex.Tok>}

def term_keeps(kids, body, rest):
  match body rest:
    case Tree.NNil{} Tree.NCons{Tree.Stmt{k, +more, +below}, +left}:
      match k:
        case Tree.STerm{}:
          kids_join_to(kids, more, D1.written(below), D1.written(left),
            told(D1.written(more), D1.written(below), D1.written(left)), {==})
        case Tree.SDef{}:
          {==}
        case Tree.SType{}:
          {==}
        case Tree.SLaw{}:
          {==}
        case Tree.SImport{}:
          {==}
        case Tree.SCase{}:
          {==}
        case Tree.SFor{}:
          {==}
        case Tree.SLet{}:
          {==}
    case Tree.NNil{} Tree.NCons{Tree.Leaf{_t}, _r}:
      {==}
    case Tree.NNil{} Tree.NCons{Tree.Group{_o, _k, _c}, _r}:
      {==}
    case Tree.NNil{} Tree.NCons{Tree.NNil{}, _r}:
      {==}
    case Tree.NNil{} Tree.NCons{Tree.NCons{_h, _t}, _r}:
      {==}
    case Tree.NNil{} Tree.Leaf{_t}:
      {==}
    case Tree.NNil{} Tree.Group{_o, _k, _c}:
      {==}
    case Tree.NNil{} Tree.Stmt{_k, _ks, _b}:
      {==}
    case Tree.NNil{} Tree.NNil{}:
      {==}
    case Tree.Leaf{_t} _r:
      {==}
    case Tree.Group{_o, _k, _c} _r:
      {==}
    case Tree.Stmt{_k, _ks, _b} _r:
      {==}
    case Tree.NCons{_h, _t} _r:
      {==}

# a case made one with lines beside it keeps the tokens of them all
law beside_keeps:
  for +kids: Tree.Node
  for +rest: Tree.Node
  for found: Maybe<&2, Bind.More>
  for e: {held(found, D1.written(rest)) == D1.written(rest) : List<&2, Lex.Tok>}
  {D1.written(Bind.joined.beside(kids, rest, found))
    == told(D1.written(kids), [], D1.written(rest)) : List<&2, Lex.Tok>}

def beside_keeps(kids, rest, found, e):
  match found:
    case None{}:
      {==}
    case Some{Bind.More{+more, +below, +left}}:
      kids_join_to(kids, more, D1.written(below), D1.written(left), D1.written(rest), e)

# joined kids over a joined body hold the tokens of the four in order
law four:
  for +kids: Tree.Node
  for +more: Tree.Node
  for +below: Tree.Node
  for +left: Tree.Node
  {M1.app(D1.written(Bind.scopes.join(kids, more)), D1.written(Bind.scopes.join(below, left)))
    == M1.app(D1.written(kids), told(D1.written(more), D1.written(below), D1.written(left))) : List<&2, Lex.Tok>}

def four(kids, more, below, left):
  +k = D1.written(kids)
  +m = D1.written(more)
  +b = D1.written(below)
  +l = D1.written(left)
  +km = D1.written(Bind.scopes.join(kids, more))
  +bl = D1.written(Bind.scopes.join(below, left))
  Equal.trans(List<&2, Lex.Tok>, M1.app(km, bl), M1.app(M1.app(k, m), bl), M1.app(k, told(m, b, l)),
    Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(z, bl), km, M1.app(k, m), M1.join(kids, more)),
    Equal.trans(List<&2, Lex.Tok>, M1.app(M1.app(k, m), bl), M1.app(M1.app(k, m), M1.app(b, l)),
      M1.app(k, told(m, b, l)),
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(M1.app(k, m), z), bl, M1.app(b, l),
        M1.join(below, left)),
      Equal.trans(List<&2, Lex.Tok>, M1.app(M1.app(k, m), M1.app(b, l)), M1.app(k, M1.app(m, M1.app(b, l))),
        M1.app(k, told(m, b, l)), M1.assoc(k, m, M1.app(b, l)),
        Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(k, z), M1.app(m, M1.app(b, l)), told(m, b, l),
          Equal.sym(List<&2, Lex.Tok>, told(m, b, l), M1.app(m, M1.app(b, l)), M1.assoc(m, b, l))))))

# a case made one with lines under it keeps the tokens of them all
law under_keeps:
  for +kids: Tree.Node
  for +body: Tree.Node
  for +rest: Tree.Node
  for found: Maybe<&2, Bind.More>
  for e: {held(found, D1.written(body)) == D1.written(body) : List<&2, Lex.Tok>}
  {D1.written(Bind.joined.under(kids, body, rest, found))
    == told(D1.written(kids), D1.written(body), D1.written(rest)) : List<&2, Lex.Tok>}

def under_keeps(kids, body, rest, found, e):
  match found:
    case None{}:
      {==}
    case Some{Bind.More{+more, +below, +left}}:
      +k = D1.written(kids)
      +w = told(D1.written(more), D1.written(below), D1.written(left))
      +j = M1.app(D1.written(Bind.scopes.join(kids, more)), D1.written(Bind.scopes.join(below, left)))
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(z, D1.written(rest)), j, M1.app(k, D1.written(body)),
        Equal.trans(List<&2, Lex.Tok>, j, M1.app(k, w), M1.app(k, D1.written(body)), four(kids, more, below, left),
          Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(k, z), w, D1.written(body), e)))

# a case that goes on, either way, keeps the tokens
law case_keeps:
  for +kids: Tree.Node
  for +body: Tree.Node
  for +rest: Tree.Node
  {D1.written(Bind.joined.case(kids, body, rest)) == told(D1.written(kids), D1.written(body), D1.written(rest))
    : List<&2, Lex.Tok>}

def case_keeps(kids, body, rest):
  match body:
    case Tree.NNil{}:
      beside_keeps(kids, rest, Bind.joined.pats(rest), pats_keeps(rest))
    case Tree.Leaf{+t}:
      {==}
    case Tree.Group{+o, +k, +c}:
      {==}
    case Tree.Stmt{+k, +ks, +b}:
      {==}
    case Tree.NCons{+h, +t}:
      +whole = {Tree.NCons{h, t} : Tree.Node}
      under_keeps(kids, whole, rest, Bind.joined.pats(whole), pats_keeps(whole))

# a `for` made one with the term under it keeps the tokens of both
law for_keeps:
  for +kids: Tree.Node
  for body: Tree.Node
  for +rest: Tree.Node
  {D1.written(Bind.joined.for(kids, body, rest)) == told(D1.written(kids), D1.written(body), D1.written(rest))
    : List<&2, Lex.Tok>}

def for_keeps(kids, body, rest):
  match body:
    case Tree.NCons{Tree.Stmt{k, +more, +below}, +left}:
      match k:
        case Tree.STerm{}:
          under_keeps(kids, Laws.before(Tree.STerm{}, more, below, left), rest, Some{Bind.More{more, below, left}},
            {==})
        case Tree.SDef{}:
          {==}
        case Tree.SType{}:
          {==}
        case Tree.SLaw{}:
          {==}
        case Tree.SImport{}:
          {==}
        case Tree.SCase{}:
          {==}
        case Tree.SFor{}:
          {==}
        case Tree.SLet{}:
          {==}
    case Tree.NCons{Tree.Leaf{+t}, +r}:
      {==}
    case Tree.NCons{Tree.Group{+o, +k, +c}, +r}:
      {==}
    case Tree.NCons{Tree.NNil{}, +r}:
      {==}
    case Tree.NCons{Tree.NCons{+h, +t}, +r}:
      {==}
    case Tree.Leaf{+t}:
      {==}
    case Tree.Group{+o, +k, +c}:
      {==}
    case Tree.Stmt{+k, +ks, +b}:
      {==}
    case Tree.NNil{}:
      {==}

# a `for` keeps its tokens whether or not its line ends open
law for_step:
  for b: Bool
  for +kids: Tree.Node
  for +body: Tree.Node
  for +rest: Tree.Node
  {D1.written(Lazy.either(Tree.Node, b, _u => Bind.joined.for(kids, body, rest),
      _v => Laws.before(Tree.SFor{}, kids, body, rest)))
    == told(D1.written(kids), D1.written(body), D1.written(rest)) : List<&2, Lex.Tok>}

def for_step(b, kids, body, rest):
  match b:
    case True{}:
      for_keeps(kids, body, rest)
    case False{}:
      {==}

# a term keeps its tokens whether or not its line ends open
law term_step:
  for b: Bool
  for +kids: Tree.Node
  for +body: Tree.Node
  for +rest: Tree.Node
  {D1.written(Lazy.either(Tree.Node, b, _u => Bind.joined.term(kids, body, rest),
      _v => Laws.before(Tree.STerm{}, kids, body, rest)))
    == told(D1.written(kids), D1.written(body), D1.written(rest)) : List<&2, Lex.Tok>}

def term_step(b, kids, body, rest):
  match b:
    case True{}:
      term_keeps(kids, body, rest)
    case False{}:
      {==}

# a case keeps its tokens whether or not its line holds the `:`
law case_step:
  for b: Bool
  for +kids: Tree.Node
  for +body: Tree.Node
  for +rest: Tree.Node
  {D1.written(Lazy.either(Tree.Node, b, _u => Laws.before(Tree.SCase{}, kids, body, rest),
      _v => Bind.joined.case(kids, body, rest)))
    == told(D1.written(kids), D1.written(body), D1.written(rest)) : List<&2, Lex.Tok>}

def case_step(b, kids, body, rest):
  match b:
    case True{}:
      {==}
    case False{}:
      case_keeps(kids, body, rest)

# a statement made one with those it goes on to keeps the tokens
law stmt_keeps:
  for k: Tree.StmtKind
  for +kids: Tree.Node
  for +body: Tree.Node
  for +rest: Tree.Node
  {D1.written(Bind.joined.stmt(k, kids, body, rest)) == told(D1.written(kids), D1.written(body), D1.written(rest))
    : List<&2, Lex.Tok>}

def stmt_keeps(k, kids, body, rest):
  match k:
    case Tree.STerm{}:
      term_step(Bind.joined.open(Bind.plan.last(kids)), kids, body, rest)
    case Tree.SCase{}:
      case_step(Bind.joined.colon(kids), kids, body, rest)
    case Tree.SDef{}:
      {==}
    case Tree.SType{}:
      {==}
    case Tree.SLaw{}:
      {==}
    case Tree.SImport{}:
      {==}
    case Tree.SFor{}:
      for_step(Bind.joined.open(Bind.plan.last(kids)), kids, body, rest)
    case Tree.SLet{}:
      {==}

def Laws.joined_keeps_tokens(root):
  match root:
    case Tree.NCons{Tree.Stmt{k, +kids, +body}, +rest}:
      +w = D1.written(kids)
      +b = Bind.joined(body)
      +r = Bind.joined(rest)
      Equal.trans(List<&2, Lex.Tok>, D1.written(Bind.joined.stmt(k, kids, b, r)), told(w, D1.written(b), D1.written(r)),
        told(w, D1.written(body), D1.written(rest)), stmt_keeps(k, kids, b, r),
        Equal.trans(List<&2, Lex.Tok>, told(w, D1.written(b), D1.written(r)), told(w, D1.written(body), D1.written(r)),
          told(w, D1.written(body), D1.written(rest)),
          Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => told(w, z, D1.written(r)), D1.written(b),
            D1.written(body),
            Laws.joined_keeps_tokens(body)),
          Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => told(w, D1.written(body), z), D1.written(r),
            D1.written(rest),
            Laws.joined_keeps_tokens(rest))))
    case Tree.NCons{Tree.Leaf{+t}, +rest}:
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(D1.written(Tree.Leaf{t}), z),
        D1.written(Bind.joined(rest)),
        D1.written(rest), Laws.joined_keeps_tokens(rest))
    case Tree.NCons{Tree.Group{+o, +k, +c}, +rest}:
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(D1.written(Tree.Group{o, k, c}), z),
        D1.written(Bind.joined(rest)),
        D1.written(rest), Laws.joined_keeps_tokens(rest))
    case Tree.NCons{Tree.NNil{}, +rest}:
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(D1.written(Tree.NNil{}), z),
        D1.written(Bind.joined(rest)),
        D1.written(rest), Laws.joined_keeps_tokens(rest))
    case Tree.NCons{Tree.NCons{+h, +t}, +rest}:
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(D1.written(Tree.NCons{h, t}), z),
        D1.written(Bind.joined(rest)),
        D1.written(rest), Laws.joined_keeps_tokens(rest))
    case Tree.Leaf{_t}:
      {==}
    case Tree.Group{_o, _k, _c}:
      {==}
    case Tree.Stmt{_k, _ks, _b}:
      {==}
    case Tree.NNil{}:
      {==}

def Laws.read_joined(_root, _lines):
  {==}

def Laws.read_from_the_last(_k, _kids, _body, _rest):
  {==}

def Laws.open_ends(k):
  match k:
    case Lex.TName{}:
      {==}
    case Lex.TUpper{}:
      {==}
    case Lex.TDotted{}:
      {==}
    case Lex.TWild{}:
      {==}
    case Lex.TKey{}:
      {==}
    case Lex.TNum{}:
      {==}
    case Lex.TStr{}:
      {==}
    case Lex.TChar{}:
      {==}
    case Lex.TComment{}:
      {==}
    case Lex.TSpace{}:
      {==}
    case Lex.TNewline{}:
      {==}
    case Lex.TOp{}:
      {==}
    case Lex.TColon{}:
      {==}
    case Lex.TEq{}:
      {==}
    case Lex.TBind{}:
      {==}
    case Lex.TArrow{}:
      {==}
    case Lex.TLam{}:
      {==}
    case Lex.TAll{}:
      {==}
    case Lex.TAmp{}:
      {==}
    case Lex.TOpen{}:
      {==}
    case Lex.TClose{}:
      {==}
    case Lex.TComma{}:
      {==}

# a term is what its line's end makes it
law term_by:
  for +kids: Tree.Node
  for +body: Tree.Node
  for +rest: Tree.Node
  for b: Bool
  for e: {Bind.joined.open(Bind.plan.last(kids)) == b : Bool}
  {Bind.joined.stmt(Tree.STerm{}, kids, body, rest)
    == Lazy.either(Tree.Node, b, _u => Bind.joined.term(kids, body, rest),
      _v => Laws.before(Tree.STerm{}, kids, body, rest)) : Tree.Node}

def term_by(kids, body, rest, b, e):
  %e : {Bind.joined.stmt(Tree.STerm{}, kids, body, rest)
    == Lazy.either(Tree.Node, _, _u => Bind.joined.term(kids, body, rest),
      _v => Laws.before(Tree.STerm{}, kids, body, rest)) : Tree.Node}
  {==}

# a case is what the `:` on its line makes it
law case_by:
  for +kids: Tree.Node
  for +body: Tree.Node
  for +rest: Tree.Node
  for b: Bool
  for e: {Bind.joined.colon(kids) == b : Bool}
  {Bind.joined.stmt(Tree.SCase{}, kids, body, rest)
    == Lazy.either(Tree.Node, b, _u => Laws.before(Tree.SCase{}, kids, body, rest),
      _v => Bind.joined.case(kids, body, rest)) : Tree.Node}

def case_by(kids, body, rest, b, e):
  %e : {Bind.joined.stmt(Tree.SCase{}, kids, body, rest)
    == Lazy.either(Tree.Node, _, _u => Laws.before(Tree.SCase{}, kids, body, rest),
      _v => Bind.joined.case(kids, body, rest)) : Tree.Node}
  {==}

# the lines a case goes on to are what the `:` on the first makes them
law pats_by:
  for +line: Tree.Node
  for +below: Tree.Node
  for +rest: Tree.Node
  for b: Bool
  for e: {Bind.joined.colon(line) == b : Bool}
  {Bind.joined.pats(Laws.before(Tree.STerm{}, line, below, rest))
    == Lazy.stop(Maybe<&2, Bind.More>, b, Some{Bind.More{line, below, rest}},
      _u => Bind.joined.before(below, line, Bind.joined.pats(rest))) : Maybe<&2, Bind.More>}

def pats_by(line, below, rest, b, e):
  %e : {Bind.joined.pats(Laws.before(Tree.STerm{}, line, below, rest))
    == Lazy.stop(Maybe<&2, Bind.More>, _, Some{Bind.More{line, below, rest}},
      _u => Bind.joined.before(below, line, Bind.joined.pats(rest))) : Maybe<&2, Bind.More>}
  {==}

def Laws.term_goes_on(kids, line, below, rest, e):
  term_by(kids, Tree.NNil{}, Laws.before(Tree.STerm{}, line, below, rest), True{}, e)

def Laws.term_ends(kids, body, rest, e):
  term_by(kids, body, rest, False{}, e)

# a `for` is what its line's end makes it
law for_by:
  for +kids: Tree.Node
  for +body: Tree.Node
  for +rest: Tree.Node
  for b: Bool
  for e: {Bind.joined.open(Bind.plan.last(kids)) == b : Bool}
  {Bind.joined.stmt(Tree.SFor{}, kids, body, rest)
    == Lazy.either(Tree.Node, b, _u => Bind.joined.for(kids, body, rest),
      _v => Laws.before(Tree.SFor{}, kids, body, rest)) : Tree.Node}

def for_by(kids, body, rest, b, e):
  %e : {Bind.joined.stmt(Tree.SFor{}, kids, body, rest)
    == Lazy.either(Tree.Node, _, _u => Bind.joined.for(kids, body, rest),
      _v => Laws.before(Tree.SFor{}, kids, body, rest)) : Tree.Node}
  {==}

def Laws.for_goes_on(kids, line, below, more, rest, e):
  for_by(kids, Laws.before(Tree.STerm{}, line, below, more), rest, True{}, e)

def Laws.for_ends(kids, body, rest, e):
  for_by(kids, body, rest, False{}, e)

def Laws.case_ends(kids, body, rest, e):
  case_by(kids, body, rest, True{}, e)

def Laws.case_goes_on_under(kids, line, below, more, rest, e0, e1):
  +body = {Laws.before(Tree.STerm{}, line, below, more) : Tree.Node}
  Equal.trans(Tree.Node, Bind.joined.stmt(Tree.SCase{}, kids, body, rest),
    Bind.joined.under(kids, body, rest, Bind.joined.pats(body)),
    Laws.before(Tree.SCase{}, Bind.scopes.join(kids, line), Bind.scopes.join(below, more), rest),
    case_by(kids, body, rest, False{}, e0),
    Equal.cong(Maybe<&2, Bind.More>, Tree.Node, z => Bind.joined.under(kids, body, rest, z), Bind.joined.pats(body),
      Some{Bind.More{line, below, more}}, pats_by(line, below, more, True{}, e1)))

def Laws.case_goes_on_beside(kids, line, below, rest, e0, e1):
  +after = {Laws.before(Tree.STerm{}, line, below, rest) : Tree.Node}
  Equal.trans(Tree.Node, Bind.joined.stmt(Tree.SCase{}, kids, Tree.NNil{}, after),
    Bind.joined.beside(kids, after, Bind.joined.pats(after)),
    Laws.before(Tree.SCase{}, Bind.scopes.join(kids, line), below, rest),
    case_by(kids, Tree.NNil{}, after, False{}, e0),
    Equal.cong(Maybe<&2, Bind.More>, Tree.Node, z => Bind.joined.beside(kids, after, z), Bind.joined.pats(after),
      Some{Bind.More{line, below, rest}}, pats_by(line, below, rest, True{}, e1)))

def Laws.patterns_pass_through(line, rest, e):
  pats_by(line, Tree.NNil{}, rest, False{}, e)

# with no line to go on to, a case beside others stands alone
law none_beside:
  for +kids: Tree.Node
  for +rest: Tree.Node
  for found: Maybe<&2, Bind.More>
  for e: {Maybe.is_none(&2, Bind.More, found) == True{} : Bool}
  {Bind.joined.beside(kids, rest, found) == Laws.before(Tree.SCase{}, kids, Tree.NNil{}, rest) : Tree.Node}

def none_beside(kids, rest, found, e):
  match found:
    case None{}:
      {==}
    case Some{Bind.More{+more, +below, +left}}:
      Empty.absurd({Bind.joined.beside(kids, rest, Some{Bind.More{more, below, left}})
        == Laws.before(Tree.SCase{}, kids, Tree.NNil{}, rest) : Tree.Node},
        M0.false_true(e))

def Laws.case_unfinished(kids, rest, e0, e1):
  Equal.trans(Tree.Node, Bind.joined.stmt(Tree.SCase{}, kids, Tree.NNil{}, rest),
    Bind.joined.beside(kids, rest, Bind.joined.pats(rest)), Laws.before(Tree.SCase{}, kids, Tree.NNil{}, rest),
    case_by(kids, Tree.NNil{}, rest, False{}, e0), none_beside(kids, rest, Bind.joined.pats(rest), e1))

def Laws.others_stand(k, kids, body, rest, e):
  match k:
    case Tree.SDef{}:
      {==}
    case Tree.SType{}:
      {==}
    case Tree.SLaw{}:
      {==}
    case Tree.SImport{}:
      {==}
    case Tree.SCase{}:
      Empty.absurd({Bind.joined.stmt(Tree.SCase{}, kids, body, rest)
        == Laws.before(Tree.SCase{}, kids, body, rest) : Tree.Node},
        M0.false_true(e))
    case Tree.SFor{}:
      Empty.absurd({Bind.joined.stmt(Tree.SFor{}, kids, body, rest)
        == Laws.before(Tree.SFor{}, kids, body, rest) : Tree.Node},
        M0.false_true(e))
    case Tree.SLet{}:
      {==}
    case Tree.STerm{}:
      Empty.absurd({Bind.joined.stmt(Tree.STerm{}, kids, body, rest)
        == Laws.before(Tree.STerm{}, kids, body, rest) : Tree.Node},
        M0.false_true(e))
