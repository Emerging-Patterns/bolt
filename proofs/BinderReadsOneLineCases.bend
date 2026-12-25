# proofs of laws/BinderReadsOneLineCases.bend: a line's halves hold its tokens,
# and the cut is followed over the patterns to the first `:`
import Base
import ../laws/BinderReadsOneLineCases.bend as Laws
import ../laws/defs/ChainTokens.bend as D1
import ../src/syntax/bind.bend as Bind
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree
import ./lemmas/BoolEmptiness.bend as M0
import ./lemmas/ChainTokens.bend as M1

# the tokens of the two halves
def both(ct: Bind.Halves) -> List<&2, Lex.Tok>:
  Bind.Halves{head, tail} = ct
  M1.app(D1.written(head), D1.written(tail))

# a node before the first half is before the tokens of both
law onto_keeps:
  for +h: Tree.Node
  for ct: Bind.Halves
  {both(Bind.halves.onto(h, ct)) == M1.app(D1.written(h), both(ct)) : List<&2, Lex.Tok>}

def onto_keeps(h, ct):
  match ct:
    case Bind.Halves{+head, +tail}:
      M1.assoc(D1.written(h), D1.written(head), D1.written(tail))

# and before a line's, when the halves hold the rest of it
law onto_line:
  for +h: Tree.Node
  for +rest: Tree.Node
  for e: {both(Bind.halves(rest)) == D1.written(rest) : List<&2, Lex.Tok>}
  {both(Bind.halves.onto(h, Bind.halves(rest))) == D1.written(Tree.NCons{h, rest}) : List<&2, Lex.Tok>}

def onto_line(h, rest, e):
  Equal.trans(List<&2, Lex.Tok>, both(Bind.halves.onto(h, Bind.halves(rest))),
    M1.app(D1.written(h), both(Bind.halves(rest))), D1.written(Tree.NCons{h, rest}),
    onto_keeps(h, Bind.halves(rest)),
    Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(D1.written(h), z), both(Bind.halves(rest)),
      D1.written(rest), e))

# a line's halves hold its tokens
law halves_keep:
  for kids: Tree.Node
  {both(Bind.halves(kids)) == D1.written(kids) : List<&2, Lex.Tok>}

def halves_keep(kids):
  match kids:
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TColon{}, +t, +l, +c}}, +rest}:
      {==}
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TName{}, +t, +l, +c}}, +rest}:
      onto_line(Tree.Leaf{Lex.Tok{Lex.TName{}, t, l, c}}, rest, halves_keep(rest))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TUpper{}, +t, +l, +c}}, +rest}:
      onto_line(Tree.Leaf{Lex.Tok{Lex.TUpper{}, t, l, c}}, rest, halves_keep(rest))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TDotted{}, +t, +l, +c}}, +rest}:
      onto_line(Tree.Leaf{Lex.Tok{Lex.TDotted{}, t, l, c}}, rest, halves_keep(rest))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TWild{}, +t, +l, +c}}, +rest}:
      onto_line(Tree.Leaf{Lex.Tok{Lex.TWild{}, t, l, c}}, rest, halves_keep(rest))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TKey{}, +t, +l, +c}}, +rest}:
      onto_line(Tree.Leaf{Lex.Tok{Lex.TKey{}, t, l, c}}, rest, halves_keep(rest))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TNum{}, +t, +l, +c}}, +rest}:
      onto_line(Tree.Leaf{Lex.Tok{Lex.TNum{}, t, l, c}}, rest, halves_keep(rest))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TStr{}, +t, +l, +c}}, +rest}:
      onto_line(Tree.Leaf{Lex.Tok{Lex.TStr{}, t, l, c}}, rest, halves_keep(rest))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TChar{}, +t, +l, +c}}, +rest}:
      onto_line(Tree.Leaf{Lex.Tok{Lex.TChar{}, t, l, c}}, rest, halves_keep(rest))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TComment{}, +t, +l, +c}}, +rest}:
      onto_line(Tree.Leaf{Lex.Tok{Lex.TComment{}, t, l, c}}, rest, halves_keep(rest))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TSpace{}, +t, +l, +c}}, +rest}:
      onto_line(Tree.Leaf{Lex.Tok{Lex.TSpace{}, t, l, c}}, rest, halves_keep(rest))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TNewline{}, +t, +l, +c}}, +rest}:
      onto_line(Tree.Leaf{Lex.Tok{Lex.TNewline{}, t, l, c}}, rest, halves_keep(rest))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TOp{}, +t, +l, +c}}, +rest}:
      onto_line(Tree.Leaf{Lex.Tok{Lex.TOp{}, t, l, c}}, rest, halves_keep(rest))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TEq{}, +t, +l, +c}}, +rest}:
      onto_line(Tree.Leaf{Lex.Tok{Lex.TEq{}, t, l, c}}, rest, halves_keep(rest))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TBind{}, +t, +l, +c}}, +rest}:
      onto_line(Tree.Leaf{Lex.Tok{Lex.TBind{}, t, l, c}}, rest, halves_keep(rest))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TArrow{}, +t, +l, +c}}, +rest}:
      onto_line(Tree.Leaf{Lex.Tok{Lex.TArrow{}, t, l, c}}, rest, halves_keep(rest))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TLam{}, +t, +l, +c}}, +rest}:
      onto_line(Tree.Leaf{Lex.Tok{Lex.TLam{}, t, l, c}}, rest, halves_keep(rest))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TAll{}, +t, +l, +c}}, +rest}:
      onto_line(Tree.Leaf{Lex.Tok{Lex.TAll{}, t, l, c}}, rest, halves_keep(rest))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TAmp{}, +t, +l, +c}}, +rest}:
      onto_line(Tree.Leaf{Lex.Tok{Lex.TAmp{}, t, l, c}}, rest, halves_keep(rest))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TOpen{}, +t, +l, +c}}, +rest}:
      onto_line(Tree.Leaf{Lex.Tok{Lex.TOpen{}, t, l, c}}, rest, halves_keep(rest))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TClose{}, +t, +l, +c}}, +rest}:
      onto_line(Tree.Leaf{Lex.Tok{Lex.TClose{}, t, l, c}}, rest, halves_keep(rest))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TComma{}, +t, +l, +c}}, +rest}:
      onto_line(Tree.Leaf{Lex.Tok{Lex.TComma{}, t, l, c}}, rest, halves_keep(rest))
    case Tree.NCons{Tree.Group{+o, +k, +cl}, +rest}:
      onto_line(Tree.Group{o, k, cl}, rest, halves_keep(rest))
    case Tree.NCons{Tree.Stmt{+k, +ks, +b}, +rest}:
      onto_line(Tree.Stmt{k, ks, b}, rest, halves_keep(rest))
    case Tree.NCons{Tree.NNil{}, +rest}:
      onto_line(Tree.NNil{}, rest, halves_keep(rest))
    case Tree.NCons{Tree.NCons{+h, +tl}, +rest}:
      onto_line(Tree.NCons{h, tl}, rest, halves_keep(rest))
    case Tree.Leaf{+t}:
      M1.nil(D1.written(Tree.Leaf{t}))
    case Tree.Group{+o, +k, +c}:
      M1.nil(D1.written(Tree.Group{o, k, c}))
    case Tree.Stmt{+k, +ks, +b}:
      M1.nil(D1.written(Tree.Stmt{k, ks, b}))
    case Tree.NNil{}:
      M1.nil(D1.written(Tree.NNil{}))

# a case keeps its tokens, whatever its halves
law case_keeps:
  for +kids: Tree.Node
  for +body: Tree.Node
  for ct: Bind.Halves
  for e: {both(ct) == D1.written(kids) : List<&2, Lex.Tok>}
  {D1.written(Bind.inlined.case(kids, body, ct)) == M1.app(D1.written(kids), D1.written(body)) : List<&2, Lex.Tok>}

def case_keeps(kids, body, ct, e):
  match ct:
    case Bind.Halves{+head, Tree.NCons{+h, +t}}:
      +a = D1.written(head)
      +b = D1.written(Tree.NCons{h, t})
      +w = D1.written(body)
      Equal.trans(List<&2, Lex.Tok>, M1.app(a, M1.app(M1.app(b, w), [])), M1.app(a, M1.app(b, w)),
        M1.app(D1.written(kids), w),
        Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(a, z), M1.app(M1.app(b, w), []), M1.app(b, w),
          M1.nil(M1.app(b, w))),
        Equal.trans(List<&2, Lex.Tok>, M1.app(a, M1.app(b, w)), M1.app(M1.app(a, b), w), M1.app(D1.written(kids), w),
          Equal.sym(List<&2, Lex.Tok>, M1.app(M1.app(a, b), w), M1.app(a, M1.app(b, w)), M1.assoc(a, b, w)),
          Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(z, w), M1.app(a, b), D1.written(kids), e)))
    case Bind.Halves{+head, Tree.NNil{}}:
      {==}
    case Bind.Halves{+head, Tree.Leaf{+t}}:
      {==}
    case Bind.Halves{+head, Tree.Group{+o, +k, +c}}:
      {==}
    case Bind.Halves{+head, Tree.Stmt{+k, +ks, +b}}:
      {==}

# a statement keeps its tokens
law stmt_keeps:
  for k: Tree.StmtKind
  for +kids: Tree.Node
  for +body: Tree.Node
  {D1.written(Bind.inlined.stmt(k, kids, body)) == M1.app(D1.written(kids), D1.written(body)) : List<&2, Lex.Tok>}

def stmt_keeps(k, kids, body):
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
      case_keeps(kids, body, Bind.halves(kids), halves_keep(kids))
    case Tree.SFor{}:
      {==}
    case Tree.SLet{}:
      {==}
    case Tree.STerm{}:
      {==}

def Laws.inlined_keeps_tokens(root):
  match root:
    case Tree.NCons{Tree.Stmt{+k, +kids, +body}, +rest}:
      +w = D1.written(kids)
      +b = Bind.inlined(body)
      +s = D1.written(Bind.inlined.stmt(k, kids, b))
      +r = D1.written(Bind.inlined(rest))
      +want = M1.app(w, D1.written(body))
      Equal.trans(List<&2, Lex.Tok>, M1.app(s, r), M1.app(want, r), M1.app(want, D1.written(rest)),
        Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(z, r), s, want,
          Equal.trans(List<&2, Lex.Tok>, s, M1.app(w, D1.written(b)), want, stmt_keeps(k, kids, b),
            Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(w, z), D1.written(b), D1.written(body),
              Laws.inlined_keeps_tokens(body)))),
        Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(want, z), r, D1.written(rest),
          Laws.inlined_keeps_tokens(rest)))
    case Tree.NCons{Tree.Leaf{+t}, +rest}:
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(D1.written(Tree.Leaf{t}), z),
        D1.written(Bind.inlined(rest)), D1.written(rest),
        Laws.inlined_keeps_tokens(rest))
    case Tree.NCons{Tree.Group{+o, +k, +cl}, +rest}:
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(D1.written(Tree.Group{o, k, cl}), z),
        D1.written(Bind.inlined(rest)), D1.written(rest),
        Laws.inlined_keeps_tokens(rest))
    case Tree.NCons{Tree.NNil{}, +rest}:
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(D1.written(Tree.NNil{}), z),
        D1.written(Bind.inlined(rest)), D1.written(rest),
        Laws.inlined_keeps_tokens(rest))
    case Tree.NCons{Tree.NCons{+h, +tl}, +rest}:
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(D1.written(Tree.NCons{h, tl}), z),
        D1.written(Bind.inlined(rest)), D1.written(rest),
        Laws.inlined_keeps_tokens(rest))
    case Tree.Leaf{+t}:
      {==}
    case Tree.Group{+o, +k, +c}:
      {==}
    case Tree.Stmt{+k, +ks, +b}:
      {==}
    case Tree.NNil{}:
      {==}

def Laws.every_statement(_k, _kids, _body, _rest):
  {==}

# the line past the patterns and a `:`
def line(pats: Tree.Node, +t: String, +l: U32, +c: U32, tail: Tree.Node) -> Tree.Node:
  Bind.scopes.join(pats, Tree.NCons{Laws.colon(t, l, c), tail})

# a line of patterns, a `:` and more is cut after the `:`
law cut_after_patterns:
  for pats: Tree.Node
  for +t: String
  for +l: U32
  for +c: U32
  for +tail: Tree.Node
  for e: {Laws.patterns(pats) == True{} : Bool}
  {Bind.halves(line(pats, t, l, c, tail)) == Bind.Halves{line(pats, t, l, c, Tree.NNil{}), tail} : Bind.Halves}

def cut_after_patterns(pats, t, l, c, tail, e):
  match pats:
    case Tree.NNil{}:
      {==}
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TName{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TName{}, ht, hl, hc}}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TUpper{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TUpper{}, ht, hl, hc}}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TDotted{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TDotted{}, ht, hl, hc}}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TWild{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TWild{}, ht, hl, hc}}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TKey{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TKey{}, ht, hl, hc}}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TNum{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TNum{}, ht, hl, hc}}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TStr{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TStr{}, ht, hl, hc}}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TChar{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TChar{}, ht, hl, hc}}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TComment{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TComment{}, ht, hl, hc}}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TSpace{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TSpace{}, ht, hl, hc}}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TNewline{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TNewline{}, ht, hl, hc}}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TOp{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TOp{}, ht, hl, hc}}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TColon{}, +ht, +hl, +hc}}, +rest}:
      Empty.absurd({Bind.halves(line(Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TColon{}, ht, hl, hc}}, rest}, t, l, c, tail))
        == Bind.Halves{line(Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TColon{}, ht, hl, hc}}, rest}, t, l, c, Tree.NNil{}),
          tail} : Bind.Halves},
        M0.false_true(e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TEq{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TEq{}, ht, hl, hc}}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TBind{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TBind{}, ht, hl, hc}}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TArrow{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TArrow{}, ht, hl, hc}}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TLam{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TLam{}, ht, hl, hc}}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TAll{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TAll{}, ht, hl, hc}}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TAmp{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TAmp{}, ht, hl, hc}}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TOpen{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TOpen{}, ht, hl, hc}}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TClose{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TClose{}, ht, hl, hc}}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TComma{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TComma{}, ht, hl, hc}}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.NCons{Tree.Group{+o, +k, +cl}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Group{o, k, cl}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.NCons{Tree.Stmt{+k, +ks, +b}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Stmt{k, ks, b}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.NCons{Tree.NNil{}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.NNil{}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.NCons{Tree.NCons{+h, +tl}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.NCons{h, tl}, z),
        Bind.halves(line(rest, t, l, c, tail)), Bind.Halves{line(rest, t, l, c, Tree.NNil{}), tail},
        cut_after_patterns(rest, t, l, c, tail, e))
    case Tree.Leaf{+tk}:
      Empty.absurd({Bind.halves(line(Tree.Leaf{tk}, t, l, c, tail))
        == Bind.Halves{line(Tree.Leaf{tk}, t, l, c, Tree.NNil{}), tail} : Bind.Halves},
        M0.false_true(e))
    case Tree.Group{+o, +k, +cl}:
      Empty.absurd({Bind.halves(line(Tree.Group{o, k, cl}, t, l, c, tail))
        == Bind.Halves{line(Tree.Group{o, k, cl}, t, l, c, Tree.NNil{}), tail} : Bind.Halves},
        M0.false_true(e))
    case Tree.Stmt{+k, +ks, +b}:
      Empty.absurd({Bind.halves(line(Tree.Stmt{k, ks, b}, t, l, c, tail))
        == Bind.Halves{line(Tree.Stmt{k, ks, b}, t, l, c, Tree.NNil{}), tail} : Bind.Halves},
        M0.false_true(e))

# a line of patterns alone has no second half
law cut_of_patterns:
  for pats: Tree.Node
  for e: {Laws.patterns(pats) == True{} : Bool}
  {Bind.halves(pats) == Bind.Halves{pats, Tree.NNil{}} : Bind.Halves}

def cut_of_patterns(pats, e):
  match pats:
    case Tree.NNil{}:
      {==}
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TName{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TName{}, ht, hl, hc}}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TUpper{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TUpper{}, ht, hl, hc}}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TDotted{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TDotted{}, ht, hl, hc}}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TWild{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TWild{}, ht, hl, hc}}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TKey{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TKey{}, ht, hl, hc}}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TNum{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TNum{}, ht, hl, hc}}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TStr{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TStr{}, ht, hl, hc}}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TChar{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TChar{}, ht, hl, hc}}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TComment{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TComment{}, ht, hl, hc}}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TSpace{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TSpace{}, ht, hl, hc}}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TNewline{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TNewline{}, ht, hl, hc}}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TOp{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TOp{}, ht, hl, hc}}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TColon{}, +ht, +hl, +hc}}, +rest}:
      Empty.absurd({Bind.halves(Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TColon{}, ht, hl, hc}},
        rest}) == Bind.Halves{Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TColon{}, ht, hl, hc}}, rest},
          Tree.NNil{}} : Bind.Halves},
        M0.false_true(e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TEq{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TEq{}, ht, hl, hc}}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TBind{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TBind{}, ht, hl, hc}}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TArrow{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TArrow{}, ht, hl, hc}}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TLam{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TLam{}, ht, hl, hc}}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TAll{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TAll{}, ht, hl, hc}}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TAmp{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TAmp{}, ht, hl, hc}}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TOpen{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TOpen{}, ht, hl, hc}}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TClose{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TClose{}, ht, hl, hc}}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TComma{}, +ht, +hl, +hc}}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Leaf{Lex.Tok{Lex.TComma{}, ht, hl, hc}}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.NCons{Tree.Group{+o, +k, +cl}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Group{o, k, cl}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.NCons{Tree.Stmt{+k, +ks, +b}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.Stmt{k, ks, b}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.NCons{Tree.NNil{}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.NNil{}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.NCons{Tree.NCons{+h, +tl}, +rest}:
      Equal.cong(Bind.Halves, Bind.Halves, z => Bind.halves.onto(Tree.NCons{h, tl}, z),
        Bind.halves(rest), Bind.Halves{rest, Tree.NNil{}}, cut_of_patterns(rest, e))
    case Tree.Leaf{+tk}:
      Empty.absurd({Bind.halves(Tree.Leaf{tk}) == Bind.Halves{Tree.Leaf{tk}, Tree.NNil{}} : Bind.Halves},
        M0.false_true(e))
    case Tree.Group{+o, +k, +cl}:
      Empty.absurd({Bind.halves(Tree.Group{o, k, cl}) == Bind.Halves{Tree.Group{o, k, cl}, Tree.NNil{}} : Bind.Halves},
        M0.false_true(e))
    case Tree.Stmt{+k, +ks, +b}:
      Empty.absurd({Bind.halves(Tree.Stmt{k, ks, b}) == Bind.Halves{Tree.Stmt{k, ks, b}, Tree.NNil{}} : Bind.Halves},
        M0.false_true(e))

def Laws.body_goes_under(pats, t, l, c, h, more, body, e):
  +tail = {Tree.NCons{h, more} : Tree.Node}
  +kids = line(pats, t, l, c, tail)
  Equal.cong(Bind.Halves, Tree.Node, z => Bind.inlined.case(kids, body, z), Bind.halves(kids),
    Bind.Halves{line(pats, t, l, c, Tree.NNil{}), tail}, cut_after_patterns(pats, t, l, c, tail, e))

def Laws.let_or_term(k):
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
      {==}
    case Tree.SFor{}:
      {==}
    case Tree.SLet{}:
      {==}
    case Tree.STerm{}:
      {==}

def Laws.body_below(pats, t, l, c, body, e):
  +kids = line(pats, t, l, c, Tree.NNil{})
  Equal.cong(Bind.Halves, Tree.Node, z => Bind.inlined.case(kids, body, z), Bind.halves(kids),
    Bind.Halves{kids, Tree.NNil{}}, cut_after_patterns(pats, t, l, c, Tree.NNil{}, e))

def Laws.no_colon(pats, body, e):
  Equal.cong(Bind.Halves, Tree.Node, z => Bind.inlined.case(pats, body, z), Bind.halves(pats),
    Bind.Halves{pats, Tree.NNil{}}, cut_of_patterns(pats, e))

def Laws.others_stand(k, kids, body, e):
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
      Empty.absurd({Bind.inlined.stmt(Tree.SCase{}, kids, body) == Tree.Stmt{Tree.SCase{}, kids, body} : Tree.Node},
        M0.false_true(e))
    case Tree.SFor{}:
      {==}
    case Tree.SLet{}:
      {==}
    case Tree.STerm{}:
      {==}
