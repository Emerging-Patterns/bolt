# proofs of laws/TypedStepBindsNothing.bend
import Base
import ../laws/TypedStepBindsNothing.bend as Laws
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree
import ./lemmas/BoolEmptiness.bend as M0

# a `<-` before a chain
def bind(t: String, l: U32, c: U32, rest: Tree.Node) -> Tree.Node:
  Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TBind{}, t, l, c}}, rest}

# a `:` before a chain
def colon(t: String, l: U32, c: U32, rest: Tree.Node) -> Tree.Node:
  Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TColon{}, t, l, c}}, rest}

# past a chain with none of the three, a `<-` is the first of them
law steps_reach:
  for more: Tree.Node
  for +t: String
  for +l: U32
  for +c: U32
  for +rest: Tree.Node
  for q: {Laws.quiet(more) == True{} : Bool}
  {Tree.typed_step.steps(Laws.then(more, bind(t, l, c, rest)))
    == True{} : Bool}

def steps_reach(more, t, l, c, rest, q):
  match more:
    case Tree.NCons{Tree.Leaf{Lex.Tok{k, +_kt, +_kl, +_kc}}, +r}:
      match k:
        case Lex.TName{}:
          steps_reach(r, t, l, c, rest, q)
        case Lex.TUpper{}:
          steps_reach(r, t, l, c, rest, q)
        case Lex.TDotted{}:
          steps_reach(r, t, l, c, rest, q)
        case Lex.TWild{}:
          steps_reach(r, t, l, c, rest, q)
        case Lex.TKey{}:
          steps_reach(r, t, l, c, rest, q)
        case Lex.TNum{}:
          steps_reach(r, t, l, c, rest, q)
        case Lex.TStr{}:
          steps_reach(r, t, l, c, rest, q)
        case Lex.TChar{}:
          steps_reach(r, t, l, c, rest, q)
        case Lex.TComment{}:
          steps_reach(r, t, l, c, rest, q)
        case Lex.TSpace{}:
          steps_reach(r, t, l, c, rest, q)
        case Lex.TNewline{}:
          steps_reach(r, t, l, c, rest, q)
        case Lex.TOp{}:
          steps_reach(r, t, l, c, rest, q)
        case Lex.TColon{}:
          Empty.absurd({Tree.typed_step.steps(Laws.then(
            colon(_kt, _kl, _kc, r), bind(t, l, c, rest))) == True{} : Bool},
            M0.false_true(q))
        case Lex.TEq{}:
          Empty.absurd({Tree.typed_step.steps(Laws.then(
            Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TEq{}, _kt, _kl, _kc}}, r}, bind(t, l, c, rest))) == True{} : Bool},
            M0.false_true(q))
        case Lex.TBind{}:
          Empty.absurd({Tree.typed_step.steps(Laws.then(
            bind(_kt, _kl, _kc, r), bind(t, l, c, rest))) == True{} : Bool},
            M0.false_true(q))
        case Lex.TArrow{}:
          steps_reach(r, t, l, c, rest, q)
        case Lex.TLam{}:
          steps_reach(r, t, l, c, rest, q)
        case Lex.TAll{}:
          steps_reach(r, t, l, c, rest, q)
        case Lex.TAmp{}:
          steps_reach(r, t, l, c, rest, q)
        case Lex.TOpen{}:
          steps_reach(r, t, l, c, rest, q)
        case Lex.TClose{}:
          steps_reach(r, t, l, c, rest, q)
        case Lex.TComma{}:
          steps_reach(r, t, l, c, rest, q)
    case Tree.NCons{Tree.Group{+_o, +_g, +_z}, +r}:
      steps_reach(r, t, l, c, rest, q)
    case Tree.NCons{Tree.Stmt{+_k, +_g, +_b}, +r}:
      steps_reach(r, t, l, c, rest, q)
    case Tree.NCons{Tree.NNil{}, +r}:
      steps_reach(r, t, l, c, rest, q)
    case Tree.NCons{Tree.NCons{+_h, +_r}, +r}:
      steps_reach(r, t, l, c, rest, q)
    case Tree.Leaf{+_t}:
      {==}
    case Tree.Group{+_o, +_g, +_z}:
      {==}
    case Tree.Stmt{+_k, +_g, +_b}:
      {==}
    case Tree.NNil{}:
      {==}

# and a `:` stops the search
law steps_stop:
  for more: Tree.Node
  for +t: String
  for +l: U32
  for +c: U32
  for +rest: Tree.Node
  for q: {Laws.quiet(more) == True{} : Bool}
  {Tree.typed_step.steps(Laws.then(more, colon(t, l, c, rest)))
    == False{} : Bool}

def steps_stop(more, t, l, c, rest, q):
  match more:
    case Tree.NCons{Tree.Leaf{Lex.Tok{k, +_kt, +_kl, +_kc}}, +r}:
      match k:
        case Lex.TName{}:
          steps_stop(r, t, l, c, rest, q)
        case Lex.TUpper{}:
          steps_stop(r, t, l, c, rest, q)
        case Lex.TDotted{}:
          steps_stop(r, t, l, c, rest, q)
        case Lex.TWild{}:
          steps_stop(r, t, l, c, rest, q)
        case Lex.TKey{}:
          steps_stop(r, t, l, c, rest, q)
        case Lex.TNum{}:
          steps_stop(r, t, l, c, rest, q)
        case Lex.TStr{}:
          steps_stop(r, t, l, c, rest, q)
        case Lex.TChar{}:
          steps_stop(r, t, l, c, rest, q)
        case Lex.TComment{}:
          steps_stop(r, t, l, c, rest, q)
        case Lex.TSpace{}:
          steps_stop(r, t, l, c, rest, q)
        case Lex.TNewline{}:
          steps_stop(r, t, l, c, rest, q)
        case Lex.TOp{}:
          steps_stop(r, t, l, c, rest, q)
        case Lex.TColon{}:
          Empty.absurd({Tree.typed_step.steps(Laws.then(
            colon(_kt, _kl, _kc, r), colon(t, l, c, rest))) == False{} : Bool},
            M0.false_true(q))
        case Lex.TEq{}:
          Empty.absurd({Tree.typed_step.steps(Laws.then(
            Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TEq{}, _kt, _kl, _kc}}, r}, colon(t, l, c, rest))) == False{} : Bool},
            M0.false_true(q))
        case Lex.TBind{}:
          Empty.absurd({Tree.typed_step.steps(Laws.then(
            bind(_kt, _kl, _kc, r), colon(t, l, c, rest))) == False{} : Bool},
            M0.false_true(q))
        case Lex.TArrow{}:
          steps_stop(r, t, l, c, rest, q)
        case Lex.TLam{}:
          steps_stop(r, t, l, c, rest, q)
        case Lex.TAll{}:
          steps_stop(r, t, l, c, rest, q)
        case Lex.TAmp{}:
          steps_stop(r, t, l, c, rest, q)
        case Lex.TOpen{}:
          steps_stop(r, t, l, c, rest, q)
        case Lex.TClose{}:
          steps_stop(r, t, l, c, rest, q)
        case Lex.TComma{}:
          steps_stop(r, t, l, c, rest, q)
    case Tree.NCons{Tree.Group{+_o, +_g, +_z}, +r}:
      steps_stop(r, t, l, c, rest, q)
    case Tree.NCons{Tree.Stmt{+_k, +_g, +_b}, +r}:
      steps_stop(r, t, l, c, rest, q)
    case Tree.NCons{Tree.NNil{}, +r}:
      steps_stop(r, t, l, c, rest, q)
    case Tree.NCons{Tree.NCons{+_h, +_r}, +r}:
      steps_stop(r, t, l, c, rest, q)
    case Tree.Leaf{+_t}:
      {==}
    case Tree.Group{+_o, +_g, +_z}:
      {==}
    case Tree.Stmt{+_k, +_g, +_b}:
      {==}
    case Tree.NNil{}:
      {==}

# a `=` or `<-` past such a chain and a `:` is one after the `:`
law binds_past:
  for more: Tree.Node
  for +t: String
  for +l: U32
  for +c: U32
  for +rest: Tree.Node
  for q: {Laws.quiet(more) == True{} : Bool}
  {Tree.binds_in(Laws.then(more, colon(t, l, c, rest)))
    == Tree.binds_in(rest) : Bool}

def binds_past(more, t, l, c, rest, q):
  match more:
    case Tree.NCons{Tree.Leaf{Lex.Tok{k, +_kt, +_kl, +_kc}}, +r}:
      match k:
        case Lex.TName{}:
          binds_past(r, t, l, c, rest, q)
        case Lex.TUpper{}:
          binds_past(r, t, l, c, rest, q)
        case Lex.TDotted{}:
          binds_past(r, t, l, c, rest, q)
        case Lex.TWild{}:
          binds_past(r, t, l, c, rest, q)
        case Lex.TKey{}:
          binds_past(r, t, l, c, rest, q)
        case Lex.TNum{}:
          binds_past(r, t, l, c, rest, q)
        case Lex.TStr{}:
          binds_past(r, t, l, c, rest, q)
        case Lex.TChar{}:
          binds_past(r, t, l, c, rest, q)
        case Lex.TComment{}:
          binds_past(r, t, l, c, rest, q)
        case Lex.TSpace{}:
          binds_past(r, t, l, c, rest, q)
        case Lex.TNewline{}:
          binds_past(r, t, l, c, rest, q)
        case Lex.TOp{}:
          binds_past(r, t, l, c, rest, q)
        case Lex.TColon{}:
          Empty.absurd({Tree.binds_in(Laws.then(
            colon(_kt, _kl, _kc, r), colon(t, l, c, rest))) == Tree.binds_in(rest) : Bool},
            M0.false_true(q))
        case Lex.TEq{}:
          Empty.absurd({Tree.binds_in(Laws.then(
            Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TEq{}, _kt, _kl, _kc}}, r}, colon(t, l, c, rest)))
            == Tree.binds_in(rest) : Bool},
            M0.false_true(q))
        case Lex.TBind{}:
          Empty.absurd({Tree.binds_in(Laws.then(
            bind(_kt, _kl, _kc, r), colon(t, l, c, rest))) == Tree.binds_in(rest) : Bool},
            M0.false_true(q))
        case Lex.TArrow{}:
          binds_past(r, t, l, c, rest, q)
        case Lex.TLam{}:
          binds_past(r, t, l, c, rest, q)
        case Lex.TAll{}:
          binds_past(r, t, l, c, rest, q)
        case Lex.TAmp{}:
          binds_past(r, t, l, c, rest, q)
        case Lex.TOpen{}:
          binds_past(r, t, l, c, rest, q)
        case Lex.TClose{}:
          binds_past(r, t, l, c, rest, q)
        case Lex.TComma{}:
          binds_past(r, t, l, c, rest, q)
    case Tree.NCons{Tree.Group{+_o, +_g, +_z}, +r}:
      binds_past(r, t, l, c, rest, q)
    case Tree.NCons{Tree.Stmt{+_k, +_g, +_b}, +r}:
      binds_past(r, t, l, c, rest, q)
    case Tree.NCons{Tree.NNil{}, +r}:
      binds_past(r, t, l, c, rest, q)
    case Tree.NCons{Tree.NCons{+_h, +_r}, +r}:
      binds_past(r, t, l, c, rest, q)
    case Tree.Leaf{+_t}:
      {==}
    case Tree.Group{+_o, +_g, +_z}:
      {==}
    case Tree.Stmt{+_k, +_g, +_b}:
      {==}
    case Tree.NNil{}:
      {==}

# a type's rest and then `<-` make a step
law rest_reach:
  for more: Tree.Node
  for +t: String
  for +l: U32
  for +c: U32
  for +rest: Tree.Node
  for q: {Laws.quiet(more) == True{} : Bool}
  for f: {Laws.fields(more) == False{} : Bool}
  {Tree.typed_step.rest(Laws.then(more, bind(t, l, c, rest)))
    == True{} : Bool}

def rest_reach(more, t, l, c, rest, q, f):
  match more:
    case Tree.NCons{Tree.Group{Lex.Tok{+_k, +ot, +_l, +_c}, +_g, +_z}, +r}:
      Equal.trans(Bool,
        Bool.and(Bool.not(String.eq(ot, "{")), Tree.typed_step.steps(Laws.then(r, bind(t, l, c, rest)))),
        Tree.typed_step.steps(Laws.then(r, bind(t, l, c, rest))), True{},
        Equal.cong(Bool, Bool, b => Bool.and(Bool.not(b),
          Tree.typed_step.steps(Laws.then(r, bind(t, l, c, rest)))),
          String.eq(ot, "{"), False{}, f),
        steps_reach(r, t, l, c, rest, q))
    case Tree.NCons{Tree.Leaf{+a}, +r}:
      steps_reach(Tree.NCons{Tree.Leaf{a}, r}, t, l, c, rest, q)
    case Tree.NCons{Tree.Stmt{+a, +b, +d}, +r}:
      steps_reach(Tree.NCons{Tree.Stmt{a, b, d}, r}, t, l, c, rest, q)
    case Tree.NCons{Tree.NNil{}, +r}:
      steps_reach(Tree.NCons{Tree.NNil{}, r}, t, l, c, rest, q)
    case Tree.NCons{Tree.NCons{+a, +b}, +r}:
      steps_reach(Tree.NCons{Tree.NCons{a, b}, r}, t, l, c, rest, q)
    case Tree.Leaf{+_t}:
      {==}
    case Tree.Group{+_o, +_g, +_z}:
      {==}
    case Tree.Stmt{+_k, +_g, +_b}:
      {==}
    case Tree.NNil{}:
      {==}

# nothing and False is False
law and_false:
  for b: Bool
  {Bool.and(b, False{}) == False{} : Bool}

def and_false(b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# with a `:` first they make none
law rest_stop:
  for more: Tree.Node
  for +t: String
  for +l: U32
  for +c: U32
  for +rest: Tree.Node
  for q: {Laws.quiet(more) == True{} : Bool}
  {Tree.typed_step.rest(Laws.then(more, colon(t, l, c, rest)))
    == False{} : Bool}

def rest_stop(more, t, l, c, rest, q):
  match more:
    case Tree.NCons{Tree.Group{Lex.Tok{+_k, +ot, +_l, +_c}, +_g, +_z}, +r}:
      Equal.trans(Bool,
        Bool.and(Bool.not(String.eq(ot, "{")), Tree.typed_step.steps(Laws.then(r, colon(t, l, c, rest)))),
        Bool.and(Bool.not(String.eq(ot, "{")), False{}), False{},
        Equal.cong(Bool, Bool, b => Bool.and(Bool.not(String.eq(ot, "{")), b),
          Tree.typed_step.steps(Laws.then(r, colon(t, l, c, rest))), False{},
          steps_stop(r, t, l, c, rest, q)),
        and_false(Bool.not(String.eq(ot, "{"))))
    case Tree.NCons{Tree.Leaf{+a}, +r}:
      steps_stop(Tree.NCons{Tree.Leaf{a}, r}, t, l, c, rest, q)
    case Tree.NCons{Tree.Stmt{+a, +b, +d}, +r}:
      steps_stop(Tree.NCons{Tree.Stmt{a, b, d}, r}, t, l, c, rest, q)
    case Tree.NCons{Tree.NNil{}, +r}:
      steps_stop(Tree.NCons{Tree.NNil{}, r}, t, l, c, rest, q)
    case Tree.NCons{Tree.NCons{+a, +b}, +r}:
      steps_stop(Tree.NCons{Tree.NCons{a, b}, r}, t, l, c, rest, q)
    case Tree.Leaf{+_t}:
      {==}
    case Tree.Group{+_o, +_g, +_z}:
      {==}
    case Tree.Stmt{+_k, +_g, +_b}:
      {==}
    case Tree.NNil{}:
      {==}

# a statement that is a step is a term
law term_by:
  for +b: Bool
  for +k: Tree.StmtKind
  for e: {b == True{} : Bool}
  {Bool.pick(Tree.StmtKind, Bool.or(b, False{}), Tree.STerm{}, k) == Tree.STerm{} : Tree.StmtKind}

def term_by(b, k, e):
  Equal.cong(Bool, Tree.StmtKind, x => Bool.pick(Tree.StmtKind, Bool.or(x, False{}), Tree.STerm{}, k), b, True{}, e)

# one that is none is a let when it binds
law let_by:
  for +b: Bool
  for +d: Bool
  for +w: Bool
  for e: {b == False{} : Bool}
  for g: {d == w : Bool}
  {Bool.pick(Tree.StmtKind, Bool.or(b, False{}), Tree.STerm{},
    Bool.pick(Tree.StmtKind, d, Tree.SLet{}, Tree.STerm{}))
    == Bool.pick(Tree.StmtKind, w, Tree.SLet{}, Tree.STerm{}) : Tree.StmtKind}

def let_by(b, d, w, e, g):
  Equal.trans(Tree.StmtKind,
    Bool.pick(Tree.StmtKind, Bool.or(b, False{}), Tree.STerm{},
      Bool.pick(Tree.StmtKind, d, Tree.SLet{}, Tree.STerm{})),
    Bool.pick(Tree.StmtKind, d, Tree.SLet{}, Tree.STerm{}),
    Bool.pick(Tree.StmtKind, w, Tree.SLet{}, Tree.STerm{}),
    Equal.cong(Bool, Tree.StmtKind, x => Bool.pick(Tree.StmtKind, Bool.or(x, False{}), Tree.STerm{},
      Bool.pick(Tree.StmtKind, d, Tree.SLet{}, Tree.STerm{})), b, False{}, e),
    Equal.cong(Bool, Tree.StmtKind, x => Bool.pick(Tree.StmtKind, x, Tree.SLet{}, Tree.STerm{}), d, w, g))

def Laws.long_type_step_term(n, _x, _xl, _xc, more, bt, bl, bc, rest, q, f):
  match n:
    case Laws.Upper{}:
      term_by(Tree.typed_step.rest(Laws.then(more, bind(bt, bl, bc, rest))),
        Bool.pick(Tree.StmtKind, Tree.binds_in(Laws.then(more, bind(bt, bl, bc, rest))),
          Tree.SLet{}, Tree.STerm{}),
        rest_reach(more, bt, bl, bc, rest, q, f))
    case Laws.Dotted{}:
      term_by(Tree.typed_step.rest(Laws.then(more, bind(bt, bl, bc, rest))),
        Bool.pick(Tree.StmtKind, Tree.binds_in(Laws.then(more, bind(bt, bl, bc, rest))),
          Tree.SLet{}, Tree.STerm{}),
        rest_reach(more, bt, bl, bc, rest, q, f))

def Laws.fields_bind_let(n, _x, _xl, _xc, _ok, _ol, _oc, _inside, _close, _bt, _bl, _bc, _rest):
  match n:
    case Laws.Upper{}:
      {==}
    case Laws.Dotted{}:
      {==}

def Laws.typed_step_term(_x, _xl, _xc, _bt, _bl, _bc, _rest):
  {==}

def Laws.dotted_step_term(_x, _xl, _xc, _bt, _bl, _bc, _rest):
  {==}

def Laws.named_bind_let(_x, _xl, _xc, _bt, _bl, _bc, _rest):
  {==}

def Laws.annotated_bind_let(_x, _xl, _xc, _ct, _cl, _cc, _rest):
  {==}

def Laws.later_annotation_let(n, _x, _xl, _xc, more, ct, cl, cc, rest, q):
  match n:
    case Laws.Upper{}:
      let_by(Tree.typed_step.rest(Laws.then(more, colon(ct, cl, cc, rest))),
        Tree.binds_in(Laws.then(more, colon(ct, cl, cc, rest))), Tree.binds_in(rest),
        rest_stop(more, ct, cl, cc, rest, q), binds_past(more, ct, cl, cc, rest, q))
    case Laws.Dotted{}:
      let_by(Tree.typed_step.rest(Laws.then(more, colon(ct, cl, cc, rest))),
        Tree.binds_in(Laws.then(more, colon(ct, cl, cc, rest))), Tree.binds_in(rest),
        rest_stop(more, ct, cl, cc, rest, q), binds_past(more, ct, cl, cc, rest, q))
