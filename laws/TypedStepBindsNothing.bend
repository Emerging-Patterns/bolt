# A do-step written `T <- m`, a type and then `<-` with no `: A` between
# them, binds nothing: bend 2.0.41 reads what is before the `<-` as the type m
# runs at (`Unit <- IO.print(..)`, `Result<&1, &1, U32, Unit> <-
# Chan.send(..)`), and bend says so itself ("`_ <- m` runs m at type _; to
# bind its result, write `_ : A <- m`"). So the tree reads a statement led by
# a capitalized or dotted name as a term, never a let, when a `<-` comes
# before any `:` or `=` outside brackets: the binder sees the names in it as
# uses, not a pattern's binders, `unused` has nothing to report on them, and
# the language server hovers and colors them as types. Every other statement
# is read as before.
#
# Three of those are let as they were, though bend refuses them, for they
# read as code written for the dialect before 2.0.40 meant: a lower-case
# `x <- m`, unless x names a type; a constructor's fields, `P{a, b} <- m`;
# and a line led by a bracket, `(a, b) <- m`, which is also how a type like
# `(A & B) & C <- m` starts, so that one is still taken for a pattern.
# `X : A <- m` binds X, as any annotated bind does.
# Internal behavior of src/syntax/tree.bend, not interface.
import Base
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree

# Law vocabulary, down to the LAWs: bolt never calls any of it.

# the two names a type starts with: a capitalized one and a dotted one
type Lead is Data:
  Upper{}
  Dotted{}

# the token such a name is
def lead(n: Lead) -> Lex.TokKind:
  match n:
    case Upper{}:
      Lex.TUpper{}
    case Dotted{}:
      Lex.TDotted{}

# is the token none of `:`, `=` and `<-`?
def plain(k: Lex.TokKind) -> Bool:
  match k:
    case Lex.TColon{}:
      False{}
    case Lex.TEq{}:
      False{}
    case Lex.TBind{}:
      False{}
    case _other:
      True{}

# does the chain hold none of them, outside its brackets?
def quiet(kids: Tree.Node) -> Bool:
  match kids:
    case Tree.NCons{Tree.Leaf{Lex.Tok{k, _t, _l, _c}}, rest}:
      Bool.and(plain(k), quiet(rest))
    case Tree.NCons{_h, rest}:
      quiet(rest)
    case _other:
      True{}

# does the chain start with a constructor's fields, a `{..}`?
def fields(kids: Tree.Node) -> Bool:
  match kids:
    case Tree.NCons{Tree.Group{Lex.Tok{_k, t, _l, _c}, _g, _z}, _rest}:
      String.eq(t, "{")
    case _other:
      False{}

# a chain, then another
def then(kids: Tree.Node, more: Tree.Node) -> Tree.Node:
  match kids:
    case Tree.NCons{h, rest}:
      Tree.NCons{h, then(rest, more)}
    case _other:
      more

# LAW: a statement led by a capitalized or dotted name is a term when a `<-`
# comes before any `:` or `=`, whatever is between, but for a constructor's
# fields
law long_type_step_term:
  for n: Lead
  for +x: String
  for +xl: U32
  for +xc: U32
  for +more: Tree.Node
  for +bt: String
  for +bl: U32
  for +bc: U32
  for +rest: Tree.Node
  for q: {quiet(more) == True{} : Bool}
  for f: {fields(more) == False{} : Bool}
  {Tree.classify(Tree.NCons{Tree.Leaf{Lex.Tok{lead(n), x, xl, xc}},
    then(more, Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TBind{}, bt, bl, bc}}, rest})}) == Tree.STerm{} : Tree.StmtKind}

# LAW: a constructor's fields and then `<-` are a let, whatever the fields
law fields_bind_let:
  for n: Lead
  for +x: String
  for +xl: U32
  for +xc: U32
  for +ok: Lex.TokKind
  for +ol: U32
  for +oc: U32
  for +inside: Tree.Node
  for +close: Maybe<&2, Lex.Tok>
  for +bt: String
  for +bl: U32
  for +bc: U32
  for +rest: Tree.Node
  {Tree.classify(Tree.NCons{Tree.Leaf{Lex.Tok{lead(n), x, xl, xc}},
    Tree.NCons{Tree.Group{Lex.Tok{ok, "{", ol, oc}, inside, close},
      Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TBind{}, bt, bl, bc}}, rest}}}) == Tree.SLet{} : Tree.StmtKind}

# LAW: a statement led by a capitalized name and then `<-` is a term,
# whatever the name and whatever follows
law typed_step_term:
  for +x: String
  for +xl: U32
  for +xc: U32
  for +bt: String
  for +bl: U32
  for +bc: U32
  for +rest: Tree.Node
  {Tree.classify(Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TUpper{}, x, xl, xc}},
    Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TBind{}, bt, bl, bc}}, rest}}) == Tree.STerm{} : Tree.StmtKind}

# LAW: a statement led by a dotted name and then `<-` is a term, whatever the
# name and whatever follows
law dotted_step_term:
  for +x: String
  for +xl: U32
  for +xc: U32
  for +bt: String
  for +bl: U32
  for +bc: U32
  for +rest: Tree.Node
  {Tree.classify(Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TDotted{}, x, xl, xc}},
    Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TBind{}, bt, bl, bc}}, rest}}) == Tree.STerm{} : Tree.StmtKind}

# LAW: a statement led by a lower-case name and then `<-` is a let, whatever
# the name and whatever follows
law named_bind_let:
  for +x: String
  for +xl: U32
  for +xc: U32
  for +bt: String
  for +bl: U32
  for +bc: U32
  for +rest: Tree.Node
  {Tree.classify(Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TName{}, x, xl, xc}},
    Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TBind{}, bt, bl, bc}}, rest}}) == Tree.SLet{} : Tree.StmtKind}

# LAW: a statement led by a capitalized name and a `:` is a let exactly when
# a `=` or `<-` follows, as before: an annotation keeps its binder
law annotated_bind_let:
  for +x: String
  for +xl: U32
  for +xc: U32
  for +ct: String
  for +cl: U32
  for +c: U32
  for +rest: Tree.Node
  {Tree.classify(Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TUpper{}, x, xl, xc}},
    Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TColon{}, ct, cl, c}}, rest}})
    == Bool.pick(Tree.StmtKind, Tree.binds_in(rest), Tree.SLet{}, Tree.STerm{}) : Tree.StmtKind}

# LAW: so is one with more before the `:`: a let exactly when a `=` or `<-`
# follows it
law later_annotation_let:
  for n: Lead
  for +x: String
  for +xl: U32
  for +xc: U32
  for +more: Tree.Node
  for +ct: String
  for +cl: U32
  for +c: U32
  for +rest: Tree.Node
  for +q: {quiet(more) == True{} : Bool}
  {Tree.classify(Tree.NCons{Tree.Leaf{Lex.Tok{lead(n), x, xl, xc}},
    then(more, Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TColon{}, ct, cl, c}}, rest})})
    == Bool.pick(Tree.StmtKind, Tree.binds_in(rest), Tree.SLet{}, Tree.STerm{}) : Tree.StmtKind}
