# How the binder reads Bend's binding forms. The binder walks a file's tree
# in a mode (a constructor list, a name, a telescope, a pattern, a term, ...)
# and asks of each leaf, by the mode and the leaf's kind and sometimes a peek
# at what follows: does it record a binder, does that binder enter the
# environment, does it use a name, and is it the `=` or `<-` whose right side
# still sees the names outside the let. What resolution then does with the
# binders is laws/BinderResolvesInnermostFirst.bend, and what a type sees is
# laws/BinderTypesSeeOuterNames.bend; this file is which tokens are binders
# and uses in the first place.
import Base
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree
import ../src/syntax/bind.bend as Bind
import ./defs/TokenKinds.bend as D1
import ./defs/Chains.bend as D2

# Law vocabulary, down to the LAWs: bolt never calls any of it.

# does a leaf record a binder? In a constructor list or a name position, a
# name, capitalized or dotted. In a telescope, a name, a capitalized name, or
# an operator with a name after it (`+x`). In a pattern, a name with no
# `{..}` after it, or a capitalized name with no group after it. In a term, a
# name with `=>` after it. In a term and in a type (a telescope's or a
# pattern's), an `@` with `x:` or `X:` after it, or an `&` with `x:` after it.
# Nothing else does
def binds.records(mode: Bind.Mode, k: Lex.TokKind, +rest: Tree.Node) -> Bool:
  match mode k:
    case Bind.MCtor{} Lex.TName{}:
      True{}
    case Bind.MCtor{} Lex.TUpper{}:
      True{}
    case Bind.MCtor{} Lex.TDotted{}:
      True{}
    case Bind.MName{} Lex.TName{}:
      True{}
    case Bind.MName{} Lex.TUpper{}:
      True{}
    case Bind.MName{} Lex.TDotted{}:
      True{}
    case Bind.MTele{_kind} Lex.TOp{}:
      Bind.plan.named(rest)
    case Bind.MTele{_kind} Lex.TName{}:
      True{}
    case Bind.MTele{_kind} Lex.TUpper{}:
      True{}
    case Bind.MTeleType{_kind, _own} Lex.TAll{}:
      Bind.plan.typed(rest, True{})
    case Bind.MTeleType{_kind, _own} Lex.TAmp{}:
      Bind.plan.typed(rest, False{})
    case Bind.MLhs{_outer, _kind} Lex.TUpper{}:
      Bool.not(Bind.plan.group(rest))
    case Bind.MLhs{_outer, _kind} Lex.TName{}:
      Bool.not(Bind.plan.built(rest))
    case Bind.MLhsType{_outer} Lex.TAll{}:
      Bind.plan.typed(rest, True{})
    case Bind.MLhsType{_outer} Lex.TAmp{}:
      Bind.plan.typed(rest, False{})
    case Bind.MTerm{} Lex.TName{}:
      Bind.plan.lam(rest)
    case Bind.MTerm{} Lex.TAll{}:
      Bind.plan.typed(rest, True{})
    case Bind.MTerm{} Lex.TAmp{}:
      Bind.plan.typed(rest, False{})
    case _other _k:
      False{}

# is the mode an item's name, a constructor's or a telescope's? The file's
# items hold the first two, so the environment does not, and a telescope's
# name enters it after its type
def binds.waits(mode: Bind.Mode) -> Bool:
  match mode:
    case Bind.MCtor{}:
      True{}
    case Bind.MName{}:
      True{}
    case Bind.MTele{_kind}:
      True{}
    case _other:
      False{}

# does a leaf use a name? In a telescope's type and in a pattern's type, a
# name, capitalized or dotted. In a pattern, a capitalized or dotted name
# with a group after it, or a name with a `{..}` after it (a constructor
# applied). In a term, a capitalized or dotted name, or a name with no `=>` after it. Nothing else does
def binds.uses(mode: Bind.Mode, k: Lex.TokKind, +rest: Tree.Node) -> Bool:
  match mode k:
    case Bind.MTeleType{_kind, _own} Lex.TName{}:
      True{}
    case Bind.MTeleType{_kind, _own} Lex.TUpper{}:
      True{}
    case Bind.MTeleType{_kind, _own} Lex.TDotted{}:
      True{}
    case Bind.MLhs{_outer, _kind} Lex.TName{}:
      Bind.plan.built(rest)
    case Bind.MLhs{_outer, _kind} Lex.TUpper{}:
      Bind.plan.group(rest)
    case Bind.MLhs{_outer, _kind} Lex.TDotted{}:
      Bind.plan.group(rest)
    case Bind.MLhsType{_outer} Lex.TName{}:
      True{}
    case Bind.MLhsType{_outer} Lex.TUpper{}:
      True{}
    case Bind.MLhsType{_outer} Lex.TDotted{}:
      True{}
    case Bind.MTerm{} Lex.TName{}:
      Bool.not(Bind.plan.lam(rest))
    case Bind.MTerm{} Lex.TUpper{}:
      True{}
    case Bind.MTerm{} Lex.TDotted{}:
      True{}
    case _other _k:
      False{}

# is the mode a pattern?
def binds.is_pat(mode: Bind.Mode) -> Bool:
  match mode:
    case Bind.MLhs{_outer, _kind}:
      True{}
    case _other:
      False{}

# is the mode a pattern or a pattern's type?
def binds.is_lhs(mode: Bind.Mode) -> Bool:
  match mode:
    case Bind.MLhs{_outer, _kind}:
      True{}
    case Bind.MLhsType{_outer}:
      True{}
    case _other:
      False{}

# LAW: a chain starts with a `=>` exactly when its first node is a leaf of
# that kind
law plan_lam_leads:
  for rest: Tree.Node
  {Bind.plan.lam(rest) == D2.chains.leaf_of(D2.chains.front(rest), [Lex.TLam{}]) : Bool}

# LAW: a chain starts with a group exactly when its first node is one
law plan_group_leads:
  for rest: Tree.Node
  {Bind.plan.group(rest) == D2.chains.is_group(D2.chains.front(rest)) : Bool}

# LAW: a chain starts with a `{..}` exactly when its first node is a group
# that opens with `{`
law plan_built_leads:
  for rest: Tree.Node
  {Bind.plan.built(rest) == D2.chains.opens(rest, "{") : Bool}

# LAW: a chain starts with a name exactly when its first node is a name or a
# capitalized name
law plan_named_leads:
  for rest: Tree.Node
  {Bind.plan.named(rest) == D2.chains.leaf_of(D2.chains.front(rest), [Lex.TName{}, Lex.TUpper{}]) : Bool}

# LAW: a chain starts with `x:` exactly when its first node is a name and its
# second a `:`; it starts with `X:` that way only when capitalized names are
# asked for
law plan_typed_leads:
  for +rest: Tree.Node
  for upper: Bool
  {Bind.plan.typed(rest, upper)
    == Bool.or(
      Bool.and(D2.chains.leaf_of(D2.chains.front(rest), [Lex.TName{}]),
        D2.chains.leaf_of(D2.chains.front(D2.chains.after(rest)), [Lex.TColon{}])),
      Bool.and(D2.chains.leaf_of(D2.chains.front(rest), [Lex.TUpper{}]),
        Bool.and(D2.chains.leaf_of(D2.chains.front(D2.chains.after(rest)), [Lex.TColon{}]), upper))) : Bool}

# LAW: a leaf records a binder exactly in the forms binds.records lists
law plan_records:
  for mode: Bind.Mode
  for k: Lex.TokKind
  for +rest: Tree.Node
  {Bind.plan.rec(mode, k, rest) == binds.records(mode, k, rest) : Bool}

# LAW: a recorded binder enters the environment at once unless it is an
# item's name, a constructor's or a telescope's
law plan_pushes:
  for +mode: Bind.Mode
  for k: Lex.TokKind
  for +rest: Tree.Node
  {Bind.plan.push(mode, k, rest) == Bool.and(Bool.not(binds.waits(mode)), binds.records(mode, k, rest)) : Bool}

# LAW: a leaf uses a name exactly in the forms binds.uses lists
law plan_uses:
  for mode: Bind.Mode
  for k: Lex.TokKind
  for +rest: Tree.Node
  {Bind.plan.use(mode, k, rest) == binds.uses(mode, k, rest) : Bool}

# LAW: the type and the right side of a let see the names outside it: the
# leaf that keeps them is the `:` of a pattern, or the `=` or the `<-` of a
# pattern or of a pattern's type, and no other
law plan_keeps:
  for mode: Bind.Mode
  for +k: Lex.TokKind
  {Bind.plan.keep(mode, k)
    == Bool.or(Bool.and(binds.is_pat(mode), D1.kinds.among(k, [Lex.TColon{}])),
      Bool.and(binds.is_lhs(mode), D1.kinds.among(k, [Lex.TEq{}, Lex.TBind{}]))) : Bool}

# do the names a group binds stay bound after it? A signature's parameters
# and a pattern's binders do. Law vocabulary
def binds.group_stays(mode: Bind.Mode) -> Bool:
  match mode:
    case Bind.MSig{}:
      True{}
    case Bind.MLhs{_outer, _kind}:
      True{}
    case _other:
      False{}

# the mode the rest of a chain is read in after a leaf. After a statement's
# keyword comes its name, and after the name an operator (the `?` of
# `def f?(..)`) leaves the signature still to come. In a telescope a name
# starts its type, the binder b it records held until the type ends, and an
# operator does the same for the name it marks and steps over it; a `:` with
# no such name before it starts a type that holds none. In the type a `,`
# returns to the telescope. In a pattern a
# capitalized or dotted name with a group after it, or a name with a `{..}`
# after it, is a constructor, whose fields bind as pattern names; a `:` starts
# the pattern's type; `=` and `<-` start the term. In a term and in a type
# `@` and `&` step over the name they bind. Any other leaf leaves the mode as
# it was, a step-over ended. Law vocabulary
def binds.next(mode: Bind.Mode, k: Lex.TokKind, +b: Bind.Bind, +rest: Tree.Node) -> Bind.Mode:
  match mode k:
    case Bind.MHead{} Lex.TKey{}:
      Bind.MName{}
    case Bind.MSig{} Lex.TOp{}:
      Bind.MSig{}
    case Bind.MTele{+kind} Lex.TOp{}:
      Bool.pick(Bind.Mode, Bind.plan.named(rest), Bind.MSkip{Bind.MTeleType{kind, [b]}}, Bind.MTele{kind})
    case Bind.MTele{kind} Lex.TName{}:
      Bind.MTeleType{kind, [b]}
    case Bind.MTele{kind} Lex.TUpper{}:
      Bind.MTeleType{kind, [b]}
    case Bind.MTele{kind} Lex.TColon{}:
      Bind.MTeleType{kind, []}
    case Bind.MTeleType{kind, _own} Lex.TComma{}:
      Bind.MTele{kind}
    case Bind.MTeleType{+kind, +own} Lex.TAll{}:
      Bool.pick(Bind.Mode, Bind.plan.typed(rest, True{}), Bind.MSkip{Bind.MTeleType{kind, own}},
        Bind.MTeleType{kind, own})
    case Bind.MTeleType{+kind, +own} Lex.TAmp{}:
      Bool.pick(Bind.Mode, Bind.plan.typed(rest, False{}), Bind.MSkip{Bind.MTeleType{kind, own}},
        Bind.MTeleType{kind, own})
    case Bind.MLhs{+outer, kind} Lex.TName{}:
      Bool.pick(Bind.Mode, Bind.plan.built(rest), Bind.MLhs{outer, Bind.KPat{}}, Bind.MLhs{outer, kind})
    case Bind.MLhs{+outer, kind} Lex.TUpper{}:
      Bool.pick(Bind.Mode, Bind.plan.group(rest), Bind.MLhs{outer, Bind.KPat{}}, Bind.MLhs{outer, kind})
    case Bind.MLhs{+outer, kind} Lex.TDotted{}:
      Bool.pick(Bind.Mode, Bind.plan.group(rest), Bind.MLhs{outer, Bind.KPat{}}, Bind.MLhs{outer, kind})
    case Bind.MLhs{outer, _kind} Lex.TColon{}:
      Bind.MLhsType{outer}
    case Bind.MLhs{_outer, _kind} Lex.TEq{}:
      Bind.MTerm{}
    case Bind.MLhs{_outer, _kind} Lex.TBind{}:
      Bind.MTerm{}
    case Bind.MLhsType{_outer} Lex.TEq{}:
      Bind.MTerm{}
    case Bind.MLhsType{_outer} Lex.TBind{}:
      Bind.MTerm{}
    case Bind.MLhsType{+outer} Lex.TAll{}:
      Bool.pick(Bind.Mode, Bind.plan.typed(rest, True{}), Bind.MSkip{Bind.MLhsType{outer}}, Bind.MLhsType{outer})
    case Bind.MLhsType{+outer} Lex.TAmp{}:
      Bool.pick(Bind.Mode, Bind.plan.typed(rest, False{}), Bind.MSkip{Bind.MLhsType{outer}}, Bind.MLhsType{outer})
    case Bind.MTerm{} Lex.TAll{}:
      Bool.pick(Bind.Mode, Bind.plan.typed(rest, True{}), Bind.MSkip{Bind.MTerm{}}, Bind.MTerm{})
    case Bind.MTerm{} Lex.TAmp{}:
      Bool.pick(Bind.Mode, Bind.plan.typed(rest, False{}), Bind.MSkip{Bind.MTerm{}}, Bind.MTerm{})
    case other _k:
      Bind.plan.skip(other)

# is a node a keyword leaf? Law vocabulary
def binds.is_key(n: Tree.Node) -> Bool:
  match n:
    case Tree.Leaf{Lex.Tok{k, _t, _l, _c}}:
      D1.kinds.among(k, [Lex.TKey{}])
    case _other:
      False{}

# LAW: the names a group binds stay bound after it exactly for a signature
# and a pattern
law plan_group_keeps:
  for mode: Bind.Mode
  {Bind.plan.gkeeps(mode) == binds.group_stays(mode) : Bool}

# LAW: after a leaf the rest is read in the mode binds.next gives
law plan_next_mode:
  for mode: Bind.Mode
  for k: Lex.TokKind
  for +b: Bind.Bind
  for +rest: Tree.Node
  {Bind.plan.lmode(mode, k, b, rest) == binds.next(mode, k, b, rest) : Bind.Mode}

# LAW: a statement's keyword is a keyword leaf, read by its kind and never
# its text
law declared_key_is_keyword:
  for n: Tree.Node
  {Bind.declared.key(n) == binds.is_key(n) : Bool}

# LAW: a name is the one just put exactly when it heads the list
law again_at_head:
  for h: String
  for rest: List<&2, String>
  for +name: String
  {Bind.push_name.again(h <> rest, name) == String.eq(h, name) : Bool}

# LAW: nothing was just put on an empty list
law again_needs_a_name:
  for acc: List<&2, String>
  for +name: String
  for e: {List.is_empty(&2, String, acc) == True{} : Bool}
  {Bind.push_name.again(acc, name) == False{} : Bool}

# LAW: an import gives the file its last word as an alias, in front of those
# before, unless that word is `Base` or `import` (an import with no `as`)
law aliases_take_last_word:
  for kids: Tree.Node
  for body: Tree.Node
  for rest: Tree.Node
  for +acc: List<&2, String>
  {Bind.aliases(Tree.NCons{Tree.Stmt{Tree.SImport{}, kids, body}, rest}, acc)
    == Bind.aliases(rest,
      Bool.pick(List<&2, String>,
        Bool.or(String.eq(Bind.last_text(kids), "Base"), String.eq(Bind.last_text(kids), "import")), acc,
        Bind.last_text(kids) <> acc)) : List<&2, String>}

# LAW: in a declaration as written, spaces surround `->`
law spaced_arrow:
  for +t: String
  for e: {String.eq(t, "->") == True{} : Bool}
  {Bind.spaced(t) == " -> " : String}

# LAW: a space follows `:` and `,`
law spaced_after_colon_and_comma:
  for +t: String
  for e1: {String.eq(t, "->") == False{} : Bool}
  for e2: {Bool.or(String.eq(t, ":"), String.eq(t, ",")) == True{} : Bool}
  {Bind.spaced(t) == t ++ " " : String}

# LAW: every other token is glued to its neighbours
law spaced_glues_the_rest:
  for +t: String
  for e1: {String.eq(t, "->") == False{} : Bool}
  for e2: {Bool.or(String.eq(t, ":"), String.eq(t, ",")) == False{} : Bool}
  {Bind.spaced(t) == t : String}
