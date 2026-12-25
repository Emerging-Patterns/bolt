# A name is not in scope in its own type. In
#
#     def rook(+owner: Bool, allowed: allowed(owner)) -> U32:
#
# the parameter's type calls the file's def `allowed`, as Bend reads it, and
# in `type R<a: Data>` with `R{a: a}` the field's type is the type's
# parameter. The binder used to answer the parameter and the field, so
# renaming either broke the file. A parameter, a type's parameter or a field
# is in scope from the end of its type on; what a `for` or a let binds, from
# the end of its line, its type and its value read with the names outside it.
#
# And a type binds what a term does: the x of `@x: A -> B(x)` and of
# `&x: A -> B(x)` is bound in the rest of it, in a `for` as in a def's result.
# What a `for`'s or a let's type binds ends with that type.
#
# Not so yet: an x that `@x:` or `&x:` binds is still taken for a name in its
# own A, and one bound in a parameter's type, outside any bracket, stays in
# scope after it.
#
# Internal behavior of src/syntax/bind.bend, not interface.
import Base
import ../src/syntax/bind.bend as Bind
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree

# Law vocabulary, down to the LAWs: bolt never calls any of it.

# a token before a chain
def before(k: Lex.TokKind, t: String, l: U32, c: U32, rest: Tree.Node) -> Tree.Node:
  Tree.NCons{Tree.Leaf{Lex.Tok{k, t, l, c}}, rest}

# the two forms that bind in a type: `@x:` and `&x:`
type Form is Data:
  All{}
  Exs{}

# the token a form starts with
def form(f: Form) -> Lex.TokKind:
  match f:
    case All{}:
      Lex.TAll{}
    case Exs{}:
      Lex.TAmp{}

# the output with one more binder
def with(b: Bind.Bind, out: Bind.Out) -> Bind.Out:
  Bind.Out{binds, uses, scopes} = out
  Bind.Out{b <> binds, uses, scopes}

# LAW: in a telescope `x: y`, y is resolved against the names outside, x not
# among them, whatever the two names are, the same one included; x is in
# front of them once the telescope ends
law parameter_type_sees_outer_names:
  for +kind: Bind.BindKind
  for +xt: String
  for +xl: U32
  for +xc: U32
  for +ct: String
  for +cl: U32
  for +cc: U32
  for +yt: String
  for +yl: U32
  for +yc: U32
  for +env: List<&2, Bind.Bind>
  for +ns: Bind.Names
  for +binds: List<&2, Bind.Bind>
  for +uses: List<&2, Bind.Use>
  for +scopes: List<&2, Bind.Scope>
  exs note: String
  {Bind.walk(before(Lex.TName{}, xt, xl, xc,
    before(Lex.TColon{}, ct, cl, cc, before(Lex.TName{}, yt, yl, yc, Tree.NNil{}))),
    Bind.MTele{kind}, env, ns, Bind.Out{binds, uses, scopes})
    == Bind.W{Bind.Bind{xt, xl, xc, kind, note} <> env,
      Bind.Out{Bind.Bind{xt, xl, xc, kind, note} <> binds,
        Bind.Use{yt, yl, yc, Bind.resolve(env, yt, ns)} <> uses, scopes}} : Bind.W}

# LAW: so is what a bracket in the type holds, read as a term is
law brackets_in_a_type_see_them:
  for +kind: Bind.BindKind
  for +own: List<&2, Bind.Bind>
  for +open: Lex.Tok
  for +inside: Tree.Node
  for +close: Maybe<&2, Lex.Tok>
  for +rest: Tree.Node
  for +env: List<&2, Bind.Bind>
  for +ns: Bind.Names
  for +out: Bind.Out
  {Bind.walk(Tree.NCons{Tree.Group{open, inside, close}, rest}, Bind.MTeleType{kind, own}, env, ns, out)
    == Bind.walk(rest, Bind.MTeleType{kind, own}, env, ns,
      Bind.out_of(Bind.walk(inside, Bind.MTerm{}, env, ns, out))) : Bind.W}

# LAW: at the `,` after its type a parameter comes in front of the names
# outside, for the parameters after it
law next_parameter_sees_it:
  for +kind: Bind.BindKind
  for +own: List<&2, Bind.Bind>
  for +t: String
  for +l: U32
  for +c: U32
  for +rest: Tree.Node
  for +env: List<&2, Bind.Bind>
  for +ns: Bind.Names
  for +out: Bind.Out
  {Bind.walk(before(Lex.TComma{}, t, l, c, rest), Bind.MTeleType{kind, own}, env, ns, out)
    == Bind.walk(rest, Bind.MTele{kind}, List.append(&2, Bind.Bind, own, env), ns, out) : Bind.W}

# LAW: past the `:` of a `for` or a let, its type, and its value after that,
# are read with the names outside it, and the lines after it with the names
# it had bound at the `:`, whatever its type binds
law for_type_sees_outer_names:
  for +outer: List<&2, Bind.Bind>
  for +kind: Bind.BindKind
  for +t: String
  for +l: U32
  for +c: U32
  for +rest: Tree.Node
  for +env: List<&2, Bind.Bind>
  for +ns: Bind.Names
  for +out: Bind.Out
  {Bind.walk(before(Lex.TColon{}, t, l, c, rest), Bind.MLhs{outer, kind}, env, ns, out)
    == Bind.W{env, Bind.out_of(Bind.walk(rest, Bind.MLhsType{outer}, outer, ns, out))} : Bind.W}

# LAW: in the type of a `for` or a let, `@x:` and `&x:` bind x for the rest
law for_type_binds:
  for f: Form
  for +outer: List<&2, Bind.Bind>
  for +at: String
  for +al: U32
  for +ac: U32
  for +xt: String
  for +xl: U32
  for +xc: U32
  for +ct: String
  for +cl: U32
  for +cc: U32
  for +rest: Tree.Node
  for +env: List<&2, Bind.Bind>
  for +ns: Bind.Names
  for +out: Bind.Out
  {Bind.walk(before(form(f), at, al, ac, before(Lex.TName{}, xt, xl, xc, before(Lex.TColon{}, ct, cl, cc, rest))),
    Bind.MLhsType{outer}, env, ns, out)
    == Bind.walk(before(Lex.TColon{}, ct, cl, cc, rest), Bind.MLhsType{outer},
      Bind.Bind{xt, xl, xc, Bind.KTypeVar{}, ""} <> env, ns,
      with(Bind.Bind{xt, xl, xc, Bind.KTypeVar{}, ""}, out)) : Bind.W}

# LAW: and in a parameter's
law parameter_type_binds:
  for f: Form
  for +kind: Bind.BindKind
  for +own: List<&2, Bind.Bind>
  for +at: String
  for +al: U32
  for +ac: U32
  for +xt: String
  for +xl: U32
  for +xc: U32
  for +ct: String
  for +cl: U32
  for +cc: U32
  for +rest: Tree.Node
  for +env: List<&2, Bind.Bind>
  for +ns: Bind.Names
  for +out: Bind.Out
  {Bind.walk(before(form(f), at, al, ac, before(Lex.TName{}, xt, xl, xc, before(Lex.TColon{}, ct, cl, cc, rest))),
    Bind.MTeleType{kind, own}, env, ns, out)
    == Bind.walk(before(Lex.TColon{}, ct, cl, cc, rest), Bind.MTeleType{kind, own},
      Bind.Bind{xt, xl, xc, Bind.KTypeVar{}, ""} <> env, ns,
      with(Bind.Bind{xt, xl, xc, Bind.KTypeVar{}, ""}, out)) : Bind.W}
