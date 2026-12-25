# proofs of laws/BinderTypesSeeOuterNames.bend: each is one or two steps of
# the walk, which compute
import Base
import ../laws/BinderTypesSeeOuterNames.bend as Laws
import ../src/syntax/bind.bend as Bind
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree

# a result is its environment and its output
law whole:
  for w: Bind.W
  {Bind.W{Bind.env_of(w), Bind.out_of(w)} == w : Bind.W}

def whole(w):
  match w:
    case Bind.W{_env, _out}:
      {==}

# and so are the two of a result put together so
law twice:
  for w: Bind.W
  {Bind.W{Bind.env_of(Bind.W{Bind.env_of(w), Bind.out_of(w)}),
    Bind.out_of(Bind.W{Bind.env_of(w), Bind.out_of(w)})} == w : Bind.W}

def twice(w):
  match w:
    case Bind.W{_env, _out}:
      {==}

def Laws.parameter_type_sees_outer_names(
  _kind,
  xt,
  _xl,
  _xc,
  ct,
  cl,
  cc,
  yt,
  yl,
  yc,
  _env,
  _ns,
  _binds,
  _uses,
  _scopes
):
  ("" ++ xt ++ Bind.render(Laws.before(Lex.TColon{}, ct, cl, cc,
    Laws.before(Lex.TName{}, yt, yl, yc, Tree.NNil{}))), {==})

def Laws.brackets_in_a_type_see_them(_kind, _own, open, _inside, _close, _rest, _env, _ns, _out):
  match open:
    case Lex.Tok{_k, _t, _l, _c}:
      {==}

def Laws.next_parameter_sees_it(kind, own, _t, _l, _c, rest, env, ns, out):
  whole(Bind.walk(rest, Bind.MTele{kind}, List.append(&2, Bind.Bind, own, env), ns, out))

def Laws.for_type_sees_outer_names(_outer, _kind, _t, _l, _c, _rest, _env, _ns, _out):
  {==}

def Laws.for_type_binds(f, outer, _at, _al, _ac, xt, xl, xc, ct, cl, cc, rest, env, ns, out):
  match f:
    case Laws.All{}:
      match out:
        case Bind.Out{+binds, +uses, +scopes}:
          +b = {Bind.Bind{xt, xl, xc, Bind.KTypeVar{}, ""} : Bind.Bind}
          +o = {Bind.Out{b <> binds, uses, scopes} : Bind.Out}
          +w = Bind.walk(Laws.before(Lex.TColon{}, ct, cl, cc, rest), Bind.MLhsType{outer}, b <> env, ns, o)
          twice(w)
    case Laws.Exs{}:
      match out:
        case Bind.Out{+binds, +uses, +scopes}:
          +b = {Bind.Bind{xt, xl, xc, Bind.KTypeVar{}, ""} : Bind.Bind}
          +o = {Bind.Out{b <> binds, uses, scopes} : Bind.Out}
          +w = Bind.walk(Laws.before(Lex.TColon{}, ct, cl, cc, rest), Bind.MLhsType{outer}, b <> env, ns, o)
          twice(w)

def Laws.parameter_type_binds(f, kind, own, _at, _al, _ac, xt, xl, xc, ct, cl, cc, rest, env, ns, out):
  match f:
    case Laws.All{}:
      match out:
        case Bind.Out{+binds, +uses, +scopes}:
          +b = {Bind.Bind{xt, xl, xc, Bind.KTypeVar{}, ""} : Bind.Bind}
          +o = {Bind.Out{b <> binds, uses, scopes} : Bind.Out}
          +w = Bind.walk(Laws.before(Lex.TColon{}, ct, cl, cc, rest), Bind.MTeleType{kind, own}, b <> env, ns, o)
          twice(w)
    case Laws.Exs{}:
      match out:
        case Bind.Out{+binds, +uses, +scopes}:
          +b = {Bind.Bind{xt, xl, xc, Bind.KTypeVar{}, ""} : Bind.Bind}
          +o = {Bind.Out{b <> binds, uses, scopes} : Bind.Out}
          +w = Bind.walk(Laws.before(Lex.TColon{}, ct, cl, cc, rest), Bind.MTeleType{kind, own}, b <> env, ns, o)
          twice(w)
