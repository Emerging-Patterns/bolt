# proofs of laws/ConstructorsHaveAnyName.bend: the walk's one step computes
# for each kind of name, and the outline's scan is followed char by char
import Base
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree
import ../src/syntax/bind.bend as Bind
import ../src/syntax/outline.bend as Outline
import ../src/lazy/lazy.bend as Lazy
import ../laws/ConstructorsHaveAnyName.bend as Laws
import ./lemmas/BoolEmptiness.bend as M1

# a result is its environment and its output
law whole:
  for w: Bind.W
  {Bind.W{Bind.env_of(w), Bind.out_of(w)} == w : Bind.W}

def whole(w):
  match w:
    case Bind.W{_env, _out}:
      {==}

def Laws.declared(k, t, l, c, rest, env, ns, binds, uses, scopes):
  match k:
    case Laws.Small{}:
      whole(Bind.walk(rest, Bind.MSig{}, env, ns,
        Bind.Out{Bind.Bind{t, l, c, Bind.KCtor{}, ""} <> binds, uses, scopes}))
    case Laws.Capital{}:
      whole(Bind.walk(rest, Bind.MSig{}, env, ns,
        Bind.Out{Bind.Bind{t, l, c, Bind.KCtor{}, ""} <> binds, uses, scopes}))
    case Laws.Dotted{}:
      whole(Bind.walk(rest, Bind.MSig{}, env, ns,
        Bind.Out{Bind.Bind{t, l, c, Bind.KCtor{}, ""} <> binds, uses, scopes}))

def Laws.matched(k, t, l, c, gk, gl, gc, fields, close, rest, outer, _bk, env, ns, binds, uses, scopes):
  match k:
    case Laws.Small{}:
      whole(Bind.walk(Tree.NCons{Tree.Group{Lex.Tok{gk, "{", gl, gc}, fields, close}, rest},
        Bind.MLhs{outer, Bind.KPat{}}, env, ns,
        Bind.Out{binds, Bind.Use{t, l, c, Bind.resolve(env, t, ns)} <> uses, scopes}))
    case Laws.Capital{}:
      whole(Bind.walk(Tree.NCons{Tree.Group{Lex.Tok{gk, "{", gl, gc}, fields, close}, rest},
        Bind.MLhs{outer, Bind.KPat{}}, env, ns,
        Bind.Out{binds, Bind.Use{t, l, c, Bind.resolve(env, t, ns)} <> uses, scopes}))
    case Laws.Dotted{}:
      whole(Bind.walk(Tree.NCons{Tree.Group{Lex.Tok{gk, "{", gl, gc}, fields, close}, rest},
        Bind.MLhs{outer, Bind.KPat{}}, env, ns,
        Bind.Out{binds, Bind.Use{t, l, c, Bind.resolve(env, t, ns)} <> uses, scopes}))

# both sides of an `and` that holds: a test that is not so, and the rest
law first_off:
  for a: Bool
  for b: Bool
  for e: {Bool.and(Bool.not(a), b) == True{} : Bool}
  {False{} == a : Bool}

def first_off(a, _b, e):
  match a:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({False{} == a : Bool}, M1.false_true(e))

# both sides of an `and` that holds: the rest does
law rest_on:
  for a: Bool
  for b: Bool
  for e: {Bool.and(Bool.not(a), b) == True{} : Bool}
  {b == True{} : Bool}

def rest_on(a, b, e):
  match a:
    case False{}:
      e
    case True{}:
      Empty.absurd({b == True{} : Bool}, M1.false_true(e))

# spaces after a name change nothing: what comes after them decides
law gap:
  for k: Nat
  for +more: List<&2, Char>
  for +v: Bool
  for g: {Outline.ctor.opens(more, Outline.HGap{}) == v : Bool}
  {Outline.ctor.opens(Laws.line([], k, more), Outline.HGap{}) == v : Bool}

def gap(k, more, v, g):
  match k:
    case 0n:
      g
    case 1n+p:
      gap(p, more, v, g)

# the rest of a name and spaces after it change nothing
law named:
  for t: List<&2, Char>
  for k: Nat
  for +more: List<&2, Char>
  for +v: Bool
  for e: {Laws.in_name(t) == True{} : Bool}
  for n: {Outline.ctor.opens(more, Outline.HName{}) == v : Bool}
  for g: {Outline.ctor.opens(more, Outline.HGap{}) == v : Bool}
  {Outline.ctor.opens(Laws.line(t, k, more), Outline.HName{}) == v : Bool}

def named(t, k, more, v, e, n, g):
  match t k:
    case Nil{} 0n:
      n
    case Nil{} 1n+p:
      gap(p, more, v, g)
    case Con{+h, +r} +j:
      +e2 = e
      %first_off(Outline.name.stop(h), Laws.in_name(r), e2) :
        {Outline.ctor.opens(Laws.line(r, j, more),
          Bool.pick(Outline.Head, _, Outline.ctor.past(h), Outline.HName{})) == v : Bool}
      named(r, j, more, v, rest_on(Outline.name.stop(h), Laws.in_name(r), e2), n, g)

# the first char of a name starts one, and `named` reads the rest
law started:
  for +h: Char
  for +t: List<&2, Char>
  for +k: Nat
  for +more: List<&2, Char>
  for +v: Bool
  for +e: {Laws.in_name(h <> t) == True{} : Bool}
  for n: {Outline.ctor.opens(more, Outline.HName{}) == v : Bool}
  for g: {Outline.ctor.opens(more, Outline.HGap{}) == v : Bool}
  {Outline.ctor.opens(Laws.line(h <> t, k, more), Outline.HStart{}) == v : Bool}

def started(h, t, k, more, v, e, n, g):
  %first_off(Outline.name.stop(h), Laws.in_name(t), e) :
    {Outline.ctor.opens(Laws.line(t, k, more),
      Bool.pick(Outline.Head, _, Outline.HOther{}, Outline.HName{})) == v : Bool}
  named(t, k, more, v, rest_on(Outline.name.stop(h), Laws.in_name(t), e), n, g)

# past its `{` a line opens a constructor, whatever is left of it
law settled:
  for cs: List<&2, Char>
  {Outline.ctor.opens(cs, Outline.HCtor{}) == True{} : Bool}

def settled(cs):
  match cs:
    case Nil{}:
      {==}
    case Con{_h, _t}:
      {==}

# past anything else it opens none
law refused:
  for cs: List<&2, Char>
  {Outline.ctor.opens(cs, Outline.HOther{}) == False{} : Bool}

def refused(cs):
  match cs:
    case Nil{}:
      {==}
    case Con{_h, _t}:
      {==}

def Laws.outlined(h, t, k, rest, e):
  started(h, t, k, '{' <> rest, True{}, e, settled(rest), settled(rest))

def Laws.field_is_none(h, t, k, rest, e):
  started(h, t, k, ':' <> rest, False{}, e, refused(rest), refused(rest))

# an item, when the line opens a constructor
law kept:
  for b: Bool
  for +i: Outline.Item
  {Lazy.stop(Maybe<&2, Outline.Item>, Bool.not(b), None{}, _u => Some{i})
    == Bool.pick(Maybe<&2, Outline.Item>, b, Some{i}, None{}) : Maybe<&2, Outline.Item>}

def kept(b, _i):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.listed(t, n):
  kept(Outline.ctor.opens(String.to_list(t), Outline.HStart{}),
    Outline.Item{Outline.ICtor{}, Outline.name(t), n, t, "", ""})
