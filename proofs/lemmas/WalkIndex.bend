# the import walk's indexes answer as the scans do
import Base
import ../../src/rules/imports.bend as Imports
import ../../src/syntax/bind.bend as Bind
import ../../src/lazy/lazy.bend as Lazy
import ../../laws/BinderIndexFindsItems.bend as L1
import ./BinderIndex.bend as M1
import ./InertTextFacts.bend as M2
import ./RoleProofPicked.bend as M3
import ./BinderIndexIsContains.bend as M4

# The indexes (src/rules/imports.bend). The edges go down the low bits of
# each path's number as the World's replies do (proofs/lemmas/ReplyIndex.bend
# has the same argument); the files seen and read are in the binder's index,
# whose lookup is its scan (laws/BinderIndexFindsItems.bend).

# one level of the edge index: a lookup that goes down bit b2 past a put that
# went down bit b1 reads the put's half when the bits agree and the half the
# put left alone when they do not
law wi.step:
  for b1: Bool
  for b2: Bool
  for -sub: Imports.EIx
  for -t: Imports.EIx
  for -rest: Bool
  for -e: Imports.Edge
  for -hs: Imports.EIx -> List<&2, Imports.Edge>
  for ih: {hs(sub)
    == Bool.pick(List<&2, Imports.Edge>, rest, e <> hs(Imports.edges.ix.near(b1, t)),
      hs(Imports.edges.ix.near(b1, t))) : List<&2, Imports.Edge>}
  {hs(Imports.edges.ix.near(b2, Imports.edges.ix.join(b1, sub, Imports.edges.ix.near(Bool.not(b1), t))))
    == Bool.pick(List<&2, Imports.Edge>, Bool.and(M1.ix.bit(b1, b2), rest), e <> hs(Imports.edges.ix.near(b2, t)),
      hs(Imports.edges.ix.near(b2, t))) : List<&2, Imports.Edge>}

def wi.step(b1, b2, _sub, _tt, _rest, _ee, _hs, ih):
  match b1 b2:
    case True{} True{}:
      ih
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      ih

# a lookup after a put: the edge put in, at the front, when the two numbers
# agree in the bits walked, and what was there before
law wi.put:
  for d: Nat
  for +k1: U32
  for +k2: U32
  for +t: Imports.EIx
  for +e: Imports.Edge
  {Imports.edges.ix.at(d, k2, Imports.edges.ix.put(d, k1, t, e))
    == Bool.pick(List<&2, Imports.Edge>, M1.ix.bits(d, k1, k2), e <> Imports.edges.ix.at(d, k2, t),
      Imports.edges.ix.at(d, k2, t)) : List<&2, Imports.Edge>}

def wi.put(d, k1, k2, t, e):
  match d:
    case 0n:
      {==}
    case 1n+p:
      wi.step(U32.is_even(k1), U32.is_even(k2),
        Imports.edges.ix.put(p, U32.shr(k1), Imports.edges.ix.near(U32.is_even(k1), t), e), t,
        M1.ix.bits(p, U32.shr(k1), U32.shr(k2)), e,
        x => Imports.edges.ix.at(p, U32.shr(k2), x),
        wi.put(p, U32.shr(k1), U32.shr(k2), Imports.edges.ix.near(U32.is_even(k1), t), e))

# two paths that compare equal have numbers alike in every bit walked
law wi.alike:
  for +ep: String
  for +p: String
  for e: {String.eq(ep, p) == True{} : Bool}
  {M1.ix.bits(Bind.index.depth(), Bind.key(ep), Bind.key(p)) == True{} : Bool}

def wi.alike(ep, p, e):
  %M3.unsafe.seq(ep, p, e) : {M1.ix.bits(Bind.index.depth(), Bind.key(ep), Bind.key(_)) == True{} : Bool}
  M1.ix.bits_refl(Bind.index.depth(), Bind.key(ep))

# a test that cannot hold leaves a stop to its rest
law wi.miss:
  for s: Bool
  for -yes: List<&2, String>
  for -no: List<&2, String>
  for imp: {s == True{} : Bool} -> Empty
  {no == Lazy.stop(List<&2, String>, s, yes, _u => no) : List<&2, String>}

def wi.miss(s, yes, no, imp):
  match s:
    case True{}:
      Empty.absurd({no == Lazy.stop(List<&2, String>, True{}, yes, _u => no) : List<&2, String>}, imp({==}))
    case False{}:
      {==}

# a leaf that may hold the edge: the search of it is the search with the edge
# first, since an edge it leaves out is one the search passes
law wi.leaf:
  for b: Bool
  for +p: String
  for +ep: String
  for +ds: List<&2, String>
  for +more: List<&2, Imports.Edge>
  for imp: {String.eq(ep, p) == True{} : Bool} -> {b == True{} : Bool}
  {Imports.deps.first(Bool.pick(List<&2, Imports.Edge>, b, Imports.Edge{ep, ds} <> more, more), p)
    == Imports.deps.first(Imports.Edge{ep, ds} <> more, p) : List<&2, String>}

def wi.leaf(b, p, ep, ds, more, imp):
  match b:
    case True{}:
      {==}
    case False{}:
      wi.miss(String.eq(ep, p), ds, Imports.deps.first(more, p), e => M2.inert.false_true(imp(e)))

# what a file imports, off the edge index, is the search of the edges
law wi.deps:
  for es: List<&2, Imports.Edge>
  for +p: String
  {Imports.deps.ix(Imports.edges.ix.of(es), p) == Imports.deps.first(es, p) : List<&2, String>}

def wi.deps(es, p):
  match es:
    case Nil{}:
      {==}
    case Con{Imports.Edge{+ep, +ds}, +rest}:
      +at = Imports.edges.ix.at(Bind.index.depth(), Bind.key(p), Imports.edges.ix.of(rest))
      %Equal.sym(List<&2, Imports.Edge>,
        Imports.edges.ix.at(Bind.index.depth(), Bind.key(p),
          Imports.edges.ix.put(Bind.index.depth(), Bind.key(ep), Imports.edges.ix.of(rest), Imports.Edge{ep, ds})),
        Bool.pick(List<&2, Imports.Edge>, M1.ix.bits(Bind.index.depth(), Bind.key(ep), Bind.key(p)),
          Imports.Edge{ep, ds} <> at, at),
        wi.put(Bind.index.depth(), Bind.key(ep), Bind.key(p), Imports.edges.ix.of(rest), Imports.Edge{ep, ds})) :
        {Imports.deps.first(_, p) == Imports.deps.first(Imports.Edge{ep, ds} <> rest, p) : List<&2, String>}
      %Equal.sym(List<&2, String>,
        Imports.deps.first(Bool.pick(List<&2, Imports.Edge>, M1.ix.bits(Bind.index.depth(), Bind.key(ep), Bind.key(p)),
          Imports.Edge{ep, ds} <> at, at), p),
        Imports.deps.first(Imports.Edge{ep, ds} <> at, p),
        wi.leaf(M1.ix.bits(Bind.index.depth(), Bind.key(ep), Bind.key(p)), p, ep, ds, at,
          e => wi.alike(ep, p, e))) :
        {_ == Imports.deps.first(Imports.Edge{ep, ds} <> rest, p) : List<&2, String>}
      %Equal.sym(List<&2, String>, Imports.deps.ix(Imports.edges.ix.of(rest), p), Imports.deps.first(rest, p),
        wi.deps(rest, p)) :
        {Lazy.stop(List<&2, String>, String.eq(ep, p), ds, _u => _)
          == Imports.deps.first(Imports.Edge{ep, ds} <> rest, p) : List<&2, String>}
      {==}

# the binder's scan is the walk's
law wi.has:
  for xs: List<&2, String>
  for +d: String
  {Bind.has_item(xs, d) == Imports.seek(xs, d) : Bool}

def wi.has(xs, d):
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +rest}:
      %Equal.sym(Bool, Bind.same(h, d), String.eq(h, d), M4.ic.alike(h, d)) :
        {Lazy.or_else(_, _u => Bind.has_item(rest, d)) == Imports.seek(h <> rest, d) : Bool}
      %Equal.sym(Bool, Bind.has_item(rest, d), Imports.seek(rest, d), wi.has(rest, d)) :
        {Lazy.or_else(String.eq(h, d), _u => _) == Imports.seek(h <> rest, d) : Bool}
      {==}

# a path is in the index of some paths exactly when the walk's scan finds it
law wi.seek:
  for +xs: List<&2, String>
  for +d: String
  {Bind.indexed(Bind.index(xs), d) == Imports.seek(xs, d) : Bool}

def wi.seek(xs, d):
  Equal.trans(Bool, Bind.indexed(Bind.index(xs), d), Bind.has_item(xs, d), Imports.seek(xs, d),
    L1.index_finds(xs, d), wi.has(xs, d))

# a test, then another, or a third: the three in turn
law wi.either:
  for a: Bool
  for -b: Bool
  for -c: Bool
  {Lazy.or_else(a, _u => Bool.or(b, c)) == Bool.or(Lazy.or_else(a, _u => b), c) : Bool}

def wi.either(a, _bb, _cc):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# the files a step found, with the index of them before the files seen
def wi.kept(+found: List<&2, String>, seen: List<&2, String>) -> Imports.Fresh:
  Imports.Fresh{found, Bind.index(List.append(&2, String, found, seen))}

# paths put onto the index of others are the index of them all
law wi.onto:
  for xs: List<&2, String>
  for +ys: List<&2, String>
  {Imports.seen.onto(xs, Bind.index(ys)) == Bind.index(List.append(&2, String, xs, ys)) : Bind.Index}

def wi.onto(xs, ys):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Bind.Index, Imports.seen.onto(rest, Bind.index(ys)), Bind.index(List.append(&2, String, rest, ys)),
        wi.onto(rest, ys)) :
        {Bind.index.put(Bind.index.depth(), Bind.key(x), _, x)
          == Bind.index(List.append(&2, String, x <> rest, ys)) : Bind.Index}
      {==}

# the scan of two lists end to end is the scan of the first, then of the second
law wi.both:
  for xs: List<&2, String>
  for +ys: List<&2, String>
  for +d: String
  {Imports.seek(List.append(&2, String, xs, ys), d) == Bool.or(Imports.seek(xs, d), Imports.seek(ys, d)) : Bool}

def wi.both(xs, ys, d):
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +rest}:
      %Equal.sym(Bool, Imports.seek(List.append(&2, String, rest, ys), d),
        Bool.or(Imports.seek(rest, d), Imports.seek(ys, d)), wi.both(rest, ys, d)) :
        {Lazy.or_else(String.eq(h, d), _u => _) == Bool.or(Imports.seek(h <> rest, d), Imports.seek(ys, d)) : Bool}
      wi.either(String.eq(h, d), Imports.seek(rest, d), Imports.seek(ys, d))

# a target put on or not, by what the scans say, and the index with it: the
# list and its index stay in step
law wi.put_on:
  for a: Bool
  for b: Bool
  for c: Bool
  for +d: String
  for +more: List<&2, String>
  for +seen: List<&2, String>
  {Imports.fresh.put(Lazy.and_then(Bool.not(Bool.or(a, b)), _u => c), d, more,
    Bind.index(List.append(&2, String, more, seen)))
    == wi.kept(Bool.pick(List<&2, String>, Lazy.and_then(Bool.not(a), _u => Lazy.and_then(Bool.not(b), _v => c)),
      d <> more, more), seen) : Imports.Fresh}

def wi.put_on(a, b, c, d, more, seen):
  match a b c:
    case True{} _b _c:
      {==}
    case False{} True{} _c:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

# one step finds fresh.fast's files, and the index it leaves is the one of
# those files before the ones seen
law wi.fresh:
  for ds: List<&2, String>
  for +seen: List<&2, String>
  for +read: List<&2, String>
  {Imports.fresh.ix(ds, Bind.index(seen), Bind.index(read)) == wi.kept(Imports.fresh.fast(ds, seen, read), seen)
    : Imports.Fresh}

def wi.fresh(ds, seen, read):
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      +more = Imports.fresh.fast(rest, seen, read)
      +all = List.append(&2, String, more, seen)
      %Equal.sym(Imports.Fresh, Imports.fresh.ix(rest, Bind.index(seen), Bind.index(read)), wi.kept(more, seen),
        wi.fresh(rest, seen, read)) :
        {Imports.fresh.ask(d, _, Bind.index(read)) == wi.kept(Imports.fresh.fast(d <> rest, seen, read), seen)
          : Imports.Fresh}
      %Equal.sym(Bool, Bind.indexed(Bind.index(all), d), Bool.or(Imports.seek(more, d), Imports.seek(seen, d)),
        Equal.trans(Bool, Bind.indexed(Bind.index(all), d), Imports.seek(all, d),
          Bool.or(Imports.seek(more, d), Imports.seek(seen, d)), wi.seek(all, d), wi.both(more, seen, d))) :
        {Imports.fresh.put(Lazy.and_then(Bool.not(_), _u => Bind.indexed(Bind.index(read), d)), d, more,
          Bind.index(all)) == wi.kept(Imports.fresh.fast(d <> rest, seen, read), seen) : Imports.Fresh}
      %Equal.sym(Bool, Bind.indexed(Bind.index(read), d), Imports.seek(read, d), wi.seek(read, d)) :
        {Imports.fresh.put(Lazy.and_then(Bool.not(Bool.or(Imports.seek(more, d), Imports.seek(seen, d))), _u => _), d,
          more, Bind.index(all)) == wi.kept(Imports.fresh.fast(d <> rest, seen, read), seen) : Imports.Fresh}
      wi.put_on(Imports.seek(more, d), Imports.seek(seen, d), Imports.seek(read, d), d, more, seen)
