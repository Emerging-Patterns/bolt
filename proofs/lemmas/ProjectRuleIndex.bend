# the project rules' indexes answer as the scans do
import Base
import ../../src/finding.bend as F
import ../../src/lazy/lazy.bend as Lazy
import ../../src/syntax/bind.bend as Bind
import ../../src/syntax/outline.bend as Outline
import ../../src/rules/digest.bend as Digest
import ../../src/rules/imports.bend as Imports
import ../../src/rules/links.bend as Links
import ../../src/rules/laws/law.bend as Law
import ../../src/rules/suspicious/spare.bend as Spare
import ./ImportClosure.bend as M1
import ./WalkIndex.bend as M2

# `spare` and `coverage` ask the same few lists again for every import, def
# and type of a run, so each builds the binder's index of them once. A lookup
# there is the scan (proofs/lemmas/WalkIndex.bend), and the rest is the two
# rules' own walks, step for step.

# the same first answer, and rests that agree
law pr.or:
  for b: Bool
  for -x: Bool
  for -y: Bool
  for e: {x == y : Bool}
  {Lazy.or_else(b, _u => x) == Lazy.or_else(b, _u => y) : Bool}

def pr.or(b, x, y, e):
  match b:
    case True{}:
      {==}
    case False{}:
      e

# both sides of an or_else, each for one that agrees
law pr.or2:
  for +a: Bool
  for +b: Bool
  for +x: Bool
  for +y: Bool
  for ea: {a == b : Bool}
  for e: {x == y : Bool}
  {Lazy.or_else(a, _u => x) == Lazy.or_else(b, _u => y) : Bool}

def pr.or2(a, b, x, y, ea, e):
  Equal.trans(Bool, Lazy.or_else(a, _u => x), Lazy.or_else(b, _u => x), Lazy.or_else(b, _u => y),
    Equal.cong(Bool, Bool, c => Lazy.or_else(c, _u => x), a, b, ea), pr.or(b, x, y, e))

# a lookup in an index is `has` of what was put in it
law pr.has:
  for +xs: List<&2, String>
  for +d: String
  {Bind.indexed(Bind.index(xs), d) == Imports.has(xs, d) : Bool}

def pr.has(xs, d):
  Equal.trans(Bool, Bind.indexed(Bind.index(xs), d), Imports.seek(xs, d), Imports.has(xs, d), M2.wi.seek(xs, d),
    M1.imp.seek(xs, d))

# spare
# -----

# any of the paths loads: the index's answer is the list's
law pr.any:
  for ps: List<&2, String>
  for +ls: List<&2, String>
  {Spare.any.ix(ps, Bind.index(ls)) == Spare.any(ps, ls) : Bool}

def pr.any(ps, ls):
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      pr.or2(Bind.indexed(Bind.index(ls), p), Imports.seek(ls, p), Spare.any.ix(rest, Bind.index(ls)),
        Spare.any(rest, ls), M2.wi.seek(ls, p), pr.any(rest, ls))

# an import is idle by the run's indexes exactly when it is by its files
law pr.idle:
  for +all: List<&2, Digest.Digest>
  for +ls: List<&2, String>
  for +t: String
  {Spare.idle.ix(Spare.scope(all, ls), t) == Spare.idle(all, ls, t) : Bool}

def pr.idle(all, ls, t):
  +read = Imports.paths(Digest.edges(all))
  +cl = Spare.closure(all, t)
  +ix = Spare.any.ix(cl, Bind.index(ls))
  Equal.trans(Bool, Lazy.and_then(Bind.indexed(Bind.index(read), t), _u => Bool.not(ix)),
    Lazy.and_then(Imports.seek(read, t), _u => Bool.not(ix)),
    Lazy.and_then(Imports.seek(read, t), _u => Bool.not(Spare.any(cl, ls))),
    Equal.cong(Bool, Bool, b => Lazy.and_then(b, _u => Bool.not(ix)), Bind.indexed(Bind.index(read), t),
      Imports.seek(read, t), M2.wi.seek(read, t)),
    Equal.cong(Bool, Bool, b => Lazy.and_then(Imports.seek(read, t), _u => Bool.not(b)), ix, Spare.any(cl, ls),
      pr.any(cl, ls)))

# a file's findings by the run's indexes, the rest agreeing
law pr.file:
  for ss: List<&2, Links.Spare>
  for +path: String
  for +all: List<&2, Digest.Digest>
  for +ls: List<&2, String>
  for +xs: List<&2, F.Finding>
  for +ys: List<&2, F.Finding>
  for e: {xs == ys : List<&2, F.Finding>}
  {Spare.file.ix(ss, path, Spare.scope(all, ls), xs) == Spare.file(ss, path, all, ls, ys) : List<&2, F.Finding>}

def pr.file(ss, path, all, ls, xs, ys, e):
  match ss:
    case Nil{}:
      e
    case Con{Links.Spare{+alias, +target, +line}, +rest}:
      +more = Spare.file.ix(rest, path, Spare.scope(all, ls), xs)
      Equal.trans(List<&2, F.Finding>,
        Spare.found(Spare.idle.ix(Spare.scope(all, ls), target), alias, line, path, more),
        Spare.found(Spare.idle(all, ls, target), alias, line, path, more),
        Spare.found(Spare.idle(all, ls, target), alias, line, path, Spare.file(rest, path, all, ls, ys)),
        Equal.cong(Bool, List<&2, F.Finding>, b => Spare.found(b, alias, line, path, more),
          Spare.idle.ix(Spare.scope(all, ls), target), Spare.idle(all, ls, target), pr.idle(all, ls, target)),
        Equal.cong(List<&2, F.Finding>, List<&2, F.Finding>,
          r => Spare.found(Spare.idle(all, ls, target), alias, line, path, r), more,
          Spare.file(rest, path, all, ls, ys), pr.file(rest, path, all, ls, xs, ys, e)))

# a file kept or skipped, each side by its own walk
law pr.stop:
  for b: Bool
  for -a1: List<&2, F.Finding>
  for -a2: List<&2, F.Finding>
  for -b1: List<&2, F.Finding>
  for -b2: List<&2, F.Finding>
  for ea: {a1 == a2 : List<&2, F.Finding>}
  for eb: {b1 == b2 : List<&2, F.Finding>}
  {Lazy.stop(List<&2, F.Finding>, b, a1, _u => b1) == Lazy.stop(List<&2, F.Finding>, b, a2, _u => b2)
    : List<&2, F.Finding>}

def pr.stop(b, a1, a2, b1, b2, ea, eb):
  match b:
    case True{}:
      ea
    case False{}:
      eb

# the rule by the run's indexes is the rule by its files
law pr.spare:
  for ds: List<&2, Digest.Digest>
  for +all: List<&2, Digest.Digest>
  for +ls: List<&2, String>
  {Spare.check.ix(ds, Spare.scope(all, ls)) == Spare.check.go(ds, all, ls) : List<&2, F.Finding>}

def pr.spare(ds, all, ls):
  match ds:
    case Nil{}:
      {==}
    case Con{
      Digest.Digest{+path, _norm, _dir, _is_laws, is_law_file, _exempt, _tops, _says, _deps, _laws,
        Links.Links{_loads, +spare}}, +rest}:
      +mx = Spare.check.ix(rest, Spare.scope(all, ls))
      +mg = Spare.check.go(rest, all, ls)
      pr.stop(is_law_file, mx, mg, Spare.file.ix(spare, path, Spare.scope(all, ls), mx),
        Spare.file(spare, path, all, ls, mg), pr.spare(rest, all, ls),
        pr.file(spare, path, all, ls, mx, mg, pr.spare(rest, all, ls)))

# coverage
# --------

# one of a type's constructors is reached: the index's answer is the list's
law pr.item:
  for ns: List<&2, String>
  for +cl: List<&2, String>
  for +p: String
  {Law.any_item.ix(ns, Bind.index(cl), p) == Law.any_item(ns, cl, p) : Bool}

def pr.item(ns, cl, p):
  match ns:
    case Nil{}:
      {==}
    case Con{+name, +rest}:
      pr.or2(Bind.indexed(Bind.index(cl), Law.key(p, name)), Imports.has(cl, Law.key(p, name)),
        Law.any_item.ix(rest, Bind.index(cl), p), Law.any_item(rest, cl, p), pr.has(cl, Law.key(p, name)),
        pr.item(rest, cl, p))

# an item reported or not, each side by its own test and its own rest
law pr.gap:
  for +a: Bool
  for +b: Bool
  for +f: F.Finding
  for +xs: List<&2, F.Finding>
  for +ys: List<&2, F.Finding>
  for ea: {a == b : Bool}
  for e: {xs == ys : List<&2, F.Finding>}
  {Bool.pick(List<&2, F.Finding>, a, xs, f <> xs) == Bool.pick(List<&2, F.Finding>, b, ys, f <> ys)
    : List<&2, F.Finding>}

def pr.gap(a, b, f, xs, ys, ea, e):
  Equal.trans(List<&2, F.Finding>, Bool.pick(List<&2, F.Finding>, a, xs, f <> xs),
    Bool.pick(List<&2, F.Finding>, b, xs, f <> xs), Bool.pick(List<&2, F.Finding>, b, ys, f <> ys),
    Equal.cong(Bool, List<&2, F.Finding>, c => Bool.pick(List<&2, F.Finding>, c, xs, f <> xs), a, b, ea),
    Equal.cong(List<&2, F.Finding>, List<&2, F.Finding>, r => Bool.pick(List<&2, F.Finding>, b, r, f <> r), xs, ys, e))

# a file's gaps by the index are its gaps by the list
law pr.gaps:
  for ts: List<&2, Digest.Top>
  for +cl: List<&2, String>
  for +p: String
  for +path: String
  {Law.gaps.ix(ts, Bind.index(cl), p, path) == Law.gaps(ts, cl, p, path) : List<&2, F.Finding>}

def pr.gaps(ts, cl, p, path):
  match ts:
    case Nil{}:
      {==}
    case Con{Digest.Top{Outline.IDef{}, +name, +line, _cs, _calls}, +rest}:
      +hit = Bind.indexed(Bind.index(cl), Law.key(p, name))
      +dot = String.contains(name, ".")
      pr.gap(Lazy.or_else(dot, _u => hit), Lazy.or_else(dot, _u => Imports.has(cl, Law.key(p, name))),
        F.Finding{path, line, 0, 0, "coverage", "No quantified law reaches def " ++ name ++ "."},
        Law.gaps.ix(rest, Bind.index(cl), p, path), Law.gaps(rest, cl, p, path),
        pr.or(dot, hit, Imports.has(cl, Law.key(p, name)), pr.has(cl, Law.key(p, name))), pr.gaps(rest, cl, p, path))
    case Con{Digest.Top{Outline.IType{}, +name, +line, +cs, _calls}, +rest}:
      +hit = Bind.indexed(Bind.index(cl), Law.key(p, name))
      +ix = Law.any_item.ix(cs, Bind.index(cl), p)
      pr.gap(Lazy.or_else(hit, _u => ix),
        Lazy.or_else(Imports.has(cl, Law.key(p, name)), _u => Law.any_item(cs, cl, p)),
        F.Finding{path, line, 0, 0, "coverage", "No quantified law reaches type " ++ name ++ " or any of its constructors."},
        Law.gaps.ix(rest, Bind.index(cl), p, path), Law.gaps(rest, cl, p, path),
        pr.or2(hit, Imports.has(cl, Law.key(p, name)), ix, Law.any_item(cs, cl, p), pr.has(cl, Law.key(p, name)),
          pr.item(cs, cl, p)), pr.gaps(rest, cl, p, path))
    case Con{Digest.Top{Outline.ILaw{}, _name, _line, _cs, _calls}, +rest}:
      pr.gaps(rest, cl, p, path)
    case Con{Digest.Top{Outline.IImport{}, _name, _line, _cs, _calls}, +rest}:
      pr.gaps(rest, cl, p, path)
    case Con{Digest.Top{Outline.ICtor{}, _name, _line, _cs, _calls}, +rest}:
      pr.gaps(rest, cl, p, path)
    case Con{Digest.Top{Outline.ILocal{}, _name, _line, _cs, _calls}, +rest}:
      pr.gaps(rest, cl, p, path)

# the rule by the index of what the laws reach is the rule by the list
law pr.coverage:
  for ds: List<&2, Digest.Digest>
  for +cl: List<&2, String>
  {Law.check.ix(ds, Bind.index(cl)) == Law.check.go(ds, cl) : List<&2, F.Finding>}

def pr.coverage(ds, cl):
  match ds:
    case Nil{}:
      {==}
    case Con{Digest.Digest{+path, +norm, _dir, _is_laws, _is_law_file, exempt, +tops, _says, _deps, _laws, _links},
      +rest}:
      +mx = Law.check.ix(rest, Bind.index(cl))
      +mg = Law.check.go(rest, cl)
      +gx = Law.gaps.ix(tops, Bind.index(cl), norm, path)
      +gg = Law.gaps(tops, cl, norm, path)
      pr.stop(exempt, mx, mg, List.append(&2, F.Finding, gx, mx), List.append(&2, F.Finding, gg, mg),
        pr.coverage(rest, cl),
        Equal.trans(List<&2, F.Finding>, List.append(&2, F.Finding, gx, mx), List.append(&2, F.Finding, gg, mx),
          List.append(&2, F.Finding, gg, mg),
          Equal.cong(List<&2, F.Finding>, List<&2, F.Finding>, g => List.append(&2, F.Finding, g, mx), gx, gg,
            pr.gaps(tops, cl, norm, path)),
          Equal.cong(List<&2, F.Finding>, List<&2, F.Finding>, m => List.append(&2, F.Finding, gg, m), mx, mg,
            pr.coverage(rest, cl))))
