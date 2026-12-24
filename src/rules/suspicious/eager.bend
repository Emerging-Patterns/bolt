# rule eager: a branch of a `Bool.pick` calls a recursive def of the same
# file. Bool.pick is an ordinary def, so both branch arguments are evaluated
# before the call: the work in a branch runs whatever the condition says, and
# the condition never saves it. `pick` catches the self-call and `strict` the
# one under Bool.and/or; a call to a neighbour is the same bug and neither
# sees it (a game's overlap test moved out of a pick branch took a scene from
# 31 to 55 fps; one `gaps(..)` in a branch here ran on every file the linter
# read, 88 s of a 100 s run). Branch with `match` on the condition, in a
# helper that takes it as a parameter; a call bound above the pick is out of
# this rule's sight and still runs every time. For a search that recurses, carry
# the test as a Bool into the next call (`go(rest, k, test(h))`) and match on
# it first: the step stays a tail call and compiles to a loop, where a thunk
# around the recursive call (`Lazy.or_else(hit, _u => go(rest))`) allocates a
# closure and leaves the loop on every step (`thunk`, U015). The early exits
# of src/lazy/lazy.bend (`Lazy.stop`, `Lazy.or_else`: the last argument is a
# `Unit -> T` thunk, applied only on the branch that needs it) stay right for
# work that does not recurse. Two things keep it off idiomatic code: only a
# call to a def of this file counts, and only to one that loops (it calls
# itself, or reaches something that does), since a Base call and a one-line
# accessor are everywhere and cost nothing; only the branch arguments count,
# not the type and the condition, which run whatever is written; and what
# sits after a `=>` is a lambda's body, which the call does not run. The body
# ends at the next comma of its group, so an argument after it counts again.
import Base
import ../../src.bend as Src
import ../../finding.bend as F
import ../../syntax/lex.bend as Lex
import ../../syntax/tree.bend as Tree
import ../../lazy/lazy.bend as Lazy
import ../calls.bend as Calls
import ../../syntax/bind.bend as Bind

# every name a node calls, `f(..)`, at any depth
def called(n: Tree.Node) -> List<&2, String>:
  match n:
    case Tree.NCons{Tree.Leaf{Lex.Tok{k, +t, l, c}}, Tree.NCons{Tree.Group{Lex.Tok{_, +o, _, _}, +kids, _}, rest}}:
      +more = List.concat(&2, String, [called(kids), called(rest)])
      Bool.pick(List<&2, String>, String.eq(o, "("), t <> more, more)
    case Tree.NCons{Tree.Group{open, +kids, close}, rest}:
      List.concat(&2, String, [called(kids), called(rest)])
    case Tree.NCons{Tree.Stmt{kind, +kids, body}, rest}:
      List.concat(&2, String, [called(kids), called(body), called(rest)])
    case Tree.NCons{h, rest}:
      called(rest)
    case other:
      Nil{}

# does the list hold a name the set has?
def loops.any(cs: List<&2, String>, +set: List<&2, String>) -> Bool:
  match cs:
    case Nil{}:
      False{}
    case Con{c, t}:
      Lazy.or_else(List.contains(~String, ~String.eq, set, c), _u => loops.any(t, set))

def loops.go(ds: List<&2, Calls.Def>, +acc: List<&2, String>) -> List<&2, String>:
  match ds:
    case Nil{}:
      acc
    case Con{Calls.Def{+name, sig, body}, rest}:
      +cs = called(body)
      +deep = Bool.or(List.contains(~String, ~String.eq, cs, name), loops.any(cs, acc))
      loops.go(rest, Bool.pick(List<&2, String>, deep, name <> acc, acc))

# does the list hold a name the index has? loops.any, asked of the index of a
# set where loops.any asks the set
def any_in(cs: List<&2, String>, +ix: Bind.Index) -> Bool:
  match cs:
    case Nil{}:
      False{}
    case Con{+c, t}:
      Lazy.or_else(Bind.indexed(ix, c), _u => any_in(t, ix))

# loops.go, carrying the binder's index of the names gathered so far beside
# them (ax is Bind.index of acc, a name put in as it joins). loops.go asks the
# list for every call of every def, the calls times the looping defs: 6 s on
# a generated file of 21,344 defs, 0.1 s through the index. The two gather the
# same names (proofs/lemmas/LoopSetIndex.bend)
def loops.fast(ds: List<&2, Calls.Def>, +acc: List<&2, String>, +ax: Bind.Index) -> List<&2, String>:
  match ds:
    case Nil{}:
      acc
    case Con{Calls.Def{+name, sig, body}, rest}:
      +cs = called(body)
      +deep = Bool.or(List.contains(~String, ~String.eq, cs, name), any_in(cs, ax))
      loops.fast(rest, Bool.pick(List<&2, String>, deep, name <> acc, acc),
        Bool.pick(Bind.Index, deep, Bind.index.put(Bind.index.depth(), Bind.key(name), ax, name), ax))

# the defs of the file that loop: one that calls itself, or that reaches one
# that does (a def is defined above its use and there is no mutual recursion,
# so one pass down the file settles it)
def loops(ds: List<&2, Calls.Def>) -> List<&2, String>:
  loops.fast(ds, [], Bind.XNone{})

# the hot a leaf leaves behind: a `=>` clears it for the lambda's body; a
# comma of a pick's own group moves to its next argument, hot from the third
# on (0 the type, 1 the condition, 2 and 3 the branches), and a comma of any
# other group returns it to keep; any other leaf leaves it as it was
def work.hot(k: Lex.TokKind, +hot: Bool, +seg: U32, +keep: Bool) -> Bool:
  match k:
    case Lex.TLam{}:
      False{}
    case Lex.TComma{}:
      +in_pick = U32.is_lt(seg, 9)
      +next = Bool.pick(U32, in_pick, (seg + 1 : U32), seg)
      Bool.pick(Bool, in_pick, U32.is_ge(next, 2), keep)
    case other:
      hot

# the argument a leaf leaves behind: a comma of a pick's own group moves on
def work.seg(k: Lex.TokKind, +seg: U32) -> U32:
  match k:
    case Lex.TComma{}:
      Bool.pick(U32, U32.is_lt(seg, 9), (seg + 1 : U32), seg)
    case other:
      seg

# can the leaf name a call (it is neither a `=>` nor a comma)?
def work.name(k: Lex.TokKind) -> Bool:
  match k:
    case Lex.TLam{}:
      False{}
    case Lex.TComma{}:
      False{}
    case other:
      True{}

# the work under a def's body: hot says the node sits in a branch argument of
# a `Bool.pick` (so it runs whatever the condition), seg counts the arguments
# of the pick whose group this chain is (0 the type, 1 the condition, 2 and 3
# the branches; 9 for a chain that is not a pick's), and keep is what hot
# returns to at the next comma of a chain that is not a pick's, so a `=>`
# clears hot for the lambda's own body and not for the arguments after it. A
# leaf moves the state by its kind (work.hot, work.seg); a `=>` or a comma
# before a group names no call, so that group is walked as any other. The
# looping defs are looked through only at a hot call: few calls are
def work(
  n: Tree.Node,
  +ns: List<&2, String>,
  +self: String,
  +path: String,
  +hot: Bool,
  +seg: U32,
  +keep: Bool
) -> List<&2, F.Finding>:
  match n:
    case Tree.NCons{Tree.Leaf{Lex.Tok{+k, +t, +l, +c}}, Tree.NCons{Tree.Group{Lex.Tok{_, +o, _, _}, +kids, _}, rest}}:
      +now = work.hot(k, hot, seg, keep)
      +call = Bool.and(work.name(k), String.eq(o, "("))
      +is_pick = Bool.and(call, String.eq(t, "Bool.pick"))
      +report = Lazy.and_then(Bool.and(now, call),
        _u => Bool.and(Bool.not(String.eq(t, self)), List.contains(~String, ~String.eq, ns, t)))
      +inner = Bool.and(now, Bool.not(is_pick))
      +more = List.concat(&2, F.Finding,
        [work(kids, ns, self, path, inner, Bool.pick(U32, is_pick, 0, 9), inner),
          work(rest, ns, self, path, now, work.seg(k, seg), keep)])
      Bool.pick(List<&2, F.Finding>, report,
        F.Finding{path, l, c, U32.from_nat(String.length(t)), "eager",
          t ++ " is called in a branch of Bool.pick, which evaluates both branches, so it runs whatever the condition; branch with `match` on the condition, in a helper that takes it as a parameter."}
          <> more,
        more)
    case Tree.NCons{Tree.Leaf{Lex.Tok{+k, t, l, c}}, rest}:
      work(rest, ns, self, path, work.hot(k, hot, seg, keep), work.seg(k, seg), keep)
    case Tree.NCons{Tree.Group{open, +kids, close}, rest}:
      List.concat(&2, F.Finding, [work(kids, ns, self, path, hot, 9, hot), work(rest, ns, self, path, hot, seg, keep)])
    case Tree.NCons{Tree.Stmt{kind, +kids, body}, rest}:
      List.concat(&2, F.Finding, [work(kids, ns, self, path, False{}, 9, False{}),
        work(body, ns, self, path, False{}, 9, False{}),
        work(rest, ns, self, path, hot, seg, keep)])
    case Tree.NCons{h, rest}:
      work(rest, ns, self, path, hot, seg, keep)
    case other:
      Nil{}

def check.go(
  ds: List<&2, Calls.Def>,
  +ns: List<&2, String>,
  +path: String,
  acc: List<&2, List<&2, F.Finding>>
) -> List<&2, F.Finding>:
  match ds:
    case Nil{}:
      List.concat(&2, F.Finding, List.reverse(&2, List<&2, F.Finding>, acc))
    case Con{Calls.Def{+name, +sig, body}, rest}:
      check.go(rest, ns, path,
        Lazy.stop(List<&2, F.Finding>, Calls.exempt(path, sig), [],
          _u => work(body, ns, name, path, False{}, 9, False{})) <> acc)

# the rule
def check(s: Src.Src) -> List<&2, F.Finding>:
  Src.Src{path, text, toks, tree, bound, items} = s
  +ds = Calls.defs(tree)
  check.go(ds, loops(ds), path, [])
