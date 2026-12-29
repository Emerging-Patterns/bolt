# a run parsed a batch at a time keeps and grades what one parsed whole does
import Base
import ../../src/finding.bend as F
import ../../src/src.bend as Src
import ../../src/role.bend as Role
import ../../src/noqa.bend as Noqa
import ../../src/rules.bend as Rules
import ../../src/lazy/lazy.bend as Lazy
import ../../src/rules/digest.bend as Digest
import ../../src/lint/world.bend as W
import ../../src/lint/plan.bend as Plan
import ../../src/paths.bend as Paths
import ../../src/rules/imports.bend as Imports
import ../../src/syntax/lex.bend as Lex
import ../../src/syntax/outline.bend as Outline
import ../../laws/LargeRunParsesInBatches.bend as Laws
import ./TextScanIsLexed.bend as M1
import ./ConfigWorld.bend as M2

# a source put on the batches is that source, then theirs
law lb.put:
  for +g: Plan.Got
  for bs: List<&2, List<&2, Plan.Got>>
  {List.concat(&2, Plan.Got, Plan.batches.put(g, bs)) == g <> List.concat(&2, Plan.Got, bs) : List<&2, Plan.Got>}

def lb.put(_g, bs):
  match bs:
    case Nil{}:
      {==}
    case Con{b, rest}:
      {==}

# so is one cut from the batch before it, full or not
law lb.cut:
  for full: Bool
  for +g: Plan.Got
  for +more: List<&2, List<&2, Plan.Got>>
  {List.concat(&2, Plan.Got, Plan.batches.cut(full, g, more)) == g <> List.concat(&2, Plan.Got, more)
    : List<&2, Plan.Got>}

def lb.cut(full, g, more):
  match full:
    case True{}:
      lb.put(g, more)
    case False{}:
      lb.put(g, more)

def Laws.batches_keep_sources(gs, used, max):
  match gs:
    case Nil{}:
      {==}
    case Con{+g, +tl}:
      +full = Bool.and(U32.is_gt(U32.add(used, Plan.got.size(g)), max), U32.is_gt(used, 0))
      +next = Bool.pick(U32, full, Plan.got.size(g), U32.add(used, Plan.got.size(g)))
      Equal.trans(List<&2, Plan.Got>,
        List.concat(&2, Plan.Got, Plan.batches.cut(full, g, Plan.batches(tl, next, max))),
        g <> List.concat(&2, Plan.Got, Plan.batches(tl, next, max)),
        g <> tl,
        lb.cut(full, g, Plan.batches(tl, next, max)),
        Equal.cong(List<&2, Plan.Got>, List<&2, Plan.Got>, r => g <> r,
          List.concat(&2, Plan.Got, Plan.batches(tl, next, max)), tl, Laws.batches_keep_sources(tl, next, max)))

def Laws.batch_holds_the_budget(_p, _q):
  {==}

def Laws.batch_closes_past_the_budget(_p, _q):
  {==}

def Laws.batch_of_one_large_source(_p, _q):
  {==}

def Laws.batch_unread_takes_no_room(_p, _q, _r):
  {==}

def Laws.size_counts_texts(_ps, _cwd, _p, _q, _d, _ns):
  {==}

def Laws.budget_is_sixteen_million(_world):
  {==}

# parsing the sources of two lists is parsing each list
law lk.srcs.app:
  for xs: List<&2, Plan.Got>
  for +ys: List<&2, Plan.Got>
  {Plan.srcs_of(List.append(&2, Plan.Got, xs, ys))
    == List.append(&2, Src.Src, Plan.srcs_of(xs), Plan.srcs_of(ys)) : List<&2, Src.Src>}

def lk.srcs.app(xs, ys):
  match xs:
    case Nil{}:
      {==}
    case Con{Plan.Got{_path, None{}}, +tl}:
      lk.srcs.app(tl, ys)
    case Con{Plan.Got{+path, Some{+text}}, +tl}:
      Equal.cong(List<&2, Src.Src>, List<&2, Src.Src>, r => Src.of(path, text) <> r,
        Plan.srcs_of(List.append(&2, Plan.Got, tl, ys)),
        List.append(&2, Src.Src, Plan.srcs_of(tl), Plan.srcs_of(ys)), lk.srcs.app(tl, ys))

# what is kept of the sources of two lists is what is kept of each list
law lk.keeps.app:
  for +cs: List<&2, Plan.Conf>
  for +world: W.World
  for +rs: Plan.Roles
  for xs: List<&2, Src.Src>
  for +ys: List<&2, Src.Src>
  {Plan.keeps.srcs(cs, world, rs, List.append(&2, Src.Src, xs, ys))
    == List.append(&2, Plan.Kept, Plan.keeps.srcs(cs, world, rs, xs), Plan.keeps.srcs(cs, world, rs, ys))
    : List<&2, Plan.Kept>}

def lk.keeps.app(cs, world, rs, xs, ys):
  match xs:
    case Nil{}:
      {==}
    case Con{+s, +tl}:
      Equal.cong(List<&2, Plan.Kept>, List<&2, Plan.Kept>, r => Plan.kept.of(cs, world, rs, s) <> r,
        Plan.keeps.srcs(cs, world, rs, List.append(&2, Src.Src, tl, ys)),
        List.append(&2, Plan.Kept, Plan.keeps.srcs(cs, world, rs, tl), Plan.keeps.srcs(cs, world, rs, ys)),
        lk.keeps.app(cs, world, rs, tl, ys))

# the first files of a list, then the rest, are the list, wherever it is cut
law fk.cut.gots:
  for gs: List<&2, Plan.Got>
  for n: Nat
  {List.append(&2, Plan.Got, List.take(&2, Plan.Got, gs, n), List.drop(&2, Plan.Got, gs, n)) == gs
    : List<&2, Plan.Got>}

def fk.cut.gots(gs, n):
  match gs n:
    case Nil{} _m:
      {==}
    case Con{h, t} 0n:
      {==}
    case Con{+h, +t} 1n+ +p:
      Equal.cong(List<&2, Plan.Got>, List<&2, Plan.Got>, r => h <> r,
        List.append(&2, Plan.Got, List.take(&2, Plan.Got, t, p), List.drop(&2, Plan.Got, t, p)), t, fk.cut.gots(t, p))

# the same of parsed files
law fk.cut.srcs:
  for ss: List<&2, Src.Src>
  for n: Nat
  {List.append(&2, Src.Src, List.take(&2, Src.Src, ss, n), List.drop(&2, Src.Src, ss, n)) == ss : List<&2, Src.Src>}

def fk.cut.srcs(ss, n):
  match ss n:
    case Nil{} _m:
      {==}
    case Con{h, t} 0n:
      {==}
    case Con{+h, +t} 1n+ +p:
      Equal.cong(List<&2, Src.Src>, List<&2, Src.Src>, r => h <> r,
        List.append(&2, Src.Src, List.take(&2, Src.Src, t, p), List.drop(&2, Src.Src, t, p)), t, fk.cut.srcs(t, p))

# files parsed in halves are the files parsed in one go, whatever sizes the
# halves are cut by
law fk.srcs:
  for c: Nat
  for +ws: List<&2, U32>
  for +gs: List<&2, Plan.Got>
  {Plan.srcs.fork(c, ws, gs) == Plan.srcs_of(gs) : List<&2, Src.Src>}

def fk.srcs(c, ws, gs):
  match c:
    case 0n:
      {==}
    case 1n+ +p:
      +n = Plan.share.half(ws)
      +wx = List.take(&2, U32, ws, n)
      +wy = List.drop(&2, U32, ws, n)
      +x = List.take(&2, Plan.Got, gs, n)
      +y = List.drop(&2, Plan.Got, gs, n)
      %Equal.sym(List<&2, Src.Src>, Plan.srcs.fork(p, wx, x), Plan.srcs_of(x), fk.srcs(p, wx, x))
        : {List.append(&2, Src.Src, _, Plan.srcs.fork(p, wy, y)) == Plan.srcs_of(gs) : List<&2, Src.Src>}
      %Equal.sym(List<&2, Src.Src>, Plan.srcs.fork(p, wy, y), Plan.srcs_of(y), fk.srcs(p, wy, y))
        : {List.append(&2, Src.Src, Plan.srcs_of(x), _) == Plan.srcs_of(gs) : List<&2, Src.Src>}
      Equal.trans(List<&2, Src.Src>, List.append(&2, Src.Src, Plan.srcs_of(x), Plan.srcs_of(y)),
        Plan.srcs_of(List.append(&2, Plan.Got, x, y)), Plan.srcs_of(gs),
        Equal.sym(List<&2, Src.Src>, Plan.srcs_of(List.append(&2, Plan.Got, x, y)),
          List.append(&2, Src.Src, Plan.srcs_of(x), Plan.srcs_of(y)), lk.srcs.app(x, y)),
        Equal.cong(List<&2, Plan.Got>, List<&2, Src.Src>, z => Plan.srcs_of(z), List.append(&2, Plan.Got, x, y), gs,
          fk.cut.gots(gs, n)))

# files read down in halves keep what the files read down in one go keep,
# whatever sizes the halves are cut by
law fk.keeps:
  for c: Nat
  for +ws: List<&2, U32>
  for +cs: List<&2, Plan.Conf>
  for +world: W.World
  for +rs: Plan.Roles
  for +ss: List<&2, Src.Src>
  {Plan.keeps.fork(c, ws, cs, world, rs, ss) == Plan.keeps.srcs(cs, world, rs, ss) : List<&2, Plan.Kept>}

def fk.keeps(c, ws, cs, world, rs, ss):
  match c:
    case 0n:
      {==}
    case 1n+ +p:
      +n = Plan.share.half(ws)
      +wx = List.take(&2, U32, ws, n)
      +wy = List.drop(&2, U32, ws, n)
      +x = List.take(&2, Src.Src, ss, n)
      +y = List.drop(&2, Src.Src, ss, n)
      +kx = Plan.keeps.srcs(cs, world, rs, x)
      +ky = Plan.keeps.srcs(cs, world, rs, y)
      %Equal.sym(List<&2, Plan.Kept>, Plan.keeps.fork(p, wx, cs, world, rs, x), kx, fk.keeps(p, wx, cs, world, rs, x))
        : {List.append(&2, Plan.Kept, _, Plan.keeps.fork(p, wy, cs, world, rs, y)) == Plan.keeps.srcs(cs, world, rs, ss)
          : List<&2, Plan.Kept>}
      %Equal.sym(List<&2, Plan.Kept>, Plan.keeps.fork(p, wy, cs, world, rs, y), ky, fk.keeps(p, wy, cs, world, rs, y))
        : {List.append(&2, Plan.Kept, kx, _) == Plan.keeps.srcs(cs, world, rs, ss) : List<&2, Plan.Kept>}
      Equal.trans(List<&2, Plan.Kept>, List.append(&2, Plan.Kept, kx, ky),
        Plan.keeps.srcs(cs, world, rs, List.append(&2, Src.Src, x, y)), Plan.keeps.srcs(cs, world, rs, ss),
        Equal.sym(List<&2, Plan.Kept>, Plan.keeps.srcs(cs, world, rs, List.append(&2, Src.Src, x, y)),
          List.append(&2, Plan.Kept, kx, ky), lk.keeps.app(cs, world, rs, x, y)),
        Equal.cong(List<&2, Src.Src>, List<&2, Plan.Kept>, z => Plan.keeps.srcs(cs, world, rs, z),
          List.append(&2, Src.Src, x, y), ss, fk.cut.srcs(ss, n)))

# files parsed in halves and read down in halves, both at once
law fk.both:
  for +ws: List<&2, U32>
  for +cs: List<&2, Plan.Conf>
  for +world: W.World
  for +rs: Plan.Roles
  for +gs: List<&2, Plan.Got>
  {Plan.keeps.fork(Plan.forks(), ws, cs, world, rs, Plan.srcs.fork(Plan.forks(), ws, gs))
    == Plan.keeps.srcs(cs, world, rs, Plan.srcs_of(gs)) : List<&2, Plan.Kept>}

def fk.both(ws, cs, world, rs, gs):
  +s = Plan.srcs.fork(Plan.forks(), ws, gs)
  Equal.trans(List<&2, Plan.Kept>, Plan.keeps.fork(Plan.forks(), ws, cs, world, rs, s),
    Plan.keeps.srcs(cs, world, rs, s), Plan.keeps.srcs(cs, world, rs, Plan.srcs_of(gs)),
    fk.keeps(Plan.forks(), ws, cs, world, rs, s),
    Equal.cong(List<&2, Src.Src>, List<&2, Plan.Kept>, z => Plan.keeps.srcs(cs, world, rs, z), s, Plan.srcs_of(gs),
      fk.srcs(Plan.forks(), ws, gs)))

# batch by batch, what is kept is what is kept of every source parsed at once
law lk.batches:
  for +cs: List<&2, Plan.Conf>
  for +world: W.World
  for +rs: Plan.Roles
  for bs: List<&2, List<&2, Plan.Got>>
  {Plan.keeps.batches(cs, world, rs, bs)
    == Plan.keeps.srcs(cs, world, rs, Plan.srcs_of(List.concat(&2, Plan.Got, bs))) : List<&2, Plan.Kept>}

def lk.batches(cs, world, rs, bs):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +tl}:
      +kb = Plan.keeps.srcs(cs, world, rs, Plan.srcs_of(b))
      +ws = Plan.gots.sizes(b)
      +rest = List.concat(&2, Plan.Got, tl)
      %Equal.sym(List<&2, Plan.Kept>,
          Plan.keeps.fork(Plan.forks(), ws, cs, world, rs, Plan.srcs.fork(Plan.forks(), ws, b)), kb,
          fk.both(ws, cs, world, rs, b))
        : {List.append(&2, Plan.Kept, _, Plan.keeps.batches(cs, world, rs, tl))
          == Plan.keeps.srcs(cs, world, rs, Plan.srcs_of(List.append(&2, Plan.Got, b, rest))) : List<&2, Plan.Kept>}
      Equal.trans(List<&2, Plan.Kept>,
        List.append(&2, Plan.Kept, kb, Plan.keeps.batches(cs, world, rs, tl)),
        List.append(&2, Plan.Kept, kb, Plan.keeps.srcs(cs, world, rs, Plan.srcs_of(rest))),
        Plan.keeps.srcs(cs, world, rs, Plan.srcs_of(List.append(&2, Plan.Got, b, rest))),
        Equal.cong(List<&2, Plan.Kept>, List<&2, Plan.Kept>, r => List.append(&2, Plan.Kept, kb, r),
          Plan.keeps.batches(cs, world, rs, tl), Plan.keeps.srcs(cs, world, rs, Plan.srcs_of(rest)),
          lk.batches(cs, world, rs, tl)),
        Equal.trans(List<&2, Plan.Kept>,
          List.append(&2, Plan.Kept, kb, Plan.keeps.srcs(cs, world, rs, Plan.srcs_of(rest))),
          Plan.keeps.srcs(cs, world, rs, List.append(&2, Src.Src, Plan.srcs_of(b), Plan.srcs_of(rest))),
          Plan.keeps.srcs(cs, world, rs, Plan.srcs_of(List.append(&2, Plan.Got, b, rest))),
          Equal.sym(List<&2, Plan.Kept>,
            Plan.keeps.srcs(cs, world, rs, List.append(&2, Src.Src, Plan.srcs_of(b), Plan.srcs_of(rest))),
            List.append(&2, Plan.Kept, kb, Plan.keeps.srcs(cs, world, rs, Plan.srcs_of(rest))),
            lk.keeps.app(cs, world, rs, Plan.srcs_of(b), Plan.srcs_of(rest))),
          Equal.cong(List<&2, Src.Src>, List<&2, Plan.Kept>, z => Plan.keeps.srcs(cs, world, rs, z),
            List.append(&2, Src.Src, Plan.srcs_of(b), Plan.srcs_of(rest)),
            Plan.srcs_of(List.append(&2, Plan.Got, b, rest)),
            Equal.sym(List<&2, Src.Src>, Plan.srcs_of(List.append(&2, Plan.Got, b, rest)),
              List.append(&2, Src.Src, Plan.srcs_of(b), Plan.srcs_of(rest)), lk.srcs.app(b, rest)))))

# so the batches of the sources keep what parsing every source first keeps
law lk.all:
  for +cs: List<&2, Plan.Conf>
  for +world: W.World
  for +rs: Plan.Roles
  for +gs: List<&2, Plan.Got>
  for +used: U32
  for +max: U32
  {Plan.keeps.batches(cs, world, rs, Plan.batches(gs, used, max))
    == Plan.keeps.srcs(cs, world, rs, Plan.srcs_of(gs)) : List<&2, Plan.Kept>}

def lk.all(cs, world, rs, gs, used, max):
  e = Laws.batches_keep_sources(gs, used, max)
  %e : {Plan.keeps.batches(cs, world, rs, Plan.batches(gs, used, max))
    == Plan.keeps.srcs(cs, world, rs, Plan.srcs_of(_)) : List<&2, Plan.Kept>}
  lk.batches(cs, world, rs, Plan.batches(gs, used, max))

# the marks kept are each source's, as Noqa.of_srcs reads them
law lk.marks:
  for +cs: List<&2, Plan.Conf>
  for +world: W.World
  for +rs: Plan.Roles
  for ss: List<&2, Src.Src>
  {Plan.keeps.marks(Plan.keeps.srcs(cs, world, rs, ss)) == Noqa.of_srcs(ss) : List<&2, Noqa.Marks>}

def lk.marks(cs, world, rs, ss):
  match rs:
    case Plan.Roles{+run, +own}:
      match ss:
        case Nil{}:
          {==}
        case Con{Src.Src{+path, +text, +toks, +tree, +bound, +items}, +tl}:
          Equal.cong(List<&2, Noqa.Marks>, List<&2, Noqa.Marks>, r => Noqa.file(path, toks) <> r,
            Plan.keeps.marks(Plan.keeps.srcs(cs, world, Plan.Roles{run, own}, tl)), Noqa.of_srcs(tl),
            lk.marks(cs, world, Plan.Roles{run, own}, tl))

# the findings kept are the per-file rules' on each source, told its role
# among the run's marks
law lk.found:
  for +cs: List<&2, Plan.Conf>
  for +world: W.World
  for +run: List<&2, Role.Mark>
  for +own: List<&2, Role.Mark>
  for ss: List<&2, Src.Src>
  {Plan.keeps.found(Plan.keeps.srcs(cs, world, Plan.Roles{run, own}, ss))
    == Plan.per_file.live(cs, world, run, ss) : List<&2, F.Finding>}

def lk.found(cs, world, run, own, ss):
  match ss:
    case Nil{}:
      {==}
    case Con{Src.Src{+path, +text, +toks, +tree, +bound, +items}, +tl}:
      Equal.cong(List<&2, F.Finding>, List<&2, F.Finding>,
        r => List.concat(&2, F.Finding, [Rules.on.role.live(Plan.config.at(cs, world, path), Role.of(run, path),
          Src.Src{path, text, toks, tree, bound, items}), r]),
        Plan.keeps.found(Plan.keeps.srcs(cs, world, Plan.Roles{run, own}, tl)),
        Plan.per_file.live(cs, world, run, tl), lk.found(cs, world, run, own, tl))

# the digests kept are each source's, told its role among the sources' own
# marks
law lk.digests:
  for +cs: List<&2, Plan.Conf>
  for +world: W.World
  for +run: List<&2, Role.Mark>
  for +own: List<&2, Role.Mark>
  for ss: List<&2, Src.Src>
  {Plan.keeps.digests(Plan.keeps.srcs(cs, world, Plan.Roles{run, own}, ss)) == Digest.all.role(own, ss)
    : List<&2, Digest.Digest>}

def lk.digests(cs, world, run, own, ss):
  match ss:
    case Nil{}:
      {==}
    case Con{Src.Src{+path, +text, +toks, +tree, +bound, +items}, +tl}:
      Equal.cong(List<&2, Digest.Digest>, List<&2, Digest.Digest>,
        r => Digest.of.marked(own, Src.Src{path, text, toks, tree, bound, items}) <> r,
        Plan.keeps.digests(Plan.keeps.srcs(cs, world, Plan.Roles{run, own}, tl)), Digest.all.role(own, tl),
        lk.digests(cs, world, run, own, tl))

# a source's fact read from its text is the fact read off its parse
law lk.facts:
  for gs: List<&2, Plan.Got>
  {Role.facts(Plan.srcs_of(gs)) == Plan.facts.texts(gs) : List<&2, Role.Fact>}

def lk.facts(gs):
  match gs:
    case Nil{}:
      {==}
    case Con{Plan.Got{_path, None{}}, +tl}:
      lk.facts(tl)
    case Con{Plan.Got{+path, Some{+text}}, +tl}:
      +n = Imports.norm(path)
      %Equal.sym(List<&2, Outline.Item>, Outline.of_text(text), Outline.of_tokens(text, Lex.tokens(text)),
          M1.sc.items(text)) :
        {Role.facts(Plan.srcs_of(Plan.Got{path, Some{text}} <> tl))
          == Role.Fact{n, Imports.targets(_, n), Role.of_path(path), String.eq(Paths.base(path), "main.bend"),
            Role.states(_)} <> Plan.facts.texts(tl) : List<&2, Role.Fact>}
      Equal.cong(List<&2, Role.Fact>, List<&2, Role.Fact>, r => Role.fact(Src.of(path, text)) <> r,
        Role.facts(Plan.srcs_of(tl)), Plan.facts.texts(tl), lk.facts(tl))

# the marks picked, given the sources' own, are the marks a run reads
law lk.pick:
  for paths: List<&2, String>
  for +world: W.World
  for +s: List<&2, Src.Src>
  {Plan.marks.pick(paths, world, Role.marks(s)) == Plan.marks.run(paths, world, s) : List<&2, Role.Mark>}

def lk.pick(paths, _world, _s):
  match paths:
    case Nil{}:
      {==}
    case Con{_p, _rest}:
      {==}

# what a run keeps of its sources, graded, is what final.live grades
law lk.graded:
  for +world: W.World
  {Plan.final.of(world, Plan.confs(world), Plan.outside(world, Plan.gots.ix(Plan.inputs(world), W.ix.world(world))),
      Plan.keeps.run(Plan.keeps.srcs(Plan.confs(world), world,
        Plan.Roles{
          Plan.marks.run(W.paths.of(world), world, Plan.srcs_of(Plan.gots.ix(Plan.inputs(world), W.ix.world(world)))),
          Role.marks(Plan.srcs_of(Plan.gots.ix(Plan.inputs(world), W.ix.world(world))))},
        Plan.srcs_of(Plan.gots.ix(Plan.inputs(world), W.ix.world(world))))))
    == Plan.final.live(world) : List<&2, F.Graded>}

def lk.graded(world):
  +gs = Plan.gots.ix(Plan.inputs(world), W.ix.world(world))
  +s = Plan.srcs_of(gs)
  +cs = Plan.confs(world)
  +o = Plan.outside(world, gs)
  +ps = W.paths.of(world)
  +own = Role.marks(s)
  +run = Plan.marks.run(ps, world, s)
  +ks = Plan.keeps.srcs(cs, world, Plan.Roles{run, own}, s)
  %Equal.sym(List<&2, Noqa.Marks>, Plan.keeps.marks(ks), Noqa.of_srcs(s),
      lk.marks(cs, world, Plan.Roles{run, own}, s))
    : {Plan.final.of(world, cs, o, Plan.Run{_, Plan.keeps.found(ks), Plan.keeps.digests(ks)})
      == Plan.final.live(world) : List<&2, F.Graded>}
  %Equal.sym(List<&2, F.Finding>, Plan.keeps.found(ks), Plan.per_file.live(cs, world, run, s),
      lk.found(cs, world, run, own, s))
    : {Plan.final.of(world, cs, o, Plan.Run{Noqa.of_srcs(s), _, Plan.keeps.digests(ks)})
      == Plan.final.live(world) : List<&2, F.Graded>}
  %Equal.sym(List<&2, Digest.Digest>, Plan.keeps.digests(ks), Digest.all.role(own, s),
      lk.digests(cs, world, run, own, s))
    : {Plan.final.of(world, cs, o, Plan.Run{Noqa.of_srcs(s), Plan.per_file.live(cs, world, run, s), _})
      == Plan.final.live(world) : List<&2, F.Graded>}
  {==}

# and so it is when the rules and the grading are given the configs alone
law lk.cut:
  for +world: W.World
  {Plan.final.of(W.configs(world), Plan.confs(world),
      Plan.outside(world, Plan.gots.ix(Plan.inputs(world), W.ix.world(world))),
      Plan.keeps.run(Plan.keeps.srcs(Plan.confs(world), W.configs(world),
        Plan.Roles{
          Plan.marks.run(W.paths.of(world), world, Plan.srcs_of(Plan.gots.ix(Plan.inputs(world), W.ix.world(world)))),
          Role.marks(Plan.srcs_of(Plan.gots.ix(Plan.inputs(world), W.ix.world(world))))},
        Plan.srcs_of(Plan.gots.ix(Plan.inputs(world), W.ix.world(world))))))
    == Plan.final.live(world) : List<&2, F.Graded>}

def lk.cut(world):
  +gs = Plan.gots.ix(Plan.inputs(world), W.ix.world(world))
  +s = Plan.srcs_of(gs)
  +cs = Plan.confs(world)
  +o = Plan.outside(world, gs)
  +rs = {Plan.Roles{Plan.marks.run(W.paths.of(world), world, s), Role.marks(s)} : Plan.Roles}
  +cut = W.configs(world)
  +ks = Plan.keeps.srcs(cs, world, rs, s)
  %Equal.sym(List<&2, Plan.Kept>, Plan.keeps.srcs(cs, cut, rs, s), ks, M2.cw.kept(cs, world, rs, s))
    : {Plan.final.of(cut, cs, o, Plan.keeps.run(_)) == Plan.final.live(world) : List<&2, F.Graded>}
  %Equal.sym(List<&2, F.Graded>, Plan.final.of(cut, cs, o, Plan.keeps.run(ks)),
      Plan.final.of(world, cs, o, Plan.keeps.run(ks)), M2.cw.of(world, cs, o, Plan.keeps.run(ks)))
    : {_ == Plan.final.live(world) : List<&2, F.Graded>}
  lk.graded(world)

def Laws.final_lean(world):
  +gs = Plan.gots.ix(Plan.inputs(world), W.ix.world(world))
  +s = Plan.srcs_of(gs)
  +cs = Plan.confs(world)
  +ps = W.paths.of(world)
  +own = Role.marks(s)
  +run = Plan.marks.run(ps, world, s)
  +rs = {Plan.Roles{run, own} : Plan.Roles}
  +o = Plan.outside(world, gs)
  +cut = W.configs(world)
  +bs = Plan.batches(gs, 0, Plan.budget())
  %lk.facts(gs) : {Plan.final.of(cut, cs, o, Plan.keeps.run(Plan.keeps.batches(cs, cut,
      Plan.Roles{Plan.marks.pick(ps, world, Role.marks.facts(_)), Role.marks.facts(_)}, bs)))
    == Plan.final.live(world) : List<&2, F.Graded>}
  %Equal.sym(List<&2, Role.Mark>, Plan.marks.pick(ps, world, own), run, lk.pick(ps, world, s))
    : {Plan.final.of(cut, cs, o, Plan.keeps.run(Plan.keeps.batches(cs, cut, Plan.Roles{_, own}, bs)))
      == Plan.final.live(world) : List<&2, F.Graded>}
  %Equal.sym(List<&2, Plan.Kept>, Plan.keeps.batches(cs, cut, rs, bs), Plan.keeps.srcs(cs, cut, rs, s),
      lk.all(cs, cut, rs, gs, 0, Plan.budget()))
    : {Plan.final.of(cut, cs, o, Plan.keeps.run(_)) == Plan.final.live(world) : List<&2, F.Graded>}
  lk.cut(world)

# so do the sources worked through side by side
law lk.par:
  for +world: W.World
  {Plan.final.par(world) == Plan.final.live(world) : List<&2, F.Graded>}

def lk.par(world):
  +gs = Plan.gots.ix(Plan.inputs(world), W.ix.world(world))
  +ws = Plan.gots.sizes(gs)
  +s = Plan.srcs_of(gs)
  +cs = Plan.confs(world)
  +ps = W.paths.of(world)
  +own = Role.marks(s)
  +run = Plan.marks.run(ps, world, s)
  +rs = {Plan.Roles{run, own} : Plan.Roles}
  +o = Plan.outside(world, gs)
  +cut = W.configs(world)
  %Equal.sym(List<&2, Src.Src>, Plan.srcs.fork(Plan.forks(), ws, gs), s, fk.srcs(Plan.forks(), ws, gs))
    : {Plan.final.of(cut, cs, o, Plan.keeps.run(Plan.keeps.fork(Plan.forks(), ws, cs, cut,
      Plan.Roles{Plan.marks.pick(ps, world, Role.marks(_)), Role.marks(_)}, _)))
      == Plan.final.live(world) : List<&2, F.Graded>}
  %Equal.sym(List<&2, Role.Mark>, Plan.marks.pick(ps, world, own), run, lk.pick(ps, world, s))
    : {Plan.final.of(cut, cs, o, Plan.keeps.run(Plan.keeps.fork(Plan.forks(), ws, cs, cut, Plan.Roles{_, own}, s)))
      == Plan.final.live(world) : List<&2, F.Graded>}
  %Equal.sym(List<&2, Plan.Kept>, Plan.keeps.fork(Plan.forks(), ws, cs, cut, rs, s), Plan.keeps.srcs(cs, cut, rs, s),
      fk.keeps(Plan.forks(), ws, cs, cut, rs, s))
    : {Plan.final.of(cut, cs, o, Plan.keeps.run(_)) == Plan.final.live(world) : List<&2, F.Graded>}
  lk.cut(world)

# a pick between two values that are both a third is the third, whichever is
# taken
law lk.either:
  for b: Bool
  for -x: List<&2, F.Graded>
  for -y: List<&2, F.Graded>
  for -z: List<&2, F.Graded>
  for ex: {x == z : List<&2, F.Graded>}
  for ey: {y == z : List<&2, F.Graded>}
  {Lazy.either(List<&2, F.Graded>, b, _u => x, _v => y) == z : List<&2, F.Graded>}

def lk.either(b, _x, _y, _z, ex, ey):
  match b:
    case True{}:
      ex
    case False{}:
      ey

def Laws.final_run(world):
  lk.either(Plan.fits(world), Plan.final.par(world), Plan.final.lean(world), Plan.final.live(world), lk.par(world),
    Laws.final_lean(world))
