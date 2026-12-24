# What the planner reads off the World's index as it walks the tree (each
# directory's entries, and whether it was refused) is what it would read
# from the replies themselves, so the walk, the package roots and the refused
# directories are those the laws state over the World.
import Base
import ../../src/lint/world.bend as W
import ../../src/lint/plan.bend as Plan
import ./ReplyIndex.bend as M1

# an answer read off the index is the answer the World holds
law wr.answer:
  for world: W.World
  for +ask: W.Ask
  {W.answer.ix(W.ix.world(world), ask) == W.answer(world, ask) : Maybe<&2, W.Answer>}

def wr.answer(world, ask):
  match world:
    case W.World{_ps, _cwd, rs}:
      M1.ri.scan(rs, ask)

# a listing read off the index is the World's
law wr.listing:
  for +world: W.World
  for +dir: String
  {W.listing.ix(W.ix.world(world), dir) == W.listing(world, dir) : List<&2, String>}

def wr.listing(world, dir):
  Equal.cong(Maybe<&2, W.Answer>, List<&2, String>, W.listing.got, W.answer.ix(W.ix.world(world), W.Entries{dir}),
    W.answer(world, W.Entries{dir}), wr.answer(world, W.Entries{dir}))

# whether a directory was refused, read off the index, is the World's
law wr.refusal:
  for +world: W.World
  for +dir: String
  {W.refused.ix(W.ix.world(world), dir) == W.refused(world, dir) : Bool}

def wr.refusal(world, dir):
  Equal.cong(Maybe<&2, W.Answer>, Bool, W.refused.got, W.answer.ix(W.ix.world(world), W.Entries{dir}),
    W.answer(world, W.Entries{dir}), wr.answer(world, W.Entries{dir}))

# the walk off the index is the walk
law wr.walk:
  for fuel: Nat
  for +world: W.World
  for queue: List<&2, String>
  for +acc: List<&2, String>
  for +seen: List<&2, String>
  {Plan.walk.ix(fuel, W.ix.world(world), queue, acc, seen)
    == Plan.walk(fuel, world, queue, acc, seen) : Plan.Walk}

def wr.walk(fuel, world, queue, acc, seen):
  match fuel:
    case 0n:
      {==}
    case 1n+f:
      match queue:
        case Nil{}:
          {==}
        case Con{+dir, +rest}:
          +es = W.listing(world, dir)
          %Equal.sym(List<&2, String>, W.listing.ix(W.ix.world(world), dir), es, wr.listing(world, dir)) :
            {Plan.walk.ix(f, W.ix.world(world), List.append(&2, String, rest, Plan.walk.dirs(_, dir)),
              List.append(&2, String, Plan.walk.bends(_, dir), acc), dir <> seen)
              == Plan.walk(1n+f, world, dir <> rest, acc, seen) : Plan.Walk}
          wr.walk(f, world, List.append(&2, String, rest, Plan.walk.dirs(es, dir)),
            List.append(&2, String, Plan.walk.bends(es, dir), acc), dir <> seen)

# the refused directories off the index are refused
law wr.refused:
  for ds: List<&2, String>
  for +world: W.World
  {Plan.refused.ix(ds, W.ix.world(world)) == Plan.refused(ds, world) : List<&2, String>}

def wr.refused(ds, world):
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %Equal.sym(Bool, W.refused.ix(W.ix.world(world), d), W.refused(world, d), wr.refusal(world, d)) :
        {Bool.pick(List<&2, String>, _, d <> Plan.refused.ix(rest, W.ix.world(world)),
          Plan.refused.ix(rest, W.ix.world(world))) == Plan.refused(d <> rest, world) : List<&2, String>}
      %Equal.sym(List<&2, String>, Plan.refused.ix(rest, W.ix.world(world)), Plan.refused(rest, world),
        wr.refused(rest, world)) :
        {Bool.pick(List<&2, String>, W.refused(world, d), d <> _, _)
          == Plan.refused(d <> rest, world) : List<&2, String>}
      {==}

# the package roots off the index are roots.of
law wr.roots:
  for ds: List<&2, String>
  for +world: W.World
  {Plan.roots.of.ix(ds, W.ix.world(world)) == Plan.roots.of(ds, world) : List<&2, String>}

def wr.roots(ds, world):
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      %Equal.sym(List<&2, String>, W.listing.ix(W.ix.world(world), d), W.listing(world, d), wr.listing(world, d)) :
        {Bool.pick(List<&2, String>, Bool.and(Bool.not(String.eq(d, ".")), Plan.seen.has(_, "main.bend")),
          d <> Plan.roots.of.ix(rest, W.ix.world(world)), Plan.roots.of.ix(rest, W.ix.world(world)))
          == Plan.roots.of(d <> rest, world) : List<&2, String>}
      %Equal.sym(List<&2, String>, Plan.roots.of.ix(rest, W.ix.world(world)), Plan.roots.of(rest, world),
        wr.roots(rest, world)) :
        {Bool.pick(List<&2, String>, Bool.and(Bool.not(String.eq(d, ".")), Plan.seen.has(W.listing(world, d), "main.bend")),
          d <> _, _) == Plan.roots.of(d <> rest, world) : List<&2, String>}
      {==}
