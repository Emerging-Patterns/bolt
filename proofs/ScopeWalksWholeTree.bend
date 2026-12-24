# proofs of laws/ScopeWalksWholeTree.bend
import Base
import ../src/lint/world.bend as W
import ../src/lint/plan.bend as Plan
import ../laws/ScopeWalksWholeTree.bend as Laws
import ../laws/WalkBfs.bend as L1
import ../laws/defs/ScopeWalkFiles.bend as D1
import ./lemmas/PlannerWalkInduction.bend as M1
import ./lemmas/WalkReadsIndex.bend as M2

def Laws.walk_files(world, h):
  e = Equal.sym(List<&2, String>, W.paths.of(world), [], h)
  +r = Plan.refused(Plan.walk.read(Plan.tree(world)), world)
  %e : {Plan.files.named(_, world)
    == List.sort(~String, ~String.is_le,
      List.append(&2, String, D1.found_in(D1.bfs(100000n, world, ["."]), world),
        Plan.refused(Plan.walk.read(Plan.tree(world)), world)))
    : List<&2, String>}
  %Equal.sym(List<&2, String>, Plan.refused.ix(Plan.walk.read(Plan.tree(world)), W.ix.world(world)), r,
      M2.wr.refused(Plan.walk.read(Plan.tree(world)), world)) :
    {List.sort(~String, ~String.is_le, List.append(&2, String, Plan.walk.found(Plan.tree(world)), _))
      == List.sort(~String, ~String.is_le,
        List.append(&2, String, D1.found_in(D1.bfs(100000n, world, ["."]), world), r)) : List<&2, String>}
  Equal.cong(List<&2, String>, List<&2, String>,
    xs => List.sort(~String, ~String.is_le, List.append(&2, String, xs, r)), Plan.walk.found(Plan.tree(world)),
    D1.found_in(D1.bfs(100000n, world, ["."]), world),
    Equal.trans(List<&2, String>, Plan.walk.found(Plan.tree(world)),
      Plan.walk.found(Plan.walk(100000n, world, ["."], [], [])),
      D1.found_in(D1.bfs(100000n, world, ["."]), world),
      Equal.cong(Plan.Walk, List<&2, String>, Plan.walk.found, Plan.tree(world),
        Plan.walk(100000n, world, ["."], [], []), M2.wr.walk(100000n, world, ["."], [], [])),
      L1.walk_bfs(100000n, world)))
