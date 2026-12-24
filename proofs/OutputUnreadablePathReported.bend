# proofs of laws/OutputUnreadablePathReported.bend
import Base
import ../src/config.bend as Config
import ../src/finding.bend as F
import ../src/lint/world.bend as W
import ../src/lint/plan.bend as Plan
import ../laws/OutputUnreadablePathReported.bend as Laws

def Laws.unread_one_finding(world, path, ps, h):
  e = Equal.sym(Maybe<&2, W.Answer>, W.answer(world, W.Contents{path}), Some{W.Unread{}}, h)
  %e : {Plan.unread(Plan.Got{path, W.text.got(_)} <> Plan.gots(ps, world))
    == F.Finding{path, 0, 0, 0, "read", "Cannot read this file."} <> Plan.unread(Plan.gots(ps, world))
    : List<&2, F.Finding>}
  {==}

def Laws.directory_one_finding(world, path, ps, h):
  e = Equal.sym(Maybe<&2, W.Answer>, W.answer(world, W.Contents{path}), Some{W.Directory{}}, h)
  %e : {Plan.unread(Plan.Got{path, W.text.got(_)} <> Plan.gots(ps, world))
    == F.Finding{path, 0, 0, 0, "read", "Cannot read this file."} <> Plan.unread(Plan.gots(ps, world))
    : List<&2, F.Finding>}
  {==}

def Laws.read_is_error(cfg, _path, _line, _col, _len, _msg):
  match cfg:
    case Config.Config{_sets, _lims}:
      {==}

def Laws.refused_is_kept(world, dir, ds, h):
  Equal.cong(Maybe<&2, W.Answer>, List<&2, String>,
    m => Bool.pick(List<&2, String>, W.refused.got(m), dir <> Plan.refused(ds, world), Plan.refused(ds, world)),
    W.answer(world, W.Entries{dir}), Some{W.Unread{}}, h)

def Laws.listed_is_not_refused(world, dir, ds, ns, h):
  Equal.cong(Maybe<&2, W.Answer>, List<&2, String>,
    m => Bool.pick(List<&2, String>, W.refused.got(m), dir <> Plan.refused(ds, world), Plan.refused(ds, world)),
    W.answer(world, W.Entries{dir}), Some{W.Listed{ns}}, h)

def Laws.refusal_is_unread(names, h):
  Equal.cong(Bool, W.Answer, b => W.listed.go(b, names), W.refusal(names), True{}, h)

def Laws.listing_is_kept(names, h):
  Equal.cong(Bool, W.Answer, b => W.listed.go(b, names), W.refusal(names), False{}, h)
