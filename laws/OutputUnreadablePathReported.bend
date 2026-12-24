# A path that cannot be read is a `read` finding, and always an error: a run
# that never read a file it was given does not call it clean, whatever its
# bolt.bend says. With no files named, so is a directory the walk reads that
# the system does not let it list, since what it holds was not linted.
#
# Trusted, not proved: that the listing effect says when it was refused
# (src/walk/disk.bend).
import Base
import ../src/config.bend as Config
import ../src/finding.bend as F
import ../src/rules.bend as Rules
import ../src/lint/world.bend as W
import ../src/lint/plan.bend as Plan

# LAW: a source the World answers as unreadable is one `read` finding at its
# path, in its place among the read failures
law unread_one_finding:
  for +world: W.World
  for +path: String
  for ps: List<&2, String>
  for h: {W.answer(world, W.Contents{path}) == Some{W.Unread{}} : Maybe<&2, W.Answer>}
  {Plan.unread(Plan.gots(path <> ps, world))
    == F.Finding{path, 0, 0, 0, "read", "Cannot read this file."} <> Plan.unread(Plan.gots(ps, world))
    : List<&2, F.Finding>}

# LAW: a path the World answers as a directory is one `read` finding at its
# path, in its place among the read failures, as an unreadable file is: a
# directory named on the command line has no text to lint
law directory_one_finding:
  for +world: W.World
  for +path: String
  for ps: List<&2, String>
  for h: {W.answer(world, W.Contents{path}) == Some{W.Directory{}} : Maybe<&2, W.Answer>}
  {Plan.unread(Plan.gots(path <> ps, world))
    == F.Finding{path, 0, 0, 0, "read", "Cannot read this file."} <> Plan.unread(Plan.gots(ps, world))
    : List<&2, F.Finding>}

# LAW: a `read` finding is an error, whatever the config sets
law read_is_error:
  for +cfg: Config.Config
  for path: String
  for line: U32
  for col: U32
  for len: U32
  for msg: String
  {Rules.graded(cfg, [F.Finding{path, line, col, len, "read", msg}])
    == [F.Graded{Config.Error{}, F.Finding{path, line, col, len, "read", msg}}] : List<&2, F.Graded>}

# LAW: a listing the effect says was refused is no listing
law refusal_is_unread:
  for +names: List<&2, String>
  for h: {W.refusal(names) == True{} : Bool}
  {W.listed(names) == W.Unread{} : W.Answer}

# LAW: and any other is the names it gave
law listing_is_kept:
  for +names: List<&2, String>
  for h: {W.refusal(names) == False{} : Bool}
  {W.listed(names) == W.Listed{names} : W.Answer}

# LAW: a directory the World says could not be listed is among the ones the
# walk was refused, in its place
law refused_is_kept:
  for +world: W.World
  for +dir: String
  for ds: List<&2, String>
  for h: {W.answer(world, W.Entries{dir}) == Some{W.Unread{}} : Maybe<&2, W.Answer>}
  {Plan.refused(dir <> ds, world) == dir <> Plan.refused(ds, world) : List<&2, String>}

# LAW: one it lists is not
law listed_is_not_refused:
  for +world: W.World
  for +dir: String
  for ds: List<&2, String>
  for ns: List<&2, String>
  for h: {W.answer(world, W.Entries{dir}) == Some{W.Listed{ns}} : Maybe<&2, W.Answer>}
  {Plan.refused(dir <> ds, world) == Plan.refused(ds, world) : List<&2, String>}
