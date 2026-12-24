# `bolt format` says of every file it could not write that it could not write
# it, never that it formatted it, and then exits 1; the other files are still
# written and still named. When every write succeeds the run prints what it
# planned and exits as it planned.
#
# That the interpreter tells the planner of each write that failed is trusted
# in src/fmt/run.bend.
import Base
import ../src/fmt/plan.bend as Fp

# is the line among the lines?
def has(ls: List<&2, String>, +l: String) -> Bool:
  List.contains(~String, ~String.eq, ls, l)

# the lines a plan prints
def lines_of(pl: Fp.Plan) -> List<&2, String>:
  match pl:
    case Fp.Plan{_es, ls, _x}:
      ls

# the exit status of a plan
def exit_of(pl: Fp.Plan) -> U32:
  match pl:
    case Fp.Plan{_es, _ls, x}:
      x

# LAW: with every write done, the run says and exits as planned
law writes_done_as_planned:
  for lines: List<&2, String>
  for exit: U32
  {Fp.settled([], lines, exit) == Fp.Plan{[], lines, exit} : Fp.Plan}

# LAW: a write that failed is exit 1, whatever was planned
law failed_write_exits_1:
  for path: String
  for rest: List<&2, String>
  for lines: List<&2, String>
  for exit: U32
  {exit_of(Fp.settled(path <> rest, lines, exit)) == 1 : U32}

# LAW: a path that could not be written is said not to have been
law failed_write_is_named:
  for +failed: List<&2, String>
  for +lines: List<&2, String>
  for exit: U32
  for +path: String
  for e: {has(failed, path) == True{} : Bool}
  {has(lines_of(Fp.settled(failed, lines, exit)), "cannot write " ++ path) == True{} : Bool}

# LAW: and is never said to be formatted
law failed_write_is_not_formatted:
  for +failed: List<&2, String>
  for +lines: List<&2, String>
  for exit: U32
  for +path: String
  for e: {has(failed, path) == True{} : Bool}
  {has(lines_of(Fp.settled(failed, lines, exit)), "formatted " ++ path) == False{} : Bool}

# LAW: a planned line that names no such path as formatted is still printed
law other_lines_kept:
  for +failed: List<&2, String>
  for +lines: List<&2, String>
  for exit: U32
  for +line: String
  for e: {has(Fp.said("formatted", failed), line) == False{} : Bool}
  for h: {has(lines, line) == True{} : Bool}
  {has(lines_of(Fp.settled(failed, lines, exit)), line) == True{} : Bool}
