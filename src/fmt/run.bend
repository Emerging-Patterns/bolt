# src/fmt/run: the interpreter for `bolt format`. It fills a World as the lint
# does (src/lint.bend's loop: the same questions, answered by the same IO),
# then carries out the plan src/fmt/plan.bend makes of it: each edit written
# over its file, the lines printed, and the exit status. It decides nothing:
# which files change and what they become are the planner's. That it writes
# and prints faithfully is trusted, not proved, as with every interpreter
# here. A file is written in place, so a write that fails partway (a full
# disk) leaves the file cut; the run says so and exits 1.
# Effect: CPU event loop only.
import Base
import ../lint.bend as Lint
import ../status.bend as Status
import ../lint/world.bend as W
import ./plan.bend as Fp

# the paths not written: this one when its write failed, before the rest
def write.failed(r: Result<&1, &1, U32 & String, Unit>, path: String, more: List<&2, String>) -> List<&2, String>:
  match r:
    case Fail{_e}:
      path <> more
    case Done{_u}:
      more

# the file closed, and the write's result kept
def write.wrote(got: File & Result<&1, &1, U32 & String, Unit>) -> IO(Result<&1, &1, U32 & String, Unit>):
  (file, r) = got
  do IO<Result<&1, &1, U32 & String, Unit>>:
    File.close(file)
    return r

# the text written to an opened file, or why it did not open
def write.opened(r: Result<&1, &1, U32 & String, File>, text: String) -> IO(Result<&1, &1, U32 & String, Unit>):
  match r:
    case Fail{e}:
      IO.pure(Result<&1, &1, U32 & String, Unit>, Fail{e})
    case Done{file}:
      do IO<Result<&1, &1, U32 & String, Unit>>:
        got : File & Result<&1, &1, U32 & String, Unit> <- File.write(file, text)
        write.wrote(got)

# a file's text replaced
def write(path: String, text: String) -> IO(Result<&1, &1, U32 & String, Unit>):  # noqa: L001 IO driver
  do IO<Result<&1, &1, U32 & String, Unit>>:
    r : Result<&1, &1, U32 & String, File> <- File.open(path, "w")
    write.opened(r, text)

# each edit written, in order; the paths that could not be
def write.all(es: List<&2, Fp.Edit>) -> IO(List<&2, String>):
  match es:
    case Nil{}:
      IO.pure(List<&2, String>, Nil{})
    case Con{Fp.Edit{+path, text}, rest}:
      do IO<List<&2, String>>:
        r : Result<&1, &1, U32 & String, Unit> <- write(path, text)
        more : List<&2, String> <- write.all(rest)
        return write.failed(r, path, more)

# what a plan leaves once its edits are written: its lines printed, then its
# exit status
def finish(pl: Fp.Plan) -> IO(Unit):  # noqa: L001 IO driver
  Fp.Plan{_edits, lines, exit} = pl
  do IO<Unit>:
    Lint.print_all(lines)
    Status.stop(U32.is_gt(exit, 0))

# a plan, carried out: its edits written, then what the planner makes of the
# ones that failed
def exec(pl: Fp.Plan) -> IO(Unit):  # noqa: L001 IO driver
  Fp.Plan{edits, lines, exit} = pl
  do IO<Unit>:
    failed : List<&2, String> <- write.all(edits)
    finish(Fp.settled(failed, lines, exit))

# `bolt format` over the files given, or the tree below; check: list the files
# that would change and write none
def run(check: Bool, paths: List<&2, String>) -> IO(Unit):  # noqa: L001 IO driver
  do IO<Unit>:
    world : W.World <- Lint.fill(paths)
    exec(Fp.plan(check, world))
