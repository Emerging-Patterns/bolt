# src/lint: the interpreter for `bolt check`. It starts from a World
# holding the paths it was given and the working directory
# (src/lint/world.bend), then loops: it asks
# the planner (src/lint/plan.bend) what is still open, answers each question
# by IO, a directory listed through src/walk/ and a file read through
# src/lsp/files/ (a path that gives no text is answered as a directory when
# src/walk/ calls it one), and adds the answers to the World, until nothing
# is left to ask. Then it prints the planner's lines and exits with its status. It
# decides nothing: which files are linted, which bolt.bend grades each
# finding, and what is printed are the planner's. That it answers and prints
# faithfully is trusted, not proved: it is kept small enough to review line
# by line, as is every interpreter here (src/lsp/server.bend).
import Base
import ./lint/world.bend as W
import ./lint/plan.bend as Plan
import ./lsp/files/disk.bend as Disk
import ./walk/disk.bend as WalkDisk
import ./status.bend as Status
import ./lazy/lazy.bend as Lazy

# a path that gave no text, as an answer: a directory, or a file that cannot
# be read
def none.answer(dir: Bool) -> W.Answer:
  match dir:
    case True{}:
      W.Directory{}
    case False{}:
      W.Unread{}

# a path's text as an answer; a path that gave none is asked whether it is a
# directory
def text.answer(m: Maybe<&2, String>, path: String) -> IO(W.Answer):
  match m:
    case Some{text}:
      IO.pure(W.Answer, W.Read{text})
    case None{}:
      do IO<W.Answer>:
        dir : Bool <- WalkDisk.is_dir(path)
        return none.answer(dir)

# one question, answered
def answer(ask: W.Ask) -> IO(W.Answer):  # noqa: L001 IO driver
  match ask:
    case W.Entries{dir}:
      do IO<W.Answer>:
        es : List<&2, String> <- WalkDisk.entries(dir)
        return W.listed(es)
    case W.Contents{+path}:
      do IO<W.Answer>:
        m : Maybe<&2, String> <- Disk.read(path)
        text.answer(m, path)

# every question, answered, in order
def answer.all(asks: List<&2, W.Ask>) -> IO(List<&2, W.Reply>):
  match asks:
    case Nil{}:
      IO.pure(List<&2, W.Reply>, [])
    case Con{+ask, rest}:
      do IO<List<&2, W.Reply>>:
        a : W.Answer <- answer(ask)
        more : List<&2, W.Reply> <- answer.all(rest)
        return W.Reply{ask, a} <> more

# the World with more answers in it
def more(world: W.World, rs: List<&2, W.Reply>) -> W.World:
  W.World{paths, cwd, replies} = world
  W.World{paths, cwd, List.append(&2, W.Reply, replies, rs)}

# each line printed
def print_all(lines: List<&2, String>) -> IO(Unit):  # noqa: L001 IO driver
  match lines:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{l, t}:
      do IO<Unit>:
        IO.print(l)
        print_all(t)

# a plan, carried out: its lines printed, then its exit status
def exec(pl: Plan.Plan) -> IO(Unit):  # noqa: L001 IO driver
  Plan.Plan{lines, exit} = pl
  do IO<Unit>:
    print_all(lines)
    Status.stop(U32.is_gt(exit, 0))

# the planner's questions answered and the loop gone round again, or, when
# there are none, the World as it stands: every answer the run needs
def loop.step(asks: List<&2, W.Ask>, +world: W.World, go: W.World -> IO(W.World)) -> IO(W.World):
  match asks:
    case Nil{}:
      IO.pure(W.World, world)
    case Con{a, rest}:
      do IO<W.World>:
        rs : List<&2, W.Reply> <- answer.all(a <> rest)
        go(more(world, rs))

# the loop, under fuel: the walk's bound, plus a round for the texts and one
# to plan. Every round adds at least one answer, since the planner never asks
# what the World answers already.
def loop(fuel: Nat, +world: W.World) -> IO(W.World):  # noqa: L001 IO driver
  match fuel:
    case 0n:
      IO.die(W.World, 1, "bolt: the lint kept asking")
    case 1n+f:
      loop.step(Plan.wants(world), world, w => loop(f, w))

# the World filled from a working directory; none that can be named is
# fatal, as no relative path could be resolved against it
def fill.from(paths: List<&2, String>, +cwd: String) -> IO(W.World):
  Lazy.stop(IO(W.World), String.is_empty(cwd), IO.die(W.World, 1, "bolt: cannot name the working directory"),
    _u => loop(Nat.add(Plan.limit(), 2n), W.World{paths, cwd, []}))

# the World of a run over the files given, or the tree below, with every
# answer the planner asks for: what the lint plans from, and `bolt format`
# (src/fmt/run.bend)
def fill(paths: List<&2, String>) -> IO(W.World):  # noqa: L001 IO driver
  do IO<W.World>:
    cwd : String <- WalkDisk.cwd()
    fill.from(paths, cwd)

# the linter, over the files given, or the tree below, told whether to print
# JSON
def run(json: Bool, paths: List<&2, String>) -> IO(Unit):  # noqa: L001 IO driver
  do IO<Unit>:
    world : W.World <- fill(paths)
    exec(Plan.plan.as(json, world))
