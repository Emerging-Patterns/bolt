# src/lint/plan: `bolt` (the lint) as a pure planner. It reads a World
# (src/lint/world.bend) and returns either the questions it still needs
# answered (`wants`) or the Plan: the lines to print and the exit status
# (`plan`). The interpreter (src/lint.bend) loops on `wants`, answering each
# question by IO, until nothing is wanted, then prints `plan`'s lines and
# exits with its status. The design is docs/rfc/bolt-lint-planner.md.
#
# With no files named, the planner walks the tree under `.` as a fold over the
# World's listings: a directory not listed yet reads as empty and is asked
# for, so each round of the loop lists one more level of the tree. Once every
# directory the walk reads is listed, it asks for the text of each source and
# of every bolt.bend candidate of their directories, each once.
# A directory's candidates are taken once it is resolved against the World's
# working directory (Config.home), so a relative path is graded by the same
# bolt.bend wherever bolt runs from.
# `wants` never parses a file; `plan` parses and lints each source once, and
# reads the settings of each bolt.bend that grades a directory for `setting`
# (C011). A run whose texts are past a budget parses its sources a batch at a
# time, each batch dropped once its rules have run (`final.run`,
# laws/LargeRunParsesInBatches.bend): the same findings, in less memory.
# Once every rule has run and each finding is graded, the noqa comments
# (src/noqa.bend) silence what they name, and then the `noqa` rule reports
# the comments that silenced nothing. `bolt check --json` plans the same
# findings and status (`plan.as`), printed as one JSON object
# (src/lint/report.bend).
import Base
import ezjson@1.5.0.0/main.bend as Ezjson
import ezjson@1.5.0.0/src/value.bend as J
import ../lazy/lazy.bend as Lazy
import ./world.bend as W
import ./report.bend as Report
import ../finding.bend as F
import ../src.bend as Src
import ../role.bend as Role
import ../rules.bend as Rules
import ../rules/imports.bend as Imports
import ../config.bend as Config
import ../noqa.bend as Noqa
import ../rules/style/noqa.bend as NoqaRule
import ../rules/correctness/setting.bend as Setting
import ../syntax/bind.bend as Bind
import ../rules/digest.bend as Digest

# what `bolt` prints, in order, and the status it exits with
type Plan is Data:
  Plan{lines: List<&2, String>, exit: U32}

# the lines a plan prints
def lines.of(pl: Plan) -> List<&2, String>:
  Plan{lines, _exit} = pl
  lines

# the status a plan exits with
def exit.of(pl: Plan) -> U32:
  Plan{_lines, exit} = pl
  exit

# ---------------------------------------------------------------------------
# the walk: every `.bend` file under `.`, sorted. A hidden name (`.git`,
# `.gate`, `.claude`) and `node_modules` are not descended into. The walk keeps
# a queue of directories rather than nesting, as Bend has no mutual recursion:
# one def shrinks one argument, the fuel, which bounds how many directories are
# read.

# a directory the walk never descends into
def walk.skipped(+name: String) -> Bool:
  Bool.or(String.starts_with(name, "."), String.eq(name, "node_modules"))

# an entry's name without the "/" that marks it a directory
def walk.bare(+name: String) -> String:
  String.take(name, Nat.sub(String.length(name), 1n))

# a name directly under a directory, as a path
def walk.under(+dir: String, +name: String) -> String:
  dir ++ "/" ++ name

# the sub-directories of a listing worth descending into, as paths
def walk.dirs(es: List<&2, String>, +dir: String) -> List<&2, String>:
  match es:
    case Nil{}:
      Nil{}
    case Con{+e, rest}:
      +more = walk.dirs(rest, dir)
      +keep = Bool.and(String.ends_with(e, "/"), Bool.not(walk.skipped(walk.bare(e))))
      Bool.pick(List<&2, String>, keep, walk.under(dir, walk.bare(e)) <> more, more)

# the `.bend` files of a listing, as paths (a directory's name ends in "/")
def walk.bends(es: List<&2, String>, +dir: String) -> List<&2, String>:
  match es:
    case Nil{}:
      Nil{}
    case Con{+e, rest}:
      +more = walk.bends(rest, dir)
      Bool.pick(List<&2, String>, String.ends_with(e, ".bend"), walk.under(dir, e) <> more, more)

# a walk once it stops: the `.bend` files it found, and every directory it
# read, the last one read first
type Walk is Data:
  Walk{found: List<&2, String>, read: List<&2, String>}

# the files a walk found
def walk.found(wk: Walk) -> List<&2, String>:
  Walk{found, _read} = wk
  found

# the directories a walk read, in the order it read them
def walk.read(wk: Walk) -> List<&2, String>:
  Walk{_found, read} = wk
  List.reverse(&2, String, read)

# every `.bend` file under the directories still queued, the fuel bounding how
# many directories are read, each read through the World's listing. What is
# found is put in front of what came before, not after it, so the walk stays
# linear; `files` sorts at the end regardless.
def walk(
  fuel: Nat,
  +world: W.World,
  queue: List<&2, String>,
  acc: List<&2, String>,
  seen: List<&2, String>
) -> Walk:
  match fuel:
    case 0n:
      Walk{acc, seen}
    case 1n+f:
      match queue:
        case Nil{}:
          Walk{acc, seen}
        case Con{+dir, rest}:
          +es = W.listing(world, dir)
          walk(f, world, List.append(&2, String, rest, walk.dirs(es, dir)),
            List.append(&2, String, walk.bends(es, dir), acc), dir <> seen)

# walk, each listing read off the World's index
def walk.ix(
  fuel: Nat,
  +ix: W.Ix,
  queue: List<&2, String>,
  acc: List<&2, String>,
  seen: List<&2, String>
) -> Walk:
  match fuel:
    case 0n:
      Walk{acc, seen}
    case 1n+f:
      match queue:
        case Nil{}:
          Walk{acc, seen}
        case Con{+dir, rest}:
          +es = W.listing.ix(ix, dir)
          walk.ix(f, ix, List.append(&2, String, rest, walk.dirs(es, dir)),
            List.append(&2, String, walk.bends(es, dir), acc), dir <> seen)

# how many directories the walk reads at most; past it the walk stops,
# silently. A literal, not `U32.to_nat(100000)`: the checker keeps a literal
# whole and steps it one at a time, so laws/ScopeWalksWholeTree.bend's law can name the bound,
# where it would expand the call in unary and overflow. The compiler emits
# the same `U32.to_nat` for either.
def limit() -> Nat:
  100000n

# the walk of the tree under `.`, reading at most `limit()` directories. It
# asks for a listing at every directory, so it reads them off the World's
# index: a scan of the replies for each is the directories times the replies
def tree(+world: W.World) -> Walk:
  walk.ix(limit(), W.ix.world(world), ["."], [], [])

# ---------------------------------------------------------------------------
# the files of the run

# the directories of these the World says could not be listed, in order
def refused(ds: List<&2, String>, +world: W.World) -> List<&2, String>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{+d, rest}:
      +more = refused(rest, world)
      Bool.pick(List<&2, String>, W.refused(world, d), d <> more, more)

# refused, each read off the World's index
def refused.ix(ds: List<&2, String>, +ix: W.Ix) -> List<&2, String>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{+d, rest}:
      +more = refused.ix(rest, ix)
      Bool.pick(List<&2, String>, W.refused.ix(ix, d), d <> more, more)

# what a walk leaves to lint: the files it found, and each directory it was
# refused, which has no text and so is a `read` finding
def walk.all(+wk: Walk, +world: W.World) -> List<&2, String>:
  List.append(&2, String, walk.found(wk), refused.ix(walk.read(wk), W.ix.world(world)))

# the files named, or every `.bend` file the walk finds when none were
def files.named(paths: List<&2, String>, +world: W.World) -> List<&2, String>:
  match paths:
    case Nil{}:
      +all = walk.all(tree(world), world)
      List.sort(~String, ~String.is_le, all)
    case Con{p, rest}:
      p <> rest

# the files the lint runs over
def files(+world: W.World) -> List<&2, String>:
  files.named(W.paths.of(world), world)

# a bolt.bend is configuration, not source
def is_config(+p: String) -> Bool:
  Bool.or(String.eq(p, "bolt.bend"), String.ends_with(p, "/bolt.bend"))

# the paths that are source
def sources(ps: List<&2, String>) -> List<&2, String>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{+p, rest}:
      +more = sources(rest)
      Bool.pick(List<&2, String>, is_config(p), more, p <> more)

# the source files of the run, in file-list order
def inputs(+world: W.World) -> List<&2, String>:
  sources(files(world))

# a path as the one file it names wherever it is spelled from: resolved
# against the working directory when relative, then normalized
# (src/rules/imports.bend), so `a.bend`, `./a.bend` and `/w/a.bend` run
# from `/w` are one
def abs(+cwd: String, +path: String) -> String:
  Imports.norm(Bool.pick(String, String.starts_with(path, "/"), path, cwd ++ "/" ++ path))

# each path resolved (abs)
def norms(ps: List<&2, String>, +cwd: String) -> List<&2, String>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      abs(cwd, p) <> norms(rest, cwd)

def unseen.ix(ps: List<&2, String>, +cwd: String, +ix: Bind.Index) -> List<&2, String>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{+p, rest}:
      +more = unseen.ix(rest, cwd, ix)
      Bool.pick(List<&2, String>, Bind.indexed(ix, abs(cwd, p)), more, p <> more)

# the paths that resolve to none of the paths seen. The paths seen are held
# in the binder's index (src/syntax/bind.bend): over a whole tree every
# source is asked of every path found, and a scan of them for each took 68 of
# the 96 billion instructions of a run over 1,979 files
def unseen(ps: List<&2, String>, +cwd: String, seen: List<&2, String>) -> List<&2, String>:
  unseen.ix(ps, cwd, Bind.index(seen))

# the files a run reads its roles from: every source the walk of the tree
# finds, then each source of the run the walk does not find (one named
# outside the working directory), so each file is read once. A file's role
# follows the imports, and the file that makes a named file code, a
# package's main.bend that imports it, may be named or not
def graph(+world: W.World) -> List<&2, String>:
  +found = sources(walk.found(tree(world)))
  +cwd = W.cwd.of(world)
  List.append(&2, String, found, unseen(inputs(world), cwd, norms(found, cwd)))

# ---------------------------------------------------------------------------
# what the plan reads

# whether a path is among the paths
def seen.has(ps: List<&2, String>, +pp: String) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case Con{p, rest}:
      Lazy.or_else(String.eq(p, pp), _u => seen.has(rest, pp))

def uniq.fast(ps: List<&2, String>, +ix: Bind.Index) -> List<&2, String>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{+p, rest}:
      +dup = Bind.indexed(ix, p)
      +more = uniq.fast(rest, Bind.index.put(Bind.index.depth(), Bind.key(p), ix, p))
      Bool.pick(List<&2, String>, dup, more, p <> more)

# each path once, where it first appears: a path is kept when it is none of
# those seen and none before it (laws/UniqKeepsFirstOccurrences.bend). The
# paths met so far are held in the binder's index (src/syntax/bind.bend), each
# put in as it is met: a scan of them for every path is the paths squared,
# 3 s a round of `wants` on a project of 4,062 files
def uniq(ps: List<&2, String>, +seen: List<&2, String>) -> List<&2, String>:
  uniq.fast(ps, Bind.index(seen))

# ---------------------------------------------------------------------------
# the packages (laws/ScopePackageRootsFound.bend): every directory the walk reads but `.` whose
# listing names a main.bend, in the order the walk reads them; none when files
# were named

# the directories the walk read that hold a main.bend, `.` left out
def roots.of(ds: List<&2, String>, +world: W.World) -> List<&2, String>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{+d, rest}:
      +more = roots.of(rest, world)
      +root = Bool.and(Bool.not(String.eq(d, ".")), seen.has(W.listing(world, d), "main.bend"))
      Bool.pick(List<&2, String>, root, d <> more, more)

# roots.of, each listing read off the World's index
def roots.of.ix(ds: List<&2, String>, +ix: W.Ix) -> List<&2, String>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{+d, rest}:
      +more = roots.of.ix(rest, ix)
      +root = Bool.and(Bool.not(String.eq(d, ".")), seen.has(W.listing.ix(ix, d), "main.bend"))
      Bool.pick(List<&2, String>, root, d <> more, more)

# the package roots but `.`, as the walk names them (`./w3c`)
def roots.named(paths: List<&2, String>, +world: W.World) -> List<&2, String>:
  match paths:
    case Nil{}:
      roots.of.ix(walk.read(tree(world)), W.ix.world(world))
    case Con{_p, _rest}:
      Nil{}

# the package roots but `.`
def roots(+world: W.World) -> List<&2, String>:
  roots.named(W.paths.of(world), world)

# each package root as the project rules take it: its directory as a digest
# names one (`w3c/`)
def packages(rs: List<&2, String>) -> List<&2, String>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{r, rest}:
      Imports.dir_of(r ++ "/main.bend") <> packages(rest)

# the directory of each path
def dirs.of(ps: List<&2, String>) -> List<&2, String>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      Config.dir_of(p) <> dirs.of(rest)

# the directory of every source, each once: every finding's path is a
# source's, so these are the directories grading needs
def conf.dirs(+ps: List<&2, String>) -> List<&2, String>:
  uniq(dirs.of(ps), [])

# the bolt.bend candidates of a directory as a path names it, nearest first:
# the directory resolved against the working directory, then each parent up to
# the root
def conf.chain(+world: W.World, dir: String) -> List<&2, String>:
  Config.chain(Config.home(W.cwd.of(world), dir))

# the bolt.bend candidates of each directory, nearest first
def conf.cands(ds: List<&2, String>, +world: W.World) -> List<&2, String>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      List.append(&2, String, conf.chain(world, d), conf.cands(rest, world))

# the listing of each directory, as a question
def asks.entries(ds: List<&2, String>) -> List<&2, W.Ask>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      W.Entries{d} <> asks.entries(rest)

# the text of each path, as a question
def asks.texts(ps: List<&2, String>) -> List<&2, W.Ask>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      W.Contents{p} <> asks.texts(rest)

# the listings the plan reads: every directory the walk of the tree reads,
# whether files were named or not, since a named file's role is read from the
# imports of the whole tree (graph)
def lists(+world: W.World) -> List<&2, W.Ask>:
  asks.entries(walk.read(tree(world)))

# the texts the plan reads: each source, every file of the graph, and every
# bolt.bend candidate of the sources' directories, each once
def texts(+world: W.World) -> List<&2, W.Ask>:
  +ps = inputs(world)
  asks.texts(uniq(List.concat(&2, String, [ps, graph(world), conf.cands(conf.dirs(ps), world)]),
    []))

# every question the plan reads the World through: the listings, then the
# texts
def looks(+world: W.World) -> List<&2, W.Ask>:
  List.append(&2, W.Ask, lists(world), texts(world))

def unanswered.dirs(rs: List<&2, W.Reply>) -> List<&2, String>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{W.Reply{W.Entries{d}, _a}, rest}:
      d <> unanswered.dirs(rest)
    case Con{W.Reply{W.Contents{_p}, _a}, rest}:
      unanswered.dirs(rest)

def unanswered.paths(rs: List<&2, W.Reply>) -> List<&2, String>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{W.Reply{W.Entries{_d}, _a}, rest}:
      unanswered.paths(rest)
    case Con{W.Reply{W.Contents{p}, _a}, rest}:
      p <> unanswered.paths(rest)

def unanswered.hit(a: W.Ask, +dx: Bind.Index, +px: Bind.Index) -> Bool:
  match a:
    case W.Entries{+d}:
      Bind.indexed(dx, d)
    case W.Contents{+p}:
      Bind.indexed(px, p)

def unanswered.fast(asks: List<&2, W.Ask>, +dx: Bind.Index, +px: Bind.Index) -> List<&2, W.Ask>:
  match asks:
    case Nil{}:
      Nil{}
    case Con{+a, rest}:
      +more = unanswered.fast(rest, dx, px)
      Bool.pick(List<&2, W.Ask>, unanswered.hit(a, dx, px), more, a <> more)

def unanswered.of(asks: List<&2, W.Ask>, +rs: List<&2, W.Reply>) -> List<&2, W.Ask>:
  unanswered.fast(asks, Bind.index(unanswered.dirs(rs)), Bind.index(unanswered.paths(rs)))

# the questions a World does not answer yet, in order
# (laws/UnansweredAreOpenQuestions.bend). The World answers a question when
# some reply holds it, and a scan of the replies for every question is the
# questions times the replies (1.8 s a round of `wants` on a project of 4,062
# files). So the directories listed and the paths read are each put in the
# binder's index (src/syntax/bind.bend) once, and each question asks its own
def unanswered(asks: List<&2, W.Ask>, world: W.World) -> List<&2, W.Ask>:
  W.World{_paths, _cwd, rs} = world
  unanswered.of(asks, rs)

# the listings still open, or, once there are none, the texts still open
def wants.pick(ls: List<&2, W.Ask>, +world: W.World) -> List<&2, W.Ask>:
  match ls:
    case Nil{}:
      unanswered(texts(world), world)
    case Con{a, rest}:
      a <> rest

# the questions a World still leaves open. The file list is known only once
# every directory the walk reads is listed, so the texts wait for the walk.
def wants(+world: W.World) -> List<&2, W.Ask>:
  wants.pick(unanswered(lists(world), world), world)

# ---------------------------------------------------------------------------
# the findings

# a source path and the text the World holds for it
type Got is Data:
  Got{path: String, text: Maybe<&2, String>}

# each source with what the World answers for it
def gots(ps: List<&2, String>, +world: W.World) -> List<&2, Got>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{+p, rest}:
      Got{p, W.text(world, p)} <> gots(rest, world)

# gots, each text read off the World's index
def gots.ix(ps: List<&2, String>, +ix: W.Ix) -> List<&2, Got>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{+p, rest}:
      Got{p, W.text.ix(ix, p)} <> gots.ix(rest, ix)

# one finding for each source that could not be read
def unread(gs: List<&2, Got>) -> List<&2, F.Finding>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{Got{+path, None{}}, rest}:
      F.Finding{path, 0, 0, 0, "read", "Cannot read this file."} <> unread(rest)
    case Con{Got{_path, Some{_text}}, rest}:
      unread(rest)

# every source that was read, parsed once for every rule
def srcs_of(gs: List<&2, Got>) -> List<&2, Src.Src>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{Got{_path, None{}}, rest}:
      srcs_of(rest)
    case Con{Got{path, Some{text}}, rest}:
      Src.of(path, text) <> srcs_of(rest)

# a directory and the config its findings are graded by
type Conf is Data:
  Conf{dir: String, config: Config.Config}

# what the World holds at each path
def texts.at(ps: List<&2, String>, +world: W.World) -> List<&2, Maybe<&2, String>>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      W.text(world, p) <> texts.at(rest, world)

# texts.at, each read off the World's index
def texts.ix(ps: List<&2, String>, +ix: W.Ix) -> List<&2, Maybe<&2, String>>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      W.text.ix(ix, p) <> texts.ix(rest, ix)

# a directory's config: the nearest bolt.bend the World could read among its
# candidates, or the defaults
def conf.near(+world: W.World, dir: String) -> Config.Config:
  Config.nearest(texts.at(conf.chain(world, dir), world))

# conf.near, its candidates read off the World's index
def conf.near.ix(+world: W.World, +ix: W.Ix, dir: String) -> Config.Config:
  Config.nearest(texts.ix(conf.chain(world, dir), ix))

# each directory's config
def confs.at(ds: List<&2, String>, +world: W.World) -> List<&2, Conf>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{+d, rest}:
      Conf{d, conf.near(world, d)} <> confs.at(rest, world)

# confs.at, each directory's candidates read off the World's index
def confs.at.ix(ds: List<&2, String>, +world: W.World, +ix: W.Ix) -> List<&2, Conf>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{+d, rest}:
      Conf{d, conf.near.ix(world, ix, d)} <> confs.at.ix(rest, world, ix)

# the config of every directory grading needs
def confs(+world: W.World) -> List<&2, Conf>:
  confs.at.ix(conf.dirs(inputs(world)), world, W.ix.world(world))

# the config of a directory, from the table; one the table does not hold is
# worked out the same way (every finding's directory is in the table, so this
# never happens in a run)
def conf.find(cs: List<&2, Conf>, +world: W.World, +dir: String) -> Config.Config:
  match cs:
    case Nil{}:
      conf.near(world, dir)
    case Con{Conf{d, cfg}, rest}:
      Lazy.stop(Config.Config, String.eq(d, dir), cfg, _u => conf.find(rest, world, dir))

# the config a finding at a path is graded by: its directory's
def config.at(+cs: List<&2, Conf>, +world: W.World, path: String) -> Config.Config:
  conf.find(cs, world, Config.dir_of(path))

# every source's findings from the per-file rules, each told its role among
# the marks (src/role.bend) and run at the limits its directory's config
# sets
def per_file.role(
  +cs: List<&2, Conf>,
  +world: W.World,
  +ms: List<&2, Role.Mark>,
  ss: List<&2, Src.Src>
) -> List<&2, F.Finding>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{s, rest}:
      Src.Src{+path, text, toks, tree, bound, items} = s
      List.concat(&2, F.Finding, [Rules.on.role(config.at(cs, world, path), Role.of(ms, path),
        Src.Src{path, text, toks, tree, bound, items}), per_file.role(cs, world, ms, rest)])

# the facts (src/role.bend) of each file the World read, from its text, each
# at its path resolved against the working directory (abs)
def facts.of(gs: List<&2, Got>, +cwd: String) -> List<&2, Role.Fact>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{Got{_path, None{}}, rest}:
      facts.of(rest, cwd)
    case Con{Got{path, Some{text}}, rest}:
      Role.fact.text(abs(cwd, path), text) <> facts.of(rest, cwd)

# each path's mark as the path is spelled: its role among marks taken over
# resolved paths (abs), neither when it has none there
def marks.key(ps: List<&2, String>, +cwd: String, +ms: List<&2, Role.Mark>) -> List<&2, Role.Mark>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{+p, rest}:
      Role.Mark{Imports.norm(p), Role.of.norm(ms, abs(cwd, p))} <> marks.key(rest, cwd, ms)

# the marks of a run over files named on the line: every file of the graph
# read for its imports, the walk taken over their resolved paths, and each
# named file's role looked up there as it is named
def marks.named(+world: W.World) -> List<&2, Role.Mark>:
  +cwd = W.cwd.of(world)
  marks.key(inputs(world), cwd, Role.marks.facts(facts.of(gots.ix(graph(world), W.ix.world(world)), cwd)))

# the marks a run's roles are read from: over the whole tree, the sources'
# own; over files named on the line, the graph's, every file of the tree
# read for its imports, so the main.bend that imports a named file makes it
# code even when it is not named
def marks.run(paths: List<&2, String>, +world: W.World, +s: List<&2, Src.Src>) -> List<&2, Role.Mark>:
  match paths:
    case Nil{}:
      Role.marks(s)
    case Con{_p, _rest}:
      marks.named(world)

# the path of the first candidate the World holds a text for, as a list of
# one; none when it holds none
def conf.first(gs: List<&2, Got>) -> List<&2, String>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{Got{path, Some{_text}}, _rest}:
      [path]
    case Con{Got{_path, None{}}, rest}:
      conf.first(rest)

# the bolt.bend that grades each directory, in directory order: the first of
# its candidates the World read, as conf.near reads it; none for a directory
# graded by the defaults
def conf.used(ds: List<&2, String>, +world: W.World) -> List<&2, String>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      List.append(&2, String, conf.first(gots(conf.chain(world, d), world)), conf.used(rest, world))

# conf.used, each candidate read off the World's index
def conf.used.ix(ds: List<&2, String>, +world: W.World, +ix: W.Ix) -> List<&2, String>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      List.append(&2, String, conf.first(gots.ix(conf.chain(world, d), ix)), conf.used.ix(rest, world, ix))

# every bolt.bend grading reads, each once, in the order its directories come
def graders(+world: W.World) -> List<&2, String>:
  uniq(conf.used.ix(conf.dirs(inputs(world)), world, W.ix.world(world)), [])

# the `setting` rule's findings on each bolt.bend the World read, in order
def settings.at(gs: List<&2, Got>) -> List<&2, F.Finding>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{Got{+path, Some{text}}, rest}:
      List.append(&2, F.Finding, Setting.check(path, text), settings.at(rest))
    case Con{Got{_path, None{}}, rest}:
      settings.at(rest)

# the `setting` rule's findings: each unknown setting of every bolt.bend
# grading reads (src/rules/correctness/setting.bend)
def settings(+world: W.World) -> List<&2, F.Finding>:
  settings.at(gots(graders(world), world))

# every finding of every rule, ungraded, from the sources and what the World
# answers for them: the read failures, the per-file findings of each source,
# then `setting`'s over each bolt.bend grading reads, then the project rules'
# over every source and the other packages
def found.at(
  +cs: List<&2, Conf>,
  +world: W.World,
  +gs: List<&2, Got>,
  +s: List<&2, Src.Src>
) -> List<&2, F.Finding>:
  List.concat(&2, F.Finding, [unread(gs), per_file.role(cs, world, marks.run(W.paths.of(world), world, s), s),
    settings(world), Rules.project(s, packages(roots(world)))])

# every finding of every rule, ungraded
def found(+world: W.World) -> List<&2, F.Finding>:
  +gs = gots(inputs(world), world)
  found.at(confs(world), world, gs, srcs_of(gs))

# ---------------------------------------------------------------------------
# grading

# every finding graded by the config of its directory, in order, the ones at
# off dropped
def grade(+cs: List<&2, Conf>, +world: W.World, fs: List<&2, F.Finding>) -> List<&2, F.Graded>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{F.Finding{+path, line, col, len, rule, msg}, rest}:
      cfg = config.at(cs, world, path)
      List.append(&2, F.Graded, Rules.graded(cfg, [F.Finding{path, line, col, len, rule, msg}]), grade(cs, world, rest))

# every source's findings from the per-file rules its directory's config
# does not set off, each told its role among the marks
def per_file.live(
  +cs: List<&2, Conf>,
  +world: W.World,
  +ms: List<&2, Role.Mark>,
  ss: List<&2, Src.Src>
) -> List<&2, F.Finding>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{s, rest}:
      Src.Src{+path, text, toks, tree, bound, items} = s
      List.concat(&2, F.Finding, [Rules.on.role.live(config.at(cs, world, path), Role.of(ms, path),
        Src.Src{path, text, toks, tree, bound, items}), per_file.live(cs, world, ms, rest)])

# every finding of every rule that can be graded on, ungraded: found.at, a
# per-file rule its file's config sets off not run
def found.live(
  +cs: List<&2, Conf>,
  +world: W.World,
  +gs: List<&2, Got>,
  +s: List<&2, Src.Src>
) -> List<&2, F.Finding>:
  List.concat(&2, F.Finding, [unread(gs), per_file.live(cs, world, marks.run(W.paths.of(world), world, s), s),
    settings(world), Rules.project(s, packages(roots(world)))])

# ---------------------------------------------------------------------------
# silencing, then the `noqa` rule

# the `noqa` rule's findings on each file's marks, against the graded
# findings, each put at its file as a per-file rule's are
def noqa(ms: List<&2, Noqa.Marks>, +whole: Bool, +gs: List<&2, F.Graded>) -> List<&2, F.Finding>:
  match ms:
    case Nil{}:
      Nil{}
    case Con{Noqa.Marks{+path, mks}, rest}:
      List.append(&2, F.Finding, Rules.on.at(path, NoqaRule.check(mks, whole, path, gs)), noqa(rest, whole, gs))

# the graded findings no mark silences, in order, then the `noqa` rule's,
# graded by the grader given: nothing silences what `noqa` reports
def after(
  +ms: List<&2, Noqa.Marks>,
  +whole: Bool,
  +gs: List<&2, F.Graded>,
  grader: List<&2, F.Finding> -> List<&2, F.Graded>
) -> List<&2, F.Graded>:
  List.append(&2, F.Graded, Noqa.keep(ms, gs), grader(noqa(ms, whole, gs)))

# every finding of the run, graded, then silenced by the marks of the
# sources, then `noqa`'s own, which judges a project rule's code only when
# the run is the whole tree. The sources are parsed once for both.
def final(+world: W.World) -> List<&2, F.Graded>:
  +gs = gots(inputs(world), world)
  +s = srcs_of(gs)
  +cs = confs(world)
  after(Noqa.of_srcs(s), List.is_empty(&2, String, W.paths.of(world)), grade(cs, world, found.at(cs, world, gs, s)),
    fs => grade(cs, world, fs))

# final, a per-file rule its file's config sets off not run: the same graded
# findings (laws/OffRulesAreNotRun.bend)
def final.live(+world: W.World) -> List<&2, F.Graded>:
  +gs = gots.ix(inputs(world), W.ix.world(world))
  +s = srcs_of(gs)
  +cs = confs(world)
  after(Noqa.of_srcs(s), List.is_empty(&2, String, W.paths.of(world)),
    grade(cs, world, found.live(cs, world, gs, s)), fs => grade(cs, world, fs))

# ---------------------------------------------------------------------------
# a batch at a time (laws/LargeRunParsesInBatches.bend). Parsed, a source is
# some two hundred times its text (tokens, tree, binding, each character a
# node), and a run that parses every source first holds all of that until its
# last rule has run: 6.9 GB on a tree of 36 MB. What a run needs of a source
# once its own rules have run is small: the marks of its noqa comments, its
# findings, its digest. So past a budget the sources are parsed a batch at a
# time, each batch read down to those and dropped before the next: 3.8 GB on
# that tree. A batch, not a file, and only past the budget, since it costs
# time. The runtime hands freed memory back in the order it was freed, so
# what is parsed into it lies scattered, and the rules that walk it miss the
# cache three times as often: that tree took 2.5 times as long a file at a
# time, and a tenth longer at this budget. Every file's role is needed before
# any rule runs, so each text is also lexed once more for its imports. Under
# the budget a run parses every source first and pays neither.

# how many characters of text a run holds before it parses in batches, and
# how many a batch holds
def budget() -> U32:
  16000000

# whether the World's texts are within the budget
def fits(world: W.World) -> Bool:
  U32.is_le(W.size(world), budget())

# how many characters a source's text holds; none when it was not read
def got.size(g: Got) -> U32:
  match g:
    case Got{_path, None{}}:
      0
    case Got{_path, Some{text}}:
      W.size.text(text, 0)

# a source put at the front of the first batch, or in a batch of its own
# when there is none
def batches.put(g: Got, bs: List<&2, List<&2, Got>>) -> List<&2, List<&2, Got>>:
  match bs:
    case Nil{}:
      [[g]]
    case Con{b, rest}:
      (g <> b) <> rest

# a source before the batches after it: when the batch before it is full,
# that one ends here and the source opens the next
def batches.cut(full: Bool, g: Got, more: List<&2, List<&2, Got>>) -> List<&2, List<&2, Got>>:
  match full:
    case True{}:
      [] <> batches.put(g, more)
    case False{}:
      batches.put(g, more)

# the sources cut into batches, in order: `used` is what the open batch holds
# already, and a source that would take it past `max` opens the next, unless
# the open batch holds nothing
def batches(gs: List<&2, Got>, +used: U32, +max: U32) -> List<&2, List<&2, Got>>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{+g, rest}:
      +size = got.size(g)
      +full = Bool.and(U32.is_gt(U32.add(used, size), max), U32.is_gt(used, 0))
      batches.cut(full, g, batches(rest, Bool.pick(U32, full, size, U32.add(used, size)), max))

# the fact (src/role.bend) of each source the World read, from its text
# alone: what Role.fact reads off its parse
def facts.texts(gs: List<&2, Got>) -> List<&2, Role.Fact>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{Got{_path, None{}}, rest}:
      facts.texts(rest)
    case Con{Got{path, Some{text}}, rest}:
      Role.fact.text(path, text) <> facts.texts(rest)

# the marks a run's roles are read from (marks.run), given the sources' own
def marks.pick(paths: List<&2, String>, +world: W.World, own: List<&2, Role.Mark>) -> List<&2, Role.Mark>:
  match paths:
    case Nil{}:
      own
    case Con{_p, _rest}:
      marks.named(world)

# what a run keeps of one parsed source: its noqa marks, its findings from
# the per-file rules, and its digest for the project rules
type Kept is Data:
  Kept{marks: Noqa.Marks, found: List<&2, F.Finding>, digest: Digest.Digest}

# the marks a source's role is read from, and the marks its digest's is: the
# first are the tree's when files are named, the second always the sources'
# own (Rules.project)
type Roles is Data:
  Roles{run: List<&2, Role.Mark>, own: List<&2, Role.Mark>}

# one parsed source read down to what the run keeps of it
def kept.of(+cs: List<&2, Conf>, +world: W.World, rs: Roles, s: Src.Src) -> Kept:
  Roles{run, own} = rs
  Src.Src{+path, +text, +toks, +tree, +bound, +items} = s
  Kept{Noqa.file(path, toks),
    Rules.on.role.live(config.at(cs, world, path), Role.of(run, path), Src.Src{path, text, toks, tree, bound, items}),
    Digest.of.marked(own, Src.Src{path, text, toks, tree, bound, items})}

# each parsed source read down to what the run keeps, in order
def keeps.srcs(+cs: List<&2, Conf>, +world: W.World, +rs: Roles, ss: List<&2, Src.Src>) -> List<&2, Kept>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{s, rest}:
      kept.of(cs, world, rs, s) <> keeps.srcs(cs, world, rs, rest)

# ---------------------------------------------------------------------------
# files side by side (laws/LargeRunParsesInBatches.bend, final_run). A file is
# parsed, and read down to what the run keeps of it, without a look at any
# other, so a list of them is cut in two again and again and each half worked
# through on its own: `a b = f(x) g(y)` hands the two calls to two of the
# runtime's threads. A half holds about half of the text, not of the files,
# since one file can be a tenth of a tree. The halves are put back in order,
# so the answer is the one the whole list gives.

# how many times a run's files are cut in two: 128 parts, some five to a
# thread on a machine of 24, so a part that takes long leaves the other
# threads work
def forks() -> Nat:
  7n

# how many of the first files hold `left` characters, by the characters each
# file holds: a file counts when more than half of it is within them
def share(ws: List<&2, U32>, +left: U32) -> Nat:
  match ws:
    case Nil{}:
      0n
    case Con{+w, rest}:
      Lazy.either(Nat, U32.is_lt(U32.shr(w), left), _u => 1n+share(rest, U32.sub(left, U32.min(w, left))), _v => 0n)

# the characters of all the files
def share.sum(ws: List<&2, U32>, +n: U32) -> U32:
  match ws:
    case Nil{}:
      n
    case Con{w, rest}:
      share.sum(rest, U32.add(n, w))

# how many of the files the first half holds
def share.half(+ws: List<&2, U32>) -> Nat:
  share(ws, U32.shr(share.sum(ws, 0)))

# the characters each source holds
def gots.sizes(gs: List<&2, Got>) -> List<&2, U32>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{g, rest}:
      got.size(g) <> gots.sizes(rest)

# srcs_of, the sources cut in two `cuts` times; ws the characters each holds,
# counted once for every cut
def srcs.fork(cuts: Nat, +ws: List<&2, U32>, +gs: List<&2, Got>) -> List<&2, Src.Src>:
  match cuts:
    case 0n:
      srcs_of(gs)
    case 1n+ +c:
      +n = share.half(ws)
      a b = srcs.fork(c, List.take(&2, U32, ws, n), List.take(&2, Got, gs, n))
        srcs.fork(c, List.drop(&2, U32, ws, n), List.drop(&2, Got, gs, n))
      List.append(&2, Src.Src, a, b)

# keeps.srcs, the sources cut in two `cuts` times; ws the characters of each
def keeps.fork(
  cuts: Nat,
  +ws: List<&2, U32>,
  +cs: List<&2, Conf>,
  +world: W.World,
  +rs: Roles,
  +ss: List<&2, Src.Src>
) -> List<&2, Kept>:
  match cuts:
    case 0n:
      keeps.srcs(cs, world, rs, ss)
    case 1n+ +c:
      +n = share.half(ws)
      a b = keeps.fork(c, List.take(&2, U32, ws, n), cs, world, rs, List.take(&2, Src.Src, ss, n))
        keeps.fork(c, List.drop(&2, U32, ws, n), cs, world, rs, List.drop(&2, Src.Src, ss, n))
      List.append(&2, Kept, a, b)

# each batch parsed, read down to what the run keeps and dropped, in order
def keeps.batches(
  +cs: List<&2, Conf>,
  +world: W.World,
  +rs: Roles,
  bs: List<&2, List<&2, Got>>
) -> List<&2, Kept>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{+b, rest}:
      +ws = gots.sizes(b)
      List.append(&2, Kept, keeps.fork(forks(), ws, cs, world, rs, srcs.fork(forks(), ws, b)),
        keeps.batches(cs, world, rs, rest))

# each source's noqa marks, in order
def keeps.marks(ks: List<&2, Kept>) -> List<&2, Noqa.Marks>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{Kept{m, _found, _digest}, rest}:
      m <> keeps.marks(rest)

# every source's per-file findings, in order
def keeps.found(ks: List<&2, Kept>) -> List<&2, F.Finding>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{Kept{_marks, f, _digest}, rest}:
      List.concat(&2, F.Finding, [f, keeps.found(rest)])

# each source's digest, in order
def keeps.digests(ks: List<&2, Kept>) -> List<&2, Digest.Digest>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{Kept{_marks, _found, d}, rest}:
      d <> keeps.digests(rest)

# what is kept of every source: its marks, findings and digest
type Run is Data:
  Run{marks: List<&2, Noqa.Marks>, found: List<&2, F.Finding>, digests: List<&2, Digest.Digest>}

# what is kept of each source, as the three lists a run reads
def keeps.run(+ks: List<&2, Kept>) -> Run:
  Run{keeps.marks(ks), keeps.found(ks), keeps.digests(ks)}

# what a run reads of its World besides its sources and their configs:
# whether it is the whole tree, the read failures, `setting`'s findings and
# the other packages
type Outside is Data:
  Outside{whole: Bool, unread: List<&2, F.Finding>, settings: List<&2, F.Finding>, pkgs: List<&2, String>}

# what a run reads of its World besides its sources and their configs, from
# the World and what it holds of each source
def outside(+world: W.World, gs: List<&2, Got>) -> Outside:
  Outside{List.is_empty(&2, String, W.paths.of(world)), unread(gs), settings(world), packages(roots(world))}

# a run's graded findings from what it kept of its sources: the read
# failures, the per-file findings, `setting`'s, then the project rules' over
# the digests, graded, silenced, and `noqa`'s own (final.live)
def final.of(+world: W.World, +cs: List<&2, Conf>, o: Outside, r: Run) -> List<&2, F.Graded>:
  Outside{whole, un, set, pkgs} = o
  Run{marks, found, digests} = r
  after(marks, whole,
    grade(cs, world, List.concat(&2, F.Finding, [un, found, set, Rules.project.digests(digests, pkgs)])),
      fs => grade(cs, world, fs))

# Both runs below take what they need of the World before the per-file rules
# run, and give those and the grading the configs alone (W.configs). So once
# a source is read down to what the run keeps, nothing holds its text, and it
# is freed there, on the thread that read it; held by the World, every text
# was freed at the end of the run, one after another.

# final.live with the sources parsed a batch at a time: every source's role
# read first, from its text, then each batch parsed, read down to what the
# run keeps and dropped. The same graded findings
# (laws/LargeRunParsesInBatches.bend)
def final.lean(+world: W.World) -> List<&2, F.Graded>:
  +gs = gots.ix(inputs(world), W.ix.world(world))
  +cs = confs(world)
  +own = Role.marks.facts(facts.texts(gs))
  +o = outside(world, gs)
  +run = marks.pick(W.paths.of(world), world, own)
  +lean = W.configs(world)
  final.of(lean, cs, o, keeps.run(keeps.batches(cs, lean, Roles{run, own}, batches(gs, 0, budget()))))

# final.live with the sources worked through side by side: all parsed, then
# each one's role read off the parses, then each read down to what the run
# keeps of it. The same graded findings (laws/LargeRunParsesInBatches.bend)
def final.par(+world: W.World) -> List<&2, F.Graded>:
  +gs = gots.ix(inputs(world), W.ix.world(world))
  +ws = gots.sizes(gs)
  +s = srcs.fork(forks(), ws, gs)
  +cs = confs(world)
  +own = Role.marks(s)
  +o = outside(world, gs)
  +run = marks.pick(W.paths.of(world), world, own)
  +lean = W.configs(world)
  final.of(lean, cs, o, keeps.run(keeps.fork(forks(), ws, cs, lean, Roles{run, own}, s)))

# the graded findings of the run bolt makes: every source parsed first when
# the World's texts fit the budget, a batch at a time when they do not
def final.run(+world: W.World) -> List<&2, F.Graded>:
  Lazy.either(List<&2, F.Graded>, fits(world), _u => final.par(world), _v => final.lean(world))

# ---------------------------------------------------------------------------
# the plan

# one more at error, or the count as it was
def errors.at(l: Config.Level, more: U32) -> U32:
  match l:
    case Config.Off{}:
      more
    case Config.Warn{}:
      more
    case Config.Error{}:
      U32.inc(more)

# how many are errors
def errors(gs: List<&2, F.Graded>) -> U32:
  match gs:
    case Nil{}:
      0
    case Con{F.Graded{l, _ff}, rest}:
      errors.at(l, errors(rest))

# one more below error, or the count as it was
def warnings.at(l: Config.Level, more: U32) -> U32:
  match l:
    case Config.Off{}:
      U32.inc(more)
    case Config.Warn{}:
      U32.inc(more)
    case Config.Error{}:
      more

# how many are not errors
def warnings(gs: List<&2, F.Graded>) -> U32:
  match gs:
    case Nil{}:
      0
    case Con{F.Graded{l, _ff}, rest}:
      warnings.at(l, warnings(rest))

# whether any is an error
def has_error(gs: List<&2, F.Graded>) -> Bool:
  match gs:
    case Nil{}:
      False{}
    case Con{F.Graded{l, _ff}, rest}:
      +more = has_error(rest)
      Bool.or(Config.is_error(l), more)

# `1 error`, `2 errors`
def count(+n: U32, +what: String) -> String:
  U32.show(n) ++ " " ++ what ++ Bool.pick(String, U32.is_eq(n, 1), "", "s")

# `clean`, or the counts
def summary(+gs: List<&2, F.Graded>) -> String:
  Lazy.stop(String, List.is_empty(&2, F.Graded, gs), "clean",
    _u => count(errors(gs), "error") ++ ", " ++ count(warnings(gs), "warning"))

# every graded finding as a line
def show_all(gs: List<&2, F.Graded>) -> List<&2, String>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{g, rest}:
      F.show_graded(g) <> show_all(rest)

# `bolt` over a World: every graded finding no mark silences as a line, then
# `noqa`'s, then the summary of those, and exit 1 exactly when one is an error
def plan(+world: W.World) -> Plan:
  +gs = final.run(world)
  Plan{List.append(&2, String, show_all(gs), [summary(gs)]), Bool.pick(U32, has_error(gs), 1, 0)}

# the findings as `--json` prints them, with their counts
def report(+gs: List<&2, F.Graded>) -> J.Json:
  Report.of(errors(gs), warnings(gs), gs)

# `bolt check --json` over a World: the findings `plan` prints, as one line
# of JSON, and the same exit status
def plan.json(+world: W.World) -> Plan:
  +gs = final.run(world)
  Plan{[Ezjson.print(report(gs))], Bool.pick(U32, has_error(gs), 1, 0)}

# `bolt check` over a World, told whether to print JSON
def plan.as(json: Bool, +world: W.World) -> Plan:
  match json:
    case True{}:
      plan.json(world)
    case False{}:
      plan(world)
