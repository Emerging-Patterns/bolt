# `bolt check --json` prints one line, a JSON object: `errors` and `warnings`
# count the findings, and `findings` holds one object for each finding the
# text output prints, in the same order. A finding's object has its `path`,
# its `line` and `column` counted from 1, its `length` in characters (0: to
# the end of the line), its `level` (`error` or `warning`), its stable
# `code`, its `rule` as a bolt.bend names it, and its `message`. A key may be
# added later, so a reader skips the ones it does not know. The exit status
# is the one the text output has, and without `--json` the output is that
# text.
#
# That the line is JSON text, and reads back as this object, is ezjson's
# guarantee (its laws/PrintRoundTrips.bend and laws/GetFindsFirstKey.bend).
#
# also rests on: laws/OutputOrderIsFixed.bend, laws/ExitOnError.bend,
# laws/OutputFindingFormatHolds.bend
import Base
import ezjson@1.5.0.0/main.bend as Ezjson
import ezjson@1.5.0.0/src/value.bend as J
import ../src/config.bend as Config
import ../src/finding.bend as F
import ../src/codes.bend as Codes
import ../src/lint/world.bend as W
import ../src/lint/report.bend as Report
import ../src/lint/plan.bend as Plan
import ./defs/GradedFindingCounts.bend as D1

# what an object holds under each key, in the keys' order. Law vocabulary, as
# is the spec below
def read_all(+val: J.Json, keys: List<&2, String>) -> List<&2, J.Json>:
  match keys:
    case Nil{}:
      []
    case Con{key, rest}:
      Ezjson.get(val, key) <> read_all(val, rest)

# each graded finding's object, in order
def objects(gs: List<&2, F.Graded>) -> List<&2, J.Json>:
  match gs:
    case Nil{}:
      []
    case Con{g, rest}:
      Report.finding(g) <> objects(rest)

# LAW: a finding's object holds its path, its line and column counted from 1,
# its length, its level as the text output words it, its code, its rule and
# its message
law json_finding_reads:
  for +path: String
  for +line: U32
  for +col: U32
  for +len: U32
  for +rule: String
  for +msg: String
  for +level: Config.Level
  {read_all(Report.finding(F.Graded{level, F.Finding{path, line, col, len, rule, msg}}),
      ["path", "line", "column", "length", "level", "code", "rule", "message"])
    == [J.JStr{path}, J.JNum{U32.show((line + 1 : U32))}, J.JNum{U32.show((col + 1 : U32))}, J.JNum{U32.show(len)},
      J.JStr{Config.show(level)}, J.JStr{Codes.code(rule)}, J.JStr{rule}, J.JStr{msg}] : List<&2, J.Json>}

# LAW: `findings` is each finding's object, every one and no other, in order
law json_findings_in_order:
  for +gs: List<&2, F.Graded>
  {Ezjson.items(Ezjson.get(Plan.report(gs), "findings")) == objects(gs) : List<&2, J.Json>}

# LAW: `errors` and `warnings` count the findings at error and below it
law json_counts:
  for +gs: List<&2, F.Graded>
  {read_all(Plan.report(gs), ["errors", "warnings"])
    == [J.JNum{U32.show(U32.from_nat(D1.at_error(gs)))}, J.JNum{U32.show(U32.from_nat(D1.below_error(gs)))}]
    : List<&2, J.Json>}

# LAW: with `--json` a run prints one line, the report of the findings the
# text output prints
law json_one_line:
  for +world: W.World
  {Plan.lines.of(Plan.plan.as(True{}, world)) == [Ezjson.print(Plan.report(D1.run_graded(world)))]
    : List<&2, String>}

# LAW: `--json` never changes the exit status
law json_same_exit:
  for json: Bool
  for +world: W.World
  {Plan.exit.of(Plan.plan.as(json, world)) == Plan.exit.of(Plan.plan(world)) : U32}

# LAW: without `--json` a run is the text output's
law json_off_is_text:
  for +world: W.World
  {Plan.plan.as(False{}, world) == Plan.plan(world) : Plan.Plan}
