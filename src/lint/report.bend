# src/lint/report: what `bolt check --json` prints, a JSON object of the
# counts and every graded finding, for a program to read
# (laws/OutputJsonListsFindings.bend). Pure: the planner
# (src/lint/plan.bend) prints it on one line.
#
# Trusted, not proved: `U32.show` in Bend's base library writes plain
# digits, which is a JSON number.
import Base
import ezjson@1.5.0.0/main.bend as Ezjson
import ezjson@1.5.0.0/src/value.bend as J
import ../finding.bend as F
import ../config.bend as Config
import ../codes.bend as Codes

# a number as JSON
def num(n: U32) -> J.Json:
  J.JNum{U32.show(n)}

# a graded finding as an object: where, how far (0: to the end of the line),
# at what level, which rule by its code and its slug, and what it says; line
# and column counted from 1, as the text output counts them
def finding(g: F.Graded) -> J.Json:
  F.Graded{level, F.Finding{path, line, col, len, +rule, msg}} = g
  Ezjson.obj([("path", J.JStr{path}), ("line", num((line + 1 : U32))), ("column", num((col + 1 : U32))),
    ("length", num(len)), ("level", J.JStr{Config.show(level)}), ("code", J.JStr{Codes.code(rule)}),
    ("rule", J.JStr{rule}), ("message", J.JStr{msg})])

# every graded finding's object, in order
def findings(gs: List<&2, F.Graded>) -> List<&2, J.Json>:
  match gs:
    case Nil{}:
      []
    case Con{g, rest}:
      finding(g) <> findings(rest)

# the whole report, given how many findings are errors and how many are not
def of(errors: U32, warnings: U32, gs: List<&2, F.Graded>) -> J.Json:
  Ezjson.obj([("errors", num(errors)), ("warnings", num(warnings)), ("findings", Ezjson.arr(findings(gs)))])
