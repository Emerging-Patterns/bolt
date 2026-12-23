# proofs of laws/OutputJsonListsFindings.bend
import Base
import ezjson@1.5.0.0/main.bend as Ezjson
import ezjson@1.5.0.0/src/value.bend as J
import ../src/finding.bend as F
import ../src/lint/report.bend as Report
import ../src/lint/plan.bend as Plan
import ../laws/OutputJsonListsFindings.bend as Laws
import ../laws/defs/GradedFindingCounts.bend as D1
import ./lemmas/PlannerOutputOrder.bend as M1

def Laws.json_finding_reads(_path, _line, _col, _len, _rule, _msg, _level):
  {==}

# the cells of an array of the findings' objects, read back, are the objects
law lint.items:
  for gs: List<&2, F.Graded>
  {J.items.go(J.arr.go(Report.findings(gs))) == Laws.objects(gs) : List<&2, J.Json>}

def lint.items(gs):
  match gs:
    case Nil{}:
      {==}
    case Con{+g, +tl}:
      Equal.cong(List<&2, J.Json>, List<&2, J.Json>, r => Report.finding(g) <> r,
        J.items.go(J.arr.go(Report.findings(tl))), Laws.objects(tl), lint.items(tl))

def Laws.json_findings_in_order(gs):
  lint.items(gs)

def Laws.json_counts(gs):
  e = Equal.sym(U32, Plan.errors(gs), U32.from_nat(D1.at_error(gs)), M1.lint.errors(gs))
  %e : {Laws.read_all(Report.of(_, Plan.warnings(gs), gs), ["errors", "warnings"])
    == [J.JNum{U32.show(U32.from_nat(D1.at_error(gs)))}, J.JNum{U32.show(U32.from_nat(D1.below_error(gs)))}]
    : List<&2, J.Json>}
  w = Equal.sym(U32, Plan.warnings(gs), U32.from_nat(D1.below_error(gs)), M1.lint.warnings(gs))
  %w : {Laws.read_all(Report.of(U32.from_nat(D1.at_error(gs)), _, gs), ["errors", "warnings"])
    == [J.JNum{U32.show(U32.from_nat(D1.at_error(gs)))}, J.JNum{U32.show(U32.from_nat(D1.below_error(gs)))}]
    : List<&2, J.Json>}
  {==}

def Laws.json_one_line(world):
  e = Equal.sym(List<&2, F.Graded>, Plan.final.run(world), D1.run_graded(world), M1.lint.final.run(world))
  %e : {[Ezjson.print(Plan.report(_))] == [Ezjson.print(Plan.report(D1.run_graded(world)))] : List<&2, String>}
  {==}

def Laws.json_same_exit(json, _world):
  match json:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.json_off_is_text(_world):
  {==}
