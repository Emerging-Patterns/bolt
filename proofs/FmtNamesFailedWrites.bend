# proofs of laws/FmtNamesFailedWrites.bend
import Base
import ../src/fmt/plan.bend as Fp
import ../laws/FmtNamesFailedWrites.bend as Laws
import ./lemmas/RoleProofPicked.bend as M1

def Laws.writes_done_as_planned(_lines, _exit):
  {==}

def Laws.failed_write_exits_1(_path, _rest, _lines, _exit):
  {==}

# a search that finds in one list what another search finds in another, item
# by item
law fw.step:
  for b: Bool
  for x: Bool
  for y: Bool
  for ih: {x == True{} : Bool} -> {y == True{} : Bool}
  for e: {List.any.if(_u => x, b) == True{} : Bool}
  {List.any.if(_u => y, b) == True{} : Bool}

def fw.step(b, x, y, ih, e):
  match b:
    case True{}:
      {==}
    case False{}:
      ih(e)

# a path that failed is among the ones said to have
law fw.named:
  for +fs: List<&2, String>
  for +ys: List<&2, String>
  for +p: String
  for e: {Laws.has(fs, p) == True{} : Bool}
  {Laws.has(List.append(&2, String, Fp.said("cannot write", fs), ys), "cannot write " ++ p) == True{} : Bool}

def fw.named(fs, ys, p, e):
  match fs:
    case Nil{}:
      Empty.absurd({Laws.has(ys, "cannot write " ++ p) == True{} : Bool}, M1.unsafe.false_true(e))
    case Con{+h, +t}:
      fw.step(String.eq(h, p), Laws.has(t, p),
        Laws.has(List.append(&2, String, Fp.said("cannot write", t), ys), "cannot write " ++ p),
        z => fw.named(t, ys, p, z), e)

# and among the lines taken out
law fw.gone:
  for +fs: List<&2, String>
  for +p: String
  for e: {Laws.has(fs, p) == True{} : Bool}
  {Laws.has(Fp.said("formatted", fs), "formatted " ++ p) == True{} : Bool}

def fw.gone(fs, p, e):
  match fs:
    case Nil{}:
      e
    case Con{+h, +t}:
      fw.step(String.eq(h, p), Laws.has(t, p), Laws.has(Fp.said("formatted", t), "formatted " ++ p),
        z => fw.gone(t, p, z), e)

# no line that says a write failed says a file was formatted
law fw.skip:
  for +fs: List<&2, String>
  for +ys: List<&2, String>
  for +p: String
  {Laws.has(List.append(&2, String, Fp.said("cannot write", fs), ys), "formatted " ++ p)
    == Laws.has(ys, "formatted " ++ p) : Bool}

def fw.skip(fs, ys, p):
  match fs:
    case Nil{}:
      {==}
    case Con{h, +t}:
      fw.skip(t, ys, p)

# two lines that compare equal are both among the lines taken out, or
# neither is
law fw.same:
  for +gone: List<&2, String>
  for +l: String
  for +x: String
  for e: {String.eq(l, x) == True{} : Bool}
  {Laws.has(gone, l) == Laws.has(gone, x) : Bool}

def fw.same(gone, l, x, e):
  Equal.cong(String, Bool, s => Laws.has(gone, s), l, x, M1.unsafe.seq(l, x, e))

# one line of the lines left: a line taken out is not there
law fw.out.arm:
  for b: Bool
  for c: Bool
  for +l: String
  for +x: String
  for +gone: List<&2, String>
  for +more: List<&2, String>
  for eb: {Laws.has(gone, l) == b : Bool}
  for ec: {String.eq(l, x) == c : Bool}
  for g: {Laws.has(gone, x) == True{} : Bool}
  for ih: {Laws.has(more, x) == False{} : Bool}
  {Laws.has(Bool.pick(List<&2, String>, b, more, l <> more), x) == False{} : Bool}

def fw.out.arm(b, c, l, x, gone, more, eb, ec, g, ih):
  match b c:
    case True{} _c:
      ih
    case False{} False{}:
      %Equal.sym(Bool, String.eq(l, x), False{}, ec) :
        {List.any.if(_u => Laws.has(more, x), _) == False{} : Bool}
      ih
    case False{} True{}:
      Empty.absurd({Laws.has(l <> more, x) == False{} : Bool},
        M1.unsafe.false_true(Equal.trans(Bool, False{}, Laws.has(gone, l), True{},
          Equal.sym(Bool, Laws.has(gone, l), False{}, eb),
          Equal.trans(Bool, Laws.has(gone, l), Laws.has(gone, x), True{}, fw.same(gone, l, x, ec), g))))

# a line taken out is not among the lines left
law fw.out:
  for +ls: List<&2, String>
  for +gone: List<&2, String>
  for +x: String
  for +g: {Laws.has(gone, x) == True{} : Bool}
  {Laws.has(Fp.without(ls, gone), x) == False{} : Bool}

def fw.out(ls, gone, x, g):
  match ls:
    case Nil{}:
      {==}
    case Con{+l, +t}:
      fw.out.arm(Laws.has(gone, l), String.eq(l, x), l, x, gone, Fp.without(t, gone), {==}, {==}, g,
        fw.out(t, gone, x, g))

# one line of the lines left: a line not taken out is still there
law fw.kept.arm:
  for b: Bool
  for c: Bool
  for +l: String
  for +x: String
  for +gone: List<&2, String>
  for +more: List<&2, String>
  for -r: Bool
  for eb: {Laws.has(gone, l) == b : Bool}
  for ec: {String.eq(l, x) == c : Bool}
  for g: {Laws.has(gone, x) == False{} : Bool}
  for ih: {r == True{} : Bool} -> {Laws.has(more, x) == True{} : Bool}
  for h: {List.any.if(_u => r, c) == True{} : Bool}
  {Laws.has(Bool.pick(List<&2, String>, b, more, l <> more), x) == True{} : Bool}

def fw.kept.arm(b, c, l, x, gone, more, r, eb, ec, g, ih, h):
  match b c:
    case True{} False{}:
      ih(h)
    case False{} False{}:
      %Equal.sym(Bool, String.eq(l, x), False{}, ec) :
        {List.any.if(_u => Laws.has(more, x), _) == True{} : Bool}
      ih(h)
    case False{} True{}:
      %Equal.sym(Bool, String.eq(l, x), True{}, ec) :
        {List.any.if(_u => Laws.has(more, x), _) == True{} : Bool}
      {==}
    case True{} True{}:
      Empty.absurd({Laws.has(more, x) == True{} : Bool},
        M1.unsafe.false_true(Equal.trans(Bool, False{}, Laws.has(gone, x), True{},
          Equal.sym(Bool, Laws.has(gone, x), False{}, g),
          Equal.trans(Bool, Laws.has(gone, x), Laws.has(gone, l), True{},
            Equal.sym(Bool, Laws.has(gone, l), Laws.has(gone, x), fw.same(gone, l, x, ec)), eb))))

# a line not taken out is among the lines left
law fw.kept:
  for +ls: List<&2, String>
  for +gone: List<&2, String>
  for +x: String
  for +g: {Laws.has(gone, x) == False{} : Bool}
  for h: {Laws.has(ls, x) == True{} : Bool}
  {Laws.has(Fp.without(ls, gone), x) == True{} : Bool}

def fw.kept(ls, gone, x, g, h):
  match ls:
    case Nil{}:
      h
    case Con{+l, +t}:
      fw.kept.arm(Laws.has(gone, l), String.eq(l, x), l, x, gone, Fp.without(t, gone), Laws.has(t, x), {==}, {==}, g,
        z => fw.kept(t, gone, x, g, z), h)

# a search whose rest finds it finds it
law fw.either:
  for b: Bool
  for y: Bool
  for e: {y == True{} : Bool}
  {List.any.if(_u => y, b) == True{} : Bool}

def fw.either(b, y, e):
  match b:
    case True{}:
      {==}
    case False{}:
      e

# a found line is found after any lines put before it
law fw.after:
  for +xs: List<&2, String>
  for +ys: List<&2, String>
  for +x: String
  for +e: {Laws.has(ys, x) == True{} : Bool}
  {Laws.has(List.append(&2, String, xs, ys), x) == True{} : Bool}

def fw.after(xs, ys, x, e):
  match xs:
    case Nil{}:
      e
    case Con{+h, +t}:
      fw.either(String.eq(h, x), Laws.has(List.append(&2, String, t, ys), x), fw.after(t, ys, x, e))

def Laws.failed_write_is_named(failed, lines, exit, path, e):
  match failed:
    case Nil{}:
      Empty.absurd({Laws.has(lines, "cannot write " ++ path) == True{} : Bool}, M1.unsafe.false_true(e))
    case Con{+p, +rest}:
      fw.named(p <> rest, Fp.without(lines, Fp.said("formatted", p <> rest)), path, e)

def Laws.failed_write_is_not_formatted(failed, lines, exit, path, e):
  match failed:
    case Nil{}:
      Empty.absurd({Laws.has(lines, "formatted " ++ path) == False{} : Bool}, M1.unsafe.false_true(e))
    case Con{+p, +rest}:
      +gone = Fp.said("formatted", p <> rest)
      +left = Fp.without(lines, gone)
      Equal.trans(Bool,
        Laws.has(List.append(&2, String, Fp.said("cannot write", p <> rest), left), "formatted " ++ path),
        Laws.has(left, "formatted " ++ path), False{}, fw.skip(p <> rest, left, path),
        fw.out(lines, gone, "formatted " ++ path, fw.gone(p <> rest, path, e)))

def Laws.other_lines_kept(failed, lines, exit, line, e, h):
  match failed:
    case Nil{}:
      h
    case Con{+p, +rest}:
      +gone = Fp.said("formatted", p <> rest)
      fw.after(Fp.said("cannot write", p <> rest), Fp.without(lines, gone), line, fw.kept(lines, gone, line, e, h))
