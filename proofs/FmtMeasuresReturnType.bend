# proofs of laws/FmtMeasuresReturnType.bend
import Base
import ../src/fmt.bend as Fmt
import ../src/fmt/head.bend as Head
import ../src/lazy/lazy.bend as Lazy
import ../src/rules/style/space.bend as Space
import ../src/rules/style/wrap.bend as Wrap
import ../src/syntax/lex.bend as Lex
import ../laws/FmtMeasuresReturnType.bend as Laws
import ./lemmas/InertTextFacts.bend as FT

# LAW: a gap widens the line by what it writes
law gap_measured:
  for gp: Head.Gap
  for toks: List<&2, Lex.Tok>
  for wide: U32
  for depth: U32
  {Laws.wider(List.append(&2, Lex.Tok, Head.gap.toks(gp), toks), wide, depth)
    == Laws.wider(toks, Head.gap.wide(gp, wide), depth) : Bool}

def gap_measured(gp, _toks, _wide, _depth):
  match gp:
    case Head.GNone{}:
      {==}
    case Head.GOne{}:
      {==}
    case Head.GTwo{}:
      {==}
    case Head.GLine{}:
      {==}
    case Head.GDent{}:
      {==}
    case Head.GKeep{sp}:
      {==}

# LAW: a gap makes the line as wide as what it writes does
law gap_ran:
  for gp: Head.Gap
  for wide: U32
  {Head.gap.wide(gp, wide) == Laws.ran(Head.gap.toks(gp), wide) : U32}

def gap_ran(gp, _wide):
  match gp:
    case Head.GNone{}:
      {==}
    case Head.GOne{}:
      {==}
    case Head.GTwo{}:
      {==}
    case Head.GLine{}:
      {==}
    case Head.GDent{}:
      {==}
    case Head.GKeep{sp}:
      {==}

def Laws.width_from_def(_l, _c):
  {==}

def Laws.width_carried(st, k, t, l, c, _tail, e):
  match st:
    case Head.Out{}:
      Empty.absurd({0 == (0 + Space.width_of(k, t) : U32) : U32},
        FT.inert.false_true(Equal.sym(Bool, True{}, False{}, e)))
    case Head.In{+wk, +glued, +pv, +brk, +sp, +depth, +wide, was}:
      Equal.cong(U32, U32, z => (z + Space.width_of(k, t) : U32),
        Head.gap.wide(Head.gap_at(Head.In{wk, glued, pv, brk, sp, depth, wide, was}, Lex.Tok{k, t, l, c}), wide),
        Laws.ran(Head.gap.toks(Head.gap_at(Head.In{wk, glued, pv, brk, sp, depth, wide, was}, Lex.Tok{k, t, l, c})),
          wide),
        gap_ran(Head.gap_at(Head.In{wk, glued, pv, brk, sp, depth, wide, was}, Lex.Tok{k, t, l, c}), wide))

# the state of a header past the `->` of its return type
def past(
  wk: Wrap.Walk,
  glued: Bool,
  pv: Head.Prev,
  brk: Bool,
  sp: String,
  depth: U32,
  wide: U32
) -> Head.State:
  Head.In{wk, glued, pv, brk, sp, depth, wide, True{}}

# the state after a token past that `->`
def next(st: Head.State, tok: Lex.Tok) -> Head.State:
  Head.onward(st, tok, True{})

# is a line of what the pass writes for these tokens wider than 120?
def written(toks: List<&2, Lex.Tok>, +st: Head.State) -> Bool:
  Laws.wider(Head.heads.go(toks, st), Head.wide_of(st), Head.depth_of(st))

# LAW: once a token's width is known, the two readings stop, or go on,
# alike: past 120, at the header's `:`, or on to the tokens after it
law ended_alike:
  for g: Bool
  for b: Bool
  for +k: Lex.TokKind
  for +t: String
  for +l: U32
  for +c: U32
  for +rest: List<&2, Lex.Tok>
  for +wk: Wrap.Walk
  for +glued: Bool
  for +pv: Head.Prev
  for +brk: Bool
  for +sp: String
  for +depth: U32
  for +wide: U32
  for +w: U32
  for +d: U32
  for ih: {Head.over(rest, next(past(wk, glued, pv, brk, sp, depth, wide), Lex.Tok{k, t, l, c}))
    == Laws.wider(Head.heads.go(rest, next(past(wk, glued, pv, brk, sp, depth, wide), Lex.Tok{k, t, l, c})),
      w, d) : Bool}
  {Lazy.either(Bool, g, _a => True{},
      _b => Lazy.either(Bool, b, _c => False{},
        _d => Head.over(rest, next(past(wk, glued, pv, brk, sp, depth, wide), Lex.Tok{k, t, l, c}))))
    == Lazy.either(Bool, g, _a => True{},
      _b => Lazy.either(Bool, b, _c => False{},
        _d => Laws.wider(Head.heads.go(rest,
          Head.leave(b, past(wk, glued, pv, brk, sp, depth, wide), Lex.Tok{k, t, l, c})), w, d))) : Bool}

def ended_alike(g, b, k, t, l, c, rest, wk, glued, pv, brk, sp, depth, wide, w, d, ih):
  match g b:
    case True{} _b:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      ih

# LAW: over a token that is no blank, past the `->`, the two readings agree
# when they do over the tokens after it
law mark_measured:
  for +k: Lex.TokKind
  for +t: String
  for +l: U32
  for +c: U32
  for +rest: List<&2, Lex.Tok>
  for +wk: Wrap.Walk
  for +glued: Bool
  for +pv: Head.Prev
  for +brk: Bool
  for +sp: String
  for +depth: U32
  for +wide: U32
  for nl: {Fmt.is_newline(k) == False{} : Bool}
  for bl: {Fmt.is_space(k) == False{} : Bool}
  for ih: {Head.over(rest, next(past(wk, glued, pv, brk, sp, depth, wide), Lex.Tok{k, t, l, c}))
    == written(rest, next(past(wk, glued, pv, brk, sp, depth, wide), Lex.Tok{k, t, l, c})) : Bool}
  {Lazy.either(Bool, U32.is_gt(Head.wide_of(next(past(wk, glued, pv, brk, sp, depth, wide), Lex.Tok{k, t, l, c})), 120),
      _a => True{},
      _b => Lazy.either(Bool, Head.ends(k, depth), _c => False{},
        _d => Head.over(rest, next(past(wk, glued, pv, brk, sp, depth, wide), Lex.Tok{k, t, l, c}))))
    == Laws.wider(List.append(&2, Lex.Tok,
      Head.gap.toks(Head.gap_at(past(wk, glued, pv, brk, sp, depth, wide), Lex.Tok{k, t, l, c})),
      Lex.Tok{k, t, l, c} <> Head.heads.go(rest, Head.leave(Head.ends(k, depth),
        past(wk, glued, pv, brk, sp, depth, wide), Lex.Tok{k, t, l, c}))), wide, depth) : Bool}

def mark_measured(k, t, l, c, rest, wk, glued, pv, brk, sp, depth, wide, nl, bl, ih):
  +gp = Head.gap_at(past(wk, glued, pv, brk, sp, depth, wide), Lex.Tok{k, t, l, c})
  +gw = Head.gap.wide(gp, wide)
  +w = Head.grown(gw, k, t)
  +d = Head.depth.after(k, depth)
  +more = Head.heads.go(rest,
    Head.leave(Head.ends(k, depth), past(wk, glued, pv, brk, sp, depth, wide), Lex.Tok{k, t, l, c}))
  %Equal.sym(Bool, Laws.wider(List.append(&2, Lex.Tok, Head.gap.toks(gp), Lex.Tok{k, t, l, c} <> more), wide, depth),
    Laws.wider(Lex.Tok{k, t, l, c} <> more, gw, depth), gap_measured(gp, Lex.Tok{k, t, l, c} <> more, wide, depth))
    : {Lazy.either(Bool, U32.is_gt(w, 120), _a => True{},
        _b => Lazy.either(Bool, Head.ends(k, depth), _c => False{},
          _d => Head.over(rest, next(past(wk, glued, pv, brk, sp, depth, wide), Lex.Tok{k, t, l, c})))) == _ : Bool}
  %Equal.sym(Bool, Fmt.is_newline(k), False{}, nl)
    : {Lazy.either(Bool, U32.is_gt(w, 120), _a => True{},
        _b => Lazy.either(Bool, Head.ends(k, depth), _c => False{},
          _d => Head.over(rest, next(past(wk, glued, pv, brk, sp, depth, wide), Lex.Tok{k, t, l, c}))))
      == Lazy.either(Bool, _, _a => Laws.wider(more, 0, depth),
        _b => Lazy.either(Bool, Fmt.is_space(k), _c => Laws.wider(more, w, depth),
          _d => Lazy.either(Bool, U32.is_gt(w, 120), _e => True{},
            _f => Lazy.either(Bool, Head.ends(k, depth), _g => False{}, _h => Laws.wider(more, w, d))))) : Bool}
  %Equal.sym(Bool, Fmt.is_space(k), False{}, bl)
    : {Lazy.either(Bool, U32.is_gt(w, 120), _a => True{},
        _b => Lazy.either(Bool, Head.ends(k, depth), _c => False{},
          _d => Head.over(rest, next(past(wk, glued, pv, brk, sp, depth, wide), Lex.Tok{k, t, l, c}))))
      == Lazy.either(Bool, _, _c => Laws.wider(more, w, depth),
        _d => Lazy.either(Bool, U32.is_gt(w, 120), _e => True{},
          _f => Lazy.either(Bool, Head.ends(k, depth), _g => False{}, _h => Laws.wider(more, w, d)))) : Bool}
  ended_alike(U32.is_gt(w, 120), Head.ends(k, depth), k, t, l, c, rest, wk, glued, pv, brk, sp, depth, wide, w, d, ih)

# LAW: a state that is not past the `->` is not one that is
law absurd_mark:
  for +k: Lex.TokKind
  for +t: String
  for +l: U32
  for +c: U32
  for +rest: List<&2, Lex.Tok>
  for +st: Head.State
  for e: {False{} == True{} : Bool}
  {Lazy.either(Bool, U32.is_gt(Head.wide_of(next(st, Lex.Tok{k, t, l, c})), 120), _a => True{},
      _b => Lazy.either(Bool, Head.ends(k, Head.depth_of(st)), _c => False{},
        _d => Head.over(rest, next(st, Lex.Tok{k, t, l, c}))))
    == Laws.wider(List.append(&2, Lex.Tok, Head.gap.toks(Head.gap_at(st, Lex.Tok{k, t, l, c})),
      Lex.Tok{k, t, l, c} <> Head.heads.go(rest, Head.on_mark(st, Lex.Tok{k, t, l, c}, rest))),
      Head.wide_of(st), Head.depth_of(st)) : Bool}

def absurd_mark(k, t, l, c, rest, st, e):
  Empty.absurd({Lazy.either(Bool, U32.is_gt(Head.wide_of(next(st, Lex.Tok{k, t, l, c})), 120), _a => True{},
      _b => Lazy.either(Bool, Head.ends(k, Head.depth_of(st)), _c => False{},
        _d => Head.over(rest, next(st, Lex.Tok{k, t, l, c}))))
    == Laws.wider(List.append(&2, Lex.Tok, Head.gap.toks(Head.gap_at(st, Lex.Tok{k, t, l, c})),
      Lex.Tok{k, t, l, c} <> Head.heads.go(rest, Head.on_mark(st, Lex.Tok{k, t, l, c}, rest))),
      Head.wide_of(st), Head.depth_of(st)) : Bool}, FT.inert.false_true(e))

# LAW: the same from any state past the `->`
law tail_mark_measured:
  for +k: Lex.TokKind
  for +t: String
  for +l: U32
  for +c: U32
  for +rest: List<&2, Lex.Tok>
  for st: Head.State
  for e: {Laws.at_tail(st) == True{} : Bool}
  for nl: {Fmt.is_newline(k) == False{} : Bool}
  for bl: {Fmt.is_space(k) == False{} : Bool}
  for ih: {Head.over(rest, next(st, Lex.Tok{k, t, l, c}))
    == written(rest, next(st, Lex.Tok{k, t, l, c})) : Bool}
  {Lazy.either(Bool, U32.is_gt(Head.wide_of(next(st, Lex.Tok{k, t, l, c})), 120), _a => True{},
      _b => Lazy.either(Bool, Head.ends(k, Head.depth_of(st)), _c => False{},
        _d => Head.over(rest, next(st, Lex.Tok{k, t, l, c}))))
    == Laws.wider(List.append(&2, Lex.Tok, Head.gap.toks(Head.gap_at(st, Lex.Tok{k, t, l, c})),
      Lex.Tok{k, t, l, c} <> Head.heads.go(rest, Head.on_mark(st, Lex.Tok{k, t, l, c}, rest))),
      Head.wide_of(st), Head.depth_of(st)) : Bool}

def tail_mark_measured(k, t, l, c, rest, st, e, nl, bl, ih):
  match st:
    case Head.Out{}:
      absurd_mark(k, t, l, c, rest, Head.Out{}, e)
    case Head.In{+wk, +glued, +pv, +brk, +sp, +depth, +wide, tail}:
      match tail:
        case True{}:
          mark_measured(k, t, l, c, rest, wk, glued, pv, brk, sp, depth, wide, nl, bl, ih)
        case False{}:
          absurd_mark(k, t, l, c, rest, Head.In{wk, glued, pv, brk, sp, depth, wide, False{}}, e)

# LAW: a token past the `->` leaves the pass past it
law onward_stays:
  for st: Head.State
  for +tok: Lex.Tok
  for e: {Laws.at_tail(st) == True{} : Bool}
  {Laws.at_tail(Head.onward(st, tok, True{})) == True{} : Bool}

def onward_stays(st, _tok, e):
  match st:
    case Head.Out{}:
      e
    case Head.In{_wk, _glued, _pv, _brk, _sp, _depth, _wide, tail}:
      match tail:
        case True{}:
          {==}
        case False{}:
          {==}

# LAW: past the `->`, a space is not written, and the line is as wide as it was
law space_measured:
  for st: Head.State
  for +t: String
  for l: U32
  for c: U32
  for +rest: List<&2, Lex.Tok>
  for e: {Laws.at_tail(st) == True{} : Bool}
  for ih: {Head.over(rest, Head.on_space(st, t)) == Laws.wider(Head.heads.go(rest, Head.on_space(st, t)),
    Head.wide_of(Head.on_space(st, t)), Head.depth_of(Head.on_space(st, t))) : Bool}
  {Head.over(rest, Head.on_space(st, t)) == Laws.wider(Head.blank(st, Lex.Tok{Lex.TSpace{}, t, l, c},
    Head.heads.go(rest, Head.on_space(st, t))), Head.wide_of(st), Head.depth_of(st)) : Bool}

def space_measured(st, t, l, c, rest, e, ih):
  match st:
    case Head.Out{}:
      Empty.absurd({Head.over(rest, Head.Out{}) == Laws.wider(Lex.Tok{Lex.TSpace{}, t, l, c}
        <> Head.heads.go(rest, Head.Out{}), 0, 0) : Bool}, FT.inert.false_true(e))
    case Head.In{_wk, _glued, _pv, _brk, _sp, _depth, _wide, _tail}:
      ih

# LAW: nor is a line break
law line_measured:
  for st: Head.State
  for +t: String
  for l: U32
  for c: U32
  for +rest: List<&2, Lex.Tok>
  for e: {Laws.at_tail(st) == True{} : Bool}
  for ih: {Head.over(rest, Head.on_line(st)) == Laws.wider(Head.heads.go(rest, Head.on_line(st)),
    Head.wide_of(Head.on_line(st)), Head.depth_of(Head.on_line(st))) : Bool}
  {Head.over(rest, Head.on_line(st)) == Laws.wider(Head.blank(st, Lex.Tok{Lex.TNewline{}, t, l, c},
    Head.heads.go(rest, Head.on_line(st))), Head.wide_of(st), Head.depth_of(st)) : Bool}

def line_measured(st, t, l, c, rest, e, ih):
  match st:
    case Head.Out{}:
      Empty.absurd({Head.over(rest, Head.Out{}) == Laws.wider(Lex.Tok{Lex.TNewline{}, t, l, c}
        <> Head.heads.go(rest, Head.Out{}), 0, 0) : Bool}, FT.inert.false_true(e))
    case Head.In{_wk, _glued, _pv, _brk, _sp, _depth, _wide, _tail}:
      ih

# LAW: a space past the `->` leaves the pass past it
law space_stays:
  for st: Head.State
  for t: String
  for e: {Laws.at_tail(st) == True{} : Bool}
  {Laws.at_tail(Head.on_space(st, t)) == True{} : Bool}

def space_stays(st, _t, e):
  match st:
    case Head.Out{}:
      e
    case Head.In{_wk, _glued, _pv, _brk, _sp, _depth, _wide, _tail}:
      e

# LAW: and so does a line break
law line_stays:
  for st: Head.State
  for e: {Laws.at_tail(st) == True{} : Bool}
  {Laws.at_tail(Head.on_line(st)) == True{} : Bool}

def line_stays(st, e):
  match st:
    case Head.Out{}:
      e
    case Head.In{_wk, _glued, _pv, _brk, _sp, _depth, _wide, _tail}:
      e

def Laws.over_measures_written(toks, st, e):
  match toks:
    case Nil{}:
      {==}
    case Con{Lex.Tok{k, +t, +l, +c}, +rest}:
      match k:
        case Lex.TName{}:
          tail_mark_measured(Lex.TName{}, t, l, c, rest, st, e, {==}, {==},
            Laws.over_measures_written(rest, Head.onward(st, Lex.Tok{Lex.TName{}, t, l, c}, True{}),
              onward_stays(st, Lex.Tok{Lex.TName{}, t, l, c}, e)))
        case Lex.TUpper{}:
          tail_mark_measured(Lex.TUpper{}, t, l, c, rest, st, e, {==}, {==},
            Laws.over_measures_written(rest, Head.onward(st, Lex.Tok{Lex.TUpper{}, t, l, c}, True{}),
              onward_stays(st, Lex.Tok{Lex.TUpper{}, t, l, c}, e)))
        case Lex.TDotted{}:
          tail_mark_measured(Lex.TDotted{}, t, l, c, rest, st, e, {==}, {==},
            Laws.over_measures_written(rest, Head.onward(st, Lex.Tok{Lex.TDotted{}, t, l, c}, True{}),
              onward_stays(st, Lex.Tok{Lex.TDotted{}, t, l, c}, e)))
        case Lex.TWild{}:
          tail_mark_measured(Lex.TWild{}, t, l, c, rest, st, e, {==}, {==},
            Laws.over_measures_written(rest, Head.onward(st, Lex.Tok{Lex.TWild{}, t, l, c}, True{}),
              onward_stays(st, Lex.Tok{Lex.TWild{}, t, l, c}, e)))
        case Lex.TKey{}:
          tail_mark_measured(Lex.TKey{}, t, l, c, rest, st, e, {==}, {==},
            Laws.over_measures_written(rest, Head.onward(st, Lex.Tok{Lex.TKey{}, t, l, c}, True{}),
              onward_stays(st, Lex.Tok{Lex.TKey{}, t, l, c}, e)))
        case Lex.TNum{}:
          tail_mark_measured(Lex.TNum{}, t, l, c, rest, st, e, {==}, {==},
            Laws.over_measures_written(rest, Head.onward(st, Lex.Tok{Lex.TNum{}, t, l, c}, True{}),
              onward_stays(st, Lex.Tok{Lex.TNum{}, t, l, c}, e)))
        case Lex.TStr{}:
          tail_mark_measured(Lex.TStr{}, t, l, c, rest, st, e, {==}, {==},
            Laws.over_measures_written(rest, Head.onward(st, Lex.Tok{Lex.TStr{}, t, l, c}, True{}),
              onward_stays(st, Lex.Tok{Lex.TStr{}, t, l, c}, e)))
        case Lex.TChar{}:
          tail_mark_measured(Lex.TChar{}, t, l, c, rest, st, e, {==}, {==},
            Laws.over_measures_written(rest, Head.onward(st, Lex.Tok{Lex.TChar{}, t, l, c}, True{}),
              onward_stays(st, Lex.Tok{Lex.TChar{}, t, l, c}, e)))
        case Lex.TComment{}:
          tail_mark_measured(Lex.TComment{}, t, l, c, rest, st, e, {==}, {==},
            Laws.over_measures_written(rest, Head.onward(st, Lex.Tok{Lex.TComment{}, t, l, c}, True{}),
              onward_stays(st, Lex.Tok{Lex.TComment{}, t, l, c}, e)))
        case Lex.TSpace{}:
          space_measured(st, t, l, c, rest, e,
            Laws.over_measures_written(rest, Head.on_space(st, t), space_stays(st, t, e)))
        case Lex.TNewline{}:
          line_measured(st, t, l, c, rest, e, Laws.over_measures_written(rest, Head.on_line(st), line_stays(st, e)))
        case Lex.TOp{}:
          tail_mark_measured(Lex.TOp{}, t, l, c, rest, st, e, {==}, {==},
            Laws.over_measures_written(rest, Head.onward(st, Lex.Tok{Lex.TOp{}, t, l, c}, True{}),
              onward_stays(st, Lex.Tok{Lex.TOp{}, t, l, c}, e)))
        case Lex.TColon{}:
          tail_mark_measured(Lex.TColon{}, t, l, c, rest, st, e, {==}, {==},
            Laws.over_measures_written(rest, Head.onward(st, Lex.Tok{Lex.TColon{}, t, l, c}, True{}),
              onward_stays(st, Lex.Tok{Lex.TColon{}, t, l, c}, e)))
        case Lex.TEq{}:
          tail_mark_measured(Lex.TEq{}, t, l, c, rest, st, e, {==}, {==},
            Laws.over_measures_written(rest, Head.onward(st, Lex.Tok{Lex.TEq{}, t, l, c}, True{}),
              onward_stays(st, Lex.Tok{Lex.TEq{}, t, l, c}, e)))
        case Lex.TBind{}:
          tail_mark_measured(Lex.TBind{}, t, l, c, rest, st, e, {==}, {==},
            Laws.over_measures_written(rest, Head.onward(st, Lex.Tok{Lex.TBind{}, t, l, c}, True{}),
              onward_stays(st, Lex.Tok{Lex.TBind{}, t, l, c}, e)))
        case Lex.TArrow{}:
          tail_mark_measured(Lex.TArrow{}, t, l, c, rest, st, e, {==}, {==},
            Laws.over_measures_written(rest, Head.onward(st, Lex.Tok{Lex.TArrow{}, t, l, c}, True{}),
              onward_stays(st, Lex.Tok{Lex.TArrow{}, t, l, c}, e)))
        case Lex.TLam{}:
          tail_mark_measured(Lex.TLam{}, t, l, c, rest, st, e, {==}, {==},
            Laws.over_measures_written(rest, Head.onward(st, Lex.Tok{Lex.TLam{}, t, l, c}, True{}),
              onward_stays(st, Lex.Tok{Lex.TLam{}, t, l, c}, e)))
        case Lex.TAll{}:
          tail_mark_measured(Lex.TAll{}, t, l, c, rest, st, e, {==}, {==},
            Laws.over_measures_written(rest, Head.onward(st, Lex.Tok{Lex.TAll{}, t, l, c}, True{}),
              onward_stays(st, Lex.Tok{Lex.TAll{}, t, l, c}, e)))
        case Lex.TAmp{}:
          tail_mark_measured(Lex.TAmp{}, t, l, c, rest, st, e, {==}, {==},
            Laws.over_measures_written(rest, Head.onward(st, Lex.Tok{Lex.TAmp{}, t, l, c}, True{}),
              onward_stays(st, Lex.Tok{Lex.TAmp{}, t, l, c}, e)))
        case Lex.TOpen{}:
          tail_mark_measured(Lex.TOpen{}, t, l, c, rest, st, e, {==}, {==},
            Laws.over_measures_written(rest, Head.onward(st, Lex.Tok{Lex.TOpen{}, t, l, c}, True{}),
              onward_stays(st, Lex.Tok{Lex.TOpen{}, t, l, c}, e)))
        case Lex.TClose{}:
          tail_mark_measured(Lex.TClose{}, t, l, c, rest, st, e, {==}, {==},
            Laws.over_measures_written(rest, Head.onward(st, Lex.Tok{Lex.TClose{}, t, l, c}, True{}),
              onward_stays(st, Lex.Tok{Lex.TClose{}, t, l, c}, e)))
        case Lex.TComma{}:
          tail_mark_measured(Lex.TComma{}, t, l, c, rest, st, e, {==}, {==},
            Laws.over_measures_written(rest, Head.onward(st, Lex.Tok{Lex.TComma{}, t, l, c}, True{}),
              onward_stays(st, Lex.Tok{Lex.TComma{}, t, l, c}, e)))

def Laws.arrow_opens_tail(wk, glued, _pv, _brk, _sp, _depth, _wide, l, c, e):
  match wk:
    case Wrap.Walk{+mode, +paren, +bracket, +brace, +angle, +shut, +open, +on, +pline, +pend, +pcol, +spans}:
      %Equal.sym(Wrap.Act, Wrap.check.act(mode, Lex.TClose{}, ")", glued, paren, angle, brace, bracket),
          Wrap.AEnd{}, e)
        : {Head.opens_tail(False{}, Lex.TArrow{}, Wrap.check.mode_of(Wrap.check.maybe_note(Wrap.check.is_sep(_),
            Wrap.check.apply(_,
              Wrap.Walk{mode, paren, bracket, brace, angle, shut, open, on, pline, pend, pcol, spans},
              l, c, Wrap.check.ticks_of(")")), Lex.Tok{Lex.TClose{}, ")", l, c}))) == True{} : Bool}
      {==}

# LAW: a Bool that is true is true twice
law both_true:
  for b: Bool
  for e: {b == True{} : Bool}
  {Bool.and(b, b) == True{} : Bool}

def both_true(b, e):
  match b:
    case True{}:
      {==}
    case False{}:
      e

def Laws.blanks_keep_arrow(st, _t, k, e):
  match st:
    case Head.Out{}:
      e
    case Head.In{wk, _glued, _pv, _brk, _sp, _depth, _wide, tail}:
      both_true(Head.opens_tail(tail, k, Wrap.check.mode_of(wk)), e)

# LAW: at the `->` of a return type, the pass goes on only when it does not
# stop, and past the `->`
law leave_at_arrow:
  for b: Bool
  for +st: Head.State
  for +tok: Lex.Tok
  for o: {Head.tail_at(st, Head.kind_of(tok)) == True{} : Bool}
  {Head.leave(b, st, tok) == Lazy.either(Head.State, b, _y => Head.Out{}, _n => Head.onward(st, tok, True{}))
    : Head.State}

def leave_at_arrow(b, st, tok, o):
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, Head.tail_at(st, Head.kind_of(tok)), True{}, o)
        : {Head.onward(st, tok, _) == Head.onward(st, tok, True{}) : Head.State}
      {==}

# LAW: a state at the `->` of a return type is inside a header
law arrow_is_inside:
  for st: Head.State
  for o: {Head.tail_at(st, Lex.TArrow{}) == True{} : Bool}
  {Laws.outside(st) == False{} : Bool}

def arrow_is_inside(st, o):
  match st:
    case Head.Out{}:
      Empty.absurd({True{} == False{} : Bool}, FT.inert.false_true(o))
    case Head.In{_wk, _glued, _pv, _brk, _sp, _depth, _wide, _tail}:
      {==}

# an `->` token
def arrow(t: String, l: U32, c: U32) -> Lex.Tok:
  Lex.Tok{Lex.TArrow{}, t, l, c}

# LAW: inside a header, a token either ends the rewriting or is gone past
law inside_leaves:
  for st: Head.State
  for +tok: Lex.Tok
  for +rest: List<&2, Lex.Tok>
  for e: {Laws.outside(st) == False{} : Bool}
  {Head.on_mark(st, tok, rest) == Head.leave(Head.stops(st, tok, rest), st, tok) : Head.State}

def inside_leaves(st, tok, rest, e):
  match st:
    case Head.Out{}:
      Empty.absurd({Head.on_mark(Head.Out{}, tok, rest)
        == Head.leave(Head.stops(Head.Out{}, tok, rest), Head.Out{}, tok) : Head.State},
        FT.inert.false_true(Equal.sym(Bool, True{}, False{}, e)))
    case Head.In{_wk, _glued, _pv, _brk, _sp, _depth, _wide, _tail}:
      {==}

# LAW: at that `->`, whether the pass stops is what `over` says of the rest
law arrow_step:
  for +t: String
  for +l: U32
  for +c: U32
  for +rest: List<&2, Lex.Tok>
  for +st: Head.State
  for +o: {Head.tail_at(st, Lex.TArrow{}) == True{} : Bool}
  {Head.on_mark(st, Lex.Tok{Lex.TArrow{}, t, l, c}, rest)
    == Lazy.either(Head.State, Head.over(rest, Head.onward(st, Lex.Tok{Lex.TArrow{}, t, l, c}, True{})),
      _y => Head.Out{}, _n => Head.onward(st, Lex.Tok{Lex.TArrow{}, t, l, c}, True{})) : Head.State}

def arrow_step(t, l, c, rest, st, o):
  +tok = arrow(t, l, c)
  +wide = Head.over(rest, Head.onward(st, tok, True{}))
  %Equal.sym(Head.State, Head.on_mark(st, tok, rest), Head.leave(Head.stops(st, tok, rest), st, tok),
      inside_leaves(st, tok, rest, arrow_is_inside(st, o)))
    : {_ == Lazy.either(Head.State, wide, _y => Head.Out{}, _n => Head.onward(st, tok, True{})) : Head.State}
  %Equal.sym(Bool, Head.tail_at(st, Lex.TArrow{}), True{}, o)
    : {Head.leave(Lazy.either(Bool, _, _u => wide, _v => Head.ends(Lex.TArrow{}, Head.depth_of(st))), st, tok)
      == Lazy.either(Head.State, wide, _y => Head.Out{}, _n => Head.onward(st, tok, True{})) : Head.State}
  leave_at_arrow(wide, st, tok, o)

# LAW: after that `->` the pass, if it goes on, is past it
law arrow_tail:
  for st: Head.State
  for +tok: Lex.Tok
  for o: {Head.tail_at(st, Lex.TArrow{}) == True{} : Bool}
  {Laws.at_tail(Head.onward(st, tok, True{})) == True{} : Bool}

def arrow_tail(st, _tok, o):
  match st:
    case Head.Out{}:
      o
    case Head.In{_wk, _glued, _pv, _brk, _sp, _depth, _wide, tail}:
      match tail:
        case True{}:
          {==}
        case False{}:
          {==}

# LAW: what is written from that `->` on is the gap, the `->`, and the rest
# from the state after it
law arrow_written:
  for +t: String
  for +l: U32
  for +c: U32
  for +rest: List<&2, Lex.Tok>
  for +st: Head.State
  for +after: Head.State
  for n: {Head.on_mark(st, Lex.Tok{Lex.TArrow{}, t, l, c}, rest) == after : Head.State}
  {Head.heads.go(Lex.Tok{Lex.TArrow{}, t, l, c} <> rest, st)
    == List.append(&2, Lex.Tok, Head.gap.toks(Head.gap_at(st, Lex.Tok{Lex.TArrow{}, t, l, c})),
      Lex.Tok{Lex.TArrow{}, t, l, c} <> Head.heads.go(rest, after)) : List<&2, Lex.Tok>}

def arrow_written(t, l, c, rest, st, after, n):
  Equal.cong(Head.State, List<&2, Lex.Tok>,
    z => List.append(&2, Lex.Tok, Head.gap.toks(Head.gap_at(st, Lex.Tok{Lex.TArrow{}, t, l, c})),
      Lex.Tok{Lex.TArrow{}, t, l, c} <> Head.heads.go(rest, z)),
    Head.on_mark(st, Lex.Tok{Lex.TArrow{}, t, l, c}, rest), after, n)

# LAW: the state after that `->`, once `over` has said
law arrow_judged:
  for +b: Bool
  for +t: String
  for +l: U32
  for +c: U32
  for +rest: List<&2, Lex.Tok>
  for +st: Head.State
  for +o: {Head.tail_at(st, Lex.TArrow{}) == True{} : Bool}
  for e: {Head.over(rest, Head.onward(st, Lex.Tok{Lex.TArrow{}, t, l, c}, True{})) == b : Bool}
  {Head.on_mark(st, Lex.Tok{Lex.TArrow{}, t, l, c}, rest)
    == Lazy.either(Head.State, b, _y => Head.Out{}, _n => Head.onward(st, Lex.Tok{Lex.TArrow{}, t, l, c}, True{}))
    : Head.State}

def arrow_judged(b, t, l, c, rest, st, o, e):
  %e : {Head.on_mark(st, Lex.Tok{Lex.TArrow{}, t, l, c}, rest)
    == Lazy.either(Head.State, _, _y => Head.Out{}, _n => Head.onward(st, Lex.Tok{Lex.TArrow{}, t, l, c}, True{}))
    : Head.State}
  arrow_step(t, l, c, rest, st, o)

def Laws.wide_return_type_kept(t, l, c, rest, st, o, e):
  arrow_written(t, l, c, rest, st, Head.Out{}, arrow_judged(True{}, t, l, c, rest, st, o, e))

def Laws.other_return_type_joined(t, l, c, rest, st, o, e):
  arrow_written(t, l, c, rest, st, Head.onward(st, Lex.Tok{Lex.TArrow{}, t, l, c}, True{}),
    arrow_judged(False{}, t, l, c, rest, st, o, e))

def Laws.joined_return_type_fits(t, l, c, rest, st, o, e):
  %e : {Laws.wider(Head.heads.go(rest, Head.onward(st, Lex.Tok{Lex.TArrow{}, t, l, c}, True{})),
      Head.wide_of(Head.onward(st, Lex.Tok{Lex.TArrow{}, t, l, c}, True{})),
      Head.depth_of(Head.onward(st, Lex.Tok{Lex.TArrow{}, t, l, c}, True{}))) == _ : Bool}
  Equal.sym(Bool, Head.over(rest, Head.onward(st, Lex.Tok{Lex.TArrow{}, t, l, c}, True{})),
    Laws.wider(Head.heads.go(rest, Head.onward(st, Lex.Tok{Lex.TArrow{}, t, l, c}, True{})),
      Head.wide_of(Head.onward(st, Lex.Tok{Lex.TArrow{}, t, l, c}, True{})),
      Head.depth_of(Head.onward(st, Lex.Tok{Lex.TArrow{}, t, l, c}, True{}))),
    Laws.over_measures_written(rest, Head.onward(st, Lex.Tok{Lex.TArrow{}, t, l, c}, True{}),
      arrow_tail(st, Lex.Tok{Lex.TArrow{}, t, l, c}, o)))
