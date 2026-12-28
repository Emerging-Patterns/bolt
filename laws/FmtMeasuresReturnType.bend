# `bolt format` joins the lines of a def header's return type onto the line
# of its `)` only when no line it then writes, up to the header's `:`, is
# wider than 120 columns, counted as `space` counts them
# (laws/SpaceReportsBlanksAndWidth.bend). Otherwise the return type is left
# as it was written, line breaks and all, with its `->` on the `)` line,
# which is all `wrap` asks of it. So formatting does not turn a return type
# that broke to fit into a line `space` reports.
#
# What is measured is what is written: the width the pass works out before
# it decides is that of the very tokens it then writes.
#
# Not covered: a parameter that breaks across lines is joined however wide
# it gets. `wrap` reports it while it breaks, so there is no layout of it
# that both rules pass.
#
# also rests on: laws/FmtChangesOnlyBlankSpace.bend
# (heads_pass_other_tokens: outside a header a token is written as it is)
import Base
import ../src/fmt.bend as Fmt
import ../src/fmt/head.bend as Head
import ../src/lazy/lazy.bend as Lazy
import ../src/rules/style/space.bend as Space
import ../src/rules/style/wrap.bend as Wrap
import ../src/syntax/lex.bend as Lex

# is a line of these tokens wider than 120, up to the first `:` outside every
# bracket? wide: how wide the line they go on with is. depth: how many
# brackets are open
def wider(toks: List<&2, Lex.Tok>, +wide: U32, +depth: U32) -> Bool:
  match toks:
    case Nil{}:
      False{}
    case Con{Lex.Tok{+k, +t, _l, _c}, +rest}:
      +more = (wide + Space.width_of(k, t) : U32)
      Lazy.either(Bool, Fmt.is_newline(k), _a => wider(rest, 0, depth),
        _b => Lazy.either(Bool, Fmt.is_space(k), _c => wider(rest, more, depth),
          _d => Lazy.either(Bool, U32.is_gt(more, 120), _e => True{},
            _f => Lazy.either(Bool, Head.ends(k, depth), _g => False{},
              _h => wider(rest, more, Head.depth.after(k, depth))))))

# how wide the line is after these tokens, when they go on with one `wide`
# wide
def ran(toks: List<&2, Lex.Tok>, wide: U32) -> U32:
  match toks:
    case Nil{}:
      wide
    case Con{Lex.Tok{+k, t, _l, _c}, rest}:
      ran(rest, Lazy.either(U32, Fmt.is_newline(k), _a => 0, _b => (wide + Space.width_of(k, t) : U32)))

# is a state inside a header, past the `->` of its return type?
def at_tail(st: Head.State) -> Bool:
  match st:
    case Head.Out{}:
      False{}
    case Head.In{_wk, _glued, _pv, _brk, _sp, _depth, _wide, tail}:
      tail

# is the pass outside a header?
def outside(st: Head.State) -> Bool:
  match st:
    case Head.Out{}:
      True{}
    case other:
      False{}

# LAW: a header starts as wide as its `def`
law width_from_def:
  for +l: U32
  for +c: U32
  {Head.wide_of(Head.entered(Lex.Tok{Lex.TKey{}, "def", l, c}))
    == ran([Lex.Tok{Lex.TKey{}, "def", l, c}], 0) : U32}

# LAW: and at each token of it the pass knows how wide the line it writes is:
# as wide as the blank space written before the token leaves it, and the
# token
law width_carried:
  for st: Head.State
  for +k: Lex.TokKind
  for +t: String
  for +l: U32
  for +c: U32
  for tail: Bool
  for e: {outside(st) == False{} : Bool}
  {Head.wide_of(Head.onward(st, Lex.Tok{k, t, l, c}, tail))
    == (ran(Head.gap.toks(Head.gap_at(st, Lex.Tok{k, t, l, c})), Head.wide_of(st)) + Space.width_of(k, t) : U32) : U32}

# LAW: past the `->`, what `over` measures is what the pass writes: it says
# whether a line of it is wider than 120
law over_measures_written:
  for toks: List<&2, Lex.Tok>
  for +st: Head.State
  for +e: {at_tail(st) == True{} : Bool}
  {Head.over(toks, st) == wider(Head.heads.go(toks, st), Head.wide_of(st), Head.depth_of(st)) : Bool}

# LAW: right after the `)` that ends a header's parameter list, a `->` opens
# its return type
law arrow_opens_tail:
  for +wk: Wrap.Walk
  for +glued: Bool
  for +pv: Head.Prev
  for +brk: Bool
  for +sp: String
  for +depth: U32
  for +wide: U32
  for +l: U32
  for +c: U32
  for e: {Head.act_of(wk, Lex.Tok{Lex.TClose{}, ")", l, c}, glued) == Wrap.AEnd{} : Wrap.Act}
  {Head.tail_at(
      Head.onward(Head.In{wk, glued, pv, brk, sp, depth, wide, False{}}, Lex.Tok{Lex.TClose{}, ")", l, c}, False{}),
      Lex.TArrow{}) == True{} : Bool}

# LAW: blank space between the two does not change that, nor does a line
# break
law blanks_keep_arrow:
  for st: Head.State
  for t: String
  for k: Lex.TokKind
  for e: {Head.tail_at(st, k) == True{} : Bool}
  {Bool.and(Head.tail_at(Head.on_space(st, t), k), Head.tail_at(Head.on_line(st), k)) == True{} : Bool}

# LAW: at that `->`, a return type that would make a line wider than 120 is
# left as it is written: the pass is outside the header from there on
law wide_return_type_kept:
  for +t: String
  for +l: U32
  for +c: U32
  for +rest: List<&2, Lex.Tok>
  for +st: Head.State
  for +o: {Head.tail_at(st, Lex.TArrow{}) == True{} : Bool}
  for e: {Head.over(rest, Head.onward(st, Lex.Tok{Lex.TArrow{}, t, l, c}, True{})) == True{} : Bool}
  {Head.heads.go(Lex.Tok{Lex.TArrow{}, t, l, c} <> rest, st)
    == List.append(&2, Lex.Tok, Head.gap.toks(Head.gap_at(st, Lex.Tok{Lex.TArrow{}, t, l, c})),
      Lex.Tok{Lex.TArrow{}, t, l, c} <> Head.heads.go(rest, Head.Out{})) : List<&2, Lex.Tok>}

# LAW: any other is joined: the pass goes on, past the `->`
law other_return_type_joined:
  for +t: String
  for +l: U32
  for +c: U32
  for +rest: List<&2, Lex.Tok>
  for +st: Head.State
  for +o: {Head.tail_at(st, Lex.TArrow{}) == True{} : Bool}
  for e: {Head.over(rest, Head.onward(st, Lex.Tok{Lex.TArrow{}, t, l, c}, True{})) == False{} : Bool}
  {Head.heads.go(Lex.Tok{Lex.TArrow{}, t, l, c} <> rest, st)
    == List.append(&2, Lex.Tok, Head.gap.toks(Head.gap_at(st, Lex.Tok{Lex.TArrow{}, t, l, c})),
      Lex.Tok{Lex.TArrow{}, t, l, c} <> Head.heads.go(rest, Head.onward(st, Lex.Tok{Lex.TArrow{}, t, l, c}, True{})))
    : List<&2, Lex.Tok>}

# LAW: and then no line written up to the header's `:` is wider than 120
law joined_return_type_fits:
  for +t: String
  for +l: U32
  for +c: U32
  for +rest: List<&2, Lex.Tok>
  for +st: Head.State
  for +o: {Head.tail_at(st, Lex.TArrow{}) == True{} : Bool}
  for e: {Head.over(rest, Head.onward(st, Lex.Tok{Lex.TArrow{}, t, l, c}, True{})) == False{} : Bool}
  {wider(Head.heads.go(rest, Head.onward(st, Lex.Tok{Lex.TArrow{}, t, l, c}, True{})),
      Head.wide_of(Head.onward(st, Lex.Tok{Lex.TArrow{}, t, l, c}, True{})),
      Head.depth_of(Head.onward(st, Lex.Tok{Lex.TArrow{}, t, l, c}, True{}))) == False{} : Bool}
