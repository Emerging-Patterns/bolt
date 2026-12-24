# The scan of a text for the lines that start inside a string
# (Outline.inside.text) finds what the text's tokens say (Outline.inside).
# The scan moves as the lexer does, so at every char its flags are those of
# the tokens cut so far and of the one still open.
import Base
import ../../src/lazy/lazy.bend as Lazy
import ../../src/syntax/lex.bend as Lex
import ../../src/syntax/outline.bend as Outline
import ./LexAndTreeFacts.bend as M1

# the flags of tokens held last first
def sc.toks(toks: List<&2, Lex.Tok>) -> List<&2, Bool>:
  match toks:
    case Nil{}:
      []
    case Con{Lex.Tok{k, t, _l, _c}, rest}:
      Outline.breaks(t, Lex.is_str(k), sc.toks(rest))

# the flags of a lexer's state: its tokens', then the open one's
def sc.flags(st: Lex.St) -> List<&2, Bool>:
  match st:
    case Lex.St{_m, k, _l, _c, _sl, _sc, buf, toks}:
      Outline.breaks(M1.rword(buf), Lex.is_str(k), sc.toks(toks))

# the scan that stands where a lexer's state does
def sc.of(st: Lex.St) -> Outline.Scan:
  match st:
    case Lex.St{m, +k, l, c, sl, sc, buf, toks}:
      Outline.Scan{m, Lex.is_str(k), Outline.breaks(M1.rword(buf), Lex.is_str(k), sc.toks(toks))}

# the flags of tokens put back in order
law sc.rev:
  for xs: List<&2, Lex.Tok>
  for +ys: List<&2, Lex.Tok>
  {Outline.inside.go(List.reverse.go(&2, Lex.Tok, xs, ys), []) == Outline.inside.go(ys, sc.toks(xs)) : List<&2, Bool>}

def sc.rev(xs, ys):
  match xs:
    case Nil{}:
      {==}
    case Con{Lex.Tok{+k, +t, +l, +c}, +rest}:
      sc.rev(rest, Lex.Tok{k, t, l, c} <> ys)

# one more char at the end of a text leaves its flag last
law sc.last:
  for a: String
  for +c: Char
  for +s: Bool
  for +acc: List<&2, Bool>
  {Outline.breaks(String.append(a, SCon{c, SNil{}}), s, acc)
    == Bool.pick(List<&2, Bool>, Lex.is_newline(c), s <> Outline.breaks(a, s, acc), Outline.breaks(a, s,
      acc)) : List<&2, Bool>}

def sc.last(a, c, s, acc):
  match a:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      sc.last(t, c, s, Bool.pick(List<&2, Bool>, U32.is_eq(Char.to_u32(h), 10), s <> acc, acc))

# neither of two kinds a string's, nor is the one picked
law sc.pick:
  for b: Bool
  for +x: Lex.TokKind
  for +y: Lex.TokKind
  for ex: {Lex.is_str(x) == False{} : Bool}
  for ey: {Lex.is_str(y) == False{} : Bool}
  {Lex.is_str(Bool.pick(Lex.TokKind, b, x, y)) == False{} : Bool}

def sc.pick(b, _x, _y, ex, ey):
  match b:
    case True{}:
      ex
    case False{}:
      ey

# a name's whole kind is no string's
law sc.name:
  for +t: String
  {Lex.is_str(Lex.refine_name(t)) == False{} : Bool}

def sc.name(t):
  +up = Bool.pick(Lex.TokKind, Lex.upper_first(String.to_list(t)), Lex.TUpper{}, Lex.TName{})
  +wild = Bool.pick(Lex.TokKind, String.eq(t, "_"), Lex.TWild{}, up)
  +dot = Bool.pick(Lex.TokKind, String.contains(t, "."), Lex.TDotted{}, wild)
  sc.pick(Lex.is_keyword(t), Lex.TKey{}, dot, {==},
    sc.pick(String.contains(t, "."), Lex.TDotted{}, wild, {==},
      sc.pick(String.eq(t, "_"), Lex.TWild{}, up, {==},
        sc.pick(Lex.upper_first(String.to_list(t)), Lex.TUpper{}, Lex.TName{}, {==}, {==}))))

# an operator's whole kind is no string's
law sc.op:
  for +t: String
  {Lex.is_str(Lex.refine_op(t)) == False{} : Bool}

def sc.op(t):
  +all = Bool.or(String.eq(t, "@"), Bool.or(String.eq(t, "@+"), String.eq(t, "@-")))
  +k7 = Bool.pick(Lex.TokKind, String.eq(t, "&"), Lex.TAmp{}, Lex.TOp{})
  +k6 = Bool.pick(Lex.TokKind, all, Lex.TAll{}, k7)
  +k5 = Bool.pick(Lex.TokKind, String.eq(t, "=>"), Lex.TLam{}, k6)
  +k4 = Bool.pick(Lex.TokKind, String.eq(t, "->"), Lex.TArrow{}, k5)
  +k3 = Bool.pick(Lex.TokKind, String.eq(t, "<-"), Lex.TBind{}, k4)
  +k2 = Bool.pick(Lex.TokKind, String.eq(t, "="), Lex.TEq{}, k3)
  sc.pick(String.eq(t, ":"), Lex.TColon{}, k2, {==},
    sc.pick(String.eq(t, "="), Lex.TEq{}, k3, {==},
      sc.pick(String.eq(t, "<-"), Lex.TBind{}, k4, {==},
        sc.pick(String.eq(t, "->"), Lex.TArrow{}, k5, {==},
          sc.pick(String.eq(t, "=>"), Lex.TLam{}, k6, {==},
            sc.pick(all, Lex.TAll{}, k7, {==},
              sc.pick(String.eq(t, "&"), Lex.TAmp{}, Lex.TOp{}, {==}, {==})))))))

# a token's whole kind is a string's exactly when the kind it began with is
law sc.kind:
  for k: Lex.TokKind
  for +t: String
  {Lex.is_str(Lex.refine(k, t)) == Lex.is_str(k) : Bool}

def sc.kind(k, t):
  match k:
    case Lex.TName{}:
      sc.name(t)
    case Lex.TOp{}:
      sc.op(t)
    case Lex.TUpper{}:
      {==}
    case Lex.TDotted{}:
      {==}
    case Lex.TWild{}:
      {==}
    case Lex.TKey{}:
      {==}
    case Lex.TNum{}:
      {==}
    case Lex.TStr{}:
      {==}
    case Lex.TChar{}:
      {==}
    case Lex.TComment{}:
      {==}
    case Lex.TSpace{}:
      {==}
    case Lex.TNewline{}:
      {==}
    case Lex.TColon{}:
      {==}
    case Lex.TEq{}:
      {==}
    case Lex.TBind{}:
      {==}
    case Lex.TArrow{}:
      {==}
    case Lex.TLam{}:
      {==}
    case Lex.TAll{}:
      {==}
    case Lex.TAmp{}:
      {==}
    case Lex.TOpen{}:
      {==}
    case Lex.TClose{}:
      {==}
    case Lex.TComma{}:
      {==}

# the open token flushed, the flags stay
law sc.flush:
  for +k: Lex.TokKind
  for +sl: U32
  for +sc: U32
  for buf: List<&2, Char>
  for +toks: List<&2, Lex.Tok>
  {sc.toks(Lex.flush(k, sl, sc, buf, toks))
    == Outline.breaks(M1.rword(buf), Lex.is_str(k), sc.toks(toks)) : List<&2, Bool>}

def sc.flush(k, _sl, _sc, buf, toks):
  match buf:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +w = Lex.word(c <> rest)
      %Equal.sym(Bool, Lex.is_str(Lex.refine(k, w)), Lex.is_str(k), sc.kind(k, w)) :
        {Outline.breaks(w, _, sc.toks(toks)) == Outline.breaks(M1.rword(c <> rest), Lex.is_str(k), sc.toks(toks))
          : List<&2, Bool>}
      Equal.cong(String, List<&2, Bool>, z => Outline.breaks(z, Lex.is_str(k), sc.toks(toks)), w, M1.rword(c <> rest),
        M1.rword.word(c <> rest))

# one char: the scan stands where the lexer's state does, whether the char
# goes on with the open token or starts one
law sc.step.at:
  for on: Bool
  for +c: Char
  for +m: Lex.Mode
  for +k: Lex.TokKind
  for +l: U32
  for +cl: U32
  for +l0: U32
  for +c0: U32
  for +sl: U32
  for +sc: U32
  for +buf: List<&2, Char>
  for +toks: List<&2, Lex.Tok>
  for +m1: Lex.Mode
  for +m2: Lex.Mode
  for +k2: Lex.TokKind
  {Outline.Scan{Bool.pick(Lex.Mode, on, m1, m2), Bool.pick(Bool, on, Lex.is_str(k), Lex.is_str(k2)),
      Bool.pick(List<&2, Bool>, Lex.is_newline(c),
        Bool.pick(Bool, on, Lex.is_str(k), Lex.is_str(k2)) <> sc.flags(Lex.St{m, k, l, cl, sl, sc, buf, toks}),
        sc.flags(Lex.St{m, k, l, cl, sl, sc, buf, toks}))}
    == sc.of(Lazy.either(Lex.St, on, _u => Lex.St{m1, k, l, cl, sl, sc, c <> buf, toks},
      _v => Lex.St{m2, k2, l, cl, l0, c0, [c], Lex.flush(k, sl, sc, buf, toks)})) : Outline.Scan}

def sc.step.at(on, c, _m, k, _l, _cl, _l0, _c0, sl, sc, buf, toks, m1, m2, k2):
  match on:
    case True{}:
      Equal.cong(List<&2, Bool>, Outline.Scan, z => Outline.Scan{m1, Lex.is_str(k), z},
        Bool.pick(List<&2, Bool>, Lex.is_newline(c),
          Lex.is_str(k) <> Outline.breaks(M1.rword(buf), Lex.is_str(k), sc.toks(toks)),
          Outline.breaks(M1.rword(buf), Lex.is_str(k), sc.toks(toks))),
        Outline.breaks(String.append(M1.rword(buf), SCon{c, SNil{}}), Lex.is_str(k), sc.toks(toks)),
        Equal.sym(List<&2, Bool>, Outline.breaks(String.append(M1.rword(buf), SCon{c, SNil{}}), Lex.is_str(k),
          sc.toks(toks)),
          Bool.pick(List<&2, Bool>, Lex.is_newline(c),
            Lex.is_str(k) <> Outline.breaks(M1.rword(buf), Lex.is_str(k), sc.toks(toks)),
            Outline.breaks(M1.rword(buf), Lex.is_str(k), sc.toks(toks))),
          sc.last(M1.rword(buf), c, Lex.is_str(k), sc.toks(toks))))
    case False{}:
      Equal.cong(List<&2, Bool>, Outline.Scan,
        z => Outline.Scan{m2, Lex.is_str(k2), Bool.pick(List<&2, Bool>, Lex.is_newline(c), Lex.is_str(k2) <> z, z)},
        Outline.breaks(M1.rword(buf), Lex.is_str(k), sc.toks(toks)), sc.toks(Lex.flush(k, sl, sc, buf, toks)),
        Equal.sym(List<&2, Bool>, sc.toks(Lex.flush(k, sl, sc, buf, toks)),
          Outline.breaks(M1.rword(buf), Lex.is_str(k), sc.toks(toks)), sc.flush(k, sl, sc, buf, toks)))

# one char moves the scan to where the lexer's step goes
law sc.step:
  for +c: Char
  for st: Lex.St
  {Outline.scan.step(c, sc.of(st)) == sc.of(Lex.step(c, st)) : Outline.Scan}

def sc.step(c, st):
  match st:
    case Lex.St{+m, +k, +l, +cl, +sl, +sc, +buf, +toks}:
      +cls = Lex.classify(c)
      +nl = Lex.is_newline(c)
      sc.step.at(Lex.continues(m, cls), c, m, k, Bool.pick(U32, nl, (l + 1 : U32), l),
        Bool.pick(U32, nl, 0, (cl + 1 : U32)), l, cl, sl, sc, buf, toks, Lex.after(m, cls), Lex.begin.mode(cls),
        Lex.begin.kind(cls))

# every char: the scan of a text ends where the lexer does
law sc.run:
  for s: String
  for +st: Lex.St
  {Outline.scan(s, sc.of(st)) == sc.of(Lex.run(String.to_list(s), st)) : Outline.Scan}

def sc.run(s, st):
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +rest}:
      %Equal.sym(Outline.Scan, Outline.scan.step(c, sc.of(st)), sc.of(Lex.step(c, st)), sc.step(c, st)) :
        {Outline.scan(rest, _) == sc.of(Lex.run(String.to_list(rest), Lex.step(c, st))) : Outline.Scan}
      sc.run(rest, Lex.step(c, st))

# a finished lexer's flags are its tokens'
law sc.end:
  for st: Lex.St
  {Outline.scan.flags(sc.of(st)) == Outline.inside(Lex.finish(st)) : List<&2, Bool>}

def sc.end(st):
  match st:
    case Lex.St{_m, +k, _l, _c, +sl, +sc, +buf, +toks}:
      +got = Outline.breaks(M1.rword(buf), Lex.is_str(k), sc.toks(toks))
      +all = Lex.flush(k, sl, sc, buf, toks)
      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => False{} <> List.reverse(&2, Bool, z), got,
        Outline.inside.go(List.reverse(&2, Lex.Tok, all), []),
        Equal.sym(List<&2, Bool>, Outline.inside.go(List.reverse(&2, Lex.Tok, all), []), got,
          Equal.trans(List<&2, Bool>, Outline.inside.go(List.reverse(&2, Lex.Tok, all), []), sc.toks(all), got,
            sc.rev(all, []), sc.flush(k, sl, sc, buf, toks))))

# the lines of a text that start inside a string, scanned, are its tokens'
law sc.inside:
  for +s: String
  {Outline.inside.text(s) == Outline.inside(Lex.tokens(s)) : List<&2, Bool>}

def sc.inside(s):
  +st0 = {Lex.St{Lex.Fresh{}, Lex.TSpace{}, 0, 0, 0, 0, [], []} : Lex.St}
  +end = Lex.run(String.to_list(s), st0)
  Equal.trans(List<&2, Bool>, Outline.scan.flags(Outline.scan(s, sc.of(st0))), Outline.scan.flags(sc.of(end)),
    Outline.inside(Lex.finish(end)),
    Equal.cong(Outline.Scan, List<&2, Bool>, Outline.scan.flags, Outline.scan(s, sc.of(st0)), sc.of(end),
      sc.run(s, st0)), sc.end(end))

# a text outlined without lexing it has the items its tokens give
law sc.items:
  for +s: String
  {Outline.of_text(s) == Outline.of_tokens(s, Lex.tokens(s)) : List<&2, Outline.Item>}

def sc.items(s):
  Equal.cong(List<&2, Bool>, List<&2, Outline.Item>,
    z => Outline.finish(Outline.run(String.lines(s), Outline.St{Outline.Top{}, 0, [], []}, z)),
    Outline.inside.text(s), Outline.inside(Lex.tokens(s)), sc.inside(s))
