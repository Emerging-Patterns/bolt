# proofs of laws/GlyphReportsNumberedChars.bend
import Base
import ../src/finding.bend as F
import ../src/paths.bend as Paths
import ../src/role.bend as Role
import ../src/lazy/lazy.bend as Lazy
import ../src/syntax/lex.bend as Lex
import ../src/rules/tokens.bend as T
import ../src/rules/suspicious/empty.bend as Empty
import ../src/rules/style/numeral.bend as Numeral
import ../src/rules/style/glyph.bend as Glyph
import ../laws/GlyphReportsNumberedChars.bend as Laws
import ../laws/RoleLawFileNamed.bend as L1
import ./lemmas/RoleLawFilePicked.bend as M1
import ./lemmas/LawFileExemptions.bend as M2

# glyph: the walk adds one finding exactly where a token opens a char with a
# literal; the shape is read off its three tokens, each test from one
# hypothesis.

# a finding is added exactly when the token opens a char
law gl.hit:
  for none: Bool
  for -ds: String
  for -path: String
  for -l: U32
  for -c: U32
  for -more: List<&2, F.Finding>
  for -m: Nat
  for ih: {List.length(&2, F.Finding, more) == m : Nat}
  {List.length(&2, F.Finding, Glyph.hit.go(none, ds, path, l, c, more)) == Bool.pick(Nat, none, m, 1n+m) : Nat}

def gl.hit(none, _ds, _path, _l, _c, more, m, ih):
  match none:
    case True{}:
      ih
    case False{}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, F.Finding, more), m, ih)

def Laws.glyph_counts(toks, path, skip):
  match toks:
    case Nil{}:
      {==}
    case Con{Lex.Tok{+k, +t, l, c}, +rest}:
      +sk = Empty.item(k, t, rest, skip)
      gl.hit(String.is_empty(Glyph.found(sk, k, t, rest)), Glyph.found(sk, k, t, rest), path, l, c,
        Glyph.walk(rest, path, sk), Laws.numbered(rest, sk), Laws.glyph_counts(rest, path, sk))

def Laws.glyph_cites_char(_ds, _path, _l, _c):
  {==}

def Laws.glyph_exempt(path, _text, toks, _tree, _bound, _items, e):
  %Equal.sym(Bool, Paths.is_law_file(path), True{}, e) : {Lazy.stop(List<&2, F.Finding>, _, [],
    _u => Glyph.walk(T.sig(toks), path, False{})) == Nil{}
    : List<&2, F.Finding>}
  {==}

def Laws.role_glyph(path, _text, toks, _tree, _bound, _items):
  Equal.cong(Bool, List<&2, F.Finding>,
    z => Lazy.stop(List<&2, F.Finding>, z, [], _u => Glyph.walk(T.sig(toks), path, False{})),
    Role.is_law_file(Role.of_path(path)), Paths.is_law_file(path),
    L1.role_law_file_named(path))

def Laws.role_glyph_exempt(r, e, path, _text, toks, _tree, _bound, _items):
  M2.ex.stop(Role.is_law_file(r), e, _u => Glyph.walk(T.sig(toks), path, False{}))

def Laws.found_skips_proofs(_k, _t, _rest):
  {==}

def Laws.found_needs_chr(k, t, rest, e):
  s = Equal.sym(Bool, Glyph.named(k, t), False{}, e)
  %s : {Glyph.found.go(_, rest) == "" : String}
  {==}

def Laws.found_reads_after_chr(_rest):
  {==}

def Laws.named_skips_string(_t):
  {==}

def Laws.named_skips_comment(_t):
  {==}

# a number token in digits is its text
law gl.literal:
  for +t: String
  for d: {Numeral.digits(t) == True{} : Bool}
  {Numeral.literal(Lex.TNum{}, t) == t : String}

def gl.literal(t, d):
  s = Equal.sym(Bool, Numeral.digits(t), True{}, d)
  %s : {Bool.pick(String, _, t, "") == t : String}
  {==}

# the digits a number token gives, by whether its char has a literal
law gl.code:
  for +t: String
  for d: {Numeral.digits(t) == True{} : Bool}
  {Glyph.code(Lex.TNum{}, t) == Bool.pick(String, String.is_empty(Glyph.text(t)), "", t) : String}

def gl.code(t, d):
  Equal.cong(String, String, z => Bool.pick(String, String.is_empty(Glyph.text(z)), "", z),
    Numeral.literal(Lex.TNum{}, t), t, gl.literal(t, d))

def Laws.at_reads_number(_l1, _c1, t2, _l2, _c2, _l3, _c3, _rest, d, e):
  Equal.trans(String, Glyph.code(Lex.TNum{}, t2), Bool.pick(String, String.is_empty(Glyph.text(t2)), "", t2), t2,
    gl.code(t2, d),
    Equal.cong(Bool, String, z => Bool.pick(String, z, "", t2), String.is_empty(Glyph.text(t2)), False{}, e))

def Laws.at_needs_literal(_l1, _c1, t2, _l2, _c2, _l3, _c3, _rest, d, e):
  Equal.trans(String, Glyph.code(Lex.TNum{}, t2), Bool.pick(String, String.is_empty(Glyph.text(t2)), "", t2), "",
    gl.code(t2, d),
    Equal.cong(Bool, String, z => Bool.pick(String, z, "", t2), String.is_empty(Glyph.text(t2)), True{}, e))

# with no digits there is nothing, braces or not
law gl.go_empty:
  for ok: Bool
  {Numeral.at.go(ok, "") == "" : String}

def gl.go_empty(ok):
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.at_needs_number(k1, t1, _l1, _c1, _t2, _l2, _c2, k3, t3, _l3, _c3, _rest):
  gl.go_empty(Bool.and(String.eq(Empty.code(k1, t1), "{"), String.eq(Empty.code(k3, t3), "}")))

def Laws.at_needs_closing_brace(_l1, _c1, t2, _l2, _c2, k3, t3, _l3, _c3, _rest, e):
  Equal.cong(Bool, String, z => Numeral.at.go(z, Glyph.code(Lex.TNum{}, t2)), String.eq(Empty.code(k3, t3), "}"),
    False{}, e)

def Laws.at_needs_opening_brace(k1, t1, _l1, _c1, t2, _l2, _c2, _l3, _c3, _rest, e):
  Equal.cong(Bool, String, z => Numeral.at.go(Bool.and(z, True{}), Glyph.code(Lex.TNum{}, t2)),
    String.eq(Empty.code(k1, t1), "{"), False{}, e)

# what a code shows, its escape and its printable test in hand
law gl.shown:
  for +n: U32
  for +esc: String
  for +pr: Bool
  for e: {Glyph.escaped(n) == esc : String}
  for p: {Glyph.plain(n) == pr : Bool}
  {Glyph.shown(n) == Glyph.shown.go(String.is_empty(esc), esc, pr, n) : String}

def gl.shown(n, esc, pr, e, p):
  Equal.trans(String, Glyph.shown(n), Glyph.shown.go(String.is_empty(esc), esc, Glyph.plain(n), n),
    Glyph.shown.go(String.is_empty(esc), esc, pr, n),
    Equal.cong(String, String, z => Glyph.shown.go(String.is_empty(z), z, Glyph.plain(n), n), Glyph.escaped(n), esc, e),
    Equal.cong(Bool, String, z => Glyph.shown.go(String.is_empty(esc), esc, z, n), Glyph.plain(n), pr, p))

def Laws.shown_holds_char(n, e, p):
  gl.shown(n, "", True{}, e, p)

def Laws.shown_takes_escape(n, e):
  Equal.cong(Bool, String, z => Glyph.shown.go(z, Glyph.escaped(n), Glyph.plain(n), n),
    String.is_empty(Glyph.escaped(n)), False{}, e)

def Laws.shown_leaves_unprintable(n, e, p):
  gl.shown(n, "", False{}, e, p)
