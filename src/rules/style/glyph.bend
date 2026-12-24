# rule glyph: a `Char` written as its number where a literal says it. Among
# the significant tokens (spaces, newlines and comments dropped): `Chr`, `{`,
# a number written in decimal digits alone, and `}`, right after one another,
# where the number is a printable ASCII char (32 to 126), a tab, a newline or
# a carriage return. One finding, on the `Chr`.
#
# `Chr{10}` is `'\n'` and `Chr{65}` is `'A'`: the same value, in a term and
# in a pattern (`case Chr{10}:` is `case '\n':`). The number makes the
# reader look the char up.
#
# Left alone: any other number (`Chr{0}`, `Chr{27}`, `Chr{233}`: no plain
# literal, or one a reader cannot tell apart from its neighbours), a `Chr` of
# anything but digits (`Chr{n}`, `Chr{(n + 48 : U32)}`), a qualified name,
# and the shape written inside a string or a comment. A LAWS.bend or a
# PROOF.bend is exempt, and so is a `law` and a def that is a proof in any
# file, as for `numeral` (src/rules/style/numeral.bend).
import Base
import ../../src.bend as Src
import ../../paths.bend as Paths
import ../../role.bend as Role
import ../../lazy/lazy.bend as Lazy
import ../../finding.bend as F
import ../../syntax/lex.bend as Lex
import ../tokens.bend as T
import ../suspicious/empty.bend as Empty
import ./numeral.bend as Numeral

# the escape a char literal writes for a code: tab, newline, return, `'` and
# the backslash; "" for a code that has none here
def escaped(+n: U32) -> String:
  Bool.pick(String, U32.is_eq(n, 9), "\\t",
    Bool.pick(String, U32.is_eq(n, 10), "\\n",
      Bool.pick(String, U32.is_eq(n, 13), "\\r",
        Bool.pick(String, U32.is_eq(n, 39), "\\'", Bool.pick(String, U32.is_eq(n, 92), "\\\\", "")))))

# is a code a printable ASCII char, the space included?
def plain(+n: U32) -> Bool:
  Bool.and(U32.is_ge(n, 32), U32.is_lt(n, 127))

# what stands between the quotes of a code's literal: its escape, or the
# char itself when it is printable, or ""
def shown.go(none: Bool, esc: String, print: Bool, n: U32) -> String:
  match none print:
    case False{} _:
      esc
    case True{} True{}:
      String.from_list([Chr{n}])
    case True{} False{}:
      ""

# what stands between the quotes of a code's literal; "" when it has none
def shown(+n: U32) -> String:
  +esc = escaped(n)
  shown.go(String.is_empty(esc), esc, plain(n), n)

# what a number read shows; "" when it is no `U32`
def read(m: Maybe<&2, U32>) -> String:
  match m:
    case None{}:
      ""
    case Some{+n}:
      shown(n)

# what the literal for some digits holds between its quotes; "" for none
def text(ds: String) -> String:
  read(U32.read(ds))

# a number token in digits alone whose char has a literal: its digits; ""
# for anything else
def code(k: Lex.TokKind, t: String) -> String:
  +ds = Numeral.literal(k, t)
  Bool.pick(String, String.is_empty(text(ds)), "", ds)

# the tokens after a `Chr`: `{`, such a number and `}`? Then its digits, ""
# for any other shape
def at(toks: List<&2, Lex.Tok>) -> String:
  match toks:
    case Con{Lex.Tok{k1, t1, _l1, _c1}, Con{Lex.Tok{k2, t2, _l2, _c2}, Con{Lex.Tok{k3, t3, _l3, _c3}, _rest}}}:
      Numeral.at.go(Bool.and(String.eq(Empty.code(k1, t1), "{"), String.eq(Empty.code(k3, t3), "}")), code(k2, t2))
    case _other:
      ""

# the name `Chr`?
def named(k: Lex.TokKind, t: String) -> Bool:
  match k:
    case Lex.TUpper{}:
      String.eq(t, "Chr")
    case _other:
      False{}

# the digits of the char a token opens, if it is a `Chr`
def found.go(name: Bool, rest: List<&2, Lex.Tok>) -> String:
  match name:
    case True{}:
      at(rest)
    case False{}:
      ""

# the digits of a token's char, outside a law and a def that is a proof
def found(skip: Bool, k: Lex.TokKind, t: String, rest: List<&2, Lex.Tok>) -> String:
  match skip:
    case True{}:
      ""
    case False{}:
      found.go(named(k, t), rest)

# what a finding says: the number, and the literal for it
def say(+ds: String) -> String:
  +lit = "'" ++ text(ds) ++ "'"
  "Chr{" ++ ds ++ "} is the Char literal " ++ lit ++ "; write " ++ lit ++ "."

# the finding on a `Chr`, over its three chars
def cite(ds: String, path: String, l: U32, c: U32) -> F.Finding:
  F.Finding{path, l, c, 3, "glyph", say(ds)}

# a finding when there are digits, before the rest
def hit.go(none: Bool, ds: String, path: String, l: U32, c: U32, more: List<&2, F.Finding>) -> List<&2, F.Finding>:
  match none:
    case True{}:
      more
    case False{}:
      cite(ds, path, l, c) <> more

# the finding a token makes, if any, before the rest
def hit(+ds: String, path: String, l: U32, c: U32, more: List<&2, F.Finding>) -> List<&2, F.Finding>:
  hit.go(String.is_empty(ds), ds, path, l, c, more)

# every such char among the tokens, in order; skip says whether the tokens
# so far sit in a law or a def that is a proof
def walk(toks: List<&2, Lex.Tok>, +path: String, skip: Bool) -> List<&2, F.Finding>:
  match toks:
    case Nil{}:
      Nil{}
    case Con{Lex.Tok{+k, +t, l, c}, +rest}:
      +sk = Empty.item(k, t, rest, skip)
      hit(found(sk, k, t, rest), path, l, c, walk(rest, path, sk))

# the rule
def check(s: Src.Src) -> List<&2, F.Finding>:
  Src.Src{+path, _text, toks, _tree, _bound, _items} = s
  Lazy.stop(List<&2, F.Finding>, Paths.is_law_file(path), [], _u => walk(T.sig(toks), path, False{}))

# the rule, told the file's role (src/role.bend): a law or proof file is
# skipped
def check.role(r: Role.Role, s: Src.Src) -> List<&2, F.Finding>:
  Src.Src{path, _text, toks, _tree, _bound, _items} = s
  Lazy.stop(List<&2, F.Finding>, Role.is_law_file(r), [], _u => walk(T.sig(toks), path, False{}))
