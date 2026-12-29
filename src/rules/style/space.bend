# rule space: trailing whitespace, a tab, or a line over 120 characters. The
# width counts a string literal as two characters: a long message or a test
# fixture does not make a line hard to read, code does. A comment counts at
# its full width. An import line has no width: it cannot be broken, and its
# length is its path's and alias's. Expectation trailers (`#|` lines) are data
# and exempt from the width only: trailing whitespace on a `#|` line is still reported. A tab
# is reported wherever it sits, inside a string literal included. A line
# with both trailing whitespace and a tab is reported once, for the
# whitespace.
import Base
import ../../src.bend as Src
import ../../finding.bend as F
import ../../syntax/lex.bend as Lex
import ../../lazy/lazy.bend as Lazy

# is there a tab among the chars? hit: a char before these was one
def has_tab.go(cs: List<&2, Char>, hit: Bool) -> Bool:
  match cs hit:
    case _cs True{}:
      True{}
    case Nil{} False{}:
      False{}
    case Con{c, t} False{}:
      has_tab.go(t, Char.is_eq(c, '\t'))

# is there a tab among the chars?
def has_tab(cs: List<&2, Char>) -> Bool:
  has_tab.go(cs, False{})

# does the line end in whitespace?
def trailing(cs: List<&2, Char>) -> Bool:
  match cs:
    case Nil{}:
      False{}
    case Con{c, Nil{}}:
      Char.is_space(c)
    case Con{c, t}:
      trailing(t)

# a token's share of its line's width; a `#|` trailer line counts nothing
def width_of(k: Lex.TokKind, +t: String) -> U32:
  match k:
    case Lex.TStr{}:
      2
    case Lex.TNewline{}:
      0
    case Lex.TComment{}:
      Bool.pick(U32, String.starts_with(t, "#|"), 0, U32.from_nat(String.length(t)))
    case other:
      U32.from_nat(String.length(t))

# a finding when the width is over 120
def too_wide(+width: U32, +path: String, +n: U32, +more: List<&2, F.Finding>) -> List<&2, F.Finding>:
  Bool.pick(List<&2, F.Finding>, U32.is_gt(width, 120),
    F.Finding{path, n, 120, 0, "space", "Line is longer than 120 characters."} <> more, more)

# one pass over the tokens: a newline closes a line's width
def widths(toks: List<&2, Lex.Tok>, +path: String, +n: U32, +acc: U32) -> List<&2, F.Finding>:
  match toks:
    case Nil{}:
      too_wide(acc, path, n, [])
    case Con{Lex.Tok{Lex.TNewline{}, t, l, c}, rest}:
      too_wide(acc, path, n, widths(rest, path, (n + 1 : U32), 0))
    case Con{Lex.Tok{k, t, l, c}, rest}:
      +w = width_of(k, t)
      widths(rest, path, n, (acc + w : U32))

# the tokens with every import line cut to its newline, so the width counts
# no import; start is whether the token opens its line, and cutting whether
# it is on an import line
def unimported(toks: List<&2, Lex.Tok>, start: Bool, cutting: Bool) -> List<&2, Lex.Tok>:
  match toks:
    case Nil{}:
      Nil{}
    case Con{Lex.Tok{Lex.TNewline{}, t, l, c}, rest}:
      Lex.Tok{Lex.TNewline{}, t, l, c} <> unimported(rest, True{}, False{})
    case Con{Lex.Tok{k, +t, l, c}, +rest}:
      +cuts = Bool.or(cutting, Bool.and(start, String.eq(t, "import")))
      Lazy.either(List<&2, Lex.Tok>, cuts, _u => unimported(rest, False{}, True{}),
        _v => Lex.Tok{k, t, l, c} <> unimported(rest, False{}, False{}))

def check.line(+path: String, +n: U32, +cs: List<&2, Char>, +more: List<&2, F.Finding>) -> List<&2, F.Finding>:
  Lazy.either(List<&2, F.Finding>, trailing(cs),
    _u => F.Finding{path, n, (U32.from_nat(List.length(&2, Char, cs)) - 1 : U32), 1, "space",
      "Line has trailing whitespace."} <> more,
    _v => Bool.pick(List<&2, F.Finding>, has_tab(cs),
      F.Finding{path, n, 0, 1, "space", "Line contains a tab; indent with spaces."} <> more, more))

def check.go(lines: List<&2, String>, +path: String, +n: U32) -> List<&2, F.Finding>:
  match lines:
    case Nil{}:
      Nil{}
    case Con{line, rest}:
      check.line(path, n, String.to_list(line), check.go(rest, path, (n + 1 : U32)))

# the rule
def check(s: Src.Src) -> List<&2, F.Finding>:
  Src.Src{+path, text, toks, tree, bound, items} = s
  List.append(&2, F.Finding, check.go(String.lines(text), path, 0),
    widths(unimported(toks, True{}, False{}), path, 0, 0))
