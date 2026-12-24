# `glyph` reports exactly one finding, on the `Chr` token, for each char
# written as its number where a literal says it, among a file's significant
# tokens, outside a law and a def that is a proof, and none for anything
# else; in a law file or a proof file none at all, so told a file's role by
# its name it finds what it finds.
#
# The shape. The name `Chr`, `{`, a number token whose text is decimal digits
# and nothing else, and `}`, right after one another, where the number is a
# printable ASCII char (32 to 126), a tab, a newline or a carriage return. The
# finding shows the literal: the char itself in quotes, or its escape.
#
# Not a law here: that bend reads the literal shown as that char. It rests on
# how bend reads a char literal; all 98 were compared once on bend 2.0.41.
# Not proved either: that no comment or string changes a finding (the rule
# reads the significant tokens' kinds and the texts of code tokens only;
# laws/CodeRulesIgnoreCommentsAndStrings.bend does not list it).
import Base
import ../src/finding.bend as F
import ../src/paths.bend as Paths
import ../src/role.bend as Role
import ../src/src.bend as Src
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree
import ../src/syntax/bind.bend as Bind
import ../src/syntax/outline.bend as Outline
import ../src/rules/suspicious/empty.bend as Empty
import ../src/rules/style/numeral.bend as Numeral
import ../src/rules/style/glyph.bend as Glyph

# how many tokens open a char with a literal, a token in a law or a def
# that is a proof (Empty.item) aside
def numbered(toks: List<&2, Lex.Tok>, skip: Bool) -> Nat:
  match toks:
    case Nil{}:
      0n
    case Con{Lex.Tok{+k, +t, _l, _c}, +rest}:
      +sk = Empty.item(k, t, rest, skip)
      +m = numbered(rest, sk)
      Bool.pick(Nat, String.is_empty(Glyph.found(sk, k, t, rest)), m, 1n+m)

# LAW: over any tokens, the rule reports one finding for each token that
# opens a char with a literal, and none for any other
law glyph_counts:
  for toks: List<&2, Lex.Tok>
  for +path: String
  for skip: Bool
  {List.length(&2, F.Finding, Glyph.walk(toks, path, skip)) == numbered(toks, skip) : Nat}

# LAW: the finding sits on the `Chr`, over its three chars, and names the
# literal: what the number shows, in quotes
law glyph_cites_char:
  for +ds: String
  for path: String
  for l: U32
  for c: U32
  {Glyph.cite(ds, path, l, c) == F.Finding{path, l, c, 3, "glyph",
    "Chr{" ++ ds ++ "} is the Char literal " ++ ("'" ++ Glyph.text(ds) ++ "'") ++ "; write "
      ++ ("'" ++ Glyph.text(ds) ++ "'") ++ "."} : F.Finding}

# LAW: the rule reports nothing in a LAWS.bend or a PROOF.bend, whatever the
# source holds
law glyph_exempt:
  for +path: String
  for text: String
  for toks: List<&2, Lex.Tok>
  for tree: Tree.Node
  for bound: Bind.Bound
  for items: List<&2, Outline.Item>
  for e: {Paths.is_law_file(path) == True{} : Bool}
  {Glyph.check(Src.Src{path, text, toks, tree, bound, items}) == Nil{} : List<&2, F.Finding>}

# LAW: told a file's role by its name, the rule finds what it finds
law role_glyph:
  for +path: String
  for +text: String
  for +toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for +bound: Bind.Bound
  for +items: List<&2, Outline.Item>
  {Glyph.check.role(Role.of_path(path), Src.Src{path, text, toks, tree, bound, items})
    == Glyph.check(Src.Src{path, text, toks, tree, bound, items}) : List<&2, F.Finding>}

# LAW: told a law file's or a proof file's role, it reports nothing
law role_glyph_exempt:
  for r: Role.Role
  for e: {Role.is_law_file(r) == True{} : Bool}
  for +path: String
  for +text: String
  for +toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for +bound: Bind.Bound
  for +items: List<&2, Outline.Item>
  {Glyph.check.role(r, Src.Src{path, text, toks, tree, bound, items}) == Nil{} : List<&2, F.Finding>}

# LAW: in a law or a def that is a proof no token opens one
law found_skips_proofs:
  for k: Lex.TokKind
  for t: String
  for rest: List<&2, Lex.Tok>
  {Glyph.found(True{}, k, t, rest) == "" : String}

# LAW: outside them, a token that is no `Chr` opens none
law found_needs_chr:
  for k: Lex.TokKind
  for t: String
  for rest: List<&2, Lex.Tok>
  for e: {Glyph.named(k, t) == False{} : Bool}
  {Glyph.found(False{}, k, t, rest) == "" : String}

# LAW: and a `Chr` opens what the tokens after it give
law found_reads_after_chr:
  for rest: List<&2, Lex.Tok>
  {Glyph.found(False{}, Lex.TUpper{}, "Chr", rest) == Glyph.at(rest) : String}

# LAW: a string that says `Chr` is no `Chr`
law named_skips_string:
  for t: String
  {Glyph.named(Lex.TStr{}, t) == False{} : Bool}

# LAW: nor is a comment that does
law named_skips_comment:
  for t: String
  {Glyph.named(Lex.TComment{}, t) == False{} : Bool}

# LAW: `{`, a number in digits whose char has a literal, `}`: its digits
law at_reads_number:
  for l1: U32
  for c1: U32
  for +t2: String
  for l2: U32
  for c2: U32
  for l3: U32
  for c3: U32
  for rest: List<&2, Lex.Tok>
  for d: {Numeral.digits(t2) == True{} : Bool}
  for e: {String.is_empty(Glyph.text(t2)) == False{} : Bool}
  {Glyph.at(Lex.Tok{Lex.TOpen{}, "{", l1, c1} <> Lex.Tok{Lex.TNum{}, t2, l2, c2} <> Lex.Tok{Lex.TClose{}, "}", l3, c3}
      <> rest)
    == t2 : String}

# LAW: a number whose char has none (`Chr{0}`) is left alone
law at_needs_literal:
  for l1: U32
  for c1: U32
  for +t2: String
  for l2: U32
  for c2: U32
  for l3: U32
  for c3: U32
  for rest: List<&2, Lex.Tok>
  for d: {Numeral.digits(t2) == True{} : Bool}
  for e: {String.is_empty(Glyph.text(t2)) == True{} : Bool}
  {Glyph.at(Lex.Tok{Lex.TOpen{}, "{", l1, c1} <> Lex.Tok{Lex.TNum{}, t2, l2, c2} <> Lex.Tok{Lex.TClose{}, "}", l3, c3}
      <> rest)
    == "" : String}

# LAW: a name there is no number: `Chr{n}` builds a char from a value
law at_needs_number:
  for k1: Lex.TokKind
  for t1: String
  for l1: U32
  for c1: U32
  for +t2: String
  for l2: U32
  for c2: U32
  for k3: Lex.TokKind
  for t3: String
  for l3: U32
  for c3: U32
  for rest: List<&2, Lex.Tok>
  {Glyph.at(Lex.Tok{k1, t1, l1, c1} <> Lex.Tok{Lex.TName{}, t2, l2, c2} <> Lex.Tok{k3, t3, l3, c3}
      <> rest)
    == "" : String}

# LAW: when something other than `}` follows the number, nothing
law at_needs_closing_brace:
  for l1: U32
  for c1: U32
  for +t2: String
  for l2: U32
  for c2: U32
  for k3: Lex.TokKind
  for t3: String
  for l3: U32
  for c3: U32
  for rest: List<&2, Lex.Tok>
  for e: {String.eq(Empty.code(k3, t3), "}") == False{} : Bool}
  {Glyph.at(Lex.Tok{Lex.TOpen{}, "{", l1, c1} <> Lex.Tok{Lex.TNum{}, t2, l2, c2} <> Lex.Tok{k3, t3, l3, c3}
      <> rest)
    == "" : String}

# LAW: and when no `{` comes first, nothing
law at_needs_opening_brace:
  for k1: Lex.TokKind
  for t1: String
  for l1: U32
  for c1: U32
  for +t2: String
  for l2: U32
  for c2: U32
  for l3: U32
  for c3: U32
  for rest: List<&2, Lex.Tok>
  for e: {String.eq(Empty.code(k1, t1), "{") == False{} : Bool}
  {Glyph.at(Lex.Tok{k1, t1, l1, c1} <> Lex.Tok{Lex.TNum{}, t2, l2, c2} <> Lex.Tok{Lex.TClose{}, "}", l3, c3}
      <> rest)
    == "" : String}

# LAW: a printable char with no escape is shown as itself: the literal holds
# the very char the number names
law shown_holds_char:
  for +n: U32
  for e: {Glyph.escaped(n) == "" : String}
  for p: {Glyph.plain(n) == True{} : Bool}
  {Glyph.shown(n) == String.from_list([Chr{n}]) : String}

# LAW: a char with an escape is shown as its escape
law shown_takes_escape:
  for +n: U32
  for e: {String.is_empty(Glyph.escaped(n)) == False{} : Bool}
  {Glyph.shown(n) == Glyph.escaped(n) : String}

# LAW: and any other char is not shown, so it is not reported
law shown_leaves_unprintable:
  for +n: U32
  for e: {Glyph.escaped(n) == "" : String}
  for p: {Glyph.plain(n) == False{} : Bool}
  {Glyph.shown(n) == "" : String}
