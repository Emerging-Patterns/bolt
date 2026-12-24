# proofs of laws/RenameKeepsMeanings.bend
import Base
import ../src/lazy/lazy.bend as Lazy
import ../src/lsp/nav.bend as Nav
import ../src/lsp/proto.bend as Proto
import ../src/lsp/server.bend as Server
import ../src/syntax/bind.bend as Bind
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree
import ../laws/RenameKeepsMeanings.bend as Laws
import ./lemmas/InertTextFacts.bend as M1
import ./lemmas/WordStep.bend as M2

def Laws.rename_refuses_non_names(c, at, text, uri, name, new, h):
  Equal.cong(Bool, Server.Answer, z => Server.rename.named(z, c, at, text, uri, name, new), Nav.is_name(new),
    False{}, h)

def Laws.rename_refuses_clashes(c, at, text, uri, name, new, h, k):
  %Equal.sym(Bool, Nav.is_name(new), True{}, h) : {Server.rename.named(_, c, at, text, uri, name, new)
    == Server.Refusal{"-32803",
      "`" ++ new ++ "` already names something where `" ++ name ++ "` is used, or cannot stand there"} : Server.Answer}
  Equal.cong(Bool, Server.Answer, z => Server.rename.edit(z, c, at, uri, name, new), Nav.keeps(text, at, name, new),
    False{}, k)

def Laws.rename_edits_the_rest(c, at, text, uri, name, new, h, k):
  %Equal.sym(Bool, Nav.is_name(new), True{}, h) : {Server.rename.named(_, c, at, text, uri, name, new)
    == Server.Answer{Proto.rename(c, uri, name, new, at)} : Server.Answer}
  Equal.cong(Bool, Server.Answer, z => Server.rename.edit(z, c, at, uri, name, new), Nav.keeps(text, at, name, new),
    True{}, k)

# an and that stops at a False holds when both sides do
law rn.both:
  for a: Bool
  for -b: Bool
  for e: {Lazy.and_then(a, _u => b) == True{} : Bool}
  {Bool.and(a, b) == True{} : Bool}

def rn.both(a, _b, e):
  match a:
    case True{}:
      e
    case False{}:
      e

# positions told the same are equal
law rn.same:
  for ps: List<&2, Bind.Pos>
  for qs: List<&2, Bind.Pos>
  for e: {Nav.same(ps, qs) == True{} : Bool}
  {ps == qs : List<&2, Bind.Pos>}

def rn.same(ps, qs, e):
  match ps qs:
    case Nil{} Nil{}:
      {==}
    case Con{Bind.Pos{+l, +c}, +pt} Con{Bind.Pos{+m, +d}, +qt}:
      +hd = Bool.and(U32.is_eq(l, m), U32.is_eq(c, d))
      +b = rn.both(hd, Nav.same(pt, qt), e)
      +h = M1.inert.and_l(hd, Nav.same(pt, qt), b)
      %M2.ws.eq(l, m, M1.inert.and_l(U32.is_eq(l, m), U32.is_eq(c, d), h)) :
        {Bind.Pos{l, c} <> pt == Bind.Pos{_, d} <> qt : List<&2, Bind.Pos>}
      %M2.ws.eq(c, d, M1.inert.and_r(U32.is_eq(l, m), U32.is_eq(c, d), h)) :
        {Bind.Pos{l, c} <> pt == Bind.Pos{l, _} <> qt : List<&2, Bind.Pos>}
      %rn.same(pt, qt, M1.inert.and_r(hd, Nav.same(pt, qt), b)) :
        {Bind.Pos{l, c} <> pt == Bind.Pos{l, c} <> _ : List<&2, Bind.Pos>}
      {==}
    case Nil{} Con{_q, _qt}:
      Empty.absurd({[] == _q <> _qt : List<&2, Bind.Pos>}, M1.inert.false_true(e))
    case Con{_p, _pt} Nil{}:
      Empty.absurd({_p <> _pt == [] : List<&2, Bind.Pos>}, M1.inert.false_true(e))

def Laws.keeps_finds_the_same(text, at, name, new, h):
  rn.same(at, Nav.again(at, Bind.of_tree(Tree.of_tokens(Nav.swap(Lex.tokens(text), at, name, new)), [])), h)

def Laws.swap_leaves_other_names(k, t, l, c, rest, at, name, new, h):
  Equal.cong(Bool, List<&2, Lex.Tok>,
    z => Nav.swap.tok(Lazy.and_then(z, _u => Nav.placed(at, l, c)), Lex.Tok{k, t, l, c}, new)
      <> Nav.swap(rest, at, name, new), String.eq(t, name), False{}, h)

def Laws.swap_renames(k, t, l, c, rest, at, name, new, h, m):
  %Equal.sym(Bool, String.eq(t, name), True{}, h) :
    {Nav.swap.tok(Lazy.and_then(_, _u => Nav.placed(at, l, c)), Lex.Tok{k, t, l, c}, new)
      <> Nav.swap(rest, at, name, new)
    == Lex.Tok{Lex.refine_name(new), new, l, c} <> Nav.swap(rest, at, name, new) : List<&2, Lex.Tok>}
  Equal.cong(Bool, List<&2, Lex.Tok>,
    z => Nav.swap.tok(z, Lex.Tok{k, t, l, c}, new) <> Nav.swap(rest, at, name, new), Nav.placed(at, l, c), True{}, m)
