# The language server renames a name only to a name, and only when every name
# in the document goes on meaning what it did: with the new name in place the
# binder finds exactly the positions it found before bound together, so none
# is lost to another binder of the new name and no use of another is taken
# in. Anything else is refused, and the document is not touched.
#
# What a name means is the binder's reading (laws/BinderReadsBindingForms.bend
# and the files beside it); a form the binder does not read is not looked at
# here either. Only the open document is read: a file that imports a renamed
# def is not edited, and is not checked.
import Base
import ../src/lsp/enc.bend as Enc
import ../src/lsp/nav.bend as Nav
import ../src/lsp/proto.bend as Proto
import ../src/lsp/server.bend as Server
import ../src/syntax/bind.bend as Bind
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree

# LAW: a new name that is not one name, or is a keyword, is refused with
# InvalidParams
law rename_refuses_non_names:
  for c: Enc.Cols
  for +at: List<&2, Bind.Pos>
  for text: String
  for uri: String
  for +name: String
  for +new: String
  for h: {Nav.is_name(new) == False{} : Bool}
  {Server.rename.of(c, Nav.Sites{True{}, at}, text, uri, name, new)
    == Server.Refusal{"-32602", "`" ++ new ++ "` is not a name"} : Server.Answer}

# LAW: one that would change what a name means is refused with RequestFailed
law rename_refuses_clashes:
  for c: Enc.Cols
  for +at: List<&2, Bind.Pos>
  for text: String
  for uri: String
  for +name: String
  for +new: String
  for h: {Nav.is_name(new) == True{} : Bool}
  for k: {Nav.keeps(text, at, name, new) == False{} : Bool}
  {Server.rename.of(c, Nav.Sites{True{}, at}, text, uri, name, new)
    == Server.Refusal{"-32803",
      "`" ++ new ++ "` already names something where `" ++ name ++ "` is used, or cannot stand there"} : Server.Answer}

# LAW: any other is the edits at the name's positions
law rename_edits_the_rest:
  for +c: Enc.Cols
  for +at: List<&2, Bind.Pos>
  for text: String
  for +uri: String
  for +name: String
  for +new: String
  for h: {Nav.is_name(new) == True{} : Bool}
  for k: {Nav.keeps(text, at, name, new) == True{} : Bool}
  {Server.rename.of(c, Nav.Sites{True{}, at}, text, uri, name, new)
    == Server.Answer{Proto.rename(c, uri, name, new, at)} : Server.Answer}

# LAW: a rename that keeps every meaning is one after which the binder finds
# the same positions, in the same order
law keeps_finds_the_same:
  for +text: String
  for +at: List<&2, Bind.Pos>
  for +name: String
  for +new: String
  for h: {Nav.keeps(text, at, name, new) == True{} : Bool}
  {at == Nav.again(at, Bind.of_tree(Tree.of_tokens(Nav.swap(Lex.tokens(text), at, name, new)), []))
    : List<&2, Bind.Pos>}

# LAW: a token of another name stays as it is
law swap_leaves_other_names:
  for k: Lex.TokKind
  for +t: String
  for +l: U32
  for +c: U32
  for rest: List<&2, Lex.Tok>
  for +at: List<&2, Bind.Pos>
  for +name: String
  for +new: String
  for h: {String.eq(t, name) == False{} : Bool}
  {Nav.swap(Lex.Tok{k, t, l, c} <> rest, at, name, new) == Lex.Tok{k, t, l, c} <> Nav.swap(rest, at, name, new)
    : List<&2, Lex.Tok>}

# LAW: a token of the name at one of the positions is the new name, where it
# was
law swap_renames:
  for k: Lex.TokKind
  for +t: String
  for +l: U32
  for +c: U32
  for rest: List<&2, Lex.Tok>
  for +at: List<&2, Bind.Pos>
  for +name: String
  for +new: String
  for h: {String.eq(t, name) == True{} : Bool}
  for m: {Nav.placed(at, l, c) == True{} : Bool}
  {Nav.swap(Lex.Tok{k, t, l, c} <> rest, at, name, new)
    == Lex.Tok{Lex.refine_name(new), new, l, c} <> Nav.swap(rest, at, name, new) : List<&2, Lex.Tok>}
