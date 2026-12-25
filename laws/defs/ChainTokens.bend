# the tokens a tree holds, in order, as law vocabulary: what a rewrite of the
# tree has to keep. bolt never calls any of it
import Base
import ../../src/syntax/lex.bend as Lex
import ../../src/syntax/tree.bend as Tree

# a group's open bracket, unless it is empty: no one wrote that one
def opened(tok: Lex.Tok) -> List<&2, Lex.Tok>:
  match tok:
    case Lex.Tok{_k, "", _l, _c}:
      []
    case other:
      [other]

# a group's close bracket, when it has one
def closed(close: Maybe<&2, Lex.Tok>) -> List<&2, Lex.Tok>:
  match close:
    case Some{tok}:
      [tok]
    case None{}:
      []

# the tokens of a tree, in order
def written(n: Tree.Node) -> List<&2, Lex.Tok>:
  match n:
    case Tree.Leaf{tok}:
      [tok]
    case Tree.Group{open, kids, close}:
      List.append(&2, Lex.Tok, opened(open), List.append(&2, Lex.Tok, written(kids), closed(close)))
    case Tree.Stmt{_kind, kids, body}:
      List.append(&2, Lex.Tok, written(kids), written(body))
    case Tree.NNil{}:
      []
    case Tree.NCons{h, rest}:
      List.append(&2, Lex.Tok, written(h), written(rest))
