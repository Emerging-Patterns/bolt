# A case's body reads the same on the case's line as on the line below it.
# bolt's tree keeps `case P{t, w}: body` as one statement, and the binder used
# to read what follows the `:` as the type of a `x : T` is read, which is no
# term: in
#
#     case Tuple{table, word}: table[i] <- word
#
# the word after the `<-` was bound to nothing, and so was the y of a body
# `y => f(y)` or `@y: A -> B(y)`. Before the binder walks a tree
# (read_joined, laws/BinderReadsLinesThatGoOn.bend), what follows a case's
# first `:` on its line is made a statement under the case: a let when the tree
# reads a line of those tokens as one, else a term. No token is lost, added
# or moved.
#
# Internal behavior of src/syntax/bind.bend, not interface.
import Base
import ../src/syntax/bind.bend as Bind
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree
import ./defs/ChainTokens.bend as D1

# Law vocabulary, down to the LAWs: bolt never calls any of it.

# a `:`
def colon(t: String, l: U32, c: U32) -> Tree.Node:
  Tree.Leaf{Lex.Tok{Lex.TColon{}, t, l, c}}

# is a node anything but a `:`?
def other(n: Tree.Node) -> Bool:
  match n:
    case Tree.Leaf{Lex.Tok{Lex.TColon{}, _t, _l, _c}}:
      False{}
    case _other:
      True{}

# is it a chain with no `:` of its own? What a case holds before its `:`
def patterns(n: Tree.Node) -> Bool:
  match n:
    case Tree.NNil{}:
      True{}
    case Tree.NCons{h, rest}:
      Bool.and(other(h), patterns(rest))
    case _other:
      False{}

# is the statement a let?
def is_let(k: Tree.StmtKind) -> Bool:
  match k:
    case Tree.SLet{}:
      True{}
    case _other:
      False{}

# is the statement no case?
def no_case(k: Tree.StmtKind) -> Bool:
  match k:
    case Tree.SCase{}:
      False{}
    case _other:
      True{}

# LAW: the tree so made holds the same tokens in the same order
law inlined_keeps_tokens:
  for +root: Tree.Node
  {D1.written(Bind.inlined(root)) == D1.written(root) : List<&2, Lex.Tok>}

# LAW: every statement is read so, however deep, the ones under it first
law every_statement:
  for k: Tree.StmtKind
  for +kids: Tree.Node
  for body: Tree.Node
  for rest: Tree.Node
  {Bind.inlined(Tree.NCons{Tree.Stmt{k, kids, body}, rest})
    == Tree.NCons{Bind.inlined.stmt(k, kids, Bind.inlined(body)), Bind.inlined(rest)} : Tree.Node}

# LAW: what follows a case's first `:` is the statement under the case, with
# the lines under the case under it
law body_goes_under:
  for +pats: Tree.Node
  for +t: String
  for +l: U32
  for +c: U32
  for +h: Tree.Node
  for +more: Tree.Node
  for +body: Tree.Node
  for e: {patterns(pats) == True{} : Bool}
  {Bind.inlined.stmt(Tree.SCase{}, Bind.scopes.join(pats, Tree.NCons{colon(t, l, c), Tree.NCons{h, more}}), body)
    == Tree.Stmt{Tree.SCase{}, Bind.scopes.join(pats, Tree.NCons{colon(t, l, c), Tree.NNil{}}),
      Tree.NCons{Tree.Stmt{Bind.inlined.kind(Tree.classify(Tree.NCons{h, more})), Tree.NCons{h, more}, body},
        Tree.NNil{}}}
    : Tree.Node}

# LAW: that statement is a let when the tree reads such a line as one, and a
# term when not
law let_or_term:
  for k: Tree.StmtKind
  {Bind.inlined.kind(k) == Bool.pick(Tree.StmtKind, is_let(k), Tree.SLet{}, Tree.STerm{}) : Tree.StmtKind}

# LAW: a case whose line ends at its `:` stands as it is
law body_below:
  for +pats: Tree.Node
  for +t: String
  for +l: U32
  for +c: U32
  for +body: Tree.Node
  for e: {patterns(pats) == True{} : Bool}
  {Bind.inlined.stmt(Tree.SCase{}, Bind.scopes.join(pats, Tree.NCons{colon(t, l, c), Tree.NNil{}}), body)
    == Tree.Stmt{Tree.SCase{}, Bind.scopes.join(pats, Tree.NCons{colon(t, l, c), Tree.NNil{}}), body} : Tree.Node}

# LAW: so does one with no `:` (half-written)
law no_colon:
  for +pats: Tree.Node
  for +body: Tree.Node
  for e: {patterns(pats) == True{} : Bool}
  {Bind.inlined.stmt(Tree.SCase{}, pats, body) == Tree.Stmt{Tree.SCase{}, pats, body} : Tree.Node}

# LAW: and any statement that is no case
law others_stand:
  for k: Tree.StmtKind
  for +kids: Tree.Node
  for +body: Tree.Node
  for e: {no_case(k) == True{} : Bool}
  {Bind.inlined.stmt(k, kids, body) == Tree.Stmt{k, kids, body} : Tree.Node}
