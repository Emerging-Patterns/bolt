# What a pattern or an arrow type binds reaches every line it is written on.
# bolt's tree makes a statement of each line outside a bracket, and what one
# statement binds ends with it (laws/BinderResolvesInnermostFirst.bend), so
# `@x: A ->` with `B(x)` on the next line left that x bound to nothing, and
# so did
#
#     case P{a, b}
#       P{c, d}:
#
# for the c and the d of the case's body. Before the binder walks a tree, the
# lines of one such statement are made one: a term whose line ends in `->` or
# `&` with the term after it, a `for` whose line does with the term under it,
# and a case that holds no `:` with the lines
# after it through the first that does. No token is lost, added or moved, so
# whatever the lines are, the binder reads the same source.
#
# Read as before: every other statement, a case with no `:` anywhere after it
# (half-written), and a let whose value or type goes on over several lines.
# Internal behavior of src/syntax/bind.bend, not interface.
import Base
import ../src/syntax/bind.bend as Bind
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree
import ./defs/ChainTokens.bend as D1
import ./defs/TokenKinds.bend as D2

# Law vocabulary, down to the LAWs: bolt never calls any of it.

# a statement put before others
def before(k: Tree.StmtKind, kids: Tree.Node, body: Tree.Node, rest: Tree.Node) -> Tree.Node:
  Tree.NCons{Tree.Stmt{k, kids, body}, rest}

# LAW: the binder makes such lines one before it walks a tree, and then puts
# each case's one-line body under it (laws/BinderReadsOneLineCases.bend)
law read_joined:
  for +root: Tree.Node
  for lines: List<&2, String>
  {Bind.of_tree(root, lines)
    == Bind.finish(Bind.out_of(Bind.walk(Bind.scoped(Bind.inlined(Bind.joined(root))), Bind.MBlock{}, [],
      Bind.names_of(Bind.items(root, []), Bind.aliases(root, [])), Bind.Out{[], [], []})), lines) : Bind.Bound}

# LAW: the tree so made holds the same tokens in the same order
law joined_keeps_tokens:
  for +root: Tree.Node
  {D1.written(Bind.joined(root)) == D1.written(root) : List<&2, Lex.Tok>}

# LAW: statements are joined from the last to the first, inside out, so a
# line may go on to one that goes on itself
law read_from_the_last:
  for k: Tree.StmtKind
  for +kids: Tree.Node
  for +body: Tree.Node
  for +rest: Tree.Node
  {Bind.joined(before(k, kids, body, rest)) == Bind.joined.stmt(k, kids, Bind.joined(body), Bind.joined(rest))
    : Tree.Node}

# LAW: a line goes on when its last token is `->` or `&`
law open_ends:
  for k: Lex.TokKind
  {Bind.joined.open(k) == D2.kinds.among(k, [Lex.TArrow{}, Lex.TAmp{}]) : Bool}

# LAW: a term that ends so is one with the term after it
law term_goes_on:
  for +kids: Tree.Node
  for +line: Tree.Node
  for +below: Tree.Node
  for +rest: Tree.Node
  for e: {Bind.joined.open(Bind.plan.last(kids)) == True{} : Bool}
  {Bind.joined.stmt(Tree.STerm{}, kids, Tree.NNil{}, before(Tree.STerm{}, line, below, rest))
    == before(Tree.STerm{}, Bind.scopes.join(kids, line), below, rest) : Tree.Node}

# LAW: a term that does not stands alone
law term_ends:
  for +kids: Tree.Node
  for +body: Tree.Node
  for +rest: Tree.Node
  for e: {Bind.joined.open(Bind.plan.last(kids)) == False{} : Bool}
  {Bind.joined.stmt(Tree.STerm{}, kids, body, rest) == before(Tree.STerm{}, kids, body, rest) : Tree.Node}

# LAW: a `for` that ends so is one with the term under it; what is under that
# line, and then what follows it, is under the `for`
law for_goes_on:
  for +kids: Tree.Node
  for +line: Tree.Node
  for +below: Tree.Node
  for +more: Tree.Node
  for +rest: Tree.Node
  for e: {Bind.joined.open(Bind.plan.last(kids)) == True{} : Bool}
  {Bind.joined.stmt(Tree.SFor{}, kids, before(Tree.STerm{}, line, below, more), rest)
    == before(Tree.SFor{}, Bind.scopes.join(kids, line), Bind.scopes.join(below, more), rest) : Tree.Node}

# LAW: a `for` that does not stands alone
law for_ends:
  for +kids: Tree.Node
  for +body: Tree.Node
  for +rest: Tree.Node
  for e: {Bind.joined.open(Bind.plan.last(kids)) == False{} : Bool}
  {Bind.joined.stmt(Tree.SFor{}, kids, body, rest) == before(Tree.SFor{}, kids, body, rest) : Tree.Node}

# LAW: a case that holds its `:` stands alone
law case_ends:
  for +kids: Tree.Node
  for +body: Tree.Node
  for +rest: Tree.Node
  for e: {Bind.joined.colon(kids) == True{} : Bool}
  {Bind.joined.stmt(Tree.SCase{}, kids, body, rest) == before(Tree.SCase{}, kids, body, rest) : Tree.Node}

# LAW: one that does not is one with the line under it that does; what is
# under that line, and then what follows it, is the case's body
law case_goes_on_under:
  for +kids: Tree.Node
  for +line: Tree.Node
  for +below: Tree.Node
  for +more: Tree.Node
  for +rest: Tree.Node
  for e0: {Bind.joined.colon(kids) == False{} : Bool}
  for e1: {Bind.joined.colon(line) == True{} : Bool}
  {Bind.joined.stmt(Tree.SCase{}, kids, before(Tree.STerm{}, line, below, more), rest)
    == before(Tree.SCase{}, Bind.scopes.join(kids, line), Bind.scopes.join(below, more), rest) : Tree.Node}

# LAW: or with the line beside it that does, when nothing is under the case;
# what is under that line is the case's body
law case_goes_on_beside:
  for +kids: Tree.Node
  for +line: Tree.Node
  for +below: Tree.Node
  for +rest: Tree.Node
  for e0: {Bind.joined.colon(kids) == False{} : Bool}
  for e1: {Bind.joined.colon(line) == True{} : Bool}
  {Bind.joined.stmt(Tree.SCase{}, kids, Tree.NNil{}, before(Tree.STerm{}, line, below, rest))
    == before(Tree.SCase{}, Bind.scopes.join(kids, line), below, rest) : Tree.Node}

# LAW: a line between them with no `:` and nothing under it is passed
# through, its tokens kept in order
law patterns_pass_through:
  for +line: Tree.Node
  for +rest: Tree.Node
  for e: {Bind.joined.colon(line) == False{} : Bool}
  {Bind.joined.pats(before(Tree.STerm{}, line, Tree.NNil{}, rest))
    == Bind.joined.before(Tree.NNil{}, line, Bind.joined.pats(rest)) : Maybe<&2, Bind.More>}

# LAW: a case with no such line after it stands alone
law case_unfinished:
  for +kids: Tree.Node
  for +rest: Tree.Node
  for e0: {Bind.joined.colon(kids) == False{} : Bool}
  for e1: {Maybe.is_none(&2, Bind.More, Bind.joined.pats(rest)) == True{} : Bool}
  {Bind.joined.stmt(Tree.SCase{}, kids, Tree.NNil{}, rest) == before(Tree.SCase{}, kids, Tree.NNil{}, rest) : Tree.Node}

# the statements that are no term, `for` or case. Law vocabulary
def whole(k: Tree.StmtKind) -> Bool:
  match k:
    case Tree.STerm{}:
      False{}
    case Tree.SCase{}:
      False{}
    case Tree.SFor{}:
      False{}
    case _other:
      True{}

# LAW: any other statement stands alone
law others_stand:
  for k: Tree.StmtKind
  for +kids: Tree.Node
  for +body: Tree.Node
  for +rest: Tree.Node
  for e: {whole(k) == True{} : Bool}
  {Bind.joined.stmt(k, kids, body, rest) == before(k, kids, body, rest) : Tree.Node}
