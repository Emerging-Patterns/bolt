# What a lambda (`x =>`) or a typed arrow (`@x:`, `&x:`) binds is bound up to
# the comma or the closing bracket that ends it, and not past it: the last
# `x` of `f(x => x, x)` is the outer one, and the `x` of a last parameter
# `f: @x: A -> B` is not in the def's body. Before the binder walks a tree,
# each such form that a comma or a bracket ends is put, up to there, in a
# group of its own, and what is bound inside a group is not bound after it
# (laws/BinderResolvesInnermostFirst.bend, `groups`). One that neither ends
# stays as it is, so a let that ends in `=>` still binds for the lines under
# it (laws/LetReadsTheLinesUnderIt.bend).
#
# The tree the binder walks holds every token of the tree it was given, in
# the same order; the groups added have an empty bracket no source has.
import Base
import ../src/syntax/bind.bend as Bind
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree
import ./defs/ChainTokens.bend as D1

# LAW: the tree the binder walks holds the same tokens in the same order
law scoped_keeps_tokens:
  for +root: Tree.Node
  {D1.written(Bind.scoped(root)) == D1.written(root) : List<&2, Lex.Tok>}

# LAW: a node that starts a binding form is put, with the nodes up to the
# comma after it, in a group, the comma and what follows outside
law form_ends_at_comma:
  for inside: Bool
  for h: Tree.Node
  for elem: Tree.Node
  for comma: Tree.Node
  for rest: Tree.Node
  {Bind.scopes.put(inside, h, False{}, True{}, Bind.Cut{elem, Tree.NCons{comma, rest}})
    == Bind.Cut{Tree.NCons{Bind.scopes.group(Tree.NCons{h, elem}), Tree.NNil{}}, Tree.NCons{comma, rest}} : Bind.Cut}

# LAW: in brackets, with no comma after it, it is put in one with the nodes
# up to the bracket
law form_ends_at_bracket:
  for h: Tree.Node
  for elem: Tree.Node
  {Bind.scopes.put(True{}, h, False{}, True{}, Bind.Cut{elem, Tree.NNil{}})
    == Bind.Cut{Tree.NCons{Bind.scopes.group(Tree.NCons{h, elem}), Tree.NNil{}}, Tree.NNil{}} : Bind.Cut}

# LAW: outside brackets, with no comma after it, it stays as it is
law form_without_end_stays:
  for h: Tree.Node
  for elem: Tree.Node
  {Bind.scopes.put(False{}, h, False{}, True{}, Bind.Cut{elem, Tree.NNil{}})
    == Bind.Cut{Tree.NCons{h, elem}, Tree.NNil{}} : Bind.Cut}

# LAW: any other node goes before the nodes up to the comma
law other_nodes_stay:
  for inside: Bool
  for h: Tree.Node
  for elem: Tree.Node
  for after: Tree.Node
  {Bind.scopes.put(inside, h, False{}, False{}, Bind.Cut{elem, after})
    == Bind.Cut{Tree.NCons{h, elem}, after} : Bind.Cut}
