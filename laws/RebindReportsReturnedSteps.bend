# `rebind` reports exactly one finding for each do block that ends by binding
# a step's result and giving it straight back, on the name the step binds,
# and none for anything else; in a law file or a proof file none at all, so
# told a file's role by its name it finds what it finds.
#
# The shape, over the tree. A statement whose own tokens open `do` and then
# `IO`, `Result` or `Maybe`; the last two statements right under it; the
# first of the two a step with its type written, `x : T <- m` or
# `+x : T <- m`, nothing under it; the second giving back x and nothing else:
# `return x`, a call of `IO.pure`, `Result.pure` or `Maybe.pure` whose last
# argument is x alone, `Some{x}` or `Done{x}`.
#
# Not a law here: that the block means the same without the two. It rests on
# those monads' binds handing the value on (`bind(m, x => pure(x))` is `m`),
# which are Base's and not bolt's.
import Base
import ../src/finding.bend as F
import ../src/src.bend as Src
import ../src/paths.bend as Paths
import ../src/role.bend as Role
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree
import ../src/syntax/bind.bend as Bind
import ../src/syntax/outline.bend as Outline
import ../src/rules/style/rebind.bend as Rebind

# one when there is a name, none when not
def one(m: Maybe<&2, Lex.Tok>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{_t}:
      1n

# how many statements of a tree, at any depth under statements, are such a
# block
def blocks(n: Tree.Node) -> Nat:
  match n:
    case Tree.NCons{h, rest}:
      Nat.add(blocks(h), blocks(rest))
    case Tree.Stmt{_k, kids, +body}:
      Nat.add(one(Rebind.found(kids, body)), blocks(body))
    case _other:
      0n

# LAW: over any tree, the rule adds one finding for each such block, and
# none for anything else
law rebind_counts:
  for n: Tree.Node
  for +path: String
  for +more: List<&2, F.Finding>
  {List.length(&2, F.Finding, Rebind.walk(n, path, more)) == Nat.add(blocks(n), List.length(&2, F.Finding, more))
    : Nat}

# LAW: outside a LAWS.bend and a PROOF.bend the rule walks the source's tree
law rebind_reads_tree:
  for +path: String
  for +text: String
  for +toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for +bound: Bind.Bound
  for +items: List<&2, Outline.Item>
  for e: {Paths.is_law_file(path) == False{} : Bool}
  {Rebind.check(Src.Src{path, text, toks, tree, bound, items}) == Rebind.walk(tree, path, []) : List<&2, F.Finding>}

# LAW: the rule reports nothing in a LAWS.bend or a PROOF.bend, whatever the
# source holds
law rebind_exempt:
  for +path: String
  for +text: String
  for +toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for +bound: Bind.Bound
  for +items: List<&2, Outline.Item>
  for e: {Paths.is_law_file(path) == True{} : Bool}
  {Rebind.check(Src.Src{path, text, toks, tree, bound, items}) == Nil{} : List<&2, F.Finding>}

# LAW: told a file's role by its name, the rule finds what it finds
law role_rebind:
  for +path: String
  for +text: String
  for +toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for +bound: Bind.Bound
  for +items: List<&2, Outline.Item>
  {Rebind.check.role(Role.of_path(path), Src.Src{path, text, toks, tree, bound, items})
    == Rebind.check(Src.Src{path, text, toks, tree, bound, items}) : List<&2, F.Finding>}

# LAW: told a law file's or a proof file's role, it reports nothing
law role_rebind_exempt:
  for r: Role.Role
  for e: {Role.is_law_file(r) == True{} : Bool}
  for +path: String
  for +text: String
  for +toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for +bound: Bind.Bound
  for +items: List<&2, Outline.Item>
  {Rebind.check.role(r, Src.Src{path, text, toks, tree, bound, items}) == Nil{} : List<&2, F.Finding>}

# LAW: the finding sits on the name the step binds, over its length
law rebind_cites_name:
  for k: Lex.TokKind
  for +t: String
  for l: U32
  for c: U32
  for path: String
  for more: List<&2, F.Finding>
  {Rebind.hit(Some{Lex.Tok{k, t, l, c}}, path, more)
    == F.Finding{path, l, c, U32.from_nat(String.length(t)), "rebind", Rebind.say(t)} <> more : List<&2, F.Finding>}

# LAW: a statement that opens no do block of the three monads is none
law found_needs_block:
  for kids: Tree.Node
  for body: Tree.Node
  for e: {Rebind.block(kids) == False{} : Bool}
  {Rebind.found(kids, body) == None{} : Maybe<&2, Lex.Tok>}

# LAW: one that does is read at the last two statements under it
law found_reads_last:
  for kids: Tree.Node
  for body: Tree.Node
  for e: {Rebind.block(kids) == True{} : Bool}
  {Rebind.found(kids, body) == Rebind.last(body) : Maybe<&2, Lex.Tok>}

# LAW: a `do` before a name is a block when the name is one of the three
law block_names_monad:
  for t: String
  for k: Lex.TokKind
  for l: U32
  for c: U32
  for m: U32
  for o: U32
  for rest: Tree.Node
  {Rebind.block(Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TKey{}, "do", l, c}}, Tree.NCons{Tree.Leaf{Lex.Tok{k, t, m, o}}, rest}})
    == Rebind.passes(t) : Bool}

# LAW: the three are IO, Result and Maybe, and no other name is
law passes_names_three:
  for +t: String
  {Rebind.passes(t) == Bool.or(String.eq(t, "IO"), Bool.or(String.eq(t, "Result"), String.eq(t, "Maybe"))) : Bool}

# LAW: two statements that end a block are read as the pair
law last_reads_pair:
  for a: Tree.Node
  for b: Tree.Node
  {Rebind.last(Tree.NCons{a, Tree.NCons{b, Tree.NNil{}}}) == Rebind.pair(a, b) : Maybe<&2, Lex.Tok>}

# LAW: and what stands before the last two changes nothing
law last_skips_first:
  for h: Tree.Node
  for a: Tree.Node
  for b: Tree.Node
  for rest: Tree.Node
  {Rebind.last(Tree.NCons{h, Tree.NCons{a, Tree.NCons{b, rest}}}) == Rebind.last(Tree.NCons{a, Tree.NCons{b, rest}})
    : Maybe<&2, Lex.Tok>}

# LAW: a step and a statement after it are the shape when the name the one
# binds is the name the other gives back
law pair_needs_same_name:
  for k: Tree.StmtKind
  for j: Tree.StmtKind
  for ka: Tree.Node
  for kb: Tree.Node
  for under: Tree.Node
  {Rebind.pair(Tree.Stmt{k, ka, Tree.NNil{}}, Tree.Stmt{j, kb, under})
    == Rebind.same(Rebind.bound(ka), Rebind.returned(kb))
    : Maybe<&2, Lex.Tok>}

# LAW: a name given back is the shape when it is the one bound
law same_takes_equal:
  for k: Lex.TokKind
  for +t: String
  for l: U32
  for c: U32
  for r: String
  for e: {String.eq(t, r) == True{} : Bool}
  {Rebind.same(Some{Lex.Tok{k, t, l, c}}, r) == Some{Lex.Tok{k, t, l, c}} : Maybe<&2, Lex.Tok>}

# LAW: and not when it is another
law same_leaves_other:
  for k: Lex.TokKind
  for +t: String
  for l: U32
  for c: U32
  for r: String
  for e: {String.eq(t, r) == False{} : Bool}
  {Rebind.same(Some{Lex.Tok{k, t, l, c}}, r) == None{} : Maybe<&2, Lex.Tok>}

# LAW: `x : ..` binds x when a `<-` comes after it before any `=`
law bound_reads_step:
  for +t: String
  for +l: U32
  for +c: U32
  for l2: U32
  for c2: U32
  for +rest: Tree.Node
  for e: {Rebind.steps(rest) == True{} : Bool}
  {Rebind.bound(Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TName{}, t, l, c}},
    Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TColon{}, ":", l2, c2}}, rest}}) == Some{Lex.Tok{Lex.TName{}, t, l, c}}
    : Maybe<&2, Lex.Tok>}

# LAW: `x : ..` with no `<-` first is a let or no binder: nothing
law bound_leaves_let:
  for +t: String
  for +l: U32
  for +c: U32
  for l2: U32
  for c2: U32
  for +rest: Tree.Node
  for e: {Rebind.steps(rest) == False{} : Bool}
  {Rebind.bound(Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TName{}, t, l, c}},
    Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TColon{}, ":", l2, c2}}, rest}}) == None{} : Maybe<&2, Lex.Tok>}

# LAW: a `+` before the name changes nothing
law bound_skips_plus:
  for l: U32
  for c: U32
  for kids: Tree.Node
  {Rebind.bound(Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TOp{}, "+", l, c}}, kids}) == Rebind.step(kids) : Maybe<&2, Lex.Tok>}

# LAW: `return x` gives back x
law returned_reads_return:
  for t: String
  for l: U32
  for c: U32
  for m: U32
  for o: U32
  {Rebind.returned(Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TKey{}, "return", l, c}},
    Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TName{}, t, m, o}}, Tree.NNil{}}}) == t : String}

# LAW: a call or a constructor gives back its last argument when it is one
# that only wraps it, and nothing when it is any other
law returned_reads_pure:
  for f: String
  for l: U32
  for c: U32
  for o: Lex.Tok
  for args: Tree.Node
  for e: Maybe<&2, Lex.Tok>
  {Rebind.returned(Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TDotted{}, f, l, c}},
    Tree.NCons{Tree.Group{o, args, e}, Tree.NNil{}}}) == Rebind.pured(Rebind.pure(f), args) : String}
