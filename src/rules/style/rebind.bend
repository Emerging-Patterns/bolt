# rule rebind: a do block that ends by binding a step's result and returning
# it. Over the tree: a statement that opens `do IO`, `do Result` or
# `do Maybe`, the last two statements under it being a step with its type
# written, `x : T <- m` (or `+x : T <- m`), with nothing under it, and one that
# gives the same name back: `return x`, `IO.pure(T, x)`, `Result.pure(.., x)`,
# `Maybe.pure(.., x)`, `Some{x}` or `Done{x}`. One finding, on the x of the step.
#
# The two lines say `m`: written as the block's last statement, m is what the
# block gives. The reader does not have to check that the name is only passed
# on. And where m is the def's own call, the call is then the last thing the
# def does: a loop that hands its result back through a name keeps every step
# waiting (bend 2.0.41 on JS, an IO loop of 1,000,000 steps: 1.65 s and
# 690 MB, against 0.15 s and 63 MB).
#
# Left alone: a block of any other monad (its bind may do more than pass the
# value on, as one that counts its steps does), a let (`x : T = v`), a step
# with no type or with a pattern, a last statement that gives anything but
# that one name back,
# a step wrapped over lines outside its brackets, and a do block written
# inside brackets, which the tree keeps as one chain. A law file and a proof
# file are exempt.
import Base
import ../../src.bend as Src
import ../../paths.bend as Paths
import ../../role.bend as Role
import ../../lazy/lazy.bend as Lazy
import ../../finding.bend as F
import ../../syntax/lex.bend as Lex
import ../../syntax/tree.bend as Tree

# a monad whose bind only passes the value on?
def passes(+t: String) -> Bool:
  Bool.or(String.eq(t, "IO"), Bool.or(String.eq(t, "Result"), String.eq(t, "Maybe")))

# do a statement's own tokens open `do` and such a monad?
def block(kids: Tree.Node) -> Bool:
  match kids:
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TKey{}, d, _l, _c}}, Tree.NCons{Tree.Leaf{Lex.Tok{_k, t, _m, _o}}, _rest}}:
      Bool.and(String.eq(d, "do"), passes(t))
    case _other:
      False{}

# is the first `<-` or `=` of a chain a `<-`?
def steps(n: Tree.Node) -> Bool:
  match n:
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TBind{}, _t, _l, _c}}, _rest}:
      True{}
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TEq{}, _t, _l, _c}}, _rest}:
      False{}
    case Tree.NCons{_h, rest}:
      steps(rest)
    case _other:
      False{}

# a name when what follows it is a step
def step.go(ok: Bool, x: Lex.Tok) -> Maybe<&2, Lex.Tok>:
  match ok:
    case True{}:
      Some{x}
    case False{}:
      None{}

# the name a typed step binds: `x`, `:`, and a `<-` further on
def step(kids: Tree.Node) -> Maybe<&2, Lex.Tok>:
  match kids:
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TName{}, t, l, c}},
      Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TColon{}, _t, _l, _c}}, r}}:
      step.go(steps(r), Lex.Tok{Lex.TName{}, t, l, c})
    case _other:
      None{}

# the name a step binds, a `+` before it or not
def bound(kids: Tree.Node) -> Maybe<&2, Lex.Tok>:
  match kids:
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TOp{}, "+", _l, _c}}, rest}:
      step(rest)
    case other:
      step(other)

# a pure of those monads, or a constructor its bind reads as one?
def pure(+t: String) -> Bool:
  Bool.or(String.eq(t, "IO.pure"), Bool.or(String.eq(t, "Result.pure"),
    Bool.or(String.eq(t, "Maybe.pure"), Bool.or(String.eq(t, "Some"), String.eq(t, "Done")))))

# the last argument in a group's kids when it is a name alone, `lone` saying
# that an argument opens here; "" for any other
def arg(kids: Tree.Node, lone: Bool) -> String:
  match kids:
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TName{}, t, _l, _c}}, Tree.NNil{}}:
      Bool.pick(String, lone, t, "")
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TComma{}, _t, _l, _c}}, rest}:
      arg(rest, True{})
    case Tree.NCons{_h, rest}:
      arg(rest, False{})
    case _other:
      ""

# a call's last argument, when the call is a pure
def pured(ok: Bool, args: Tree.Node) -> String:
  match ok:
    case True{}:
      arg(args, True{})
    case False{}:
      ""

# the name a statement gives back: `return x`, `IO.pure(T, x)` (Result's and
# Maybe's too), `Some{x}` or `Done{x}`, and nothing else; "" for any other
def returned(kids: Tree.Node) -> String:
  match kids:
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TKey{}, r, _l, _c}},
      Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TName{}, t, _m, _o}}, Tree.NNil{}}}:
      Bool.pick(String, String.eq(r, "return"), t, "")
    case Tree.NCons{Tree.Leaf{Lex.Tok{_k, f, _l, _c}}, Tree.NCons{Tree.Group{_o, args, _e}, Tree.NNil{}}}:
      pured(pure(f), args)
    case _other:
      ""

# the name a step binds, when it is the one returned
def same(m: Maybe<&2, Lex.Tok>, r: String) -> Maybe<&2, Lex.Tok>:
  match m:
    case None{}:
      None{}
    case Some{Lex.Tok{k, +t, l, c}}:
      step.go(String.eq(t, r), Lex.Tok{k, t, l, c})

# two statements, the first with nothing under it: the name the one binds and
# the other returns
def pair(a: Tree.Node, b: Tree.Node) -> Maybe<&2, Lex.Tok>:
  match a b:
    case Tree.Stmt{_k, ka, Tree.NNil{}} Tree.Stmt{_j, kb, _under}:
      same(bound(ka), returned(kb))
    case _x _y:
      None{}

# the name the last two statements of a block bind and return
def last(body: Tree.Node) -> Maybe<&2, Lex.Tok>:
  match body:
    case Tree.NCons{a, Tree.NCons{b, Tree.NNil{}}}:
      pair(a, b)
    case Tree.NCons{_h, rest}:
      last(rest)
    case _other:
      None{}

# the name, when the statement is a do block of such a monad
def found.go(ok: Bool, body: Tree.Node) -> Maybe<&2, Lex.Tok>:
  match ok:
    case True{}:
      last(body)
    case False{}:
      None{}

# the name a do block binds last only to return it, given the statement's own
# tokens and the statements under it
def found(kids: Tree.Node, body: Tree.Node) -> Maybe<&2, Lex.Tok>:
  found.go(block(kids), body)

# what a finding says
def say(+x: String) -> String:
  x ++ " is bound only to be given back; end the block with what is right of its `<-`, and drop the line after it."

# the finding on a name, if there is one, before the rest
def hit(m: Maybe<&2, Lex.Tok>, path: String, more: List<&2, F.Finding>) -> List<&2, F.Finding>:
  match m:
    case None{}:
      more
    case Some{Lex.Tok{_k, +t, l, c}}:
      F.Finding{path, l, c, U32.from_nat(String.length(t)), "rebind", say(t)} <> more

# every such block of a tree, in order, before the rest
def walk(n: Tree.Node, +path: String, more: List<&2, F.Finding>) -> List<&2, F.Finding>:
  match n:
    case Tree.NCons{h, rest}:
      walk(h, path, walk(rest, path, more))
    case Tree.Stmt{_k, kids, +body}:
      hit(found(kids, body), path, walk(body, path, more))
    case _other:
      more

# the rule
def check(s: Src.Src) -> List<&2, F.Finding>:
  Src.Src{+path, _text, _toks, tree, _bound, _items} = s
  Lazy.stop(List<&2, F.Finding>, Paths.is_law_file(path), [], _u => walk(tree, path, []))

# the rule, told the file's role (src/role.bend): a law or proof file is
# skipped
def check.role(r: Role.Role, s: Src.Src) -> List<&2, F.Finding>:
  Src.Src{path, _text, _toks, tree, _bound, _items} = s
  Lazy.stop(List<&2, F.Finding>, Role.is_law_file(r), [], _u => walk(tree, path, []))
