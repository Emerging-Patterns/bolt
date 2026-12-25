# rule synonym: a call of a Base `String` def that Base has a shorter name
# for. Over the tree of each def, two calls:
#   - `String.split(x, '\n')`, the newline written so or `Chr{10}`, is
#     `String.lines(x)`;
#   - `String.join(xs, "")`, the empty text written so or `SNil{}`, is
#     `String.concat(xs)`.
# One finding for each, on its name. x may be anything: the message shows it
# when it is a plain name, and `..` when it is not.
#
# The name says at once what the last argument leaves to be worked out. Base
# defines `String.lines` as that split. `String.concat` gives the join's text
# for every list, but bend does not see the two as one term, so a proof that
# unfolds the join, or a type in a body that holds it, may have to be written
# again. The case for either is the plainer word, not the time.
#
# Left alone: any other last argument, a name for the newline among them; a
# file that imports a module as `String`, which may hold a `lines` or a
# `concat` of its own, or that does not import Base; and replacements in one
# another. `String.join(String.split(x, c), r)` is x with every c replaced by
# r. Where x opens with such a replacement too, or this one opens the x of
# another, the calls read as steps that are alike, and a name for one of them
# would hide that. A replacement alone is reported:
# `String.join(String.lines(s), " ")` reads well.
#
# A LAWS.bend or a PROOF.bend is exempt, and so is a `law` and a def that is a
# proof. Of any other def its header is left alone, where a call stands in a
# type, and in its body what `underflow` leaves alone: `{a == b : T}`, a `%`
# rewrite, and the arguments of `Equal.*` and `Empty.absurd`. In all of these
# bend may need the call as it is written.
import Base
import ../../src.bend as Src
import ../../paths.bend as Paths
import ../../role.bend as Role
import ../../lazy/lazy.bend as Lazy
import ../../finding.bend as F
import ../../syntax/lex.bend as Lex
import ../../syntax/tree.bend as Tree
import ../../syntax/outline.bend as Outline
import ../tokens.bend as T
import ../calls.bend as Calls
import ../suspicious/empty.bend as Empty
import ../correctness/underflow.bend as Underflow

# is a name one of the two?
def named(+f: String) -> Bool:
  Bool.or(String.eq(f, "String.split"), String.eq(f, "String.join"))

# the name Base has for a call of f whose last argument reads so; "" when it
# has none
def word(+f: String, +last: String) -> String:
  Bool.pick(String, Bool.and(String.eq(f, "String.split"),
    Bool.or(String.eq(last, "'\\n'"), String.eq(last, "Chr{10}"))), "String.lines",
    Bool.pick(String, Bool.and(String.eq(f, "String.join"),
      Bool.or(String.eq(last, "\"\""), String.eq(last, "SNil{}"))), "String.concat", ""))

# an argument as a message shows it: a plain name, or `..`
def shown(x: Tree.Node) -> String:
  match x:
    case Tree.NCons{Tree.Leaf{Lex.Tok{k, t, _l, _c}}, Tree.NNil{}}:
      Bool.pick(String, Empty.plain(k), t, "..")
    case _other:
      ".."

# what a finding says: the call, and the name for it; "" when there is none
def say(+w: String, f: String, last: String, +x: String) -> String:
  Bool.pick(String, String.is_empty(w), "",
    f ++ "(" ++ x ++ ", " ++ last ++ ") has a shorter name in Base; write " ++ w ++ "(" ++ x ++ ").")

# what is said of a call of f, given its arguments; "" for nothing
def said(+f: String, args: List<&2, Tree.Node>) -> String:
  match args:
    case [x, last]:
      +t = Lex.text(Tree.leaves(last))
      say(word(f, t), f, t, shown(x))
    case _other:
      ""

# the arguments of the call of f a chain opens with, none when it opens with
# no such call
def opens(n: Tree.Node, f: String) -> Tree.Node:
  match n:
    case Tree.NCons{Tree.Leaf{Lex.Tok{_k, t, _l, _c}}, Tree.NCons{Tree.Group{_o, kids, _e}, _rest}}:
      Bool.pick(Tree.Node, String.eq(t, f), kids, Tree.NNil{})
    case _other:
      Tree.NNil{}

# does a chain hold anything?
def some(n: Tree.Node) -> Bool:
  match n:
    case Tree.NCons{_h, _rest}:
      True{}
    case _other:
      False{}

# does a chain open with a replacement, `String.join(String.split(x, c), r)`?
def swaps(n: Tree.Node) -> Bool:
  some(opens(opens(n, "String.join"), "String.split"))

# is a call of f, given its arguments, a replacement whose x opens with
# another?
def stacks(f: String, args: Tree.Node) -> Bool:
  Bool.and(String.eq(f, "String.join"), swaps(opens(args, "String.split")))

# given that a call of f is one of nested replacements, is the call that opens
# its arguments one too? A join's is, the split; a split's is when it opens
# another
def inner(nested: Bool, f: String, args: Tree.Node) -> Bool:
  Bool.and(nested, Bool.or(String.eq(f, "String.join"), swaps(args)))

# the finding on a name, when something is said of its call, before the rest
def hit.go(
  none: Bool,
  f: String,
  l: U32,
  c: U32,
  msg: String,
  path: String,
  more: List<&2, F.Finding>
) -> List<&2, F.Finding>:
  match none:
    case True{}:
      more
    case False{}:
      F.Finding{path, l, c, T.width(f), "synonym", msg} <> more

# the finding a call makes, if any, before the rest
def hit(f: String, l: U32, c: U32, +msg: String, path: String, more: List<&2, F.Finding>) -> List<&2, F.Finding>:
  hit.go(String.is_empty(msg), f, l, c, msg, path, more)

# does a chain open with the `%` of a rewrite?
def rewrites(n: Tree.Node) -> Bool:
  match n:
    case Tree.NCons{h, _rest}:
      Underflow.rewrites(h, Tree.NNil{})
    case _other:
      False{}

# do brackets hold a statement or a proof, given the text of the token before
# them ("" for none)?
def proves(before: String, o: Lex.Tok, +kids: Tree.Node) -> Bool:
  Bool.or(Underflow.proves(Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TName{}, before, 0, 0}}, Tree.NNil{}}, o, kids),
    rewrites(kids))

# every such call of a tree, in order, before the rest; nested says whether
# the call it opens with is one of nested replacements
def walk(n: Tree.Node, nested: Bool, +path: String, +more: List<&2, F.Finding>) -> List<&2, F.Finding>:
  match n:
    case Tree.NCons{Tree.Leaf{Lex.Tok{_k, +f, l, c}}, Tree.NCons{Tree.Group{o, +kids, _e}, rest}}:
      +on = Bool.or(nested, stacks(f, kids))
      +after = walk(rest, False{}, path, more)
      Lazy.stop(List<&2, F.Finding>, proves(f, o, kids), after,
        _u => hit(f, l, c, Lazy.stop(String, Bool.or(Bool.not(named(f)), on), "", _v => said(f, Calls.args(kids))),
          path, walk(kids, inner(on, f, kids), path, after)))
    case Tree.NCons{h, rest}:
      walk(h, False{}, path, walk(rest, False{}, path, more))
    case Tree.Group{o, +kids, _e}:
      Lazy.stop(List<&2, F.Finding>, proves("", o, kids), more, _u => walk(kids, False{}, path, more))
    case Tree.Stmt{_k, +kids, body}:
      +after = walk(body, False{}, path, more)
      Lazy.stop(List<&2, F.Finding>, rewrites(kids), after, _u => walk(kids, False{}, path, after))
    case _other:
      more

# is a `:` the one of a name that a type binds, `@x: A -> B` or `&x: A -> B`,
# given the two tokens before the name? `A & B` is a pair, so an `&` counts
# only behind an arrow
def binds(a: String, +b: String) -> Bool:
  Bool.or(String.starts_with(b, "@"), Bool.and(String.eq(b, "&"), String.eq(a, "->")))

# what a def's line holds past the `:` that ends its header, a body written
# there: the first `:` in no brackets, the one of a name that the result type
# binds aside. a, b and c are the last three tokens, "" for none
def past_header(sig: Tree.Node, +a: String, +b: String, +c: String) -> Tree.Node:
  match sig:
    case Tree.NCons{+h, +rest}:
      Lazy.either(Tree.Node, Bool.and(Calls.kind.leaf(~Calls.kind.colon, h), Bool.not(binds(a, b))), _u => rest,
        _v => past_header(rest, b, c, Calls.leaf.text(h)))
    case _other:
      Tree.NNil{}

# every such call among a file's defs, in order: a def that is a proof is
# passed over, and so is the header of any other
def over(ds: List<&2, Calls.Def>, +path: String) -> List<&2, F.Finding>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Calls.Def{_name, +sig, +body}, rest}:
      +more = over(rest, path)
      Lazy.stop(List<&2, F.Finding>, Calls.proof(sig), more,
        _u => walk(past_header(sig, "", "", ""), False{}, path, walk(body, False{}, path, more)))

# is `String` Base's in a file with these items? Not when a module is imported
# under that name, nor when Base is not imported
def based(+items: List<&2, Outline.Item>) -> Bool:
  Bool.and(Maybe.is_some(&2, String, Outline.import_path(items, "Base")),
    Bool.not(Maybe.is_some(&2, String, Outline.import_path(items, "String"))))

# the rule
def check(s: Src.Src) -> List<&2, F.Finding>:
  Src.Src{+path, _text, _toks, tree, _bound, items} = s
  Lazy.stop(List<&2, F.Finding>, Bool.or(Paths.is_law_file(path), Bool.not(based(items))), [],
    _u => over(Calls.defs(tree), path))

# the rule, told the file's role (src/role.bend): a law or proof file is
# skipped
def check.role(r: Role.Role, s: Src.Src) -> List<&2, F.Finding>:
  Src.Src{path, _text, _toks, tree, _bound, items} = s
  Lazy.stop(List<&2, F.Finding>, Bool.or(Role.is_law_file(r), Bool.not(based(items))), [],
    _u => over(Calls.defs(tree), path))
