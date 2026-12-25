# `synonym` reports exactly one finding for each call that Base has a shorter
# name for, `String.split(x, '\n')` and `String.join(xs, "")`, on the call's
# name, and none for anything else; in a law file or a proof file none at all,
# so told a file's role by its name it finds what it finds.
#
# The calls. `String.split` of two arguments, the second `'\n'` or `Chr{10}`,
# is `String.lines`. `String.join` of two, the second `""` or `SNil{}`, is
# `String.concat`. The first may be anything; the finding shows it when it is
# a plain name and `..` when it is not.
#
# Left alone. A call that is part of nested replacements: a replacement is
# `String.join(String.split(x, c), r)`, and it is nested when its x opens with
# one too, or when it opens the x of one. A call in a def's header, up to the
# `:` that ends it, since it stands in a type there. Where a header goes on
# below a line that holds the `:` of a bound name, `-> @x: A ->`, that covers
# no line after this one: `Calls.defs` gives those as the body
# (laws/DefSignatureRunsToItsColon.bend). A call in a statement or a proof,
# wherever that stands: in the brackets of `{a == b : T}`, in a chain that
# opens with the `%` of a rewrite, and in the arguments of an `Equal.` name or
# of `Empty.absurd`. In all of these bend may need the call as it is written,
# since it does not see the join and `String.concat` as one term. A type in a
# body that holds such a call and no `==` is read like any other code. And
# every call in a file that imports a module as `String`, or that does not
# import Base.
#
# Proved for every tree the parser makes. A chain opens with a token, with
# brackets or with a statement, and for each a law below says what it adds to
# the findings and what is read next.
#
# Not a law here: that the names mean what the calls do. `String.lines` is
# defined as that split; that `String.concat` gives the join's text was
# proved for every list when the rule was written (bend 2.0.41). Not proved
# either: that no comment or string changes a finding. The rule reads the
# tree, which holds no comment, and `""` is a string it looks for
# (laws/CodeRulesIgnoreCommentsAndStrings.bend leaves the rule out).
import Base
import ../src/finding.bend as F
import ../src/paths.bend as Paths
import ../src/role.bend as Role
import ../src/src.bend as Src
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree
import ../src/syntax/bind.bend as Bind
import ../src/syntax/outline.bend as Outline
import ../src/rules/calls.bend as Calls
import ../src/rules/suspicious/empty.bend as Empty
import ../src/rules/style/synonym.bend as Synonym

# a token at no place in particular
def tok(k: Lex.TokKind, t: String) -> Lex.Tok:
  Lex.Tok{k, t, 0, 0}

# a name
def name(t: String) -> List<&2, Lex.Tok>:
  [tok(Lex.TName{}, t)]

# a char literal, by its text
def chr(t: String) -> List<&2, Lex.Tok>:
  [tok(Lex.TChar{}, t)]

# a string literal, by its text
def str(t: String) -> List<&2, Lex.Tok>:
  [tok(Lex.TStr{}, t)]

# `f(x)`, the name at a place
def called(f: String, l: U32, c: U32, x: List<&2, Lex.Tok>) -> List<&2, Lex.Tok>:
  Lex.Tok{Lex.TDotted{}, f, l, c} <> tok(Lex.TOpen{}, "(") <> List.append(&2, Lex.Tok, x, [tok(Lex.TClose{}, ")")])

# `f(x, y)`
def call(f: String, l: U32, c: U32, x: List<&2, Lex.Tok>, y: List<&2, Lex.Tok>) -> List<&2, Lex.Tok>:
  called(f, l, c, List.append(&2, Lex.Tok, x, tok(Lex.TComma{}, ",") <> y))

# what the rule adds to more for a line of a def that reads as the tokens
def found(x: List<&2, Lex.Tok>, path: String, more: List<&2, F.Finding>) -> List<&2, F.Finding>:
  Synonym.walk(Tree.of_tokens(x), False{}, path, more)

# the names Base has
type Short is Data:
  Lines{}
  Concat{}

# a name
def short(w: Short) -> String:
  match w:
    case Lines{}:
      "String.lines"
    case Concat{}:
      "String.concat"

# the def a call of which it stands for
def longer(w: Short) -> String:
  match w:
    case Lines{}:
      "String.split"
    case Concat{}:
      "String.join"

# the last argument of that call, in the two ways to write it
def written(w: Short, plain: Bool) -> String:
  match w plain:
    case Lines{} True{}:
      "'\\n'"
    case Lines{} False{}:
      "Chr{10}"
    case Concat{} True{}:
      "\"\""
    case Concat{} False{}:
      "SNil{}"

# its tokens
def last(w: Short, plain: Bool) -> List<&2, Lex.Tok>:
  match w plain:
    case Lines{} True{}:
      chr("'\\n'")
    case Lines{} False{}:
      [tok(Lex.TUpper{}, "Chr"), tok(Lex.TOpen{}, "{"), tok(Lex.TNum{}, "10"), tok(Lex.TClose{}, "}")]
    case Concat{} True{}:
      str("\"\"")
    case Concat{} False{}:
      [tok(Lex.TUpper{}, "SNil"), tok(Lex.TOpen{}, "{"), tok(Lex.TClose{}, "}")]

# what a finding says of such a call, its first argument shown as x
def says(+w: Short, plain: Bool, +x: String) -> String:
  longer(w) ++ "(" ++ x ++ ", " ++ written(w, plain) ++ ") has a shorter name in Base; write " ++ short(w) ++ "(" ++ x
    ++ ")."

# how many chars the name of such a call has
def wide(w: Short) -> U32:
  match w:
    case Lines{}:
      12
    case Concat{}:
      11

# LAW: read from its tokens, such a call makes one finding, on its name, that
# gives the shorter one
law spelled_call_reported:
  for w: Short
  for plain: Bool
  for x: String
  for l: U32
  for c: U32
  for path: String
  for more: List<&2, F.Finding>
  {found(call(longer(w), l, c, name(x), last(w, plain)), path, more)
    == F.Finding{path, l, c, wide(w), "synonym", says(w, plain, x)} <> more : List<&2, F.Finding>}

# a token and the brackets after it, at the front of a chain
def front(t: Lex.Tok, o: Lex.Tok, kids: Tree.Node, z: Maybe<&2, Lex.Tok>, rest: Tree.Node) -> Tree.Node:
  Tree.NCons{Tree.Leaf{t}, Tree.NCons{Tree.Group{o, kids, z}, rest}}

# what the call of f that a chain opens with holds; nothing when it opens with
# no such call
def within(f: String, n: Tree.Node) -> Tree.Node:
  match n:
    case Tree.NCons{Tree.Leaf{Lex.Tok{_k, t, _l, _c}}, Tree.NCons{Tree.Group{_o, kids, _z}, _rest}}:
      Bool.pick(Tree.Node, String.eq(t, f), kids, Tree.NNil{})
    case _other:
      Tree.NNil{}

# does a chain hold anything?
def filled(n: Tree.Node) -> Bool:
  match n:
    case Tree.NCons{_h, _rest}:
      True{}
    case _other:
      False{}

# does a chain open with a replacement, `String.join(String.split(x, c), r)`?
def replaces(n: Tree.Node) -> Bool:
  filled(within("String.split", within("String.join", n)))

# is a call with these arguments a replacement whose x opens with another?
def nests(w: Short, kids: Tree.Node) -> Bool:
  match w:
    case Lines{}:
      False{}
    case Concat{}:
      replaces(within("String.split", kids))

# does a chain hold an `==` among its own nodes?
def equation(n: Tree.Node) -> Bool:
  match n:
    case Tree.NCons{h, rest}:
      Bool.or(String.eq(Calls.leaf.text(h), "=="), equation(rest))
    case _other:
      False{}

# does a chain open with a `%`, as a rewrite does?
def rewrite(n: Tree.Node) -> Bool:
  match n:
    case Tree.NCons{Tree.Leaf{Lex.Tok{k, t, _l, _c}}, _rest}:
      Bool.and(Calls.kind.oper(k), String.eq(t, "%"))
    case _other:
      False{}

# is a text a name whose arguments are proofs?
def lemma(+t: String) -> Bool:
  Bool.or(String.starts_with(t, "Equal."), String.eq(t, "Empty.absurd"))

# do brackets hold a statement or a proof: `{.. == ..}`, the arguments of a
# lemma, or a rewrite? before is the text in front of them, "" for none
def proof(+before: String, o: Lex.Tok, +kids: Tree.Node) -> Bool:
  Lex.Tok{_k, open, _l, _c} = o
  Bool.or(Bool.or(lemma(before), Bool.and(String.eq(open, "{"), equation(kids))), rewrite(kids))

# a first argument as a finding shows it: a plain name, or `..`
def seen(x: Tree.Node) -> String:
  match x:
    case Tree.NCons{Tree.Leaf{Lex.Tok{k, t, _l, _c}}, Tree.NNil{}}:
      Bool.pick(String, Empty.plain(k), t, "..")
    case _other:
      ".."

# LAW: whatever its first argument is and whatever stands after it, such a
# call makes that one finding, and its arguments and the rest are read next
law call_reported:
  for +w: Short
  for +plain: Bool
  for k: Lex.TokKind
  for l: U32
  for c: U32
  for o: Lex.Tok
  for +kids: Tree.Node
  for z: Maybe<&2, Lex.Tok>
  for +rest: Tree.Node
  for +x: Tree.Node
  for +y: Tree.Node
  for +path: String
  for +more: List<&2, F.Finding>
  for a: {Calls.args(kids) == [x, y] : List<&2, Tree.Node>}
  for b: {Lex.text(Tree.leaves(y)) == written(w, plain) : String}
  for e: {nests(w, kids) == False{} : Bool}
  for s: {proof(longer(w), o, kids) == False{} : Bool}
  {Synonym.walk(front(Lex.Tok{k, longer(w), l, c}, o, kids, z, rest), False{}, path, more)
    == F.Finding{path, l, c, wide(w), "synonym", says(w, plain, seen(x))}
      <> Synonym.walk(kids, False{}, path, Synonym.walk(rest, False{}, path, more)) : List<&2, F.Finding>}

# are there two arguments, the last written in one of the two ways?
def apt(+w: Short, as: List<&2, Tree.Node>) -> Bool:
  match as:
    case [_x, +y]:
      Bool.or(String.eq(Lex.text(Tree.leaves(y)), written(w, True{})),
        String.eq(Lex.text(Tree.leaves(y)), written(w, False{})))
    case _other:
      False{}

# LAW: with any other arguments a call of either name makes none, with a name
# bound to the newline or to `""` too, and they are read
law call_left:
  for +w: Short
  for k: Lex.TokKind
  for l: U32
  for c: U32
  for o: Lex.Tok
  for +kids: Tree.Node
  for z: Maybe<&2, Lex.Tok>
  for +rest: Tree.Node
  for +path: String
  for +more: List<&2, F.Finding>
  for a: {apt(w, Calls.args(kids)) == False{} : Bool}
  for e: {nests(w, kids) == False{} : Bool}
  for s: {proof(longer(w), o, kids) == False{} : Bool}
  {Synonym.walk(front(Lex.Tok{k, longer(w), l, c}, o, kids, z, rest), False{}, path, more)
    == Synonym.walk(kids, False{}, path, Synonym.walk(rest, False{}, path, more)) : List<&2, F.Finding>}

# LAW: a replacement whose x is one too makes none, and its arguments are read
# as nested
law nest_left:
  for k: Lex.TokKind
  for l: U32
  for c: U32
  for o: Lex.Tok
  for +kids: Tree.Node
  for z: Maybe<&2, Lex.Tok>
  for +rest: Tree.Node
  for +path: String
  for +more: List<&2, F.Finding>
  for e: {nests(Concat{}, kids) == True{} : Bool}
  for s: {proof("String.join", o, kids) == False{} : Bool}
  {Synonym.walk(front(Lex.Tok{k, "String.join", l, c}, o, kids, z, rest), False{}, path, more)
    == Synonym.walk(kids, True{}, path, Synonym.walk(rest, False{}, path, more)) : List<&2, F.Finding>}

# are the arguments of a nested call nested too? A join's are, for the split
# they open with; a split's are when they open with a replacement
def goes_on(w: Short, kids: Tree.Node) -> Bool:
  match w:
    case Lines{}:
      replaces(kids)
    case Concat{}:
      True{}

# LAW: nor does the call that opens what is read as nested: there always is
# one
law nested_left:
  for +w: Short
  for k: Lex.TokKind
  for l: U32
  for c: U32
  for o: Lex.Tok
  for +kids: Tree.Node
  for z: Maybe<&2, Lex.Tok>
  for +rest: Tree.Node
  for +path: String
  for +more: List<&2, F.Finding>
  for s: {proof(longer(w), o, kids) == False{} : Bool}
  {Synonym.walk(front(Lex.Tok{k, longer(w), l, c}, o, kids, z, rest), True{}, path, more)
    == Synonym.walk(kids, goes_on(w, kids), path, Synonym.walk(rest, False{}, path, more)) : List<&2, F.Finding>}

# LAW: brackets that hold a statement or a proof are passed over, whatever
# token stands before them and whatever call it makes
law proof_left:
  for k: Lex.TokKind
  for +t: String
  for l: U32
  for c: U32
  for o: Lex.Tok
  for +kids: Tree.Node
  for z: Maybe<&2, Lex.Tok>
  for +rest: Tree.Node
  for nested: Bool
  for +path: String
  for +more: List<&2, F.Finding>
  for e: {proof(t, o, kids) == True{} : Bool}
  {Synonym.walk(front(Lex.Tok{k, t, l, c}, o, kids, z, rest), nested, path, more)
    == Synonym.walk(rest, False{}, path, more) : List<&2, F.Finding>}

# LAW: and so they are where no token stands before them
law proof_alone_left:
  for o: Lex.Tok
  for +kids: Tree.Node
  for z: Maybe<&2, Lex.Tok>
  for +rest: Tree.Node
  for +path: String
  for +more: List<&2, F.Finding>
  for e: {proof("", o, kids) == True{} : Bool}
  {Synonym.walk(Tree.NCons{Tree.Group{o, kids, z}, rest}, False{}, path, more)
    == Synonym.walk(rest, False{}, path, more) : List<&2, F.Finding>}

# does a chain open with brackets?
def bracketed(n: Tree.Node) -> Bool:
  match n:
    case Tree.NCons{Tree.Group{_o, _kids, _z}, _rest}:
      True{}
    case _other:
      False{}

# LAW: a token with no brackets of its own makes none, whatever it is:
# `f(String.split, x, '\n')`
law token_left:
  for t: Lex.Tok
  for rest: Tree.Node
  for path: String
  for more: List<&2, F.Finding>
  for e: {bracketed(rest) == False{} : Bool}
  {Synonym.walk(Tree.NCons{Tree.Leaf{t}, rest}, False{}, path, more) == Synonym.walk(rest, False{}, path, more)
    : List<&2, F.Finding>}

# a replacement, `String.join(String.split(x, c), r)`, its two names at a
# place each
def swap(x: List<&2, Lex.Tok>, c: List<&2, Lex.Tok>, r: List<&2, Lex.Tok>, l: U32, m: U32) -> List<&2, Lex.Tok>:
  call("String.join", l, 0, call("String.split", m, 0, x, c), r)

# LAW: a replacement alone is two calls like any others: each is reported when
# it has a shorter name
law one_swap_reported:
  for x: String
  for l: U32
  for m: U32
  for path: String
  for more: List<&2, F.Finding>
  {found(swap(name(x), chr("'\\n'"), str("\"\""), l, m), path, more)
    == F.Finding{path, l, 0, 11, "synonym", says(Concat{}, True{}, "..")}
      <> F.Finding{path, m, 0, 12, "synonym", says(Lines{}, True{}, x)} <> more : List<&2, F.Finding>}

# LAW: a replacement in another makes none, whatever the four literals are
law two_swaps_left:
  for x: String
  for c: String
  for r: String
  for d: String
  for s: String
  for path: String
  for more: List<&2, F.Finding>
  {found(swap(swap(name(x), chr(c), str(r), 0, 0), chr(d), str(s), 0, 0), path, more) == more : List<&2, F.Finding>}

# LAW: but a call that stands in them and is no part of them is reported: the
# first thing replaced in, or what is put in
law swaps_read:
  for xs: String
  for c: String
  for r: String
  for d: String
  for ys: String
  for l: U32
  for m: U32
  for path: String
  for more: List<&2, F.Finding>
  {found(swap(swap(call("String.join", l, 0, name(xs), str("\"\"")), chr(c), str(r), 0, 0), chr(d),
    call("String.join", m, 0, name(ys), str("\"\"")), 0, 0), path, more)
    == F.Finding{path, l, 0, 11, "synonym", says(Concat{}, True{}, xs)}
      <> F.Finding{path, m, 0, 11, "synonym", says(Concat{}, True{}, ys)} <> more : List<&2, F.Finding>}

# is a text one of the two names?
def either(+t: String) -> Bool:
  Bool.or(String.eq(t, "String.split"), String.eq(t, "String.join"))

# does a tree hold a token that is?
def holds(n: Tree.Node) -> Bool:
  match n:
    case Tree.Leaf{Lex.Tok{_k, t, _l, _c}}:
      either(t)
    case Tree.Group{_o, kids, _c}:
      holds(kids)
    case Tree.Stmt{_k, kids, body}:
      Bool.or(holds(kids), holds(body))
    case Tree.NCons{h, rest}:
      Bool.or(holds(h), holds(rest))
    case Tree.NNil{}:
      False{}

# LAW: a tree that holds neither name has no finding, whatever else it holds
law no_name_no_finding:
  for +n: Tree.Node
  for +e: {holds(n) == False{} : Bool}
  for nested: Bool
  for +path: String
  for +more: List<&2, F.Finding>
  {Synonym.walk(n, nested, path, more) == more : List<&2, F.Finding>}

# LAW: a token that is neither adds nothing and hides nothing: what stands
# after it is read, the arguments of any other call too. Only a lemma hides
# its own
law walk_passes_token:
  for k: Lex.TokKind
  for +t: String
  for l: U32
  for c: U32
  for rest: Tree.Node
  for +path: String
  for +more: List<&2, F.Finding>
  for +e: {either(t) == False{} : Bool}
  for +s: {lemma(t) == False{} : Bool}
  {Synonym.walk(Tree.NCons{Tree.Leaf{Lex.Tok{k, t, l, c}}, rest}, False{}, path, more)
    == Synonym.walk(rest, False{}, path, more) : List<&2, F.Finding>}

# LAW: what any other brackets hold is read before what stands after them
law walk_reads_brackets:
  for o: Lex.Tok
  for +kids: Tree.Node
  for z: Maybe<&2, Lex.Tok>
  for +rest: Tree.Node
  for +path: String
  for +more: List<&2, F.Finding>
  for e: {proof("", o, kids) == False{} : Bool}
  {Synonym.walk(Tree.NCons{Tree.Group{o, kids, z}, rest}, False{}, path, more)
    == Synonym.walk(kids, False{}, path, Synonym.walk(rest, False{}, path, more)) : List<&2, F.Finding>}

# LAW: and so are the lines of a def, their own tokens before the lines under
# them
law walk_reads_statement:
  for k: Tree.StmtKind
  for +kids: Tree.Node
  for +body: Tree.Node
  for +rest: Tree.Node
  for +path: String
  for +more: List<&2, F.Finding>
  for e: {rewrite(kids) == False{} : Bool}
  {Synonym.walk(Tree.NCons{Tree.Stmt{k, kids, body}, rest}, False{}, path, more)
    == Synonym.walk(kids, False{}, path, Synonym.walk(body, False{}, path, Synonym.walk(rest, False{}, path, more)))
    : List<&2, F.Finding>}

# LAW: but of a line that is a rewrite only the lines under it are
law rewrite_left:
  for k: Tree.StmtKind
  for +kids: Tree.Node
  for +body: Tree.Node
  for +rest: Tree.Node
  for +path: String
  for +more: List<&2, F.Finding>
  for e: {rewrite(kids) == True{} : Bool}
  {Synonym.walk(Tree.NCons{Tree.Stmt{k, kids, body}, rest}, False{}, path, more)
    == Synonym.walk(body, False{}, path, Synonym.walk(rest, False{}, path, more)) : List<&2, F.Finding>}

# LAW: a def that is a proof is passed over
law proof_def_left:
  for f: String
  for +sig: Tree.Node
  for body: Tree.Node
  for rest: List<&2, Calls.Def>
  for path: String
  for e: {Calls.proof(sig) == True{} : Bool}
  {Synonym.over(Calls.Def{f, sig, body} <> rest, path) == Synonym.over(rest, path) : List<&2, F.Finding>}

# is a `:` the one of a name that a type binds, `@x: A -> B`, `@+x: A -> B`,
# `@-x: A -> B` or `-> &x: A -> B`, given the two tokens before the name? With
# no arrow before it the `&` is the pair `A & B`
def bound(a: String, +b: String) -> Bool:
  Bool.or(String.starts_with(b, "@"), Bool.and(String.eq(b, "&"), String.eq(a, "->")))

# what a def's signature holds past the `:` that ends the header, a body
# written on that line: the first `:` in no brackets that is not the one of a
# bound name. a, b and c are the three tokens before n, "" for none
def past_colon(n: Tree.Node, +a: String, +b: String, +c: String) -> Tree.Node:
  match n:
    case Tree.NCons{+h, +rest}:
      Bool.pick(Tree.Node, Bool.and(Calls.kind.leaf(~Calls.kind.colon, h), Bool.not(bound(a, b))), rest,
        past_colon(rest, b, c, Calls.leaf.text(h)))
    case _other:
      Tree.NNil{}

# LAW: any other is read from the end of its header on: a body written on the
# same line, and the lines under it. Nothing in the header is reported
law def_read:
  for f: String
  for +sig: Tree.Node
  for body: Tree.Node
  for rest: List<&2, Calls.Def>
  for path: String
  for e: {Calls.proof(sig) == False{} : Bool}
  {Synonym.over(Calls.Def{f, sig, body} <> rest, path)
    == Synonym.walk(past_colon(sig, "", "", ""), False{}, path,
      Synonym.walk(body, False{}, path, Synonym.over(rest, path)))
    : List<&2, F.Finding>}

# LAW: after the last def there is nothing more to find
law no_def_no_finding:
  for path: String
  {Synonym.over(Nil{}, path) == Nil{} : List<&2, F.Finding>}

# does a file import a module under a name? `import Base` is under `Base`
def imports(items: List<&2, Outline.Item>, +alias: String) -> Bool:
  Maybe.is_some(&2, String, Outline.import_path(items, alias))

# LAW: a file that is no law file by its name, imports Base and gives the name
# `String` to no module is read, its defs one by one
law check_reads_defs:
  for +path: String
  for text: String
  for toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for bound: Bind.Bound
  for +items: List<&2, Outline.Item>
  for e: {Paths.is_law_file(path) == False{} : Bool}
  for b: {imports(items, "Base") == True{} : Bool}
  for s: {imports(items, "String") == False{} : Bool}
  {Synonym.check(Src.Src{path, text, toks, tree, bound, items}) == Synonym.over(Calls.defs(tree), path)
    : List<&2, F.Finding>}

# LAW: one that does not import Base has no finding: its `String` is another
law check_needs_base:
  for +path: String
  for text: String
  for toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for bound: Bind.Bound
  for +items: List<&2, Outline.Item>
  for b: {imports(items, "Base") == False{} : Bool}
  {Synonym.check(Src.Src{path, text, toks, tree, bound, items}) == Nil{} : List<&2, F.Finding>}

# LAW: nor has one with a module named `String`, which may hold a `lines` or a
# `concat` of its own
law check_leaves_alias:
  for +path: String
  for text: String
  for toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for bound: Bind.Bound
  for +items: List<&2, Outline.Item>
  for s: {imports(items, "String") == True{} : Bool}
  {Synonym.check(Src.Src{path, text, toks, tree, bound, items}) == Nil{} : List<&2, F.Finding>}

# LAW: the rule reports nothing in a LAWS.bend or a PROOF.bend, whatever the
# source holds
law synonym_exempt:
  for +path: String
  for text: String
  for toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for bound: Bind.Bound
  for +items: List<&2, Outline.Item>
  for e: {Paths.is_law_file(path) == True{} : Bool}
  {Synonym.check(Src.Src{path, text, toks, tree, bound, items}) == Nil{} : List<&2, F.Finding>}

# LAW: told a file's role by its name, the rule finds what it finds
law role_synonym:
  for +path: String
  for +text: String
  for +toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for +bound: Bind.Bound
  for +items: List<&2, Outline.Item>
  {Synonym.check.role(Role.of_path(path), Src.Src{path, text, toks, tree, bound, items})
    == Synonym.check(Src.Src{path, text, toks, tree, bound, items}) : List<&2, F.Finding>}

# LAW: told a law file's or a proof file's role, it reports nothing
law role_synonym_exempt:
  for r: Role.Role
  for e: {Role.is_law_file(r) == True{} : Bool}
  for +path: String
  for +text: String
  for +toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for +bound: Bind.Bound
  for +items: List<&2, Outline.Item>
  {Synonym.check.role(r, Src.Src{path, text, toks, tree, bound, items}) == Nil{} : List<&2, F.Finding>}
