# `longhand` reports exactly one finding for each line of a do block that
# spells out what the block does by itself, on the line's first token, and
# none for anything else; in a law file or a proof file none at all, so told
# a file's role by its name it finds what it finds.
#
# The lines, over the tree. A block is a statement whose own tokens end in
# `do M<..>:`, for any name M, and the statements right under it. Two kinds
# of line are reported:
#   - a statement before the last that starts `Unit <-`, or with a name that
#     starts with `_` and then `: Unit <-`: a step that binds nothing. Not
#     when a statement after it in the block says that name again, for it may
#     read it. `_` alone is not looked for: bend lets nobody read it;
#   - the last statement, when another stands above it and it is a call of
#     `M.pure` and nothing else, whose arguments start with what the header
#     holds between its angle brackets: what `return` says. Not where
#     `rebind` reports the block (laws/RebindReportsReturnedSteps.bend).
# The definitions below read those lines off the tree on their own and spell
# out what each finding says; the first law says the rule finds what they
# find, in the order they are read.
#
# Not a law here: that a block means the same with the plain line. bend reads
# `Unit <- m` as `m`, and `return v` as the call; that is bend's, not bolt's.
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
import ../src/rules/style/longhand.bend as Longhand

# a node's text when it is one token, "" when it is not
def text(n: Tree.Node) -> String:
  match n:
    case Tree.Leaf{Lex.Tok{_k, t, _l, _c}}:
      t
    case _other:
      ""

# the text of a chain's nth node
def word(n: Tree.Node, i: Nat) -> String:
  match n i:
    case Tree.NCons{h, _rest} 0n:
      text(h)
    case Tree.NCons{_h, rest} 1n+p:
      word(rest, p)
    case _n _i:
      ""

# the tokens of a tree, back to back
def flat(n: Tree.Node) -> String:
  Lex.text(Tree.leaves(n))

# does a statement start `Unit <-`, or `_ : Unit <-` under any name that
# starts with `_`?
def hollow(+kids: Tree.Node) -> Bool:
  Bool.or(Bool.and(String.eq(word(kids, 0n), "Unit"), String.eq(word(kids, 1n), "<-")),
    Bool.and(String.starts_with(word(kids, 0n), "_"), Bool.and(String.eq(word(kids, 1n), ":"),
      Bool.and(String.eq(word(kids, 2n), "Unit"), String.eq(word(kids, 3n), "<-")))))

# is a name one of the tokens of a tree?
def says(n: Tree.Node, +x: String) -> Bool:
  match n:
    case Tree.Leaf{Lex.Tok{k, t, _l, _c}}:
      Bool.and(Lex.is_name(k), String.eq(t, x))
    case Tree.Group{_o, kids, _e}:
      says(kids, x)
    case Tree.Stmt{_k, kids, body}:
      Bool.or(says(kids, x), says(body, x))
    case Tree.NNil{}:
      False{}
    case Tree.NCons{h, rest}:
      Bool.or(says(h, x), says(rest, x))

# is a step's first word a name that starts with `_`, not `_` alone, and do
# the statements after it say it again?
def said_again(+x: String, rest: Tree.Node) -> Bool:
  Bool.and(Bool.and(String.starts_with(x, "_"), Bool.not(String.eq(x, "_"))), says(rest, x))

# is a statement of a block such a step, does another stand under it, and
# does none under it say its name again?
def binds_nothing(block: Bool, s: Tree.Node, rest: Tree.Node) -> Bool:
  match block s rest:
    case True{} Tree.Stmt{_k, +kids, _under} Tree.NCons{next, more}:
      Bool.and(hollow(kids), Bool.not(said_again(word(kids, 0n), Tree.NCons{next, more})))
    case _b _s _r:
      False{}

# how a pure of its own starts under four nodes that are `do M<..>:`:
# `M.pure(`, the types and a comma; none under any other four
def own_pure.at(a: Tree.Node, b: Tree.Node, c: Tree.Node, d: Tree.Node) -> Maybe<&2, String>:
  match c:
    case Tree.Group{o, types, _e}:
      Bool.pick(Maybe<&2, String>, Bool.and(String.eq(text(a), "do"), String.eq(text(d), ":")),
        Some{text(b) ++ ".pure(" ++ String.drop(flat(Tree.Group{o, types, None{}}), 1n) ++ ","}, None{})
    case _other:
      None{}

# the same in the block a statement opens, which its last four nodes tell
def own_pure(kids: Tree.Node) -> Maybe<&2, String>:
  match kids:
    case Tree.NCons{a, Tree.NCons{b, Tree.NCons{c, Tree.NCons{d, Tree.NNil{}}}}}:
      own_pure.at(a, b, c, d)
    case Tree.NCons{_h, rest}:
      own_pure(rest)
    case _other:
      None{}

# does a statement's text start so, and is it one name and one bracket,
# nothing else and nothing under it?
def calls(start: Maybe<&2, String>, s: Tree.Node) -> Bool:
  match start s:
    case Some{t} Tree.Stmt{_k, Tree.NCons{f, Tree.NCons{Tree.Group{o, args, e}, Tree.NNil{}}}, Tree.NNil{}}:
      String.starts_with(flat(Tree.NCons{f, Tree.NCons{Tree.Group{o, args, e}, Tree.NNil{}}}), t)
    case _t _s:
      False{}

# the last statement of two or more, none of fewer
def last(body: Tree.Node) -> Tree.Node:
  match body:
    case Tree.NCons{_a, Tree.NCons{b, Tree.NNil{}}}:
      b
    case Tree.NCons{_a, rest}:
      last(rest)
    case _other:
      Tree.NNil{}

# is there nothing for `rebind` to report in the block a statement opens,
# and does the block end in its own pure?
def ends_in_pure(+kids: Tree.Node, +body: Tree.Node) -> Bool:
  Bool.and(Maybe.is_none(&2, Lex.Tok, Rebind.found(kids, body)), calls(own_pure(kids), last(body)))

# one finding over a token, when ok
def one(ok: Bool, at: Maybe<&2, Lex.Tok>, msg: String, path: String) -> List<&2, F.Finding>:
  match ok at:
    case True{} Some{Lex.Tok{_k, +t, l, c}}:
      [F.Finding{path, l, c, U32.from_nat(String.length(t)), "longhand", msg}]
    case _ok _at:
      []

# what there is to find in a tree, as it is read: of a chain, each statement
# and then what is under it; of a statement, what is under it and then its
# block's end. `block` says that a chain is the statements of a block
def found(n: Tree.Node, +block: Bool, +path: String) -> List<&2, F.Finding>:
  match n:
    case Tree.NCons{+h, +rest}:
      List.append(&2, F.Finding, one(binds_nothing(block, h, rest), Tree.first(h),
        "This step binds nothing; write only what is right of its `<-`.", path),
        List.append(&2, F.Finding, found(h, False{}, path), found(rest, block, path)))
    case Tree.Stmt{_k, +kids, +body}:
      List.append(&2, F.Finding, found(body, Maybe.is_some(&2, String, own_pure(kids)), path),
        one(ends_in_pure(kids, body), Tree.first(last(body)),
          "This is what the block gives; write `return` and the call's last argument.", path))
    case _other:
      []

# LAW: over any tree, the rule adds one finding for each such line, on its
# first token, in order, and none for anything else
law longhand_finds_lines:
  for n: Tree.Node
  for +block: Bool
  for +path: String
  for +more: List<&2, F.Finding>
  {Longhand.walk(n, block, path, more) == List.append(&2, F.Finding, found(n, block, path), more)
    : List<&2, F.Finding>}

# LAW: outside a LAWS.bend and a PROOF.bend the rule walks the source's tree,
# whose statements stand in no block
law longhand_reads_tree:
  for +path: String
  for +text: String
  for +toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for +bound: Bind.Bound
  for +items: List<&2, Outline.Item>
  for e: {Paths.is_law_file(path) == False{} : Bool}
  {Longhand.check(Src.Src{path, text, toks, tree, bound, items}) == Longhand.walk(tree, False{}, path, [])
    : List<&2, F.Finding>}

# LAW: the rule reports nothing in a LAWS.bend or a PROOF.bend, whatever the
# source holds
law longhand_exempt:
  for +path: String
  for +text: String
  for +toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for +bound: Bind.Bound
  for +items: List<&2, Outline.Item>
  for e: {Paths.is_law_file(path) == True{} : Bool}
  {Longhand.check(Src.Src{path, text, toks, tree, bound, items}) == Nil{} : List<&2, F.Finding>}

# LAW: told a file's role by its name, the rule finds what it finds
law role_longhand:
  for +path: String
  for +text: String
  for +toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for +bound: Bind.Bound
  for +items: List<&2, Outline.Item>
  {Longhand.check.role(Role.of_path(path), Src.Src{path, text, toks, tree, bound, items})
    == Longhand.check(Src.Src{path, text, toks, tree, bound, items}) : List<&2, F.Finding>}

# LAW: told a law file's or a proof file's role, it reports nothing
law role_longhand_exempt:
  for r: Role.Role
  for e: {Role.is_law_file(r) == True{} : Bool}
  for +path: String
  for +text: String
  for +toks: List<&2, Lex.Tok>
  for +tree: Tree.Node
  for +bound: Bind.Bound
  for +items: List<&2, Outline.Item>
  {Longhand.check.role(r, Src.Src{path, text, toks, tree, bound, items}) == Nil{} : List<&2, F.Finding>}
