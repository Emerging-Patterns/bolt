# src/syntax/bind: where every name in a source is bound, and what every other
# name refers to. One walk over the tree threads an environment (the binders
# in scope, innermost first) through Bend's binding forms:
#   - an item's name (`def f`, `type T`, `law l`, a constructor line);
#   - a telescope: a def's parameters, a type's parameters, a constructor's
#     fields, each type seeing the names before it;
#   - `case p:` patterns and `for x: T` / `exs x: T where P`, for the lines
#     under them;
#   - a let (`x = v`, `+x = v`, `x : T = v`, `x : T <- m`, `a b = f g`,
#     `(a, K{b}) = p`) for the lines after it in its block -- the right side
#     sees the outer names, so `st = step(st)` reads the old st, on one line
#     or with the value on the lines under a let that ends in `=` or `<-`;
#     under a let that ends in `=>` they are the lambda's body and see its
#     parameters too;
#   - `x => e`, `@x: A -> B` and `&x: A -> B`, up to the next comma or the
#     bracket around them, or for the rest of their sequence (`scoped`).
# A named rewrite `%h@e : P` binds nothing: h and the `@` are stepped over,
# so e is read as the term it is and not as the `@e:` of an arrow.
# The walk branches on token and statement kinds, never on a computed test,
# so each step recurses on one subtree and the checker accepts it.
# A binder shadows an item of the same name; a dotted name is an item of the
# file (`text.of`) or, through an import alias, of another file (`Lex.Tok`);
# anything else is free (Base, or unknown).
import Base
import ./lex.bend as Lex
import ../lazy/lazy.bend as Lazy
import ./tree.bend as Tree

# what a binder is: an item's or a constructor's name, a parameter, a type's
# parameter, a constructor's field, a let name, a pattern binder, a law's
# `for`, or a type-level `@x:` / `&x:`
type BindKind is Data:
  KItem{}
  KCtor{}
  KParam{}
  KTypeParam{}
  KField{}
  KLocal{}
  KPat{}
  KFor{}
  KTypeVar{}

# KLocal is a name a let, a do-bind or a lambda binds; KPat one bound by a
# pattern (a case, or a destructuring let). note: what to show for it -- a
# declaration's own text (`+x: U32`), else the line that bound it
type Bind is Data:
  Bind{name: String, line: U32, col: U32, kind: BindKind, note: String}

# what a use refers to: a binder of the file (by position), an item of the
# file, an item behind an import alias, or nothing known (Base, or unknown)
type Target is Data:
  TLocal{line: U32, col: U32}
  TItem{name: String}
  TQual{alias: String, name: String}
  TFree{}

# a name that is not a binder, with what it refers to
type Use is Data:
  Use{name: String, line: U32, col: U32, target: Target}

# the names in scope at a statement's line
type Scope is Data:
  Scope{line: U32, env: List<&2, Bind>}

# everything the binder knows about a source, each list in source order
type Bound is Data:
  Bound{binds: List<&2, Bind>, uses: List<&2, Use>, scopes: List<&2, Scope>}

# a line and a column
type Pos is Data:
  Pos{line: U32, col: U32}

# names of the file
# -----------------

# a name that can be declared: plain, capitalized or dotted
def declared.is_name(k: Lex.TokKind) -> Bool:
  match k:
    case Lex.TName{}:
      True{}
    case Lex.TUpper{}:
      True{}
    case Lex.TDotted{}:
      True{}
    case other:
      False{}

# a leaf's name, when its kind is one: the kind is tested, the text only kept
def declared.name(n: Tree.Node) -> Maybe<&2, String>:
  match n:
    case Tree.Leaf{Lex.Tok{k, t, l, c}}:
      Bool.pick(Maybe<&2, String>, declared.is_name(k), Some{t}, None{})
    case other:
      None{}

# the item a statement declares: the first name after its keyword
def declared.go(kids: Tree.Node) -> Maybe<&2, String>:
  match kids:
    case Tree.NCons{h, rest}:
      declared.name(h)
    case other:
      None{}

# a keyword?
def declared.is_key(k: Lex.TokKind) -> Bool:
  match k:
    case Lex.TKey{}:
      True{}
    case other:
      False{}

# a keyword leaf? its kind is read, never its text
def declared.key(n: Tree.Node) -> Bool:
  match n:
    case Tree.Leaf{Lex.Tok{k, t, l, c}}:
      declared.is_key(k)
    case other:
      False{}

# the item a statement declares: the first name after its keyword
def declared(kids: Tree.Node) -> Maybe<&2, String>:
  match kids:
    case Tree.NCons{h, +rest}:
      Lazy.either(Maybe<&2, String>, declared.key(h), _u => declared.go(rest), _v => declared(rest))
    case other:
      None{}

# is the name at the head of the list?
def push_name.again(acc: List<&2, String>, +name: String) -> Bool:
  match acc:
    case Nil{}:
      False{}
    case Con{h, _rest}:
      String.eq(h, name)

# a name, when there is one, onto a list, unless it is the name just put
# there: a proof file's `law x` and its `def x` are one item, and every use
# no binder holds is looked for in this list
def push_name(m: Maybe<&2, String>, +acc: List<&2, String>) -> List<&2, String>:
  match m:
    case None{}:
      acc
    case Some{+name}:
      Lazy.stop(List<&2, String>, push_name.again(acc, name), acc, _u => name <> acc)

# a type's constructors: the first name of each line under it
def ctors(body: Tree.Node, acc: List<&2, String>) -> List<&2, String>:
  match body:
    case Tree.NCons{Tree.Stmt{k, kids, b}, rest}:
      ctors(rest, push_name(declared.go(kids), acc))
    case other:
      acc

# the defs, laws, types and constructors of a source
def items(root: Tree.Node, acc: List<&2, String>) -> List<&2, String>:
  match root:
    case Tree.NCons{Tree.Stmt{Tree.SDef{}, kids, body}, rest}:
      items(rest, push_name(declared(kids), acc))
    case Tree.NCons{Tree.Stmt{Tree.SLaw{}, kids, body}, rest}:
      items(rest, push_name(declared(kids), acc))
    case Tree.NCons{Tree.Stmt{Tree.SType{}, kids, body}, rest}:
      items(rest, ctors(body, push_name(declared(kids), acc)))
    case Tree.NCons{other, rest}:
      items(rest, acc)
    case other:
      acc

# the text of a chain's last leaf
def last_text(kids: Tree.Node) -> String:
  match kids:
    case Tree.NCons{Tree.Leaf{Lex.Tok{k, t, l, c}}, Tree.NNil{}}:
      t
    case Tree.NCons{h, rest}:
      last_text(rest)
    case other:
      ""

# the import aliases of a source: the last token of each `import .. as X`
def aliases(root: Tree.Node, +acc: List<&2, String>) -> List<&2, String>:
  match root:
    case Tree.NCons{Tree.Stmt{Tree.SImport{}, kids, body}, rest}:
      +last = last_text(kids)
      aliases(rest, Bool.pick(List<&2, String>, Bool.or(String.eq(last, "Base"), String.eq(last, "import")), acc,
        last <> acc))
    case Tree.NCons{other, rest}:
      aliases(rest, acc)
    case other:
      acc

# resolution
# ----------

# the innermost binder of a name in an environment; hit: the binder before
# env was the name, so the search stops there
def find.go(env: List<&2, Bind>, +name: String, hit: Maybe<&2, Bind>) -> Maybe<&2, Bind>:
  match env:
    case Nil{}:
      hit
    case Con{Bind{+n, l, c, k, note}, t}:
      match hit:
        case Some{x}:
          Some{x}
        case None{}:
          find.go(t, name, Bool.pick(Maybe<&2, Bind>, String.eq(n, name), Some{Bind{n, l, c, k, note}}, None{}))

# the innermost binder of a name in an environment
def find(env: List<&2, Bind>, +name: String) -> Maybe<&2, Bind>:
  find.go(env, name, None{})

def head_of.go(cs: List<&2, Char>) -> List<&2, Char>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{+c, t}:
      Lazy.stop(List<&2, Char>, Char.is_eq(c, '.'), Nil{}, _u => c <> head_of.go(t))

# a dotted name's part before the first dot
def head_of(cs: List<&2, Char>) -> String:
  String.from_list(head_of.go(cs))

# a dotted name's part after the first dot
def rest_of(cs: List<&2, Char>) -> String:
  match cs:
    case Nil{}:
      ""
    case Con{c, +t}:
      Lazy.stop(String, Char.is_eq(c, '.'), String.from_list(t), _u => rest_of(t))

# is the name among these?
def has(names: List<&2, String>, +name: String) -> Bool:
  List.contains(~String, ~String.eq, names, name)

# two names alike, char by char, stopping at the first that differs:
# String.eq, without the pairs String.cmp builds on every step
def same(a: String, b: String) -> Bool:
  match a b:
    case SNil{} SNil{}:
      True{}
    case SNil{} SCon{_h2, _t2}:
      False{}
    case SCon{_h1, _t1} SNil{}:
      False{}
    case SCon{h1, t1} SCon{h2, t2}:
      Lazy.and_then(Char.is_eq(h1, h2), _u => same(t1, t2))

# is the name among the file's items? `has`, stopping at the first hit, as
# every use no binder holds asks it of every item
def has_item(names: List<&2, String>, +name: String) -> Bool:
  match names:
    case Nil{}:
      False{}
    case Con{h, rest}:
      Lazy.or_else(same(h, name), _u => has_item(rest, name))

# The index of a file's items. Every use no binder holds asks whether its
# name is an item, and a scan of the items for each one is the uses times
# the items: a file of 6,500 items spent 14.5 s there and 0.1 s on all the
# rest of its binding. The index is a binary trie on the low bits of a
# number folded from the name's chars, a leaf holding the names that reach
# it; a lookup walks down by the asked name's number and scans that one
# leaf. It answers as the scan does (laws/BinderIndexFindsItems.bend).
type Index is Data:
  XNone{}
  XLeaf{names: List<&2, String>}
  XNode{lo: Index, hi: Index}

# how many bits of a name's number the index branches on
def index.depth() -> Nat:
  12n

# a name's number: its chars folded, each onto 31 times the number so far
def key.go(name: String, +acc: U32) -> U32:
  match name:
    case SNil{}:
      acc
    case SCon{Chr{x}, rest}:
      key.go(rest, (acc * 31 + x : U32))

# a name's number
def key(name: String) -> U32:
  key.go(name, 7)

# the names at a leaf, none elsewhere
def index.names(ix: Index) -> List<&2, String>:
  match ix:
    case XNone{}:
      Nil{}
    case XLeaf{names}:
      names
    case XNode{_lo, _hi}:
      Nil{}

# the low half for a set bit, the high half else
def index.pick(b: Bool, lo: Index, hi: Index) -> Index:
  match b:
    case True{}:
      lo
    case False{}:
      hi

# the half of a node a bit goes down, empty elsewhere
def index.near(b: Bool, ix: Index) -> Index:
  match ix:
    case XNode{lo, hi}:
      index.pick(b, lo, hi)
    case other:
      XNone{}

# a node whose half down a bit is sub, and the other half far
def index.join(b: Bool, sub: Index, far: Index) -> Index:
  match b:
    case True{}:
      XNode{sub, far}
    case False{}:
      XNode{far, sub}

# the index with one more name, down the low bits of its number
def index.put(d: Nat, +k: U32, +ix: Index, name: String) -> Index:
  match d:
    case 0n:
      XLeaf{name <> index.names(ix)}
    case 1n+p:
      index.join(U32.is_even(k), index.put(p, U32.shr(k), index.near(U32.is_even(k), ix), name),
        index.near(Bool.not(U32.is_even(k)), ix))

# is the name at the end of its number's way down the index?
def index.has(d: Nat, +k: U32, ix: Index, +name: String) -> Bool:
  match d:
    case 0n:
      has_item(index.names(ix), name)
    case 1n+p:
      index.has(p, U32.shr(k), index.near(U32.is_even(k), ix), name)

# the index of these names
def index(names: List<&2, String>) -> Index:
  match names:
    case Nil{}:
      XNone{}
    case Con{+nm, rest}:
      index.put(index.depth(), key(nm), index(rest), nm)

# is the name among the names the index was built from?
def indexed(ix: Index, +name: String) -> Bool:
  index.has(index.depth(), key(name), ix, name)

# the names an environment holds: the file's items, its aliases, and the
# index of the items, which is what a lookup reads
type Names is Data:
  Names{items: List<&2, String>, aliases: List<&2, String>, index: Index}

# the names of a file from its items and aliases
def names_of(+its: List<&2, String>, als: List<&2, String>) -> Names:
  Names{its, als, index(its)}

# a name no binder holds and no item has: an imported file's when it is
# dotted and an alias is before the dot. Only a dotted name is cut
def resolve.qual(dotted: Bool, +name: String, als: List<&2, String>) -> Target:
  match dotted:
    case False{}:
      TFree{}
    case True{}:
      +cs = String.to_list(name)
      +head = head_of(cs)
      Lazy.stop(Target, Bool.not(has(als, head)), TFree{}, _u => TQual{head, rest_of(cs)})

def resolve.local(m: Maybe<&2, Bind>, +name: String, ns: Names) -> Target:
  match m:
    case Some{Bind{n, l, c, k, note}}:
      TLocal{l, c}
    case None{}:
      Names{its, als, ix} = ns
      Lazy.stop(Target, indexed(ix, name), TItem{name}, _u => resolve.qual(String.contains(name, "."), name, als))

# what a name at a point refers to, given what is in scope
def resolve(env: List<&2, Bind>, +name: String, ns: Names) -> Target:
  resolve.local(find(env, name), name, ns)

# the walk
# --------

# what the walk has gathered so far, each list reversed
type Out is Data:
  Out{binds: List<&2, Bind>, uses: List<&2, Use>, scopes: List<&2, Scope>}

# what the walk is reading; MLhs and MLhsType carry the environment the
# type and the right side of the let will see, and MLhs the kind its names
# bind with. MTeleType carries the binder whose type it reads, which is in
# scope from the end of that type on.
# MSkip steps over one node (a name a form already bound), then reads on in
# next; MStop reads nothing more
type Mode is Data:
  MBlock{}
  MCtors{}
  MCtor{}
  MHead{}
  MName{}
  MSig{}
  MTele{kind: BindKind}
  MTeleType{kind: BindKind, own: List<&2, Bind>}
  MLhs{outer: List<&2, Bind>, kind: BindKind}
  MLhsType{outer: List<&2, Bind>}
  MTerm{}
  MSkip{next: Mode}
  MStop{}

# the walk's result: the environment after, and the output
type W is Data:
  W{env: List<&2, Bind>, out: Out}

# a declaration as written: `+x: List<&2, U32>`, `~f: U32 -> U32`. A space
# follows `:` and `,`, spaces surround `->`, everything else is glued
def spaced(+t: String) -> String:
  Bool.pick(String, String.eq(t, "->"), " -> ",
    Bool.pick(String, Bool.or(String.eq(t, ":"), String.eq(t, ",")), t ++ " ", t))

# a group's close bracket, "" when it never closed
def render_close(close: Maybe<&2, Lex.Tok>) -> String:
  match close:
    case None{}:
      ""
    case Some{Lex.Tok{k, t, l, c}}:
      t

# the text of a whole chain
def render_all(n: Tree.Node) -> String:
  match n:
    case Tree.NCons{Tree.Leaf{Lex.Tok{k, t, l, c}}, rest}:
      spaced(t) ++ render_all(rest)
    case Tree.NCons{Tree.Group{Lex.Tok{k, t, l, c}, kids, close}, rest}:
      t ++ render_all(kids) ++ render_close(close) ++ render_all(rest)
    case other:
      ""

# the text of a chain up to its first comma
def render(n: Tree.Node) -> String:
  match n:
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TComma{}, t, l, c}}, rest}:
      ""
    case Tree.NCons{Tree.Leaf{Lex.Tok{k, t, l, c}}, rest}:
      spaced(t) ++ render(rest)
    case Tree.NCons{Tree.Group{Lex.Tok{k, t, l, c}, kids, close}, rest}:
      t ++ render_all(kids) ++ render_close(close) ++ render(rest)
    case other:
      ""

# a use of a name, resolved against the environment
def use(+name: String, line: U32, col: U32, +env: List<&2, Bind>, ns: Names, out: Out) -> W:
  Out{binds, uses, scopes} = out
  W{env, Out{binds, Use{name, line, col, resolve(env, name, ns)} <> uses, scopes}}

# the names in scope at a statement's line, recorded
def mark(line: U32, +env: List<&2, Bind>, out: Out) -> Out:
  Out{binds, uses, scopes} = out
  Out{binds, uses, Scope{line, env} <> scopes}

# what the names of a telescope bind as, by its bracket: `(` parameters,
# `<` (or `<+`, `<-`) type parameters, `{` fields
def tele_kind(+o: String) -> BindKind:
  Bool.pick(BindKind, String.eq(o, "("), KParam{},
    Bool.pick(BindKind, String.starts_with(o, "<"), KTypeParam{}, KField{}))

# a result's environment
def env_of(w: W) -> List<&2, Bind>:
  W{env, out} = w
  env

# a result's output
def out_of(w: W) -> Out:
  W{env, out} = w
  out

# the plan of a step
# ------------------
# The walk takes a node apart only as far as its head (a leaf, a group, a
# statement, or anything else), and recurses on the head's parts and on the
# rest of the chain. What each step does -- the mode it reads the rest in,
# whether it binds or uses a name, which environment it passes on -- is
# decided by the plain defs below, from the mode, the head and a peek at the
# rest. The forms that need a peek (`K{..}`, `k{..}`, `op name`, `x =>`, `@x:`, `&x:`)
# read the rest from where they are, and a name the form already bound is
# stepped over in MSkip.

# does the chain start with a leaf of this kind?
def plan.lam(rest: Tree.Node) -> Bool:
  match rest:
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TLam{}, _t, _l, _c}}, _r}:
      True{}
    case _other:
      False{}

# does the chain start with a group?
def plan.group(rest: Tree.Node) -> Bool:
  match rest:
    case Tree.NCons{Tree.Group{_o, _g, _cl}, _r}:
      True{}
    case _other:
      False{}

# does the chain start with a `{..}` group?
def plan.built(rest: Tree.Node) -> Bool:
  match rest:
    case Tree.NCons{h, _r}:
      Tree.opens(h, "{")
    case _other:
      False{}

# does the chain start with a name (lower or upper case)?
def plan.named(rest: Tree.Node) -> Bool:
  match rest:
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TName{}, _t, _l, _c}}, _r}:
      True{}
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TUpper{}, _t, _l, _c}}, _r}:
      True{}
    case _other:
      False{}

# does the chain start with a name and a `:`? An upper-case name counts when
# upper says so
def plan.typed(rest: Tree.Node, upper: Bool) -> Bool:
  match rest:
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TName{}, _t, _l, _c}},
      Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TColon{}, _ct, _cl, _cc}}, _r}}:
      True{}
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TUpper{}, _t, _l, _c}},
      Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TColon{}, _ct, _cl, _cc}}, _r}}:
      upper
    case _other:
      False{}

# does the chain start with a name, of either case, and an `@`: the `h@` of a named rewrite,
# `%h@e : P`, where h names the equation inside P and e proves it?
def plan.rewrites(rest: Tree.Node) -> Bool:
  match rest:
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TUpper{}, _t, _l, _c}},
      Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TAll{}, _at, _al, _ac}}, _r}}:
      True{}
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TName{}, _t, _l, _c}},
      Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TAll{}, _at, _al, _ac}}, _r}}:
      True{}
    case _other:
      False{}

# the chain's first token; a blank one when it does not start with a leaf
def plan.peek(rest: Tree.Node) -> Lex.Tok:
  match rest:
    case Tree.NCons{Tree.Leaf{tok}, _r}:
      tok
    case _other:
      Lex.Tok{Lex.TSpace{}, "", 0, 0}

# the chain after its first node
def plan.tail(rest: Tree.Node) -> Tree.Node:
  match rest:
    case Tree.NCons{_h, r}:
      r
    case _other:
      Tree.NNil{}

# the mode the rest is read in after a head that means nothing in this mode
def plan.skip(mode: Mode) -> Mode:
  match mode:
    case MBlock{}:
      MStop{}
    case MCtors{}:
      MStop{}
    case MCtor{}:
      MSig{}
    case MHead{}:
      MHead{}
    case MName{}:
      MSig{}
    case MSig{}:
      MTerm{}
    case MTele{kind}:
      MTele{kind}
    case MTeleType{kind, own}:
      MTeleType{kind, own}
    case MLhs{outer, kind}:
      MLhs{outer, kind}
    case MLhsType{outer}:
      MLhsType{outer}
    case MTerm{}:
      MTerm{}
    case MSkip{next}:
      next
    case MStop{}:
      MStop{}

# the mode the rest is read in after a leaf of kind k that would record b. An
# operator after a def's name is the `?` of `def f?(..)`, and its parameters
# come after it
def plan.lmode(mode: Mode, k: Lex.TokKind, +b: Bind, +rest: Tree.Node) -> Mode:
  match mode k:
    case MHead{} Lex.TKey{}:
      MName{}
    case MSig{} Lex.TOp{}:
      MSig{}
    case MTele{+kind} Lex.TOp{}:
      Bool.pick(Mode, plan.named(rest), MSkip{MTeleType{kind, [b]}}, MTele{kind})
    case MTele{kind} Lex.TName{}:
      MTeleType{kind, [b]}
    case MTele{kind} Lex.TUpper{}:
      MTeleType{kind, [b]}
    case MTele{kind} Lex.TColon{}:
      MTeleType{kind, []}
    case MTeleType{kind, _own} Lex.TComma{}:
      MTele{kind}
    case MTeleType{+kind, +own} Lex.TAll{}:
      Bool.pick(Mode, plan.typed(rest, True{}), MSkip{MTeleType{kind, own}}, MTeleType{kind, own})
    case MTeleType{+kind, +own} Lex.TAmp{}:
      Bool.pick(Mode, plan.typed(rest, False{}), MSkip{MTeleType{kind, own}}, MTeleType{kind, own})
    case MLhs{+outer, kind} Lex.TName{}:
      Bool.pick(Mode, plan.built(rest), MLhs{outer, KPat{}}, MLhs{outer, kind})
    case MLhs{+outer, kind} Lex.TUpper{}:
      Bool.pick(Mode, plan.group(rest), MLhs{outer, KPat{}}, MLhs{outer, kind})
    case MLhs{+outer, kind} Lex.TDotted{}:
      Bool.pick(Mode, plan.group(rest), MLhs{outer, KPat{}}, MLhs{outer, kind})
    case MLhs{outer, _kind} Lex.TColon{}:
      MLhsType{outer}
    case MLhs{_outer, _kind} Lex.TEq{}:
      MTerm{}
    case MLhs{_outer, _kind} Lex.TBind{}:
      MTerm{}
    case MLhsType{_outer} Lex.TEq{}:
      MTerm{}
    case MLhsType{_outer} Lex.TBind{}:
      MTerm{}
    case MLhsType{+outer} Lex.TAll{}:
      Bool.pick(Mode, plan.typed(rest, True{}), MSkip{MLhsType{outer}}, MLhsType{outer})
    case MLhsType{+outer} Lex.TAmp{}:
      Bool.pick(Mode, plan.typed(rest, False{}), MSkip{MLhsType{outer}}, MLhsType{outer})
    case MTerm{} Lex.TAll{}:
      Bool.pick(Mode, plan.typed(rest, True{}), MSkip{MTerm{}}, MTerm{})
    case MTerm{} Lex.TAmp{}:
      Bool.pick(Mode, plan.typed(rest, False{}), MSkip{MTerm{}}, MTerm{})
    case other _k:
      plan.skip(other)

# the mode the rest of a term is read in after a leaf of kind k saying t: a
# `%` with a name and an `@` behind it starts a named rewrite (`%h@e : P`),
# and its name and `@` are stepped over; any other leaf is read by its kind
def plan.after.term(k: Lex.TokKind, +t: String, +b: Bind, +rest: Tree.Node) -> Mode:
  match k:
    case Lex.TOp{}:
      Bool.pick(Mode, Bool.and(String.eq(t, "%"), plan.rewrites(rest)), MSkip{MSkip{MTerm{}}}, MTerm{})
    case other:
      plan.lmode(MTerm{}, other, b, rest)

# the mode the rest is read in after a leaf of kind k saying t: by its kind
# (plan.lmode), but for the `%` of a named rewrite in a term
def plan.after(mode: Mode, k: Lex.TokKind, +t: String, +b: Bind, +rest: Tree.Node) -> Mode:
  match mode:
    case MTerm{}:
      plan.after.term(k, t, b, rest)
    case other:
      plan.lmode(other, k, b, rest)

# does a leaf of kind k record a binder?
def plan.rec(mode: Mode, k: Lex.TokKind, +rest: Tree.Node) -> Bool:
  match mode k:
    case MCtor{} Lex.TName{}:
      True{}
    case MCtor{} Lex.TUpper{}:
      True{}
    case MCtor{} Lex.TDotted{}:
      True{}
    case MName{} Lex.TName{}:
      True{}
    case MName{} Lex.TUpper{}:
      True{}
    case MName{} Lex.TDotted{}:
      True{}
    case MTele{_kind} Lex.TOp{}:
      plan.named(rest)
    case MTele{_kind} Lex.TName{}:
      True{}
    case MTele{_kind} Lex.TUpper{}:
      True{}
    case MTeleType{_kind, _own} Lex.TAll{}:
      plan.typed(rest, True{})
    case MTeleType{_kind, _own} Lex.TAmp{}:
      plan.typed(rest, False{})
    case MLhs{_outer, _kind} Lex.TUpper{}:
      Bool.not(plan.group(rest))
    case MLhs{_outer, _kind} Lex.TName{}:
      Bool.not(plan.built(rest))
    case MLhsType{_outer} Lex.TAll{}:
      plan.typed(rest, True{})
    case MLhsType{_outer} Lex.TAmp{}:
      plan.typed(rest, False{})
    case MTerm{} Lex.TName{}:
      plan.lam(rest)
    case MTerm{} Lex.TAll{}:
      plan.typed(rest, True{})
    case MTerm{} Lex.TAmp{}:
      plan.typed(rest, False{})
    case _other _k:
      False{}

# does the binder a leaf records go into the environment at once? All do but
# an item's name and a constructor's, which the file's items hold, and a
# telescope's, which is in scope after its type (plan.held)
def plan.push(mode: Mode, k: Lex.TokKind, rest: Tree.Node) -> Bool:
  match mode:
    case MCtor{}:
      False{}
    case MName{}:
      False{}
    case MTele{_kind}:
      False{}
    case other:
      plan.rec(other, k, rest)

# the binder a telescope's type is the type of: none anywhere else
def plan.held(mode: Mode) -> List<&2, Bind>:
  match mode:
    case MTeleType{_kind, own}:
      own
    case _other:
      []

# is the leaf a `,`, the end of a telescope's type?
def plan.comma(k: Lex.TokKind) -> Bool:
  match k:
    case Lex.TComma{}:
      True{}
    case _other:
      False{}

# does a leaf of kind k use a name?
def plan.use(mode: Mode, k: Lex.TokKind, +rest: Tree.Node) -> Bool:
  match mode k:
    case MTeleType{_kind, _own} Lex.TName{}:
      True{}
    case MTeleType{_kind, _own} Lex.TUpper{}:
      True{}
    case MTeleType{_kind, _own} Lex.TDotted{}:
      True{}
    case MLhs{_outer, _kind} Lex.TName{}:
      plan.built(rest)
    case MLhs{_outer, _kind} Lex.TUpper{}:
      plan.group(rest)
    case MLhs{_outer, _kind} Lex.TDotted{}:
      plan.group(rest)
    case MLhsType{_outer} Lex.TName{}:
      True{}
    case MLhsType{_outer} Lex.TUpper{}:
      True{}
    case MLhsType{_outer} Lex.TDotted{}:
      True{}
    case MTerm{} Lex.TName{}:
      Bool.not(plan.lam(rest))
    case MTerm{} Lex.TUpper{}:
      True{}
    case MTerm{} Lex.TDotted{}:
      True{}
    case _other _k:
      False{}

# is a leaf of kind k the `:`, `=` or `<-` of a let, whose type and right side
# see the names outside the let?
def plan.keep(mode: Mode, k: Lex.TokKind) -> Bool:
  match mode k:
    case MLhs{_outer, _kind} Lex.TColon{}:
      True{}
    case MLhs{_outer, _kind} Lex.TEq{}:
      True{}
    case MLhs{_outer, _kind} Lex.TBind{}:
      True{}
    case MLhsType{_outer} Lex.TEq{}:
      True{}
    case MLhsType{_outer} Lex.TBind{}:
      True{}
    case _other _k:
      False{}

# the environment outside a let's left side
def plan.outer(mode: Mode) -> List<&2, Bind>:
  match mode:
    case MLhs{outer, _kind}:
      outer
    case MLhsType{outer}:
      outer
    case _other:
      []

# a binder at the next token, with the note its kind shows
def plan.ahead(tok: Lex.Tok, kind: BindKind, +note: String) -> Bind:
  match tok:
    case Lex.Tok{_k, t, l, c}:
      Bind{t, l, c, kind, note}

# the name of the next token, "" when there is none
def plan.ahead_name(tok: Lex.Tok) -> String:
  match tok:
    case Lex.Tok{_k, t, _l, _c}:
      t

# the binder a leaf records: its own name, or for `op name`, `@x:` and `&x:`
# the name after it. A telescope's binder notes its declaration
def plan.binder(mode: Mode, k: Lex.TokKind, +text: String, line: U32, col: U32, +rest: Tree.Node) -> Bind:
  match mode k:
    case MCtor{} _k:
      Bind{text, line, col, KCtor{}, ""}
    case MName{} _k:
      Bind{text, line, col, KItem{}, ""}
    case MTele{kind} Lex.TOp{}:
      plan.ahead(plan.peek(rest), kind, text ++ plan.ahead_name(plan.peek(rest)) ++ render(plan.tail(rest)))
    case MTele{kind} _k:
      Bind{text, line, col, kind, "" ++ text ++ render(rest)}
    case MTeleType{_kind, _own} _k:
      plan.ahead(plan.peek(rest), KTypeVar{}, "")
    case MLhs{_outer, kind} _k:
      Bind{text, line, col, kind, ""}
    case MLhsType{_outer} _k:
      plan.ahead(plan.peek(rest), KTypeVar{}, "")
    case MTerm{} Lex.TName{}:
      Bind{text, line, col, KLocal{}, ""}
    case MTerm{} _k:
      plan.ahead(plan.peek(rest), KTypeVar{}, "")
    case _other _k:
      Bind{text, line, col, KLocal{}, ""}

# a binder onto the environment, when there is one
def plan.pushed(push: Bool, +b: Bind, env: List<&2, Bind>) -> List<&2, Bind>:
  match push:
    case True{}:
      b <> env
    case False{}:
      env

# a binder onto the output, when there is one
def plan.recorded(rec: Bool, +b: Bind, out: Out) -> Out:
  match rec:
    case True{}:
      Out{binds, uses, scopes} = out
      Out{b <> binds, uses, scopes}
    case False{}:
      out

# a use onto the output, when there is one
def plan.used(usd: Bool, +name: String, line: U32, col: U32, env: List<&2, Bind>, ns: Names, out: Out) -> Out:
  match usd:
    case True{}:
      out_of(use(name, line, col, env, ns, out))
    case False{}:
      out

# the environment the rest is read with after a leaf: the one outside a
# let's left side at its `:` or `=`, else this one with the leaf's binder on
# it
def plan.enter(
  keep: Bool,
  outer: List<&2, Bind>,
  push: Bool,
  +b: Bind,
  env: List<&2, Bind>
) -> List<&2, Bind>:
  match keep:
    case True{}:
      outer
    case False{}:
      plan.pushed(push, b, env)

# the mode a group's insides are read in; MStop when they mean nothing here
def plan.ginner(mode: Mode, +gt: String) -> Mode:
  match mode:
    case MSig{}:
      MTele{tele_kind(gt)}
    case MTeleType{_kind, _own}:
      MTerm{}
    case MLhs{outer, _kind}:
      MLhs{outer, KPat{}}
    case MLhsType{_outer}:
      MTerm{}
    case MTerm{}:
      MTerm{}
    case _other:
      MStop{}

# the mode the rest is read in after a group
def plan.gnext(mode: Mode) -> Mode:
  match mode:
    case MSig{}:
      MTerm{}
    case MLhs{outer, _kind}:
      MLhs{outer, KPat{}}
    case other:
      plan.skip(other)

# do the names a group binds stay bound after it? A signature's parameters
# and a pattern's binders do
def plan.gkeeps(mode: Mode) -> Bool:
  match mode:
    case MSig{}:
      True{}
    case MLhs{_outer, _kind}:
      True{}
    case _other:
      False{}

# the mode a statement's header is read in
def plan.kmode(mode: Mode, sk: Tree.StmtKind, +env: List<&2, Bind>) -> Mode:
  match mode sk:
    case MBlock{} Tree.SDef{}:
      MHead{}
    case MBlock{} Tree.SLaw{}:
      MHead{}
    case MBlock{} Tree.SType{}:
      MHead{}
    case MBlock{} Tree.SImport{}:
      MStop{}
    case MBlock{} Tree.SCase{}:
      MLhs{env, KPat{}}
    case MBlock{} Tree.SFor{}:
      MLhs{env, KFor{}}
    case MBlock{} Tree.SLet{}:
      MLhs{env, KLocal{}}
    case MBlock{} Tree.STerm{}:
      MTerm{}
    case MCtors{} _sk:
      MCtor{}
    case _other _sk:
      MStop{}

# the mode a statement's body is read in
def plan.bmode(mode: Mode, sk: Tree.StmtKind) -> Mode:
  match mode sk:
    case MBlock{} Tree.SType{}:
      MCtors{}
    case MBlock{} Tree.SImport{}:
      MStop{}
    case MBlock{} _sk:
      MBlock{}
    case _other _sk:
      MStop{}

# is the scope recorded before a statement's header?
def plan.mark_head(mode: Mode, sk: Tree.StmtKind) -> Bool:
  match mode sk:
    case MBlock{} Tree.SCase{}:
      True{}
    case MBlock{} Tree.SFor{}:
      True{}
    case MBlock{} Tree.SLet{}:
      True{}
    case MBlock{} Tree.STerm{}:
      True{}
    case MCtors{} _sk:
      True{}
    case _other _sk:
      False{}

# is the scope recorded between a statement's header and its body? A def's is
def plan.mark_body(mode: Mode, sk: Tree.StmtKind) -> Bool:
  match mode sk:
    case MBlock{} Tree.SDef{}:
      True{}
    case _other _sk:
      False{}

# the scope recorded onto the output, when it is
def plan.marked(yes: Bool, line: U32, +env: List<&2, Bind>, out: Out) -> Out:
  match yes:
    case True{}:
      mark(line, env, out)
    case False{}:
      out

# does a statement close its scope for the statements after it? All but a
# let and a `for` in a block do
def plan.scoped(mode: Mode, sk: Tree.StmtKind) -> Bool:
  match mode sk:
    case MBlock{} Tree.SFor{}:
      False{}
    case MBlock{} Tree.SLet{}:
      False{}
    case _other _sk:
      True{}

# the mode the statements after a statement are read in
def plan.snext(mode: Mode) -> Mode:
  match mode:
    case MBlock{}:
      MBlock{}
    case MCtors{}:
      MCtors{}
    case other:
      plan.skip(other)

# what the lines under a statement are to it. Bend's blocks are layout-free,
# and the tree puts every deeper line under the line above it, so under a
# let they are one of three things, told by the let's last token: its value
# (the let's own line ends in `=` or `<-`), the body of the lambda that is
# its value (it ends in `=>`), or simply the next statements
type Under is Data:
  UNext{}
  UValue{}
  ULambda{}

# the kind of a chain's last node when it is a leaf; a space's for a chain
# that ends in a group or holds nothing
def plan.last(kids: Tree.Node) -> Lex.TokKind:
  match kids:
    case Tree.NCons{Tree.Leaf{Lex.Tok{k, _t, _l, _c}}, Tree.NNil{}}:
      k
    case Tree.NCons{_h, Tree.NNil{}}:
      Lex.TSpace{}
    case Tree.NCons{_h, rest}:
      plan.last(rest)
    case _other:
      Lex.TSpace{}

# what a let's last token says of the lines under it
def plan.wraps.by(k: Lex.TokKind) -> Under:
  match k:
    case Lex.TEq{}:
      UValue{}
    case Lex.TBind{}:
      UValue{}
    case Lex.TLam{}:
      ULambda{}
    case _other:
      UNext{}

# what the lines under a let are to it: with none under it, nothing is asked
def plan.wraps.let(kids: Tree.Node, body: Tree.Node) -> Under:
  match body:
    case Tree.NCons{_h, _t}:
      plan.wraps.by(plan.last(kids))
    case _other:
      UNext{}

# what the lines under a statement are to it: only a let in a block has a
# value or a lambda's body there
def plan.wraps(mode: Mode, sk: Tree.StmtKind, kids: Tree.Node, body: Tree.Node) -> Under:
  match mode sk:
    case MBlock{} Tree.SLet{}:
      plan.wraps.let(kids, body)
    case _other _sk:
      UNext{}

# the environment the lines under a statement are read with. The next
# statements see what the header left (a let's names included). A let's
# value sees the names outside the let, as its right side does on one line
# (`st =` then `step(st)` reads the old st). A lambda's body sees those and
# the lambda's parameters: what the let's own line leaves when it is read as
# a term (inner)
def plan.under(
  u: Under,
  outer: List<&2, Bind>,
  after: List<&2, Bind>,
  inner: Unit -> List<&2, Bind>
) -> List<&2, Bind>:
  match u:
    case UNext{}:
      after
    case UValue{}:
      outer
    case ULambda{}:
      inner(Unit{})

# the walk: one node in one mode, against an environment. It takes the node
# apart as far as its head, and the plan above says what the head does in
# this mode. Every recursive call is on a subtree (kids, body, gkids or
# rest), never on n itself
def walk(n: Tree.Node, +mode: Mode, +env: List<&2, Bind>, +ns: Names, out: Out) -> W:
  match n:
    case Tree.NCons{hd, +rest}:
      match hd:
        case Tree.Leaf{Lex.Tok{+k, +t, +l, +c}}:
          +keep = plan.keep(mode, k)
          +bb = plan.binder(mode, k, t, l, c, rest)
          +o1 = plan.recorded(plan.rec(mode, k, rest), bb, out)
          +o2 = plan.used(plan.use(mode, k, rest), t, l, c, env, ns, o1)
          +e1 = Bool.pick(List<&2, Bind>, plan.comma(k), List.append(&2, Bind, plan.held(mode), env), env)
          +e2 = plan.enter(keep, plan.outer(mode), plan.push(mode, k, rest), bb, e1)
          +r = walk(rest, plan.after(mode, k, t, bb, rest), e2, ns, o2)
          W{Bool.pick(List<&2, Bind>, keep, env, env_of(r)), out_of(r)}
        case Tree.Group{Lex.Tok{_gk, gt, _gl, _gc}, gkids, _close}:
          +g = walk(gkids, plan.ginner(mode, gt), env, ns, out)
          walk(rest, plan.gnext(mode), Bool.pick(List<&2, Bind>, plan.gkeeps(mode), env_of(g), env), ns, out_of(g))
        case Tree.Stmt{+sk, +kids, +body}:
          +h = walk(kids, plan.kmode(mode, sk, env), env, ns,
            plan.marked(plan.mark_head(mode, sk), Tree.line(kids), env, out))
          +under = plan.under(plan.wraps(mode, sk, kids, body), env, env_of(h),
            _u => env_of(walk(kids, MTerm{}, env, ns, Out{[], [], []})))
          +b = walk(body, plan.bmode(mode, sk), under, ns,
            plan.marked(plan.mark_body(mode, sk), Tree.line(kids), env_of(h), out_of(h)))
          walk(rest, plan.snext(mode), Bool.pick(List<&2, Bind>, plan.scoped(mode, sk), env, env_of(h)), ns, out_of(b))
        case _other:
          walk(rest, plan.skip(mode), env, ns, out)
    case _other:
      W{List.append(&2, Bind, plan.held(mode), env), out}

# notes
# -----

# leading spaces dropped
def lstrip(cs: List<&2, Char>) -> List<&2, Char>:
  match cs:
    case Con{' ', t}:
      lstrip(t)
    case other:
      other

# a line's text without its indentation
def stripped(+text: String) -> String:
  String.from_list(lstrip(String.to_list(text)))

# a declaration carries its own note; anything else shows the line that
# bound it, which `text` gives only when it is asked for
def note_for(kind: BindKind, +note: String, text: Unit -> String) -> String:
  match kind:
    case KParam{}:
      note
    case KField{}:
      note
    case KTypeParam{}:
      note
    case other:
      text(Unit{})

# the lines from line `line` on, given the lines from line `at` on: a step
# forward from where the last binder was, not a walk from the first line
def annotate.ahead(+line: U32, +at: U32, cur: List<&2, String>) -> List<&2, String>:
  List.drop(&2, String, cur, U32.to_nat(U32.sub(line, at)))

# the first line of these, or ""
def annotate.head(+cur: List<&2, String>) -> String:
  Maybe.default(&2, String, List.head(&2, String, cur), "")

# a line read from the first, for a binder behind the last one
def annotate.back(lines: List<&2, String>, +line: U32) -> String:
  Maybe.default(&2, String, List.get(&2, String, lines, U32.to_nat(line)), "")

# every binder with its note filled. Binders come in source order, so the
# lines are read once, front to back, from where the last binder was (`cur`
# holds the lines from line `at` on); a binder behind that point reads its
# line from the start
def annotate.go(binds: List<&2, Bind>, +lines: List<&2, String>, +at: U32, +cur: List<&2, String>) -> List<&2, Bind>:
  match binds:
    case Nil{}:
      Nil{}
    case Con{Bind{name, +line, col, +kind, note}, rest}:
      +ahead = U32.is_ge(line, at)
      +here = Lazy.either(List<&2, String>, ahead, _u => annotate.ahead(line, at, cur), _v => cur)
      +text = Lazy.either(String, ahead, _u => annotate.head(here), _v => annotate.back(lines, line))
      Bind{name, line, col, kind, note_for(kind, note, _w => stripped(text))}
        <> annotate.go(rest, lines, Bool.pick(U32, ahead, line, at), here)

# every binder with its note filled
def annotate(binds: List<&2, Bind>, +lines: List<&2, String>) -> List<&2, Bind>:
  annotate.go(binds, lines, 0, lines)

# where a lambda's scope ends
# ----------------------------
# The walk reads a chain from left to right, and what a lambda or an arrow
# binds stays bound to the chain's end. In a list of arguments it ends
# sooner, at the comma: the last `x` of `f(x => x, x)` is not the lambda's.
# In brackets it ends at the closing one: the `x` of a last parameter
# `f: @x: A -> B` is not the def's. So before the walk, a lambda (`x =>`) or
# a typed arrow (`@x:`, `&x:`) is put, through to that comma or bracket, in a
# group of its own, and what a group binds ends with it
# (laws/BinderResolvesInnermostFirst.bend). Outside brackets, one with no
# comma after it is left alone: a let that ends in `=>` binds for the lines
# under it.

# a chain cut at its first comma: the nodes before it, and the comma with all
# after it, nothing when there is none
type Cut is Data:
  Cut{elem: Tree.Node, after: Tree.Node}

# one chain put before another
def scopes.join(a: Tree.Node, b: Tree.Node) -> Tree.Node:
  match a:
    case Tree.NCons{h, rest}:
      Tree.NCons{h, scopes.join(rest, b)}
    case Tree.NNil{}:
      b
    case other:
      Tree.NCons{other, b}

# a cut chain, whole again
def scopes.whole(ct: Cut) -> Tree.Node:
  Cut{elem, after} = ct
  scopes.join(elem, after)

# a group no one wrote
def scopes.group(kids: Tree.Node) -> Tree.Node:
  Tree.Group{Lex.Tok{Lex.TOpen{}, "", 0, 0}, kids, None{}}

# does something end a binding form: a comma after it, or the bracket its
# chain is in?
def scopes.ends(inside: Bool, after: Tree.Node) -> Bool:
  match after:
    case Tree.NCons{_c, _rest}:
      True{}
    case _other:
      inside

# a binding form that something ends, in a group; another as it is
def scopes.shut(ends: Bool, elem: Tree.Node, after: Tree.Node) -> Cut:
  match ends:
    case True{}:
      Cut{Tree.NCons{scopes.group(elem), Tree.NNil{}}, after}
    case False{}:
      Cut{elem, after}

# a node put before a cut chain; inside: the chain is in brackets; binds: the
# node starts a lambda or a typed arrow
def scopes.put(inside: Bool, h: Tree.Node, comma: Bool, binds: Bool, ct: Cut) -> Cut:
  match comma binds ct:
    case True{} _b Cut{elem, after}:
      Cut{Tree.NNil{}, Tree.NCons{h, scopes.join(elem, after)}}
    case False{} True{} Cut{elem, +after}:
      scopes.shut(scopes.ends(inside, after), Tree.NCons{h, elem}, after)
    case False{} False{} Cut{elem, after}:
      Cut{Tree.NCons{h, elem}, after}

# does a leaf of this kind start a lambda or a typed arrow, before this rest?
def scopes.binds(k: Lex.TokKind, rest: Tree.Node) -> Bool:
  match k:
    case Lex.TName{}:
      plan.lam(rest)
    case Lex.TAll{}:
      plan.typed(rest, True{})
    case Lex.TAmp{}:
      plan.typed(rest, False{})
    case _other:
      False{}

# is the next leaf still inside the head of a named rewrite, `%h@`, whose `@`
# starts no arrow? rw: this one is
def scopes.rewrites(rw: Bool, k: Lex.TokKind, +t: String, +rest: Tree.Node) -> Bool:
  match k:
    case Lex.TOp{}:
      Bool.and(String.eq(t, "%"), plan.rewrites(rest))
    case Lex.TName{}:
      rw
    case Lex.TUpper{}:
      rw
    case _other:
      False{}

# a tree with each such form in a group of its own, cut at its first comma;
# inside: the chain is in brackets
def scopes.cut(n: Tree.Node, +inside: Bool, +rw: Bool) -> Cut:
  match n:
    case Tree.NCons{Tree.Leaf{Lex.Tok{+k, +t, l, c}}, +rest}:
      +binds = Bool.and(Bool.not(rw), scopes.binds(k, rest))
      scopes.put(inside, Tree.Leaf{Lex.Tok{k, t, l, c}}, Lex.is_comma(k), binds,
        scopes.cut(rest, inside, scopes.rewrites(rw, k, t, rest)))
    case Tree.NCons{Tree.Group{open, kids, close}, rest}:
      scopes.put(inside, Tree.Group{open, scopes.whole(scopes.cut(kids, True{}, False{})), close}, False{}, False{},
        scopes.cut(rest, inside, False{}))
    case Tree.NCons{Tree.Stmt{sk, kids, body}, rest}:
      scopes.put(inside,
        Tree.Stmt{sk, scopes.whole(scopes.cut(kids, False{}, False{})),
          scopes.whole(scopes.cut(body, False{}, False{}))},
        False{}, False{}, scopes.cut(rest, inside, False{}))
    case Tree.NCons{h, rest}:
      scopes.put(inside, h, False{}, False{}, scopes.cut(rest, inside, False{}))
    case other:
      Cut{other, Tree.NNil{}}

# a tree as the walk reads it: each lambda and typed arrow that a comma or a
# bracket ends in a group of its own
def scoped(root: Tree.Node) -> Tree.Node:
  scopes.whole(scopes.cut(root, False{}, False{}))

# lines that go on
# ----------------
# The tree makes a statement of each line outside a bracket, so a pattern or
# an arrow type written over several lines is several statements, and what the
# first of them binds is not bound in the next. Before the walk they are made
# one (laws/BinderReadsLinesThatGoOn.bend): a term whose line ends in `->` or
# `&` goes on to the term after it, a `for` that does goes on to the term
# under it, and a case goes on until a line that holds its `:`.

# a token no term ends in: more of it is to come
def joined.open(k: Lex.TokKind) -> Bool:
  match k:
    case Lex.TArrow{}:
      True{}
    case Lex.TAmp{}:
      True{}
    case _other:
      False{}

# a `:` among a line's own tokens?
def joined.colon(kids: Tree.Node) -> Bool:
  match kids:
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TColon{}, _t, _l, _c}}, _r}:
      True{}
    case Tree.NCons{_h, rest}:
      joined.colon(rest)
    case _other:
      False{}

# the lines a case goes on to: their tokens, what is under the last of them,
# and what follows it
type More is Data:
  More{kids: Tree.Node, body: Tree.Node, rest: Tree.Node}

# a line before the ones found after it. One with lines of its own under it
# is no pattern
def joined.before(under: Tree.Node, kids: Tree.Node, found: Maybe<&2, More>) -> Maybe<&2, More>:
  match under found:
    case Tree.NNil{} Some{More{more, body, rest}}:
      Some{More{scopes.join(kids, more), body, rest}}
    case _under _found:
      None{}

# the lines a case goes on to, through the first that holds a `:`; none when
# there is none, or something else comes before it
def joined.pats(n: Tree.Node) -> Maybe<&2, More>:
  match n:
    case Tree.NCons{Tree.Stmt{Tree.STerm{}, +kids, +body}, +rest}:
      Lazy.stop(Maybe<&2, More>, joined.colon(kids), Some{More{kids, body, rest}},
        _u => joined.before(body, kids, joined.pats(rest)))
    case _other:
      None{}

# a case with the lines under it that it goes on to; the ones left are its
# body
def joined.under(kids: Tree.Node, body: Tree.Node, rest: Tree.Node, found: Maybe<&2, More>) -> Tree.Node:
  match found:
    case None{}:
      Tree.NCons{Tree.Stmt{Tree.SCase{}, kids, body}, rest}
    case Some{More{more, below, left}}:
      Tree.NCons{Tree.Stmt{Tree.SCase{}, scopes.join(kids, more), scopes.join(below, left)}, rest}

# a case with the lines beside it that it goes on to
def joined.beside(kids: Tree.Node, rest: Tree.Node, found: Maybe<&2, More>) -> Tree.Node:
  match found:
    case None{}:
      Tree.NCons{Tree.Stmt{Tree.SCase{}, kids, Tree.NNil{}}, rest}
    case Some{More{more, below, left}}:
      Tree.NCons{Tree.Stmt{Tree.SCase{}, scopes.join(kids, more), below}, left}

# a case with no `:` on its line, made one with the lines it goes on to
def joined.case(kids: Tree.Node, +body: Tree.Node, +rest: Tree.Node) -> Tree.Node:
  match body:
    case Tree.NNil{}:
      joined.beside(kids, rest, joined.pats(rest))
    case _some:
      joined.under(kids, body, rest, joined.pats(body))

# a term whose line ends open, made one with the term after it
def joined.term(kids: Tree.Node, body: Tree.Node, rest: Tree.Node) -> Tree.Node:
  match body rest:
    case Tree.NNil{} Tree.NCons{Tree.Stmt{Tree.STerm{}, more, below}, left}:
      Tree.NCons{Tree.Stmt{Tree.STerm{}, scopes.join(kids, more), below}, left}
    case under after:
      Tree.NCons{Tree.Stmt{Tree.STerm{}, kids, under}, after}

# a `for` whose line ends open, made one with the term under it
def joined.for(kids: Tree.Node, body: Tree.Node, rest: Tree.Node) -> Tree.Node:
  match body:
    case Tree.NCons{Tree.Stmt{Tree.STerm{}, more, below}, left}:
      Tree.NCons{Tree.Stmt{Tree.SFor{}, scopes.join(kids, more), scopes.join(below, left)}, rest}
    case other:
      Tree.NCons{Tree.Stmt{Tree.SFor{}, kids, other}, rest}

# a statement put before the ones after it, made one with those it goes on to
def joined.stmt(sk: Tree.StmtKind, +kids: Tree.Node, +body: Tree.Node, +rest: Tree.Node) -> Tree.Node:
  match sk:
    case Tree.STerm{}:
      Lazy.either(Tree.Node, joined.open(plan.last(kids)), _u => joined.term(kids, body, rest),
        _v => Tree.NCons{Tree.Stmt{Tree.STerm{}, kids, body}, rest})
    case Tree.SCase{}:
      Lazy.either(Tree.Node, joined.colon(kids), _u => Tree.NCons{Tree.Stmt{Tree.SCase{}, kids, body}, rest},
        _v => joined.case(kids, body, rest))
    case Tree.SFor{}:
      Lazy.either(Tree.Node, joined.open(plan.last(kids)), _u => joined.for(kids, body, rest),
        _v => Tree.NCons{Tree.Stmt{Tree.SFor{}, kids, body}, rest})
    case other:
      Tree.NCons{Tree.Stmt{other, kids, body}, rest}

# a tree with each statement that goes on over several lines made one
def joined(n: Tree.Node) -> Tree.Node:
  match n:
    case Tree.NCons{Tree.Stmt{sk, kids, body}, rest}:
      joined.stmt(sk, kids, joined(body), joined(rest))
    case Tree.NCons{h, rest}:
      Tree.NCons{h, joined(rest)}
    case other:
      other

# a case's body on its own line
# -----------------------------
# `case P{a}: body` is one statement in the tree, its body the last tokens of
# the line. Before the walk that body is made a statement under the case, as
# if it were written on the line below (laws/BinderReadsOneLineCases.bend).

# a case's line cut after its first `:`: up to it, and past it
type Halves is Data:
  Halves{head: Tree.Node, tail: Tree.Node}

# a node before the first half
def halves.onto(h: Tree.Node, ct: Halves) -> Halves:
  Halves{head, tail} = ct
  Halves{Tree.NCons{h, head}, tail}

# a line cut after its first `:`; nothing is past it when there is none
def halves(kids: Tree.Node) -> Halves:
  match kids:
    case Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TColon{}, t, l, c}}, rest}:
      Halves{Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TColon{}, t, l, c}}, Tree.NNil{}}, rest}
    case Tree.NCons{h, rest}:
      halves.onto(h, halves(rest))
    case other:
      Halves{other, Tree.NNil{}}

# what a case's body is as a statement: a let when the tree reads a line of
# those tokens as one, else a term. No body is a def, so the `@` a def's
# attribute starts with (`@unsafe`) is none here
def inlined.kind(k: Tree.StmtKind) -> Tree.StmtKind:
  match k:
    case Tree.SLet{}:
      Tree.SLet{}
    case _other:
      Tree.STerm{}

# a case with what is past its `:` as a statement under it, and the lines
# under the case under that
def inlined.case(kids: Tree.Node, body: Tree.Node, ct: Halves) -> Tree.Node:
  match ct:
    case Halves{head, Tree.NCons{+h, +t}}:
      Tree.Stmt{Tree.SCase{}, head,
        Tree.NCons{Tree.Stmt{inlined.kind(Tree.classify(Tree.NCons{h, t})), Tree.NCons{h, t}, body}, Tree.NNil{}}}
    case _whole:
      Tree.Stmt{Tree.SCase{}, kids, body}

# a statement with its own line's body under it, when it is a case
def inlined.stmt(sk: Tree.StmtKind, +kids: Tree.Node, body: Tree.Node) -> Tree.Node:
  match sk:
    case Tree.SCase{}:
      inlined.case(kids, body, halves(kids))
    case other:
      Tree.Stmt{other, kids, body}

# a tree with the body on each case's own line made a statement under it
def inlined(n: Tree.Node) -> Tree.Node:
  match n:
    case Tree.NCons{Tree.Stmt{sk, kids, body}, rest}:
      Tree.NCons{inlined.stmt(sk, kids, inlined(body)), inlined(rest)}
    case Tree.NCons{h, rest}:
      Tree.NCons{h, inlined(rest)}
    case other:
      other

# putting it together
# -------------------

# the gathered output, in source order and annotated
def finish(o: Out, lines: List<&2, String>) -> Bound:
  Out{binds, uses, scopes} = o
  Bound{annotate(List.reverse(&2, Bind, binds), lines), List.reverse(&2, Use, uses), List.reverse(&2, Scope, scopes)}

# the binding structure of a parsed source
def of_tree(+root: Tree.Node, lines: List<&2, String>) -> Bound:
  finish(
    out_of(walk(scoped(inlined(joined(root))), MBlock{}, [], names_of(items(root, []), aliases(root, [])),
      Out{[], [], []})), lines)

# the binding structure of a source
def bound(+source: String) -> Bound:
  of_tree(Tree.parse(source), String.lines(source))

# queries
# -------

# where a name is: a binder, or a use of one
type Site is Data:
  SBind{bind: Bind}
  SUse{use: Use}

# does the name at (l, c) cover the position (line, col)?
def covers(+l2: U32, +c2: U32, +name: String, +line: U32, +col: U32) -> Bool:
  +end = (c2 + U32.from_nat(String.length(name)) : U32)
  Bool.and(U32.is_eq(l2, line), Bool.and(U32.is_le(c2, col), U32.is_lt(col, end)))

# the binder whose name covers a position; hit: the one before binds did,
# so the search stops there
def bind_at.go(binds: List<&2, Bind>, +line: U32, +col: U32, hit: Maybe<&2, Site>) -> Maybe<&2, Site>:
  match binds:
    case Nil{}:
      hit
    case Con{Bind{+name, +l, +c, kind, note}, rest}:
      match hit:
        case Some{x}:
          Some{x}
        case None{}:
          bind_at.go(rest, line, col,
            Bool.pick(Maybe<&2, Site>, covers(l, c, name, line, col), Some{SBind{Bind{name, l, c, kind, note}}},
              None{}))

# the binder whose name covers a position
def bind_at(binds: List<&2, Bind>, +line: U32, +col: U32) -> Maybe<&2, Site>:
  bind_at.go(binds, line, col, None{})

# the use whose name covers a position; hit: the one before uses did, so the
# search stops there
def use_at.go(uses: List<&2, Use>, +line: U32, +col: U32, hit: Maybe<&2, Site>) -> Maybe<&2, Site>:
  match uses:
    case Nil{}:
      hit
    case Con{Use{+name, +l, +c, tg}, rest}:
      match hit:
        case Some{x}:
          Some{x}
        case None{}:
          use_at.go(rest, line, col,
            Bool.pick(Maybe<&2, Site>, covers(l, c, name, line, col), Some{SUse{Use{name, l, c, tg}}}, None{}))

# the use whose name covers a position
def use_at(uses: List<&2, Use>, +line: U32, +col: U32) -> Maybe<&2, Site>:
  use_at.go(uses, line, col, None{})

def at.or(m: Maybe<&2, Site>, uses: List<&2, Use>, line: U32, col: U32) -> Maybe<&2, Site>:
  match m:
    case Some{site}:
      Some{site}
    case None{}:
      use_at(uses, line, col)

# the site at a position
def at(b: Bound, +line: U32, +col: U32) -> Maybe<&2, Site>:
  Bound{binds, uses, scopes} = b
  at.or(bind_at(binds, line, col), uses, line, col)

# the binder at a position (a use's target, or the binder itself); hit: the
# one before binds was, so the search stops there
def binder.go(binds: List<&2, Bind>, +line: U32, +col: U32, hit: Maybe<&2, Bind>) -> Maybe<&2, Bind>:
  match binds:
    case Nil{}:
      hit
    case Con{Bind{name, +l, +c, kind, note}, rest}:
      match hit:
        case Some{x}:
          Some{x}
        case None{}:
          +here = Bool.and(U32.is_eq(l, line), U32.is_eq(c, col))
          binder.go(rest, line, col, Bool.pick(Maybe<&2, Bind>, here, Some{Bind{name, l, c, kind, note}}, None{}))

# the binder at a position (a use's target, or the binder itself)
def binder(binds: List<&2, Bind>, +line: U32, +col: U32) -> Maybe<&2, Bind>:
  binder.go(binds, line, col, None{})

# the names in scope at a line: those of the statement on it, else of the
# nearest statement above
def visible.go(scopes: List<&2, Scope>, +qline: U32, best: List<&2, Bind>) -> List<&2, Bind>:
  match scopes:
    case Nil{}:
      best
    case Con{Scope{+line, env}, rest}:
      +hit = U32.is_le(line, qline)
      visible.go(rest, qline, Bool.pick(List<&2, Bind>, hit, env, best))

# the scopes hold binders before their notes were filled: read each back
def noted(m: Maybe<&2, Bind>, b: Bind) -> Bind:
  match m:
    case None{}:
      b
    case Some{full}:
      full

# does (l1, c1) come before (l2, c2) in the source?
def before(+l1: U32, +c1: U32, +l2: U32, +c2: U32) -> Bool:
  Bool.or(U32.is_lt(l1, l2), Bool.and(U32.is_eq(l1, l2), U32.is_lt(c1, c2)))

# does a cursor's head sit at or after a position (the seek stops there)?
def seek.stop(cur: List<&2, Bind>, +line: U32, +col: U32) -> Bool:
  match cur:
    case Nil{}:
      True{}
    case Con{Bind{name, +l, +c, kind, note}, rest}:
      Bool.not(before(l, c, line, col))

# the binders from the first one not before a position on; the binders are in
# source order, so none this drops sits at the position. stop is seek.stop of
# binds, carried so the step stays a loop
def seek(binds: List<&2, Bind>, +line: U32, +col: U32, +stop: Bool) -> List<&2, Bind>:
  match binds:
    case Nil{}:
      Nil{}
    case Con{h, +rest}:
      match stop:
        case True{}:
          h <> rest
        case False{}:
          seek(rest, line, col, seek.stop(rest, line, col))

# the binder at the head of a cursor, when it sits at the position
def seek.head(cur: List<&2, Bind>, +line: U32, +col: U32) -> Maybe<&2, Bind>:
  match cur:
    case Nil{}:
      None{}
    case Con{Bind{name, +l, +c, kind, note}, rest}:
      Bool.pick(Maybe<&2, Bind>, Bool.and(U32.is_eq(l, line), U32.is_eq(c, col)), Some{Bind{name, l, c, kind, note}},
        None{})

# each binder of an environment, outermost first, with the note its annotated
# twin carries, pushed onto acc (so acc ends innermost first again). cur is a
# cursor into binds that drops only binders before (tl, tc), the last one
# read: an environment's binders were pushed in source order, so each lookup
# picks up where the last stopped and binds is read once, not once per
# binder. A binder before the last one read starts the cursor over
def refresh.go(
  env: List<&2, Bind>,
  +binds: List<&2, Bind>,
  +cur: List<&2, Bind>,
  +tl: U32,
  +tc: U32,
  acc: List<&2, Bind>
) -> List<&2, Bind>:
  match env:
    case Nil{}:
      acc
    case Con{Bind{name, +l, +c, kind, note}, rest}:
      +start = Bool.pick(List<&2, Bind>, before(l, c, tl, tc), binds, cur)
      +from = seek(start, l, c, seek.stop(start, l, c))
      refresh.go(rest, binds, from, l, c, noted(seek.head(from, l, c), Bind{name, l, c, kind, note}) <> acc)

# each binder of an environment, with the note its annotated twin carries
def refresh(env: List<&2, Bind>, +binds: List<&2, Bind>) -> List<&2, Bind>:
  refresh.go(List.reverse(&2, Bind, env), binds, binds, 0, 0, [])

# the names in scope at a line: those of the statement on it, else of the
# nearest statement above
def visible(b: Bound, qline: U32) -> List<&2, Bind>:
  Bound{binds, uses, scopes} = b
  refresh(visible.go(scopes, qline, []), binds)

# every position a binder is named at: its own, then its uses'
def sites.go(uses: List<&2, Use>, +line: U32, +col: U32) -> List<&2, Pos>:
  match uses:
    case Nil{}:
      Nil{}
    case Con{Use{name, l, c, TLocal{+tl, +tc}}, rest}:
      +more = sites.go(rest, line, col)
      Bool.pick(List<&2, Pos>, Bool.and(U32.is_eq(tl, line), U32.is_eq(tc, col)), Pos{l, c} <> more, more)
    case Con{other, rest}:
      sites.go(rest, line, col)

# every position a binder is named at: its own, then its uses'
def sites(b: Bound, +line: U32, +col: U32) -> List<&2, Pos>:
  Bound{binds, uses, scopes} = b
  Pos{line, col} <> sites.go(uses, line, col)

# every position an item of the file is named at: its declaration, then its
# uses
def item_sites.binds(binds: List<&2, Bind>, +name: String) -> List<&2, Pos>:
  match binds:
    case Nil{}:
      Nil{}
    case Con{Bind{+n, l, c, KItem{}, note}, rest}:
      +more = item_sites.binds(rest, name)
      Bool.pick(List<&2, Pos>, String.eq(n, name), Pos{l, c} <> more, more)
    case Con{Bind{+n, l, c, KCtor{}, note}, rest}:
      +more = item_sites.binds(rest, name)
      Bool.pick(List<&2, Pos>, String.eq(n, name), Pos{l, c} <> more, more)
    case Con{other, rest}:
      item_sites.binds(rest, name)

def item_sites.uses(uses: List<&2, Use>, +name: String) -> List<&2, Pos>:
  match uses:
    case Nil{}:
      Nil{}
    case Con{Use{n, l, c, TItem{+t}}, rest}:
      +more = item_sites.uses(rest, name)
      Bool.pick(List<&2, Pos>, String.eq(t, name), Pos{l, c} <> more, more)
    case Con{other, rest}:
      item_sites.uses(rest, name)

# every position an item of the file is named at: its declaration, then its
# uses
def item_sites(b: Bound, +name: String) -> List<&2, Pos>:
  Bound{binds, uses, scopes} = b
  List.append(&2, Pos, item_sites.binds(binds, name), item_sites.uses(uses, name))

# every position a name not of this file is used at (Base, or through an
# alias)
def named_sites.go(uses: List<&2, Use>, +name: String) -> List<&2, Pos>:
  match uses:
    case Nil{}:
      Nil{}
    case Con{Use{+n, l, c, TLocal{tl, tc}}, rest}:
      named_sites.go(rest, name)
    case Con{Use{+n, l, c, tg}, rest}:
      +more = named_sites.go(rest, name)
      Bool.pick(List<&2, Pos>, String.eq(n, name), Pos{l, c} <> more, more)

# every position a name not of this file is used at (Base, or through an
# alias)
def named_sites(b: Bound, +name: String) -> List<&2, Pos>:
  Bound{binds, uses, scopes} = b
  named_sites.go(uses, name)
