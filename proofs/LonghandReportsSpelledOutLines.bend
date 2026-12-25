# proofs of laws/LonghandReportsSpelledOutLines.bend
import Base
import ../src/finding.bend as F
import ../src/paths.bend as Paths
import ../src/role.bend as Role
import ../src/lazy/lazy.bend as Lazy
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree
import ../src/rules/calls.bend as Calls
import ../src/rules/correctness/pick.bend as Pick
import ../src/rules/style/rebind.bend as Rebind
import ../src/rules/style/longhand.bend as Longhand
import ../laws/LonghandReportsSpelledOutLines.bend as Laws
import ../laws/RoleLawFileNamed.bend as L1

# longhand: each test of the rule is shown to be the law's own reading of
# the same tokens, case by case over the tree; then the walk, which hands its
# findings on, is the law's list with the rest after it.

# findings regrouped to the left
law lh.assoc:
  for a: List<&2, F.Finding>
  for +b: List<&2, F.Finding>
  for +c: List<&2, F.Finding>
  {List.append(&2, F.Finding, a, List.append(&2, F.Finding, b, c))
    == List.append(&2, F.Finding, List.append(&2, F.Finding, a, b), c) : List<&2, F.Finding>}

def lh.assoc(a, b, c):
  match a:
    case Nil{}:
      {==}
    case Con{+x, xs}:
      Equal.cong(List<&2, F.Finding>, List<&2, F.Finding>, z => x <> z,
        List.append(&2, F.Finding, xs, List.append(&2, F.Finding, b, c)),
        List.append(&2, F.Finding, List.append(&2, F.Finding, xs, b), c), lh.assoc(xs, b, c))

# a leaf's text, read twice
law lh.text:
  for n: Tree.Node
  {Calls.leaf.text(n) == Laws.text(n) : String}

def lh.text(n):
  match n:
    case Tree.Leaf{Lex.Tok{k, t, l, c}}:
      {==}
    case Tree.Group{o, g, e}:
      {==}
    case Tree.Stmt{k, g, b}:
      {==}
    case Tree.NNil{}:
      {==}
    case Tree.NCons{h, t}:
      {==}

# the nth node's text, read twice
law lh.word:
  for n: Tree.Node
  for i: Nat
  {Longhand.word(n, i) == Laws.word(n, i) : String}

def lh.word(n, i):
  match n i:
    case Tree.NCons{h, rest} 0n:
      lh.text(h)
    case Tree.NCons{h, rest} 1n+p:
      lh.word(rest, p)
    case Tree.Leaf{t} m:
      {==}
    case Tree.Group{o, g, e} m:
      {==}
    case Tree.Stmt{k, g, b} m:
      {==}
    case Tree.NNil{} m:
      {==}

# the four tests on a statement's first words are the law's
law lh.hollow:
  for +kids: Tree.Node
  {Longhand.idle(kids) == Laws.hollow(kids) : Bool}

def lh.hollow(kids):
  %lh.word(kids, 0n) : {Longhand.idle(kids)
    == Bool.or(Bool.and(String.eq(_, "Unit"), String.eq(Laws.word(kids, 1n), "<-")),
      Bool.and(String.starts_with(_, "_"), Bool.and(String.eq(Laws.word(kids, 1n), ":"),
        Bool.and(String.eq(Laws.word(kids, 2n), "Unit"), String.eq(Laws.word(kids, 3n), "<-"))))) : Bool}
  %lh.word(kids, 1n) : {Longhand.idle(kids)
    == Bool.or(Bool.and(String.eq(Longhand.word(kids, 0n), "Unit"), String.eq(_, "<-")),
      Bool.and(String.starts_with(Longhand.word(kids, 0n), "_"), Bool.and(String.eq(_, ":"),
        Bool.and(String.eq(Laws.word(kids, 2n), "Unit"), String.eq(Laws.word(kids, 3n), "<-"))))) : Bool}
  %lh.word(kids, 2n) : {Longhand.idle(kids)
    == Bool.or(Bool.and(String.eq(Longhand.word(kids, 0n), "Unit"), String.eq(Longhand.word(kids, 1n), "<-")),
      Bool.and(String.starts_with(Longhand.word(kids, 0n), "_"), Bool.and(String.eq(Longhand.word(kids, 1n), ":"),
        Bool.and(String.eq(_, "Unit"), String.eq(Laws.word(kids, 3n), "<-"))))) : Bool}
  %lh.word(kids, 3n) : {Longhand.idle(kids)
    == Bool.or(Bool.and(String.eq(Longhand.word(kids, 0n), "Unit"), String.eq(Longhand.word(kids, 1n), "<-")),
      Bool.and(String.starts_with(Longhand.word(kids, 0n), "_"), Bool.and(String.eq(Longhand.word(kids, 1n), ":"),
        Bool.and(String.eq(Longhand.word(kids, 2n), "Unit"), String.eq(_, "<-"))))) : Bool}
  {==}

# a finding is added on a node's first token exactly when the test holds
law lh.hit:
  for ok: Bool
  for m: Maybe<&2, Lex.Tok>
  for n: Tree.Node
  for e: {Tree.first(n) == m : Maybe<&2, Lex.Tok>}
  for -msg: String
  for -path: String
  for -more: List<&2, F.Finding>
  {Longhand.hit(Longhand.mark(ok, n), msg, path, more)
    == List.append(&2, F.Finding, Laws.one(ok, Tree.first(n), msg, path), more) : List<&2, F.Finding>}

def lh.hit(ok, m, n, e, msg, path, more):
  match ok m:
    case False{} m:
      {==}
    case True{} None{}:
      s = Equal.sym(Maybe<&2, Lex.Tok>, Tree.first(n), None{}, e)
      %s : {Longhand.hit(_, msg, path, more) == List.append(&2, F.Finding, Laws.one(True{}, _, msg, path), more)
        : List<&2, F.Finding>}
      {==}
    case True{} Some{Lex.Tok{k, t, l, c}}:
      s = Equal.sym(Maybe<&2, Lex.Tok>, Tree.first(n), Some{Lex.Tok{k, t, l, c}}, e)
      %s : {Longhand.hit(_, msg, path, more) == List.append(&2, F.Finding, Laws.one(True{}, _, msg, path), more)
        : List<&2, F.Finding>}
      {==}

# a name among a tree's tokens, read twice
law lh.says:
  for n: Tree.Node
  for +x: String
  {Pick.search.reads(n, x) == Laws.says(n, x) : Bool}

def lh.says(n, x):
  match n:
    case Tree.Leaf{Lex.Tok{k, t, l, c}}:
      {==}
    case Tree.Group{o, g, e}:
      lh.says(g, x)
    case Tree.NNil{}:
      {==}
    case Tree.Stmt{k, +g, +b}:
      %lh.says(g, x) : {Bool.or(Pick.search.reads(g, x), Pick.search.reads(b, x)) == Bool.or(_, Laws.says(b, x)) : Bool}
      %lh.says(b, x)
        : {Bool.or(Pick.search.reads(g, x), Pick.search.reads(b, x)) == Bool.or(Pick.search.reads(g, x), _) : Bool}
      {==}
    case Tree.NCons{+h, +t}:
      %lh.says(h, x) : {Bool.or(Pick.search.reads(h, x), Pick.search.reads(t, x)) == Bool.or(_, Laws.says(t, x)) : Bool}
      %lh.says(t, x)
        : {Bool.or(Pick.search.reads(h, x), Pick.search.reads(t, x)) == Bool.or(Pick.search.reads(h, x), _) : Bool}
      {==}

# a step is marked when it is idle and its name, if a readable one, is not
# said again
law lh.step.go:
  for idle: Bool
  for named: Bool
  for +kids: Tree.Node
  for +rest: Tree.Node
  {Longhand.mark(Bool.and(idle, Bool.not(Bool.and(named, Laws.says(rest, Longhand.word(kids, 0n))))), kids)
    == Longhand.step.go(idle, named, kids, rest) : Maybe<&2, Lex.Tok>}

def lh.step.go(idle, named, kids, rest):
  match idle named:
    case True{} True{}:
      Equal.cong(Bool, Maybe<&2, Lex.Tok>, z => Longhand.mark(Bool.not(z), kids),
        Laws.says(rest, Longhand.word(kids, 0n)), Pick.search.reads(rest, Longhand.word(kids, 0n)),
        Equal.sym(Bool, Pick.search.reads(rest, Longhand.word(kids, 0n)), Laws.says(rest, Longhand.word(kids, 0n)),
          lh.says(rest, Longhand.word(kids, 0n))))
    case True{} False{}:
      {==}
    case False{} named:
      {==}

# a statement of a block, found when it binds nothing and another follows
law lh.step:
  for block: Bool
  for s: Tree.Node
  for rest: Tree.Node
  for -msg: String
  for -path: String
  for -more: List<&2, F.Finding>
  {Longhand.hit(Longhand.step(block, s, rest), msg, path, more)
    == List.append(&2, F.Finding, Laws.one(Laws.binds_nothing(block, s, rest), Tree.first(s), msg, path), more)
    : List<&2, F.Finding>}

def lh.step(block, s, rest, msg, path, more):
  match block s rest:
    case False{} s rest:
      {==}
    case True{} Tree.Leaf{t} rest:
      {==}
    case True{} Tree.Group{o, g, e} rest:
      {==}
    case True{} Tree.NNil{} rest:
      {==}
    case True{} Tree.NCons{h, t} rest:
      {==}
    case True{} Tree.Stmt{k, kids, u} Tree.Leaf{t}:
      {==}
    case True{} Tree.Stmt{k, kids, u} Tree.Group{o, g, e}:
      {==}
    case True{} Tree.Stmt{k, kids, u} Tree.Stmt{j, g, b}:
      {==}
    case True{} Tree.Stmt{k, kids, u} Tree.NNil{}:
      {==}
    case True{} Tree.Stmt{k, +kids, u} Tree.NCons{+h, +t}:
      +rest = {Tree.NCons{h, t} : Tree.Node}
      +x = Longhand.word(kids, 0n)
      +ok = Bool.and(Longhand.idle(kids), Bool.not(Laws.said_again(x, rest)))
      +got = Longhand.step.go(Longhand.idle(kids), Longhand.readable(x), kids, rest)
      %lh.word(kids, 0n) : {Longhand.hit(got, msg, path, more)
        == List.append(&2, F.Finding, Laws.one(Bool.and(Laws.hollow(kids), Bool.not(Laws.said_again(_, rest))),
          Tree.first(kids), msg, path), more) : List<&2, F.Finding>}
      %lh.hollow(kids) : {Longhand.hit(got, msg, path, more)
        == List.append(&2, F.Finding, Laws.one(Bool.and(_, Bool.not(Laws.said_again(x, rest))), Tree.first(kids), msg,
          path), more) : List<&2, F.Finding>}
      %lh.step.go(Longhand.idle(kids), Longhand.readable(x), kids, rest) : {Longhand.hit(_, msg, path, more)
        == List.append(&2, F.Finding, Laws.one(ok, Tree.first(kids), msg, path), more) : List<&2, F.Finding>}
      lh.hit(ok, Tree.first(kids), kids, {==}, msg, path, more)

# a statement's shape and start, read twice
law lh.starts:
  for s: Tree.Node
  for t: String
  {Longhand.starts(s, t) == Laws.calls(Some{t}, s) : Bool}

def lh.starts(s, t):
  match s:
    case Tree.Leaf{x}:
      {==}
    case Tree.Group{o, g, e}:
      {==}
    case Tree.NNil{}:
      {==}
    case Tree.NCons{h, r}:
      {==}
    case Tree.Stmt{k, Tree.Leaf{x}, u}:
      {==}
    case Tree.Stmt{k, Tree.Group{o, g, e}, u}:
      {==}
    case Tree.Stmt{k, Tree.Stmt{j, g, b}, u}:
      {==}
    case Tree.Stmt{k, Tree.NNil{}, u}:
      {==}
    case Tree.Stmt{k, Tree.NCons{f, Tree.Leaf{x}}, u}:
      {==}
    case Tree.Stmt{k, Tree.NCons{f, Tree.Group{o, g, e}}, u}:
      {==}
    case Tree.Stmt{k, Tree.NCons{f, Tree.Stmt{j, g, b}}, u}:
      {==}
    case Tree.Stmt{k, Tree.NCons{f, Tree.NNil{}}, u}:
      {==}
    case Tree.Stmt{k, Tree.NCons{f, Tree.NCons{Tree.Leaf{x}, r}}, u}:
      {==}
    case Tree.Stmt{k, Tree.NCons{f, Tree.NCons{Tree.Stmt{j, g, b}, r}}, u}:
      {==}
    case Tree.Stmt{k, Tree.NCons{f, Tree.NCons{Tree.NNil{}, r}}, u}:
      {==}
    case Tree.Stmt{k, Tree.NCons{f, Tree.NCons{Tree.NCons{x, y}, r}}, u}:
      {==}
    case Tree.Stmt{k, Tree.NCons{f, Tree.NCons{Tree.Group{o, g, e}, Tree.Leaf{x}}}, u}:
      {==}
    case Tree.Stmt{k, Tree.NCons{f, Tree.NCons{Tree.Group{o, g, e}, Tree.Group{p, q, r}}}, u}:
      {==}
    case Tree.Stmt{k, Tree.NCons{f, Tree.NCons{Tree.Group{o, g, e}, Tree.Stmt{j, q, b}}}, u}:
      {==}
    case Tree.Stmt{k, Tree.NCons{f, Tree.NCons{Tree.Group{o, g, e}, Tree.NCons{x, y}}}, u}:
      {==}
    case Tree.Stmt{k, Tree.NCons{f, Tree.NCons{Tree.Group{o, g, e}, Tree.NNil{}}}, Tree.Leaf{x}}:
      {==}
    case Tree.Stmt{k, Tree.NCons{f, Tree.NCons{Tree.Group{o, g, e}, Tree.NNil{}}}, Tree.Group{p, q, r}}:
      {==}
    case Tree.Stmt{k, Tree.NCons{f, Tree.NCons{Tree.Group{o, g, e}, Tree.NNil{}}}, Tree.Stmt{j, q, b}}:
      {==}
    case Tree.Stmt{k, Tree.NCons{f, Tree.NCons{Tree.Group{o, g, e}, Tree.NNil{}}}, Tree.NCons{x, y}}:
      {==}
    case Tree.Stmt{k, Tree.NCons{f, Tree.NCons{Tree.Group{o, g, e}, Tree.NNil{}}}, Tree.NNil{}}:
      {==}

# a start put off until its test holds is the start picked by the test
law lh.pick:
  for b: Bool
  for -t: String
  {Lazy.stop(Maybe<&2, String>, Bool.not(b), None{}, _u => Some{t}) == Bool.pick(Maybe<&2, String>, b, Some{t}, None{})
    : Maybe<&2, String>}

def lh.pick(b, t):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# four nodes that open a block, read twice
law lh.lead.at:
  for +a: Tree.Node
  for +b: Tree.Node
  for c: Tree.Node
  for +d: Tree.Node
  {Longhand.lead.at(a, b, c, d) == Laws.own_pure.at(a, b, c, d) : Maybe<&2, String>}

def lh.lead.at(a, b, c, d):
  match c:
    case Tree.Leaf{t}:
      {==}
    case Tree.Stmt{k, g, u}:
      {==}
    case Tree.NNil{}:
      {==}
    case Tree.NCons{h, r}:
      {==}
    case Tree.Group{+o, +g, +e}:
      +w = String.drop(Laws.flat(Tree.Group{o, g, None{}}), 1n) ++ ","
      %lh.text(a) : {Longhand.lead.at(a, b, Tree.Group{o, g, e}, d)
        == Bool.pick(Maybe<&2, String>, Bool.and(String.eq(_, "do"), String.eq(Laws.text(d), ":")),
          Some{Laws.text(b) ++ ".pure(" ++ w}, None{}) : Maybe<&2, String>}
      %lh.text(d) : {Longhand.lead.at(a, b, Tree.Group{o, g, e}, d)
        == Bool.pick(Maybe<&2, String>, Bool.and(String.eq(Calls.leaf.text(a), "do"), String.eq(_, ":")),
          Some{Laws.text(b) ++ ".pure(" ++ w}, None{}) : Maybe<&2, String>}
      %lh.text(b) : {Longhand.lead.at(a, b, Tree.Group{o, g, e}, d)
        == Bool.pick(Maybe<&2, String>, Bool.and(String.eq(Calls.leaf.text(a), "do"), String.eq(Calls.leaf.text(d), ":")),
          Some{_ ++ ".pure(" ++ w}, None{}) : Maybe<&2, String>}
      lh.pick(Bool.and(String.eq(Calls.leaf.text(a), "do"), String.eq(Calls.leaf.text(d), ":")),
        Calls.leaf.text(b) ++ ".pure(" ++ w)

# one node more in front, given the two readings of the rest
law lh.lead.arm:
  for +a: Tree.Node
  for r: Tree.Node
  for ih: {Longhand.lead(r) == Laws.own_pure(r) : Maybe<&2, String>}
  {Longhand.lead(Tree.NCons{a, r}) == Laws.own_pure(Tree.NCons{a, r}) : Maybe<&2, String>}

def lh.lead.arm(a, r, ih):
  match r:
    case Tree.Leaf{t}:
      ih
    case Tree.Group{o, g, e}:
      ih
    case Tree.Stmt{k, g, u}:
      ih
    case Tree.NNil{}:
      ih
    case Tree.NCons{b, Tree.Leaf{t}}:
      ih
    case Tree.NCons{b, Tree.Group{o, g, e}}:
      ih
    case Tree.NCons{b, Tree.Stmt{k, g, u}}:
      ih
    case Tree.NCons{b, Tree.NNil{}}:
      ih
    case Tree.NCons{b, Tree.NCons{c, Tree.Leaf{t}}}:
      ih
    case Tree.NCons{b, Tree.NCons{c, Tree.Group{o, g, e}}}:
      ih
    case Tree.NCons{b, Tree.NCons{c, Tree.Stmt{k, g, u}}}:
      ih
    case Tree.NCons{b, Tree.NCons{c, Tree.NNil{}}}:
      ih
    case Tree.NCons{b, Tree.NCons{c, Tree.NCons{d, Tree.Leaf{t}}}}:
      ih
    case Tree.NCons{b, Tree.NCons{c, Tree.NCons{d, Tree.Group{o, g, e}}}}:
      ih
    case Tree.NCons{b, Tree.NCons{c, Tree.NCons{d, Tree.Stmt{k, g, u}}}}:
      ih
    case Tree.NCons{b, Tree.NCons{c, Tree.NCons{d, Tree.NCons{x, y}}}}:
      ih
    case Tree.NCons{b, Tree.NCons{c, Tree.NCons{d, Tree.NNil{}}}}:
      lh.lead.at(a, b, c, d)

# how a block's own pure starts, read twice
law lh.lead:
  for kids: Tree.Node
  {Longhand.lead(kids) == Laws.own_pure(kids) : Maybe<&2, String>}

def lh.lead(kids):
  match kids:
    case Tree.Leaf{t}:
      {==}
    case Tree.Group{o, g, e}:
      {==}
    case Tree.Stmt{k, g, u}:
      {==}
    case Tree.NNil{}:
      {==}
    case Tree.NCons{+a, +r}:
      lh.lead.arm(a, r, lh.lead(r))

# one statement more on top, given the two readings of the rest
law lh.last.arm:
  for a: Tree.Node
  for r: Tree.Node
  for ih: {Longhand.last(r) == Laws.last(r) : Tree.Node}
  {Longhand.last(Tree.NCons{a, r}) == Laws.last(Tree.NCons{a, r}) : Tree.Node}

def lh.last.arm(a, r, ih):
  match r:
    case Tree.Leaf{t}:
      ih
    case Tree.Group{o, g, e}:
      ih
    case Tree.Stmt{k, g, u}:
      ih
    case Tree.NNil{}:
      ih
    case Tree.NCons{b, Tree.Leaf{t}}:
      ih
    case Tree.NCons{b, Tree.Group{o, g, e}}:
      ih
    case Tree.NCons{b, Tree.Stmt{k, g, u}}:
      ih
    case Tree.NCons{b, Tree.NCons{x, y}}:
      ih
    case Tree.NCons{b, Tree.NNil{}}:
      {==}

# a block's last statement, read twice
law lh.last:
  for body: Tree.Node
  {Longhand.last(body) == Laws.last(body) : Tree.Node}

def lh.last(body):
  match body:
    case Tree.Leaf{t}:
      {==}
    case Tree.Group{o, g, e}:
      {==}
    case Tree.Stmt{k, g, u}:
      {==}
    case Tree.NNil{}:
      {==}
    case Tree.NCons{a, +r}:
      lh.last.arm(a, r, lh.last(r))

# a block's end, found when `rebind` has nothing there and it is its pure
law lh.end.go:
  for start: Maybe<&2, String>
  for m: Maybe<&2, Lex.Tok>
  for +s: Tree.Node
  for -msg: String
  for -path: String
  for -more: List<&2, F.Finding>
  {Longhand.hit(Longhand.end.go(start, Maybe.is_some(&2, Lex.Tok, m), s), msg, path, more)
    == List.append(&2, F.Finding, Laws.one(Bool.and(Maybe.is_none(&2, Lex.Tok, m), Laws.calls(start, s)),
      Tree.first(s), msg, path), more) : List<&2, F.Finding>}

def lh.end.go(start, m, s, msg, path, more):
  match start m:
    case None{} None{}:
      {==}
    case None{} Some{x}:
      {==}
    case Some{t} Some{x}:
      {==}
    case Some{+t} None{}:
      %lh.starts(s, t) : {Longhand.hit(Longhand.mark(Longhand.starts(s, t), s), msg, path, more)
        == List.append(&2, F.Finding, Laws.one(_, Tree.first(s), msg, path), more) : List<&2, F.Finding>}
      lh.hit(Longhand.starts(s, t), Tree.first(s), s, {==}, msg, path, more)

# the same from the statement that opens the block and those under it
law lh.end:
  for +kids: Tree.Node
  for +body: Tree.Node
  for -msg: String
  for -path: String
  for -more: List<&2, F.Finding>
  {Longhand.hit(Longhand.end(Longhand.lead(kids), kids, body), msg, path, more)
    == List.append(&2, F.Finding, Laws.one(Laws.ends_in_pure(kids, body), Tree.first(Laws.last(body)), msg, path),
      more) : List<&2, F.Finding>}

def lh.end(kids, body, msg, path, more):
  +none = Maybe.is_none(&2, Lex.Tok, Rebind.found(kids, body))
  %lh.lead(kids) : {Longhand.hit(Longhand.end(Longhand.lead(kids), kids, body), msg, path, more)
    == List.append(&2, F.Finding, Laws.one(Bool.and(none, Laws.calls(_, Laws.last(body))),
      Tree.first(Laws.last(body)), msg, path), more) : List<&2, F.Finding>}
  %lh.last(body) : {Longhand.hit(Longhand.end(Longhand.lead(kids), kids, body), msg, path, more)
    == List.append(&2, F.Finding, Laws.one(Bool.and(none, Laws.calls(Longhand.lead(kids), _)), Tree.first(_), msg,
      path), more) : List<&2, F.Finding>}
  lh.end.go(Longhand.lead(kids), Rebind.found(kids, body), Longhand.last(body), msg, path, more)

def Laws.longhand_finds_lines(n, block, path, more):
  match n:
    case Tree.Leaf{t}:
      {==}
    case Tree.Group{o, g, e}:
      {==}
    case Tree.NNil{}:
      {==}
    case Tree.NCons{+h, +rest}:
      +all = Longhand.walk(Tree.NCons{h, rest}, block, path, more)
      +o = Laws.one(Laws.binds_nothing(block, h, rest), Tree.first(h), Longhand.say.step(), path)
      +fh = Laws.found(h, False{}, path)
      +fr = Laws.found(rest, block, path)
      +tl = Longhand.walk(rest, block, path, more)
      %lh.assoc(o, List.append(&2, F.Finding, fh, fr), more) : {all == _ : List<&2, F.Finding>}
      %lh.assoc(fh, fr, more) : {all == List.append(&2, F.Finding, o, _) : List<&2, F.Finding>}
      %Laws.longhand_finds_lines(rest, block, path, more)
        : {all == List.append(&2, F.Finding, o, List.append(&2, F.Finding, fh, _)) : List<&2, F.Finding>}
      %Laws.longhand_finds_lines(h, False{}, path, tl) : {all == List.append(&2, F.Finding, o, _) : List<&2, F.Finding>}
      lh.step(block, h, rest, Longhand.say.step(), path, Longhand.walk(h, False{}, path, tl))
    case Tree.Stmt{k, +kids, +body}:
      +all = Longhand.walk(Tree.Stmt{k, kids, body}, block, path, more)
      +e = Laws.one(Laws.ends_in_pure(kids, body), Tree.first(Laws.last(body)), Longhand.say.pure(), path)
      +tl = Longhand.hit(Longhand.end(Longhand.lead(kids), kids, body), Longhand.say.pure(), path, more)
      %lh.assoc(Laws.found(body, Maybe.is_some(&2, String, Laws.own_pure(kids)), path), e, more)
        : {all == _ : List<&2, F.Finding>}
      %lh.end(kids, body, Longhand.say.pure(), path, more)
        : {all == List.append(&2, F.Finding, Laws.found(body, Maybe.is_some(&2, String, Laws.own_pure(kids)), path), _)
          : List<&2, F.Finding>}
      %lh.lead(kids) : {all == List.append(&2, F.Finding, Laws.found(body, Maybe.is_some(&2, String, _), path), tl)
        : List<&2, F.Finding>}
      Laws.longhand_finds_lines(body, Maybe.is_some(&2, String, Longhand.lead(kids)), path, tl)

def Laws.longhand_reads_tree(path, _text, _toks, tree, _bound, _items, e):
  Equal.cong(Bool, List<&2, F.Finding>,
    z => Lazy.stop(List<&2, F.Finding>, z, [], _u => Longhand.walk(tree, False{}, path, [])), Paths.is_law_file(path),
    False{}, e)

def Laws.longhand_exempt(path, _text, _toks, tree, _bound, _items, e):
  Equal.cong(Bool, List<&2, F.Finding>,
    z => Lazy.stop(List<&2, F.Finding>, z, [], _u => Longhand.walk(tree, False{}, path, [])), Paths.is_law_file(path),
    True{}, e)

def Laws.role_longhand(path, _text, _toks, tree, _bound, _items):
  Equal.cong(Bool, List<&2, F.Finding>,
    z => Lazy.stop(List<&2, F.Finding>, z, [], _u => Longhand.walk(tree, False{}, path, [])),
    Role.is_law_file(Role.of_path(path)), Paths.is_law_file(path), L1.role_law_file_named(path))

def Laws.role_longhand_exempt(r, e, path, _text, _toks, tree, _bound, _items):
  Equal.cong(Bool, List<&2, F.Finding>,
    z => Lazy.stop(List<&2, F.Finding>, z, [], _u => Longhand.walk(tree, False{}, path, [])), Role.is_law_file(r),
    True{}, e)
