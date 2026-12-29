# proofs of laws/ForeignReportsMissingBackend.bend
import Base
import ../src/finding.bend as F
import ../src/syntax/bind.bend as Bind
import ../src/lazy/lazy.bend as Lazy
import ../src/syntax/tree.bend as Tree
import ../src/rules/pedantic/foreign.bend as Foreign
import ../src/rules/calls.bend as Calls
import ../laws/ForeignReportsMissingBackend.bend as Laws
import ./lemmas/BoolEmptiness.bend as M0

# foreign (laws/ForeignReportsMissingBackend.bend): the rule's lanes are the law's imports and
# suffixes, its message is empty exactly when the def is not bad, and its
# header test is the law's.

# the early exits of the header test are the plain and and or
law foreign.hd:
  for a: Bool
  for b: Bool
  for -x: Bool
  for -y: Bool
  for ih: {x == y : Bool}
  {Lazy.stop(Bool, Bool.not(a), False{}, _u => Lazy.or_else(b, _v => x)) == Bool.and(a, Bool.or(b, y)) : Bool}

def foreign.hd(a, b, _x, _y, ih):
  match a:
    case False{}:
      {==}
    case True{}:
      match b:
        case True{}:
          {==}
        case False{}:
          ih

def Laws.foreign_native(lines):
  match lines:
    case Nil{}:
      {==}
    case Con{+line, +rest}:
      foreign.hd(String.starts_with(line, "#"), String.eq(line, "# lanes: native"), Foreign.native_only.go(rest),
        Laws.foreign.headed(rest), Laws.foreign_native(rest))

# a body with no more imports ends with the lanes gathered so far
law foreign.done:
  for c: Bool
  for js: Bool
  {Some{Foreign.Lanes{c, js}} == Some{Foreign.Lanes{Bool.or(c, False{}), Bool.or(js, False{})}}
    : Maybe<&2, Foreign.Lanes>}

def foreign.done(c, js):
  match c:
    case True{}:
      match js:
        case True{}:
          {==}
        case False{}:
          {==}
    case False{}:
      match js:
        case True{}:
          {==}
        case False{}:
          {==}

# gathering a lane early or late gives the same lanes
law foreign.shift:
  for +i: Bool
  for a: Bool
  for +b: Bool
  for +c: Bool
  for d: Bool
  for +e: Bool
  for +f: Bool
  {Bool.pick(Maybe<&2, Foreign.Lanes>, i,
      Some{Foreign.Lanes{Bool.or(Bool.or(a, b), c), Bool.or(Bool.or(d, e), f)}}, None{})
    == Bool.pick(Maybe<&2, Foreign.Lanes>, i,
      Some{Foreign.Lanes{Bool.or(a, Bool.or(b, c)), Bool.or(d, Bool.or(e, f))}}, None{}) : Maybe<&2, Foreign.Lanes>}

def foreign.shift(_i, a, _b, _c, d, _e, _f):
  match a:
    case True{}:
      match d:
        case True{}:
          {==}
        case False{}:
          {==}
    case False{}:
      match d:
        case True{}:
          {==}
        case False{}:
          {==}

# the rule's lanes of the imports after the first, onto the lanes so far
law foreign.lgo:
  for body: Tree.Node
  for +c: Bool
  for +js: Bool
  {Foreign.lanes.go(body, c, js)
    == Bool.pick(Maybe<&2, Foreign.Lanes>, Laws.foreign.imports(body),
      Some{Foreign.Lanes{Bool.or(c, Laws.foreign.has(body, ".c\"")), Bool.or(js, Laws.foreign.has(body, ".js\""))}},
      None{}) : Maybe<&2, Foreign.Lanes>}

def foreign.lgo(body, c, js):
  match body:
    case Tree.NCons{h, +rest}:
      match h:
        case Tree.Stmt{kind, +kids, ib}:
          match kind:
            case Tree.SImport{}:
              +ec = String.ends_with(Foreign.target(kids), ".c\"")
              +ej = String.ends_with(Foreign.target(kids), ".js\"")
              Equal.trans(Maybe<&2, Foreign.Lanes>, Foreign.lanes.go(rest, Bool.or(c, ec), Bool.or(js, ej)),
                Bool.pick(Maybe<&2, Foreign.Lanes>, Laws.foreign.imports(rest),
                  Some{Foreign.Lanes{Bool.or(Bool.or(c, ec), Laws.foreign.has(rest, ".c\"")),
                    Bool.or(Bool.or(js, ej), Laws.foreign.has(rest, ".js\""))}}, None{}),
                Bool.pick(Maybe<&2, Foreign.Lanes>, Laws.foreign.imports(rest),
                  Some{Foreign.Lanes{Bool.or(c, Bool.or(ec, Laws.foreign.has(rest, ".c\""))),
                    Bool.or(js, Bool.or(ej, Laws.foreign.has(rest, ".js\"")))}}, None{}),
                foreign.lgo(rest, Bool.or(c, ec), Bool.or(js, ej)),
                foreign.shift(Laws.foreign.imports(rest), c, ec, Laws.foreign.has(rest, ".c\""), js, ej,
                  Laws.foreign.has(rest, ".js\"")))
            case Tree.SDef{}:
              {==}
            case Tree.SType{}:
              {==}
            case Tree.SLaw{}:
              {==}
            case Tree.SCase{}:
              {==}
            case Tree.SFor{}:
              {==}
            case Tree.SLet{}:
              {==}
            case Tree.STerm{}:
              {==}
        case Tree.Leaf{x}:
          {==}
        case Tree.Group{a, b, d}:
          {==}
        case Tree.NNil{}:
          {==}
        case Tree.NCons{a, b}:
          {==}
    case Tree.Leaf{x}:
      foreign.done(c, js)
    case Tree.Group{a, b, d}:
      foreign.done(c, js)
    case Tree.Stmt{a, b, d}:
      foreign.done(c, js)
    case Tree.NNil{}:
      foreign.done(c, js)

# the rule's lanes of a def's body: the law's lanes of a foreign def, else none
law foreign.lanes:
  for body: Tree.Node
  {Foreign.lanes(body)
    == Bool.pick(Maybe<&2, Foreign.Lanes>, Laws.foreign.only(body),
      Some{Foreign.Lanes{Laws.foreign.has(body, ".c\""), Laws.foreign.has(body, ".js\"")}}, None{})
    : Maybe<&2, Foreign.Lanes>}

def foreign.lanes(body):
  match body:
    case Tree.NCons{h, +rest}:
      match h:
        case Tree.Stmt{kind, +kids, ib}:
          match kind:
            case Tree.SImport{}:
              foreign.lgo(rest, String.ends_with(Foreign.target(kids), ".c\""),
                String.ends_with(Foreign.target(kids), ".js\""))
            case Tree.SDef{}:
              {==}
            case Tree.SType{}:
              {==}
            case Tree.SLaw{}:
              {==}
            case Tree.SCase{}:
              {==}
            case Tree.SFor{}:
              {==}
            case Tree.SLet{}:
              {==}
            case Tree.STerm{}:
              {==}
        case Tree.Leaf{x}:
          {==}
        case Tree.Group{a, b, d}:
          {==}
        case Tree.NNil{}:
          {==}
        case Tree.NCons{a, b}:
          {==}
    case Tree.Leaf{x}:
      {==}
    case Tree.Group{a, b, d}:
      {==}
    case Tree.Stmt{a, b, d}:
      {==}
    case Tree.NNil{}:
      {==}

# the rule's message is empty exactly when the lanes are not bad
law foreign.lack:
  for o: Bool
  for c: Bool
  for j: Bool
  for native: Bool
  for +nm: String
  {String.is_empty(Foreign.lack(Bool.pick(Maybe<&2, Foreign.Lanes>, o, Some{Foreign.Lanes{c, j}}, None{}), native, nm))
    == Bool.not(Bool.and(o, Bool.or(Bool.and(c, Bool.and(Bool.not(j), Bool.not(native))), Bool.and(j, Bool.not(c)))))
    : Bool}

def foreign.lack(o, c, j, native, _nm):
  match o:
    case False{}:
      {==}
    case True{}:
      match c:
        case True{}:
          match j:
            case True{}:
              match native:
                case True{}:
                  {==}
                case False{}:
                  {==}
            case False{}:
              match native:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case False{}:
          match j:
            case True{}:
              match native:
                case True{}:
                  {==}
                case False{}:
                  {==}
            case False{}:
              match native:
                case True{}:
                  {==}
                case False{}:
                  {==}

# a finding in front unless the message is empty adds one to the count
law foreign.at2:
  for bad: Bool
  for -x: F.Finding
  for -more: List<&2, F.Finding>
  for -m: Nat
  for ih: {List.length(&2, F.Finding, more) == m : Nat}
  {List.length(&2, F.Finding, Bool.pick(List<&2, F.Finding>, Bool.not(bad), more, x <> more))
    == Bool.pick(Nat, bad, 1n+m, m) : Nat}

def foreign.at2(bad, _x, more, m, ih):
  match bad:
    case True{}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, F.Finding, more), m, ih)
    case False{}:
      ih

# a top-level def onto a rest the law holds for
law foreign.def:
  for +kids: Tree.Node
  for +body: Tree.Node
  for +rest: Tree.Node
  for +native: Bool
  for +path: String
  for ih: {List.length(&2, F.Finding, Foreign.check.go(rest, native, path)) == Laws.foreign.count(rest, native) : Nat}
  {List.length(&2, F.Finding, Foreign.check.go(Tree.NCons{Tree.Stmt{Tree.SDef{}, kids, body}, rest}, native, path))
    == Laws.foreign.count(Tree.NCons{Tree.Stmt{Tree.SDef{}, kids, body}, rest}, native) : Nat}

def foreign.def(kids, body, rest, native, path, ih):
  +ub = Calls.under(kids, body)
  +nm = Foreign.name.of(Bind.declared(kids))
  +msg = Foreign.lack(Foreign.lanes(ub), native, nm)
  +more = Foreign.check.go(rest, native, path)
  +bad = Laws.foreign.bad(ub, native)
  +x = {F.Finding{path, Tree.line(kids), Tree.col(kids), 0, "foreign", msg} : F.Finding}
  +e = Equal.trans(Bool, String.is_empty(msg),
    String.is_empty(Foreign.lack(Bool.pick(Maybe<&2, Foreign.Lanes>, Laws.foreign.only(ub),
      Some{Foreign.Lanes{Laws.foreign.has(ub, ".c\""), Laws.foreign.has(ub, ".js\"")}}, None{}), native, nm)),
    Bool.not(bad),
    Equal.cong(Maybe<&2, Foreign.Lanes>, Bool, z => String.is_empty(Foreign.lack(z, native, nm)), Foreign.lanes(ub),
      Bool.pick(Maybe<&2, Foreign.Lanes>, Laws.foreign.only(ub),
        Some{Foreign.Lanes{Laws.foreign.has(ub, ".c\""), Laws.foreign.has(ub, ".js\"")}}, None{}),
      foreign.lanes(ub)),
    foreign.lack(Laws.foreign.only(ub), Laws.foreign.has(ub, ".c\""), Laws.foreign.has(ub, ".js\""), native, nm))
  Equal.trans(Nat, List.length(&2, F.Finding, Bool.pick(List<&2, F.Finding>, String.is_empty(msg), more, x <> more)),
    List.length(&2, F.Finding, Bool.pick(List<&2, F.Finding>, Bool.not(bad), more, x <> more)),
    Bool.pick(Nat, bad, 1n+Laws.foreign.count(rest, native), Laws.foreign.count(rest, native)),
    Equal.cong(Bool, Nat, z => List.length(&2, F.Finding, Bool.pick(List<&2, F.Finding>, z, more, x <> more)),
      String.is_empty(msg), Bool.not(bad), e),
    foreign.at2(bad, x, more, Laws.foreign.count(rest, native), ih))

def Laws.foreign_walk_counts(root, native, path):
  match root:
    case Tree.NCons{h, +rest}:
      match h:
        case Tree.Stmt{kind, +kids, +body}:
          match kind:
            case Tree.SDef{}:
              foreign.def(kids, body, rest, native, path, Laws.foreign_walk_counts(rest, native, path))
            case Tree.SType{}:
              Laws.foreign_walk_counts(rest, native, path)
            case Tree.SLaw{}:
              Laws.foreign_walk_counts(rest, native, path)
            case Tree.SImport{}:
              Laws.foreign_walk_counts(rest, native, path)
            case Tree.SCase{}:
              Laws.foreign_walk_counts(rest, native, path)
            case Tree.SFor{}:
              Laws.foreign_walk_counts(rest, native, path)
            case Tree.SLet{}:
              Laws.foreign_walk_counts(rest, native, path)
            case Tree.STerm{}:
              Laws.foreign_walk_counts(rest, native, path)
        case Tree.Leaf{x}:
          Laws.foreign_walk_counts(rest, native, path)
        case Tree.Group{a, b, d}:
          Laws.foreign_walk_counts(rest, native, path)
        case Tree.NNil{}:
          Laws.foreign_walk_counts(rest, native, path)
        case Tree.NCons{a, b}:
          Laws.foreign_walk_counts(rest, native, path)
    case Tree.Leaf{x}:
      {==}
    case Tree.Group{a, b, d}:
      {==}
    case Tree.Stmt{a, b, d}:
      {==}
    case Tree.NNil{}:
      {==}

# a search that met one ends with one
law foreign.met:
  for root: Tree.Node
  {Foreign.any(root, True{}) == True{} : Bool}

def foreign.met(root):
  match root:
    case Tree.NCons{_h, rest}:
      foreign.met(rest)
    case Tree.Leaf{_x}:
      {==}
    case Tree.Group{_a, _b, _d}:
      {==}
    case Tree.Stmt{_a, _b, _d}:
      {==}
    case Tree.NNil{}:
      {==}

# a search that ends with none had met none
law foreign.hit:
  for b: Bool
  for root: Tree.Node
  for e: {Foreign.any(root, b) == False{} : Bool}
  {b == False{} : Bool}

def foreign.hit(b, root, e):
  match b:
    case True{}:
      Equal.trans(Bool, True{}, Foreign.any(root, True{}), False{},
        Equal.sym(Bool, Foreign.any(root, True{}), True{}, foreign.met(root)), e)
    case False{}:
      {==}

# a def that is not foreign reports nothing, native only or not
law foreign.quiet.def:
  for m: Maybe<&2, Foreign.Lanes>
  for +n1: Bool
  for +n2: Bool
  for +name: String
  for +line: U32
  for +col: U32
  for +path: String
  for +r1: List<&2, F.Finding>
  for +r2: List<&2, F.Finding>
  for none: {Maybe.is_some(&2, Foreign.Lanes, m) == False{} : Bool}
  for ih: {r1 == r2 : List<&2, F.Finding>}
  {Foreign.at(Foreign.lack(m, n1, name), line, col, path, r1) == Foreign.at(Foreign.lack(m, n2, name), line, col, path,
      r2) : List<&2, F.Finding>}

def foreign.quiet.def(m, n1, n2, name, line, col, path, r1, r2, none, ih):
  match m:
    case None{}:
      ih
    case Some{+l}:
      Empty.absurd({Foreign.at(Foreign.lack(Some{l}, n1, name), line, col, path, r1) == Foreign.at(
        Foreign.lack(Some{l}, n2, name), line, col, path, r2) : List<&2, F.Finding>}, M0.true_false(none))

# a file with no foreign def reports the same, native only or not
law foreign.quiet:
  for root: Tree.Node
  for +n1: Bool
  for +n2: Bool
  for +path: String
  for +e: {Foreign.any(root, False{}) == False{} : Bool}
  {Foreign.check.go(root, n1, path) == Foreign.check.go(root, n2, path) : List<&2, F.Finding>}

def foreign.quiet(root, n1, n2, path, e):
  match root:
    case Tree.NCons{h, +rest}:
      match h:
        case Tree.Stmt{kind, +kids, +body}:
          match kind:
            case Tree.SDef{}:
              +m = Foreign.lanes(Calls.under(kids, body))
              +hit = Maybe.is_some(&2, Foreign.Lanes, m)
              +none = foreign.hit(hit, rest, e)
              +i = Equal.trans(Bool, Foreign.any(rest, False{}), Foreign.any(rest, hit), False{},
                Equal.cong(Bool, Bool, z => Foreign.any(rest, z), False{}, hit, Equal.sym(Bool, hit, False{}, none)), e)
              foreign.quiet.def(m, n1, n2, Foreign.name.of(Bind.declared(kids)), Tree.line(kids), Tree.col(kids), path,
                Foreign.check.go(rest, n1, path), Foreign.check.go(rest, n2, path), none,
                foreign.quiet(rest, n1, n2, path, i))
            case Tree.SType{}:
              foreign.quiet(rest, n1, n2, path, e)
            case Tree.SLaw{}:
              foreign.quiet(rest, n1, n2, path, e)
            case Tree.SImport{}:
              foreign.quiet(rest, n1, n2, path, e)
            case Tree.SCase{}:
              foreign.quiet(rest, n1, n2, path, e)
            case Tree.SFor{}:
              foreign.quiet(rest, n1, n2, path, e)
            case Tree.SLet{}:
              foreign.quiet(rest, n1, n2, path, e)
            case Tree.STerm{}:
              foreign.quiet(rest, n1, n2, path, e)
        case Tree.Leaf{x}:
          foreign.quiet(rest, n1, n2, path, e)
        case Tree.Group{a, b, d}:
          foreign.quiet(rest, n1, n2, path, e)
        case Tree.NNil{}:
          foreign.quiet(rest, n1, n2, path, e)
        case Tree.NCons{a, b}:
          foreign.quiet(rest, n1, n2, path, e)
    case Tree.Leaf{x}:
      {==}
    case Tree.Group{a, b, d}:
      {==}
    case Tree.Stmt{a, b, d}:
      {==}
    case Tree.NNil{}:
      {==}

# so the heading need not be read there
law foreign.asked:
  for hit: Bool
  for +tree: Tree.Node
  for +native: Bool
  for +path: String
  for e: {Foreign.any(tree, False{}) == hit : Bool}
  {Foreign.check.go(tree, Lazy.and_then(hit, _u => native), path) == Foreign.check.go(tree, native, path)
    : List<&2, F.Finding>}

def foreign.asked(hit, tree, native, path, e):
  match hit:
    case True{}:
      {==}
    case False{}:
      foreign.quiet(tree, False{}, native, path, e)

# the rule's count, its heading read only where a def is foreign
law foreign.counts:
  for +path: String
  for +text: String
  for +tree: Tree.Node
  {List.length(&2, F.Finding, Foreign.check.go(tree, Lazy.and_then(Foreign.any(tree, False{}),
      _u => Foreign.native_only(text)), path))
    == Laws.foreign.count(tree, Laws.foreign.headed(String.lines(text))) : Nat}

def foreign.counts(path, text, tree):
  %Equal.sym(List<&2, F.Finding>, Foreign.check.go(tree, Lazy.and_then(Foreign.any(tree, False{}),
      _u => Foreign.native_only(text)), path), Foreign.check.go(tree, Foreign.native_only(text), path),
    foreign.asked(Foreign.any(tree, False{}), tree, Foreign.native_only(text), path, {==})) :
    {List.length(&2, F.Finding, _) == Laws.foreign.count(tree, Laws.foreign.headed(String.lines(text))) : Nat}
  Equal.trans(Nat, List.length(&2, F.Finding, Foreign.check.go(tree, Foreign.native_only(text), path)),
    Laws.foreign.count(tree, Foreign.native_only(text)),
    Laws.foreign.count(tree, Laws.foreign.headed(String.lines(text))),
    Laws.foreign_walk_counts(tree, Foreign.native_only(text), path),
    Equal.cong(Bool, Nat, z => Laws.foreign.count(tree, z), Foreign.native_only(text),
      Laws.foreign.headed(String.lines(text)), Laws.foreign_native(String.lines(text))))

def Laws.foreign_counts(path, text, _toks, tree, _bound, _items):
  foreign.counts(path, text, tree)
