# proofs of laws/RebindReportsReturnedSteps.bend
import Base
import ../src/finding.bend as F
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree
import ../src/rules/style/rebind.bend as Rebind
import ../src/paths.bend as Paths
import ../src/role.bend as Role
import ../src/lazy/lazy.bend as Lazy
import ../laws/RebindReportsReturnedSteps.bend as Laws
import ../laws/RoleLawFileNamed.bend as L1

# rebind: the walk hands its findings on, so each statement adds its one and
# the count is the sum; the shape is read off the tree by evaluation, or from
# the one test it turns on.

# a sum regrouped to the left
law rb.assoc:
  for a: Nat
  for +b: Nat
  for +c: Nat
  {Nat.add(a, Nat.add(b, c)) == Nat.add(Nat.add(a, b), c) : Nat}

def rb.assoc(a, b, c):
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, Nat.add(b, c)), Nat.add(Nat.add(p, b), c), rb.assoc(p, b, c))

# a finding is added exactly when there is a name
law rb.hit:
  for m: Maybe<&2, Lex.Tok>
  for -path: String
  for -more: List<&2, F.Finding>
  {List.length(&2, F.Finding, Rebind.hit(m, path, more)) == Nat.add(Laws.one(m), List.length(&2, F.Finding, more))
    : Nat}

def rb.hit(m, _path, _more):
  match m:
    case None{}:
      {==}
    case Some{Lex.Tok{k, t, l, c}}:
      {==}

def Laws.rebind_counts(n, path, more):
  match n:
    case Tree.Leaf{t}:
      {==}
    case Tree.Group{o, g, e}:
      {==}
    case Tree.NNil{}:
      {==}
    case Tree.NCons{+h, +rest}:
      +tl = Rebind.walk(rest, path, more)
      Equal.trans(Nat, List.length(&2, F.Finding, Rebind.walk(h, path, tl)),
        Nat.add(Laws.blocks(h), List.length(&2, F.Finding, tl)),
        Nat.add(Nat.add(Laws.blocks(h), Laws.blocks(rest)), List.length(&2, F.Finding, more)),
        Laws.rebind_counts(h, path, tl),
        Equal.trans(Nat, Nat.add(Laws.blocks(h), List.length(&2, F.Finding, tl)),
          Nat.add(Laws.blocks(h), Nat.add(Laws.blocks(rest), List.length(&2, F.Finding, more))),
          Nat.add(Nat.add(Laws.blocks(h), Laws.blocks(rest)), List.length(&2, F.Finding, more)),
          Equal.cong(Nat, Nat, z => Nat.add(Laws.blocks(h), z), List.length(&2, F.Finding, tl),
            Nat.add(Laws.blocks(rest), List.length(&2, F.Finding, more)), Laws.rebind_counts(rest, path, more)),
          rb.assoc(Laws.blocks(h), Laws.blocks(rest), List.length(&2, F.Finding, more))))
    case Tree.Stmt{k, +kids, +body}:
      +m = Rebind.found(kids, body)
      +tl = Rebind.walk(body, path, more)
      Equal.trans(Nat, List.length(&2, F.Finding, Rebind.hit(m, path, tl)),
        Nat.add(Laws.one(m), List.length(&2, F.Finding, tl)),
        Nat.add(Nat.add(Laws.one(m), Laws.blocks(body)), List.length(&2, F.Finding, more)),
        rb.hit(m, path, tl),
        Equal.trans(Nat, Nat.add(Laws.one(m), List.length(&2, F.Finding, tl)),
          Nat.add(Laws.one(m), Nat.add(Laws.blocks(body), List.length(&2, F.Finding, more))),
          Nat.add(Nat.add(Laws.one(m), Laws.blocks(body)), List.length(&2, F.Finding, more)),
          Equal.cong(Nat, Nat, z => Nat.add(Laws.one(m), z), List.length(&2, F.Finding, tl),
            Nat.add(Laws.blocks(body), List.length(&2, F.Finding, more)), Laws.rebind_counts(body, path, more)),
          rb.assoc(Laws.one(m), Laws.blocks(body), List.length(&2, F.Finding, more))))

def Laws.rebind_reads_tree(path, _text, _toks, tree, _bound, _items, e):
  Equal.cong(Bool, List<&2, F.Finding>, z => Lazy.stop(List<&2, F.Finding>, z, [], _u => Rebind.walk(tree, path, [])),
    Paths.is_law_file(path), False{}, e)

def Laws.rebind_exempt(path, _text, _toks, tree, _bound, _items, e):
  Equal.cong(Bool, List<&2, F.Finding>, z => Lazy.stop(List<&2, F.Finding>, z, [], _u => Rebind.walk(tree, path, [])),
    Paths.is_law_file(path), True{}, e)

def Laws.role_rebind(path, _text, _toks, tree, _bound, _items):
  Equal.cong(Bool, List<&2, F.Finding>, z => Lazy.stop(List<&2, F.Finding>, z, [], _u => Rebind.walk(tree, path, [])),
    Role.is_law_file(Role.of_path(path)), Paths.is_law_file(path), L1.role_law_file_named(path))

def Laws.role_rebind_exempt(r, e, path, _text, _toks, tree, _bound, _items):
  Equal.cong(Bool, List<&2, F.Finding>, z => Lazy.stop(List<&2, F.Finding>, z, [], _u => Rebind.walk(tree, path, [])),
    Role.is_law_file(r), True{}, e)

def Laws.rebind_cites_name(_k, _t, _l, _c, _path, _more):
  {==}

def Laws.found_needs_block(kids, body, e):
  Equal.cong(Bool, Maybe<&2, Lex.Tok>, z => Rebind.found.go(z, body), Rebind.block(kids), False{}, e)

def Laws.found_reads_last(kids, body, e):
  Equal.cong(Bool, Maybe<&2, Lex.Tok>, z => Rebind.found.go(z, body), Rebind.block(kids), True{}, e)

def Laws.block_names_monad(_t, _k, _l, _c, _m, _o, _rest):
  {==}

def Laws.passes_names_three(_t):
  {==}

def Laws.last_reads_pair(_a, _b):
  {==}

def Laws.last_skips_first(_h, _a, _b, _rest):
  {==}

def Laws.pair_needs_same_name(_k, _j, _ka, _kb, _under):
  {==}

def Laws.same_takes_equal(k, t, l, c, r, e):
  Equal.cong(Bool, Maybe<&2, Lex.Tok>, z => Rebind.step.go(z, Lex.Tok{k, t, l, c}), String.eq(t, r), True{}, e)

def Laws.same_leaves_other(k, t, l, c, r, e):
  Equal.cong(Bool, Maybe<&2, Lex.Tok>, z => Rebind.step.go(z, Lex.Tok{k, t, l, c}), String.eq(t, r), False{}, e)

def Laws.bound_reads_step(t, l, c, _l2, _c2, rest, e):
  Equal.cong(Bool, Maybe<&2, Lex.Tok>, z => Rebind.step.go(z, Lex.Tok{Lex.TName{}, t, l, c}), Rebind.steps(rest),
    True{}, e)

def Laws.bound_leaves_let(t, l, c, _l2, _c2, rest, e):
  Equal.cong(Bool, Maybe<&2, Lex.Tok>, z => Rebind.step.go(z, Lex.Tok{Lex.TName{}, t, l, c}), Rebind.steps(rest),
    False{}, e)

def Laws.bound_skips_plus(_l, _c, _kids):
  {==}

def Laws.returned_reads_return(_t, _l, _c, _m, _o):
  {==}

def Laws.returned_reads_pure(_f, _l, _c, _o, _args, _e):
  {==}
