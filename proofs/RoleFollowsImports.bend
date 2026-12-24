# proofs of laws/RoleFollowsImports.bend
import Base
import ../src/src.bend as Src
import ../src/paths.bend as Paths
import ../src/role.bend as Role
import ../src/lazy/lazy.bend as Lazy
import ../src/rules/imports.bend as Imports
import ../laws/RoleFollowsImports.bend as Laws
import ../src/syntax/bind.bend as Bind
import ../src/syntax/outline.bend as Outline
import ../src/syntax/lex.bend as Lex
import ./lemmas/BinderIndexIsContains.bend as M1
import ./lemmas/TextScanIsLexed.bend as M2

# roles from the imports (laws/RoleFollowsImports.bend). The law's
# vocabulary reads the facts the way src/role.bend does, so each list is the
# rule's by induction on the facts, and the marks are then the rule's marks
# over the same three walks.

# the graph of the facts is the law's
law rf.edges:
  for fs: List<&2, Role.Fact>
  {Role.edges(fs) == Laws.role.edges(fs) : List<&2, Imports.Edge>}

def rf.edges(fs):
  match fs:
    case Nil{}:
      {==}
    case Con{Role.Fact{+norm, +deps, +named, +entry, +states}, +rest}:
      %Equal.sym(List<&2, Imports.Edge>, Role.edges(rest), Laws.role.edges(rest), rf.edges(rest)) :
        {Imports.Edge{norm, deps} <> _ == Laws.role.edges(Role.Fact{norm, deps, named, entry, states} <> rest)
          : List<&2, Imports.Edge>}
      {==}

# the paths of the facts are the law's
law rf.paths:
  for fs: List<&2, Role.Fact>
  {Role.paths(fs) == Laws.role.paths(fs) : List<&2, String>}

def rf.paths(fs):
  match fs:
    case Nil{}:
      {==}
    case Con{Role.Fact{+norm, +deps, +named, +entry, +states}, +rest}:
      %Equal.sym(List<&2, String>, Role.paths(rest), Laws.role.paths(rest), rf.paths(rest)) :
        {norm <> _ == Laws.role.paths(Role.Fact{norm, deps, named, entry, states} <> rest) : List<&2, String>}
      {==}

# the roots of the laws are the law's
law rf.roots:
  for fs: List<&2, Role.Fact>
  {Role.roots(fs) == Laws.role.roots(fs) : List<&2, String>}

def rf.roots(fs):
  match fs:
    case Nil{}:
      {==}
    case Con{Role.Fact{+norm, +deps, +named, +entry, +states}, +rest}:
      %Equal.sym(List<&2, String>, Role.roots(rest), Laws.role.roots(rest), rf.roots(rest)) :
        {Bool.pick(List<&2, String>, Role.is_law_file(named), norm <> _, _)
          == Laws.role.roots(Role.Fact{norm, deps, named, entry, states} <> rest) : List<&2, String>}
      {==}

# the roots of the law files are the law's
law rf.lawful:
  for fs: List<&2, Role.Fact>
  {Role.lawful(fs) == Laws.role.lawful(fs) : List<&2, String>}

def rf.lawful(fs):
  match fs:
    case Nil{}:
      {==}
    case Con{Role.Fact{+norm, +deps, +named, +entry, +states}, +rest}:
      %Equal.sym(List<&2, String>, Role.lawful(rest), Laws.role.lawful(rest), rf.lawful(rest)) :
        {Bool.pick(List<&2, String>, Role.is_laws(named), norm <> _, _)
          == Laws.role.lawful(Role.Fact{norm, deps, named, entry, states} <> rest) : List<&2, String>}
      {==}

# the roots of the code, asked of the index of what the laws reach, are the
# law's over the list
law rf.code:
  for fs: List<&2, Role.Fact>
  for +laws: List<&2, String>
  {Role.code.fast(fs, Bind.index(laws)) == Laws.role.code(fs, laws) : List<&2, String>}

def rf.code(fs, laws):
  match fs:
    case Nil{}:
      {==}
    case Con{Role.Fact{+norm, +deps, +named, +entry, +states}, +rest}:
      +fast = Role.code.fast(rest, Bind.index(laws))
      %Equal.sym(Bool, Bind.indexed(Bind.index(laws), norm), List.contains(~String, ~String.eq, laws, norm),
        M1.ic.indexed(laws, norm)) :
        {Bool.pick(List<&2, String>, Bool.or(entry, Bool.not(_)), norm <> fast, fast)
          == Laws.role.code(Role.Fact{norm, deps, named, entry, states} <> rest, laws) : List<&2, String>}
      %Equal.sym(List<&2, String>, fast, Laws.role.code(rest, laws), rf.code(rest, laws)) :
        {Bool.pick(List<&2, String>, Bool.or(entry, Bool.not(List.contains(~String, ~String.eq, laws, norm))),
          norm <> _, _) == Laws.role.code(Role.Fact{norm, deps, named, entry, states} <> rest, laws) : List<&2, String>}
      {==}

# the marks over the indexes of three reaches are the law's over the three
law rf.marks:
  for fs: List<&2, Role.Fact>
  for +lib: Bool
  for +laws: List<&2, String>
  for +lawful: List<&2, String>
  for +code: List<&2, String>
  {Role.marks.fast(fs, lib, Bind.index(laws), Bind.index(lawful), Bind.index(code))
    == Laws.role.marks(fs, lib, laws, lawful, code) : List<&2, Role.Mark>}

def rf.marks(fs, lib, laws, lawful, code):
  match fs:
    case Nil{}:
      {==}
    case Con{Role.Fact{+norm, +deps, +named, +entry, +states}, +rest}:
      +fast = Role.marks.fast(rest, lib, Bind.index(laws), Bind.index(lawful), Bind.index(code))
      +goal = Laws.role.marks(Role.Fact{norm, deps, named, entry, states} <> rest, lib, laws, lawful, code)
      +inl = List.contains(~String, ~String.eq, laws, norm)
      +inc = List.contains(~String, ~String.eq, code, norm)
      +inf = List.contains(~String, ~String.eq, lawful, norm)
      +ixc = Bind.indexed(Bind.index(code), norm)
      +ixf = Bind.indexed(Bind.index(lawful), norm)
      %Equal.sym(Bool, Bind.indexed(Bind.index(laws), norm), inl, M1.ic.indexed(laws, norm)) :
        {Bool.pick(List<&2, Role.Mark>,
          Bool.and(Bool.and(_, Bool.not(ixc)), Bool.not(Role.source(lib, ixf, named, states))),
          Role.Mark{norm, Role.role.of(named, Role.reached(ixf))} <> fast, fast) == goal : List<&2, Role.Mark>}
      %Equal.sym(Bool, ixc, inc, M1.ic.indexed(code, norm)) :
        {Bool.pick(List<&2, Role.Mark>,
          Bool.and(Bool.and(inl, Bool.not(_)), Bool.not(Role.source(lib, ixf, named, states))),
          Role.Mark{norm, Role.role.of(named, Role.reached(ixf))} <> fast, fast) == goal : List<&2, Role.Mark>}
      %Equal.sym(Bool, ixf, inf, M1.ic.indexed(lawful, norm)) :
        {Bool.pick(List<&2, Role.Mark>,
          Bool.and(Bool.and(inl, Bool.not(inc)), Bool.not(Role.source(lib, _, named, states))),
          Role.Mark{norm, Role.role.of(named, Role.reached(_))} <> fast, fast) == goal : List<&2, Role.Mark>}
      %Equal.sym(List<&2, Role.Mark>, fast, Laws.role.marks(rest, lib, laws, lawful, code),
        rf.marks(rest, lib, laws, lawful, code)) :
        {Bool.pick(List<&2, Role.Mark>,
          Bool.and(Bool.and(inl, Bool.not(inc)), Bool.not(Role.source(lib, inf, named, states))),
          Role.Mark{norm, Laws.role.given(named, inf)} <> _, _) == goal : List<&2, Role.Mark>}
      {==}

# an or that stops at a True is the or
law rf.or:
  for b: Bool
  for -x: Bool
  for -y: Bool
  for ih: {x == y : Bool}
  {Lazy.or_else(b, _u => x) == Bool.or(b, y) : Bool}

def rf.or(b, _x, _y, ih):
  match b:
    case True{}:
      {==}
    case False{}:
      ih

# the search for a main.bend is the law's
law rf.entered:
  for fs: List<&2, Role.Fact>
  {Role.entered(fs) == Laws.role.entered(fs) : Bool}

def rf.entered(fs):
  match fs:
    case Nil{}:
      {==}
    case Con{Role.Fact{norm, deps, named, entry, states}, +rest}:
      rf.or(entry, Role.entered(rest), Laws.role.entered(rest), rf.entered(rest))

# an item's test is the law's
law rf.is_law:
  for k: Outline.ItemKind
  {Role.is_law(k) == Laws.role.lawful_item(k) : Bool}

def rf.is_law(k):
  match k:
    case Outline.IImport{}:
      {==}
    case Outline.IDef{}:
      {==}
    case Outline.ILaw{}:
      {==}
    case Outline.IType{}:
      {==}
    case Outline.ICtor{}:
      {==}
    case Outline.ILocal{}:
      {==}

# the search for a law among the items is the law's
law rf.states:
  for items: List<&2, Outline.Item>
  {Role.states(items) == Laws.role.states(items) : Bool}

def rf.states(items):
  match items:
    case Nil{}:
      {==}
    case Con{Outline.Item{+kind, name, line, sig, doc, path}, +rest}:
      Equal.trans(Bool, Lazy.or_else(Role.is_law(kind), _u => Role.states(rest)),
        Lazy.or_else(Laws.role.lawful_item(kind), _u => Role.states(rest)),
        Bool.or(Laws.role.lawful_item(kind), Laws.role.states(rest)),
        Equal.cong(Bool, Bool, z => Lazy.or_else(z, _u => Role.states(rest)), Role.is_law(kind),
          Laws.role.lawful_item(kind), rf.is_law(kind)),
        rf.or(Laws.role.lawful_item(kind), Role.states(rest), Laws.role.states(rest), rf.states(rest)))

# a search that stops at the first mark is the pick of its role
law rf.either:
  for b: Bool
  for -r: Role.Role
  for -x: Role.Role
  for -y: Role.Role
  for ih: {x == y : Role.Role}
  {Lazy.either(Role.Role, b, _u => r, _v => x) == Bool.pick(Role.Role, b, r, y) : Role.Role}

def rf.either(b, _r, _x, _y, ih):
  match b:
    case True{}:
      {==}
    case False{}:
      ih

def Laws.fact_reads(path, _text, _toks, _tree, _bound, items):
  Equal.cong(Bool, Role.Fact, z => Role.Fact{Imports.norm(path), Imports.targets(items, Imports.norm(path)),
    Role.of_path(path), String.eq(Paths.base(path), "main.bend"), z}, Role.states(items), Laws.role.states(items),
    rf.states(items))

def Laws.fact_of_text(path, text):
  +n = Imports.norm(path)
  Equal.cong(List<&2, Outline.Item>, Role.Fact,
    items => Role.Fact{n, Imports.targets(items, n), Role.of_path(path), String.eq(Paths.base(path), "main.bend"),
      Role.states(items)}, Outline.of_text(text), Outline.of_tokens(text, Lex.tokens(text)), M2.sc.items(text))

def Laws.facts_in_order(_s, _ss):
  {==}

def Laws.reach_walks(fs, from):
  %rf.edges(fs) :
    {Role.reach(fs, from)
      == Imports.walk(List.length(&2, Role.Fact, fs), from, from, _, Laws.role.paths(fs)) : List<&2, String>}
  %rf.paths(fs) :
    {Role.reach(fs, from)
      == Imports.walk(List.length(&2, Role.Fact, fs), from, from, Role.edges(fs), _) : List<&2, String>}
  {==}

def Laws.marks_follow_imports(fs):
  +ls = Role.reach(fs, Role.roots(fs))
  +lf = Role.reach(fs, Role.lawful(fs))
  +cd = Role.reach(fs, Role.code(fs, ls))
  +lib = Bool.not(Role.entered(fs))
  %rf.roots(fs) :
    {Role.marks.facts(fs)
      == Laws.role.marks(fs, Bool.not(Laws.role.entered(fs)), Role.reach(fs, _), Role.reach(fs, Laws.role.lawful(fs)),
        Role.reach(fs, Laws.role.code(fs, Role.reach(fs, _)))) : List<&2, Role.Mark>}
  %rf.lawful(fs) :
    {Role.marks.facts(fs)
      == Laws.role.marks(fs, Bool.not(Laws.role.entered(fs)), ls, Role.reach(fs, _),
        Role.reach(fs, Laws.role.code(fs, ls))) : List<&2, Role.Mark>}
  %rf.code(fs, ls) :
    {Role.marks.facts(fs)
      == Laws.role.marks(fs, Bool.not(Laws.role.entered(fs)), ls, lf, Role.reach(fs, _)) : List<&2, Role.Mark>}
  %rf.entered(fs) :
    {Role.marks.facts(fs) == Laws.role.marks(fs, Bool.not(_), ls, lf, cd) : List<&2, Role.Mark>}
  rf.marks(fs, lib, ls, lf, cd)

def Laws.marks_of_run(_ss):
  {==}

def Laws.role_of_first_mark(ms, n):
  match ms:
    case Nil{}:
      {==}
    case Con{Role.Mark{+norm, +role}, +rest}:
      rf.either(String.eq(norm, n), role, Role.of.norm(rest, n), Laws.role.first(rest, n),
        Laws.role_of_first_mark(rest, n))

def Laws.role_of_path(ms, path):
  %Laws.role_of_first_mark(ms, Imports.norm(path)) :
    {Role.of(ms, path)
      == Bool.pick(Role.Role, Role.is_law_file(Role.of_path(path)), Role.of_path(path), _) : Role.Role}
  {==}
