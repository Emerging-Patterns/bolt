# proofs of laws/LambdaScopeEndsAtComma.bend
import Base
import ../src/syntax/bind.bend as Bind
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree
import ../laws/LambdaScopeEndsAtComma.bend as Laws
import ../laws/defs/ChainTokens.bend as D1
import ./lemmas/ChainTokens.bend as M1

# the tokens of a cut chain
def sc.held(ct: Bind.Cut) -> List<&2, Lex.Tok>:
  match ct:
    case Bind.Cut{elem, after}:
      M1.app(D1.written(elem), D1.written(after))

# a cut chain made whole holds its tokens
law sc.whole:
  for ct: Bind.Cut
  {D1.written(Bind.scopes.whole(ct)) == sc.held(ct) : List<&2, Lex.Tok>}

def sc.whole(ct):
  match ct:
    case Bind.Cut{elem, after}:
      M1.join(elem, after)

# a form put in a group keeps the tokens
law sc.shut:
  for ends: Bool
  for +elem: Tree.Node
  for +after: Tree.Node
  {sc.held(Bind.scopes.shut(ends, elem, after)) == M1.app(D1.written(elem), D1.written(after)) : List<&2, Lex.Tok>}

def sc.shut(ends, elem, after):
  match ends:
    case True{}:
      +w = D1.written(elem)
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(z, D1.written(after)),
        M1.app(M1.app(w, []), []), w,
        Equal.trans(List<&2, Lex.Tok>, M1.app(M1.app(w, []), []), M1.app(w, []), w, M1.nil(M1.app(w, [])), M1.nil(w)))
    case False{}:
      {==}

# a node put before a cut chain puts its tokens before
law sc.put:
  for +inside: Bool
  for +h: Tree.Node
  for comma: Bool
  for binds: Bool
  for ct: Bind.Cut
  {sc.held(Bind.scopes.put(inside, h, comma, binds, ct)) == M1.app(D1.written(h), sc.held(ct)) : List<&2, Lex.Tok>}

def sc.put(inside, h, comma, binds, ct):
  match comma binds ct:
    case True{} _b Bind.Cut{+elem, +after}:
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(D1.written(h), z),
        D1.written(Bind.scopes.join(elem, after)), M1.app(D1.written(elem), D1.written(after)),
        M1.join(elem, after))
    case False{} True{} Bind.Cut{+elem, +after}:
      Equal.trans(List<&2, Lex.Tok>, sc.held(Bind.scopes.shut(Bind.scopes.ends(inside, after), Tree.NCons{h, elem},
        after)),
        M1.app(M1.app(D1.written(h), D1.written(elem)), D1.written(after)),
        M1.app(D1.written(h), M1.app(D1.written(elem), D1.written(after))),
        sc.shut(Bind.scopes.ends(inside, after), Tree.NCons{h, elem}, after),
        M1.assoc(D1.written(h), D1.written(elem), D1.written(after)))
    case False{} False{} Bind.Cut{+elem, +after}:
      M1.assoc(D1.written(h), D1.written(elem), D1.written(after))

# a node before a chain that keeps its tokens, both kept
law sc.step:
  for +inside: Bool
  for +h: Tree.Node
  for +g: Tree.Node
  for +comma: Bool
  for +binds: Bool
  for +ct: Bind.Cut
  for +rest: Tree.Node
  for eh: {D1.written(h) == D1.written(g) : List<&2, Lex.Tok>}
  for er: {sc.held(ct) == D1.written(rest) : List<&2, Lex.Tok>}
  {sc.held(Bind.scopes.put(inside, h, comma, binds, ct)) == M1.app(D1.written(g), D1.written(rest)) : List<&2,
    Lex.Tok>}

def sc.step(inside, h, g, comma, binds, ct, rest, eh, er):
  Equal.trans(List<&2, Lex.Tok>, sc.held(Bind.scopes.put(inside, h, comma, binds, ct)), M1.app(D1.written(h),
    sc.held(ct)),
    M1.app(D1.written(g), D1.written(rest)), sc.put(inside, h, comma, binds, ct),
    Equal.trans(List<&2, Lex.Tok>, M1.app(D1.written(h), sc.held(ct)), M1.app(D1.written(g), sc.held(ct)),
      M1.app(D1.written(g), D1.written(rest)),
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(z, sc.held(ct)), D1.written(h),
        D1.written(g), eh),
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(D1.written(g), z), sc.held(ct),
        D1.written(rest), er)))

# cutting a tree keeps its tokens
law sc.cut:
  for n: Tree.Node
  for +inside: Bool
  for +rw: Bool
  {sc.held(Bind.scopes.cut(n, inside, rw)) == D1.written(n) : List<&2, Lex.Tok>}

# a chain cut and made whole keeps its tokens, given that cutting it does
law sc.again:
  for +n: Tree.Node
  for +inside: Bool
  for e: {sc.held(Bind.scopes.cut(n, inside, False{})) == D1.written(n) : List<&2, Lex.Tok>}
  {D1.written(Bind.scopes.whole(Bind.scopes.cut(n, inside, False{}))) == D1.written(n) : List<&2, Lex.Tok>}

def sc.again(n, inside, e):
  Equal.trans(List<&2, Lex.Tok>, D1.written(Bind.scopes.whole(Bind.scopes.cut(n, inside, False{}))),
    sc.held(Bind.scopes.cut(n, inside, False{})), D1.written(n), sc.whole(Bind.scopes.cut(n, inside, False{})), e)

def sc.cut(n, inside, rw):
  match n:
    case Tree.NCons{h, +rest}:
      match h:
        case Tree.Leaf{Lex.Tok{+k, +t, +l, +c}}:
          +tok = {Tree.Leaf{Lex.Tok{k, t, l, c}} : Tree.Node}
          +next = Bind.scopes.rewrites(rw, k, t, rest)
          sc.step(inside, tok, tok, Lex.is_comma(k), Bool.and(Bool.not(rw), Bind.scopes.binds(k, rest)),
            Bind.scopes.cut(rest, inside, next), rest, {==}, sc.cut(rest, inside, next))
        case Tree.Group{+open, +kids, +close}:
          +new = Bind.scopes.whole(Bind.scopes.cut(kids, True{}, False{}))
          sc.step(inside, Tree.Group{open, new, close}, Tree.Group{open, kids, close}, False{}, False{},
            Bind.scopes.cut(rest, inside, False{}), rest,
            Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>,
              z => M1.app(D1.opened(open), M1.app(z, D1.closed(close))), D1.written(new),
              D1.written(kids), sc.again(kids, True{}, sc.cut(kids, True{}, False{}))), sc.cut(rest, inside, False{}))
        case Tree.Stmt{+sk, +kids, +body}:
          +nk = Bind.scopes.whole(Bind.scopes.cut(kids, False{}, False{}))
          +nb = Bind.scopes.whole(Bind.scopes.cut(body, False{}, False{}))
          sc.step(inside, Tree.Stmt{sk, nk, nb}, Tree.Stmt{sk, kids, body}, False{}, False{},
            Bind.scopes.cut(rest, inside, False{}), rest,
            Equal.trans(List<&2, Lex.Tok>, M1.app(D1.written(nk), D1.written(nb)),
              M1.app(D1.written(kids), D1.written(nb)),
              M1.app(D1.written(kids), D1.written(body)),
              Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(z, D1.written(nb)), D1.written(nk),
                D1.written(kids), sc.again(kids, False{}, sc.cut(kids, False{}, False{}))),
              Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => M1.app(D1.written(kids), z), D1.written(nb),
                D1.written(body), sc.again(body, False{}, sc.cut(body, False{}, False{})))), sc.cut(rest, inside,
                  False{}))
        case Tree.NNil{}:
          sc.step(inside, Tree.NNil{}, Tree.NNil{}, False{}, False{}, Bind.scopes.cut(rest, inside, False{}), rest,
            {==},
            sc.cut(rest, inside, False{}))
        case Tree.NCons{+x, +y}:
          sc.step(inside, Tree.NCons{x, y}, Tree.NCons{x, y}, False{}, False{}, Bind.scopes.cut(rest, inside,
            False{}), rest,
            {==}, sc.cut(rest, inside, False{}))
    case Tree.NNil{}:
      {==}
    case Tree.Leaf{tok}:
      {==}
    case Tree.Group{o, k, c}:
      M1.nil(D1.written(Tree.Group{o, k, c}))
    case Tree.Stmt{k, ks, bd}:
      M1.nil(D1.written(Tree.Stmt{k, ks, bd}))

def Laws.scoped_keeps_tokens(root):
  sc.again(root, False{}, sc.cut(root, False{}, False{}))

def Laws.form_ends_at_comma(_inside, _h, _elem, _comma, _rest):
  {==}

def Laws.form_ends_at_bracket(_h, _elem):
  {==}

def Laws.form_without_end_stays(_h, _elem):
  {==}

def Laws.other_nodes_stay(_inside, _h, _elem, _after):
  {==}
