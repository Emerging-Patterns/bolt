# proofs of laws/LambdaScopeEndsAtComma.bend
import Base
import ../src/syntax/bind.bend as Bind
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree
import ../laws/LambdaScopeEndsAtComma.bend as Laws

# one list of tokens put before another
def sc.app(a: List<&2, Lex.Tok>, b: List<&2, Lex.Tok>) -> List<&2, Lex.Tok>:
  List.append(&2, Lex.Tok, a, b)

# three lists put together either way are one
law sc.assoc:
  for a: List<&2, Lex.Tok>
  for -b: List<&2, Lex.Tok>
  for -c: List<&2, Lex.Tok>
  {sc.app(sc.app(a, b), c) == sc.app(a, sc.app(b, c)) : List<&2, Lex.Tok>}

def sc.assoc(a, b, c):
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => h <> z, sc.app(sc.app(t, b), c),
        sc.app(t, sc.app(b, c)), sc.assoc(t, b, c))

# nothing put after a list leaves it
law sc.nil:
  for a: List<&2, Lex.Tok>
  {sc.app(a, []) == a : List<&2, Lex.Tok>}

def sc.nil(a):
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => h <> z, sc.app(t, []), t, sc.nil(t))

# a joined chain holds the one's tokens, then the other's
law sc.join:
  for a: Tree.Node
  for +b: Tree.Node
  {Laws.written(Bind.scopes.join(a, b)) == sc.app(Laws.written(a), Laws.written(b)) : List<&2, Lex.Tok>}

def sc.join(a, b):
  match a:
    case Tree.NCons{+h, +t}:
      Equal.trans(List<&2, Lex.Tok>, sc.app(Laws.written(h), Laws.written(Bind.scopes.join(t, b))),
        sc.app(Laws.written(h), sc.app(Laws.written(t), Laws.written(b))),
        sc.app(sc.app(Laws.written(h), Laws.written(t)), Laws.written(b)),
        Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => sc.app(Laws.written(h), z),
          Laws.written(Bind.scopes.join(t, b)), sc.app(Laws.written(t), Laws.written(b)), sc.join(t, b)),
        Equal.sym(List<&2, Lex.Tok>, sc.app(sc.app(Laws.written(h), Laws.written(t)), Laws.written(b)),
          sc.app(Laws.written(h), sc.app(Laws.written(t), Laws.written(b))),
          sc.assoc(Laws.written(h), Laws.written(t), Laws.written(b))))
    case Tree.NNil{}:
      {==}
    case Tree.Leaf{tok}:
      {==}
    case Tree.Group{o, k, c}:
      {==}
    case Tree.Stmt{k, ks, bd}:
      {==}

# the tokens of a cut chain
def sc.held(ct: Bind.Cut) -> List<&2, Lex.Tok>:
  match ct:
    case Bind.Cut{elem, after}:
      sc.app(Laws.written(elem), Laws.written(after))

# a cut chain made whole holds its tokens
law sc.whole:
  for ct: Bind.Cut
  {Laws.written(Bind.scopes.whole(ct)) == sc.held(ct) : List<&2, Lex.Tok>}

def sc.whole(ct):
  match ct:
    case Bind.Cut{elem, after}:
      sc.join(elem, after)

# a form put in a group keeps the tokens
law sc.shut:
  for ends: Bool
  for +elem: Tree.Node
  for +after: Tree.Node
  {sc.held(Bind.scopes.shut(ends, elem, after)) == sc.app(Laws.written(elem), Laws.written(after)) : List<&2, Lex.Tok>}

def sc.shut(ends, elem, after):
  match ends:
    case True{}:
      +w = Laws.written(elem)
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => sc.app(z, Laws.written(after)),
        sc.app(sc.app(w, []), []), w,
        Equal.trans(List<&2, Lex.Tok>, sc.app(sc.app(w, []), []), sc.app(w, []), w, sc.nil(sc.app(w, [])), sc.nil(w)))
    case False{}:
      {==}

# a node put before a cut chain puts its tokens before
law sc.put:
  for +inside: Bool
  for +h: Tree.Node
  for comma: Bool
  for binds: Bool
  for ct: Bind.Cut
  {sc.held(Bind.scopes.put(inside, h, comma, binds, ct)) == sc.app(Laws.written(h), sc.held(ct)) : List<&2, Lex.Tok>}

def sc.put(inside, h, comma, binds, ct):
  match comma binds ct:
    case True{} _b Bind.Cut{+elem, +after}:
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => sc.app(Laws.written(h), z),
        Laws.written(Bind.scopes.join(elem, after)), sc.app(Laws.written(elem), Laws.written(after)),
        sc.join(elem, after))
    case False{} True{} Bind.Cut{+elem, +after}:
      Equal.trans(List<&2, Lex.Tok>, sc.held(Bind.scopes.shut(Bind.scopes.ends(inside, after), Tree.NCons{h, elem},
        after)),
        sc.app(sc.app(Laws.written(h), Laws.written(elem)), Laws.written(after)),
        sc.app(Laws.written(h), sc.app(Laws.written(elem), Laws.written(after))),
        sc.shut(Bind.scopes.ends(inside, after), Tree.NCons{h, elem}, after),
        sc.assoc(Laws.written(h), Laws.written(elem), Laws.written(after)))
    case False{} False{} Bind.Cut{+elem, +after}:
      sc.assoc(Laws.written(h), Laws.written(elem), Laws.written(after))

# a node before a chain that keeps its tokens, both kept
law sc.step:
  for +inside: Bool
  for +h: Tree.Node
  for +g: Tree.Node
  for +comma: Bool
  for +binds: Bool
  for +ct: Bind.Cut
  for +rest: Tree.Node
  for eh: {Laws.written(h) == Laws.written(g) : List<&2, Lex.Tok>}
  for er: {sc.held(ct) == Laws.written(rest) : List<&2, Lex.Tok>}
  {sc.held(Bind.scopes.put(inside, h, comma, binds, ct)) == sc.app(Laws.written(g), Laws.written(rest)) : List<&2,
    Lex.Tok>}

def sc.step(inside, h, g, comma, binds, ct, rest, eh, er):
  Equal.trans(List<&2, Lex.Tok>, sc.held(Bind.scopes.put(inside, h, comma, binds, ct)), sc.app(Laws.written(h),
    sc.held(ct)),
    sc.app(Laws.written(g), Laws.written(rest)), sc.put(inside, h, comma, binds, ct),
    Equal.trans(List<&2, Lex.Tok>, sc.app(Laws.written(h), sc.held(ct)), sc.app(Laws.written(g), sc.held(ct)),
      sc.app(Laws.written(g), Laws.written(rest)),
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => sc.app(z, sc.held(ct)), Laws.written(h),
        Laws.written(g), eh),
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => sc.app(Laws.written(g), z), sc.held(ct),
        Laws.written(rest), er)))

# cutting a tree keeps its tokens
law sc.cut:
  for n: Tree.Node
  for +inside: Bool
  for +rw: Bool
  {sc.held(Bind.scopes.cut(n, inside, rw)) == Laws.written(n) : List<&2, Lex.Tok>}

# a chain cut and made whole keeps its tokens, given that cutting it does
law sc.again:
  for +n: Tree.Node
  for +inside: Bool
  for e: {sc.held(Bind.scopes.cut(n, inside, False{})) == Laws.written(n) : List<&2, Lex.Tok>}
  {Laws.written(Bind.scopes.whole(Bind.scopes.cut(n, inside, False{}))) == Laws.written(n) : List<&2, Lex.Tok>}

def sc.again(n, inside, e):
  Equal.trans(List<&2, Lex.Tok>, Laws.written(Bind.scopes.whole(Bind.scopes.cut(n, inside, False{}))),
    sc.held(Bind.scopes.cut(n, inside, False{})), Laws.written(n), sc.whole(Bind.scopes.cut(n, inside, False{})), e)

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
              z => sc.app(Laws.opened(open), sc.app(z, Laws.closed(close))), Laws.written(new),
              Laws.written(kids), sc.again(kids, True{}, sc.cut(kids, True{}, False{}))), sc.cut(rest, inside, False{}))
        case Tree.Stmt{+sk, +kids, +body}:
          +nk = Bind.scopes.whole(Bind.scopes.cut(kids, False{}, False{}))
          +nb = Bind.scopes.whole(Bind.scopes.cut(body, False{}, False{}))
          sc.step(inside, Tree.Stmt{sk, nk, nb}, Tree.Stmt{sk, kids, body}, False{}, False{},
            Bind.scopes.cut(rest, inside, False{}), rest,
            Equal.trans(List<&2, Lex.Tok>, sc.app(Laws.written(nk), Laws.written(nb)),
              sc.app(Laws.written(kids), Laws.written(nb)),
              sc.app(Laws.written(kids), Laws.written(body)),
              Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => sc.app(z, Laws.written(nb)), Laws.written(nk),
                Laws.written(kids), sc.again(kids, False{}, sc.cut(kids, False{}, False{}))),
              Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => sc.app(Laws.written(kids), z), Laws.written(nb),
                Laws.written(body), sc.again(body, False{}, sc.cut(body, False{}, False{})))), sc.cut(rest, inside,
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
      sc.nil(Laws.written(Tree.Group{o, k, c}))
    case Tree.Stmt{k, ks, bd}:
      sc.nil(Laws.written(Tree.Stmt{k, ks, bd}))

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
