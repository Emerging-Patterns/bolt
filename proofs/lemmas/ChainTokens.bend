# the tokens of joined chains (laws/defs/ChainTokens.bend): lists of them put
# together, and one chain put before another
import Base
import ../../src/syntax/bind.bend as Bind
import ../../src/syntax/lex.bend as Lex
import ../../src/syntax/tree.bend as Tree
import ../../laws/defs/ChainTokens.bend as D1

# one list of tokens put before another
def app(a: List<&2, Lex.Tok>, b: List<&2, Lex.Tok>) -> List<&2, Lex.Tok>:
  List.append(&2, Lex.Tok, a, b)

# three lists put together either way are one
law assoc:
  for a: List<&2, Lex.Tok>
  for -b: List<&2, Lex.Tok>
  for -c: List<&2, Lex.Tok>
  {app(app(a, b), c) == app(a, app(b, c)) : List<&2, Lex.Tok>}

def assoc(a, b, c):
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => h <> z, app(app(t, b), c),
        app(t, app(b, c)), assoc(t, b, c))

# nothing put after a list leaves it
law nil:
  for a: List<&2, Lex.Tok>
  {app(a, []) == a : List<&2, Lex.Tok>}

def nil(a):
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => h <> z, app(t, []), t, nil(t))

# a joined chain holds the one's tokens, then the other's
law join:
  for a: Tree.Node
  for +b: Tree.Node
  {D1.written(Bind.scopes.join(a, b)) == app(D1.written(a), D1.written(b)) : List<&2, Lex.Tok>}

def join(a, b):
  match a:
    case Tree.NCons{+h, +t}:
      Equal.trans(List<&2, Lex.Tok>, app(D1.written(h), D1.written(Bind.scopes.join(t, b))),
        app(D1.written(h), app(D1.written(t), D1.written(b))),
        app(app(D1.written(h), D1.written(t)), D1.written(b)),
        Equal.cong(List<&2, Lex.Tok>, List<&2, Lex.Tok>, z => app(D1.written(h), z),
          D1.written(Bind.scopes.join(t, b)), app(D1.written(t), D1.written(b)), join(t, b)),
        Equal.sym(List<&2, Lex.Tok>, app(app(D1.written(h), D1.written(t)), D1.written(b)),
          app(D1.written(h), app(D1.written(t), D1.written(b))),
          assoc(D1.written(h), D1.written(t), D1.written(b))))
    case Tree.NNil{}:
      {==}
    case Tree.Leaf{tok}:
      {==}
    case Tree.Group{o, k, c}:
      {==}
    case Tree.Stmt{k, ks, bd}:
      {==}
