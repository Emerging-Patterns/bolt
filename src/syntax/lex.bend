# src/syntax/lex: a source as tokens with positions. Lossless: every char lands
# in exactly one token, so the texts concatenate back to the source, whatever
# the source is. A string runs to its closing quote across newlines, as in
# bend, so an unclosed one runs to the end of the file (bend rejects that
# file). A char literal and a comment end at their line's end. One char per
# step, a tail-recursive state machine.
#
# A name is letters, digits, `_` and `.` (`List.map`, `M.go`). Operator chars
# group into runs (`->`, `<-`, `=>`, `==`, `++`), except `:`, which always
# stands alone: `List<U32>:` must not read `>:`.
#
# Kinds tell apart what binds from what does not, so a walk over the tokens
# can branch by constructor: a keyword (TKey), a dotted name (TDotted: never
# a binder), a capitalized one (TUpper: a constructor before `{`, a type, or
# a binder), `_` (TWild), and the operators that bind: `:` `=` `<-` `->` `=>`
# `@` `&`.
#
# Trusted, not proved: this lexer, the tree and the outline read a file as
# bend does, for the constructs the rules depend on; bolt cannot call bend's
# parser from Bend. Checked against bend 2.0.25: a string literal runs across
# newlines to its closing quote, and the outline reads no line that starts
# inside one; a `>` inside `(..)`, `[..]` or `{..}` within `<..>` is an
# operator and does not close the angle group; names are ASCII in both. One
# divergence remains: bend accepts a char literal holding a raw newline, which
# this lexer ends at its line's end. One difference is decided: a line
# indented deeper, outside brackets, is a child statement in bolt's tree,
# where bend reads one expression; on a continued `++`, `<>` or boolean or, a
# let value, a lambda body and a call argument, `tail`, `strict`, `concat`,
# `unused` and `reach` report what they report on one line, and `wrap` reports
# a header whose `-> T:` sits on the next line.
import Base
import ../rchars.bend as Rchars

# the kinds; TName is a plain name (lowercase, undotted): what a pattern can
# bind
type TokKind is Data:
  TName{}
  TUpper{}
  TDotted{}
  TWild{}
  TKey{}
  TNum{}
  TStr{}
  TChar{}
  TComment{}
  TSpace{}
  TNewline{}
  TOp{}
  TColon{}
  TEq{}
  TBind{}
  TArrow{}
  TLam{}
  TAll{}
  TAmp{}
  TOpen{}
  TClose{}
  TComma{}

# line and col are 0-based, of the token's first char
type Tok is Data:
  Tok{kind: TokKind, text: String, line: U32, col: U32}

# what a char is, for the machine
type Class is Data:
  CAlpha{}
  CDigit{}
  CDot{}
  CQuote{}
  CTick{}
  CBack{}
  CHash{}
  CSpace{}
  CNewline{}
  COp{}
  CAt{}
  CColon{}
  COpen{}
  CClose{}
  CComma{}

# what the machine is inside of; Fresh: the next char starts a token
type Mode is Data:
  Fresh{}
  InName{}
  InNum{}
  InStr{}
  InStrEsc{}
  InChar{}
  InCharEsc{}
  InComment{}
  InSpace{}
  InOp{}

# buf and toks are reversed; (sl, sc) is where the current token started
type St is Data:
  St{mode: Mode, kind: TokKind, line: U32, col: U32, sl: U32, sc: U32, buf: List<&2, Char>, toks: List<&2, Tok>}

# the class of a code point, given the class any other character would get.
# Written as comparisons rather than as `case '.':` arms because the arms
# cost a fifth of bolt's build memory through bend 2.0.40. On 2.0.41 they
# cost nothing that can be measured (1.104 GB against 1.096 GB, the same
# time), so either spelling will do now.
def classify.go(+x: U32, other: Class) -> Class:
  Bool.pick(Class, U32.is_eq(x, 46), CDot{},  # '.'
  Bool.pick(Class, U32.is_eq(x, 34), CQuote{},  # '"'
  Bool.pick(Class, U32.is_eq(x, 39), CTick{},  # '\''
  Bool.pick(Class, U32.is_eq(x, 92), CBack{},  # '\\'
  Bool.pick(Class, U32.is_eq(x, 35), CHash{},  # '#'
  Bool.pick(Class, U32.is_eq(x, 32), CSpace{},  # ' '
  Bool.pick(Class, U32.is_eq(x, 9), CSpace{},  # '\t'
  Bool.pick(Class, U32.is_eq(x, 13), CSpace{},  # '\r'
  Bool.pick(Class, U32.is_eq(x, 10), CNewline{},  # '\n'
  Bool.pick(Class, U32.is_eq(x, 64), CAt{},  # '@'
  Bool.pick(Class, U32.is_eq(x, 58), CColon{},  # ':'
  Bool.pick(Class, U32.is_eq(x, 44), CComma{},  # ','
  Bool.pick(Class, U32.is_eq(x, 40), COpen{},  # '('
  Bool.pick(Class, U32.is_eq(x, 91), COpen{},  # '['
  Bool.pick(Class, U32.is_eq(x, 123), COpen{},  # '{'
  Bool.pick(Class, U32.is_eq(x, 41), CClose{},  # ')'
  Bool.pick(Class, U32.is_eq(x, 93), CClose{},  # ']'
  Bool.pick(Class, U32.is_eq(x, 125), CClose{},  # '}'
  Bool.pick(Class, U32.is_eq(x, 95), CAlpha{},  # '_'
    other)))))))))))))))))))

# a char's class
def classify(+c: Char) -> Class:
  +other = Bool.pick(Class, Char.is_alpha(c), CAlpha{},
    Bool.pick(Class, Char.is_digit(c), CDigit{}, COp{}))
  classify.go(Char.to_u32(c), other)

# does a char of this class continue the token the machine is inside of? An
# `@` continues no operator: `->@x:` is `->`, then the binder mark
def continues(mm: Mode, cls: Class) -> Bool:
  match mm cls:
    case Fresh{} c:
      False{}
    case InName{} CAlpha{}:
      True{}
    case InName{} CDigit{}:
      True{}
    case InName{} CDot{}:
      True{}
    case InNum{} CDigit{}:
      True{}
    case InNum{} CDot{}:
      True{}
    case InNum{} CAlpha{}:
      True{}
    case InStr{} c:
      True{}
    case InStrEsc{} c:
      True{}
    case InChar{} CNewline{}:
      False{}
    case InChar{} c:
      True{}
    case InCharEsc{} CNewline{}:
      False{}
    case InCharEsc{} c:
      True{}
    case InComment{} CNewline{}:
      False{}
    case InComment{} c:
      True{}
    case InSpace{} CSpace{}:
      True{}
    case InOp{} COp{}:
      True{}
    case InOp{} CDot{}:
      True{}
    case m c:
      False{}

# the mode after a char that continued the token
def after(mm: Mode, cls: Class) -> Mode:
  match mm cls:
    case InStr{} CQuote{}:
      Fresh{}
    case InStr{} CBack{}:
      InStrEsc{}
    case InStrEsc{} c:
      InStr{}
    case InChar{} CTick{}:
      Fresh{}
    case InChar{} CBack{}:
      InCharEsc{}
    case InCharEsc{} c:
      InChar{}
    case m c:
      m

# the mode and the kind of the token a char starts
def begin.mode(cls: Class) -> Mode:
  match cls:
    case CAlpha{}:
      InName{}
    case CDigit{}:
      InNum{}
    case CQuote{}:
      InStr{}
    case CTick{}:
      InChar{}
    case CHash{}:
      InComment{}
    case CSpace{}:
      InSpace{}
    case COp{}:
      InOp{}
    case CAt{}:
      InOp{}
    case CDot{}:
      InOp{}
    case CBack{}:
      InOp{}
    case other:
      Fresh{}

def begin.kind(cls: Class) -> TokKind:
  match cls:
    case CAlpha{}:
      TName{}
    case CDigit{}:
      TNum{}
    case CQuote{}:
      TStr{}
    case CTick{}:
      TChar{}
    case CHash{}:
      TComment{}
    case CSpace{}:
      TSpace{}
    case CNewline{}:
      TNewline{}
    case COpen{}:
      TOpen{}
    case CClose{}:
      TClose{}
    case CComma{}:
      TComma{}
    case other:
      TOp{}

# the buffered chars as a string, in order
def word(buf: List<&2, Char>) -> String:
  Rchars.text(buf)

# is the text one of Bend's keywords?
def is_keyword(t: String) -> Bool:
  match t:
    case "def":
      True{}
    case "type":
      True{}
    case "law":
      True{}
    case "match":
      True{}
    case "case":
      True{}
    case "do":
      True{}
    case "return":
      True{}
    case "for":
      True{}
    case "exs":
      True{}
    case "where":
      True{}
    case "is":
      True{}
    case "import":
      True{}
    case "Type":
      True{}
    case "Data":
      True{}
    case "Kind":
      True{}
    case "Quant":
      True{}
    case other:
      False{}

# does the text start with a capital?
def upper_first(cs: List<&2, Char>) -> Bool:
  match cs:
    case Nil{}:
      False{}
    case Con{c, t}:
      Char.is_upper(c)

# a whole name's kind
def refine_name(+t: String) -> TokKind:
  Bool.pick(TokKind, is_keyword(t), TKey{},
    Bool.pick(TokKind, String.contains(t, "."), TDotted{},
      Bool.pick(TokKind, String.eq(t, "_"), TWild{},
        Bool.pick(TokKind, upper_first(String.to_list(t)), TUpper{}, TName{}))))

# a whole operator's kind
def refine_op(+t: String) -> TokKind:
  Bool.pick(TokKind, String.eq(t, ":"), TColon{},
    Bool.pick(TokKind, String.eq(t, "="), TEq{},
      Bool.pick(TokKind, String.eq(t, "<-"), TBind{},
        Bool.pick(TokKind, String.eq(t, "->"), TArrow{},
          Bool.pick(TokKind, String.eq(t, "=>"), TLam{},
            Bool.pick(TokKind, Bool.or(String.eq(t, "@"), Bool.or(String.eq(t, "@+"), String.eq(t, "@-"))), TAll{},
              Bool.pick(TokKind, String.eq(t, "&"), TAmp{}, TOp{})))))))

# a name's or an operator's kind, once its text is whole
def refine(kind: TokKind, t: String) -> TokKind:
  match kind:
    case TName{}:
      refine_name(t)
    case TOp{}:
      refine_op(t)
    case other:
      other

# a whole token
def cut(kind: TokKind, sl: U32, sc: U32, +t: String) -> Tok:
  Tok{refine(kind, t), t, sl, sc}

# the token so far joins the others, when it has a char
def flush(kind: TokKind, sl: U32, sc: U32, buf: List<&2, Char>, toks: List<&2, Tok>) -> List<&2, Tok>:
  match buf:
    case Nil{}:
      toks
    case Con{c, rest}:
      cut(kind, sl, sc, word(c <> rest)) <> toks

# is the char a line break, '\n'? The one char whose class is CNewline
def is_newline(c: Char) -> Bool:
  U32.is_eq(Char.to_u32(c), 10)

# the line after a char, and the column: a line break starts the next line
def step.line(nl: Bool, +line: U32) -> U32:
  Bool.pick(U32, nl, (line + 1 : U32), line)

def step.col(nl: Bool, col: U32) -> U32:
  Bool.pick(U32, nl, 0, (col + 1 : U32))

# the state after a char of this class, told whether it continues the current
# token. The token is flushed (its text reversed, its kind refined) once,
# where it ends, not on every char of it
def step.go(on: Bool, +cls: Class, +c: Char, st: St) -> St:
  match on:
    case True{}:
      St{mode, kind, line, col, sl, sc, buf, toks} = st
      St{after(mode, cls), kind, step.line(is_newline(c), line), step.col(is_newline(c), col), sl, sc, c <> buf, toks}
    case False{}:
      St{_mode, kind, +line, +col, sl, sc, buf, toks} = st
      St{begin.mode(cls), begin.kind(cls), step.line(is_newline(c), line), step.col(is_newline(c), col), line, col, [c],
        flush(kind, sl, sc, buf, toks)}

# one char: it continues the current token, or starts a new one
def step(+c: Char, st: St) -> St:
  St{+mode, kind, line, col, sl, sc, buf, toks} = st
  +cls = classify(c)
  step.go(continues(mode, cls), cls, c, St{mode, kind, line, col, sl, sc, buf, toks})

# every char, in order
def run(text: String, st: St) -> St:
  match text:
    case SNil{}:
      st
    case SCon{c, t}:
      run(t, step(c, st))

# the tokens once the chars are over, the last one flushed
def finish(st: St) -> List<&2, Tok>:
  St{mode, kind, line, col, sl, sc, buf, toks} = st
  List.reverse(&2, Tok, flush(kind, sl, sc, buf, toks))

# a source as tokens
def tokens(source: String) -> List<&2, Tok>:
  finish(run(source, St{Fresh{}, TSpace{}, 0, 0, 0, 0, [], []}))

# the tokens' texts, back to back: the source
def text.go(toks: List<&2, Tok>, acc: List<&2, String>) -> List<&2, String>:
  match toks:
    case Nil{}:
      acc
    case Con{Tok{k, t, l, c}, rest}:
      text.go(rest, t <> acc)

# the tokens' texts, back to back: the source
def text(toks: List<&2, Tok>) -> String:
  String.concat(List.reverse(&2, String, text.go(toks, [])))

# an opening bracket?
def is_open(k: TokKind) -> Bool:
  match k:
    case TOpen{}:
      True{}
    case other:
      False{}

# a comma?
def is_comma(k: TokKind) -> Bool:
  match k:
    case TComma{}:
      True{}
    case other:
      False{}

# any identifier: a name, a keyword, a dotted or a capitalized one, `_`
def is_name(k: TokKind) -> Bool:
  match k:
    case TName{}:
      True{}
    case TUpper{}:
      True{}
    case TDotted{}:
      True{}
    case TWild{}:
      True{}
    case TKey{}:
      True{}
    case other:
      False{}

# a newline?
def is_nl(k: TokKind) -> Bool:
  match k:
    case TNewline{}:
      True{}
    case other:
      False{}

# not space, a newline or a comment
def significant(k: TokKind) -> Bool:
  match k:
    case TSpace{}:
      False{}
    case TNewline{}:
      False{}
    case TComment{}:
      False{}
    case other:
      True{}

# a string literal?
def is_str(k: TokKind) -> Bool:
  match k:
    case TStr{}:
      True{}
    case other:
      False{}
