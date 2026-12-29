# grading reads the same configs in the World cut down to them (W.configs) as
# in the whole one, so a run that lets the sources' texts go grades the same
import Base
import ../../src/finding.bend as F
import ../../src/config.bend as Config
import ../../src/src.bend as Src
import ../../src/role.bend as Role
import ../../src/noqa.bend as Noqa
import ../../src/rules.bend as Rules
import ../../src/rules/digest.bend as Digest
import ../../src/lazy/lazy.bend as Lazy
import ../../src/lint/world.bend as W
import ../../src/lint/plan.bend as Plan
import ./RoleProofPicked.bend as M1

# a name put before `bolt.bend` may be a config's, whatever was before it
law cw.named.go:
  for s: String
  for hit: Bool
  {W.is_conf.go(s ++ "bolt.bend", hit) == True{} : Bool}

def cw.named.go(s, hit):
  match s hit:
    case SNil{} True{}:
      {==}
    case SNil{} False{}:
      {==}
    case SCon{_c, _t} True{}:
      {==}
    case SCon{+c, +t} False{}:
      cw.named.go(t, String.eq(SCon{c, t ++ "bolt.bend"}, "bolt.bend"))

# a name put before `bolt.bend` may be a config's
law cw.named:
  for s: String
  {W.is_conf(s ++ "bolt.bend") == True{} : Bool}

def cw.named(s):
  cw.named.go(s, False{})

# a reply that is let go is no answer to a config's question: its path is
# not a config's, so it is another path
law cw.other:
  for same: Bool
  for +q: String
  for +p: String
  for a: W.Answer
  for rest: Maybe<&2, W.Answer>
  for es: {String.eq(q, p) == same : Bool}
  for eq: {W.is_conf(q) == False{} : Bool}
  for ep: {W.is_conf(p) == True{} : Bool}
  {rest == Lazy.stop(Maybe<&2, W.Answer>, same, Some{a}, _u => rest) : Maybe<&2, W.Answer>}

def cw.other(same, q, p, a, rest, es, eq, ep):
  match same:
    case False{}:
      {==}
    case True{}:
      +e = M1.unsafe.seq(q, p, es)
      Empty.absurd({rest == Some{a} : Maybe<&2, W.Answer>}, M1.unsafe.false_true(Equal.trans(Bool, False{},
        W.is_conf(q), True{}, Equal.sym(Bool, W.is_conf(q), False{}, eq),
        Equal.trans(Bool, W.is_conf(q), W.is_conf(p), True{}, Equal.cong(String, Bool, W.is_conf, q, p, e), ep))))

# a config's question, one reply on: kept or let go, it answers as it did
law cw.step:
  for keep: Bool
  for +q: String
  for +p: String
  for +a: W.Answer
  for +got: List<&2, W.Reply>
  for +rs: List<&2, W.Reply>
  for eq: {W.is_conf(q) == keep : Bool}
  for ep: {W.is_conf(p) == True{} : Bool}
  for ih: {W.answer.in(got, W.Contents{p}) == W.answer.in(rs, W.Contents{p}) : Maybe<&2, W.Answer>}
  {W.answer.in(W.configs.put(keep, W.Reply{W.Contents{q}, a}, got), W.Contents{p})
    == W.answer.in(W.Reply{W.Contents{q}, a} <> rs, W.Contents{p}) : Maybe<&2, W.Answer>}

def cw.step(keep, q, p, a, got, rs, eq, ep, ih):
  match keep:
    case True{}:
      %ih : {Lazy.stop(Maybe<&2, W.Answer>, String.eq(q, p), Some{a}, _u => W.answer.in(got, W.Contents{p}))
        == Lazy.stop(Maybe<&2, W.Answer>, String.eq(q, p), Some{a}, _u => _) : Maybe<&2, W.Answer>}
      {==}
    case False{}:
      %ih : {W.answer.in(got, W.Contents{p}) == Lazy.stop(Maybe<&2, W.Answer>, String.eq(q, p), Some{a}, _u => _)
        : Maybe<&2, W.Answer>}
      cw.other(String.eq(q, p), q, p, a, W.answer.in(got, W.Contents{p}), {==}, eq, ep)

# a config's question is answered alike by the replies kept and by them all
law cw.in:
  for rs: List<&2, W.Reply>
  for +p: String
  for +ep: {W.is_conf(p) == True{} : Bool}
  {W.answer.in(W.configs.go(rs), W.Contents{p}) == W.answer.in(rs, W.Contents{p}) : Maybe<&2, W.Answer>}

def cw.in(rs, p, ep):
  match rs:
    case Nil{}:
      {==}
    case Con{W.Reply{W.Entries{_d}, _a}, rest}:
      cw.in(rest, p, ep)
    case Con{W.Reply{W.Contents{+q}, +a}, +rest}:
      cw.step(W.is_conf(q), q, p, a, W.configs.go(rest), rest, {==}, ep, cw.in(rest, p, ep))

# so a config's text is the same in both Worlds
law cw.text:
  for w: W.World
  for +p: String
  for ep: {W.is_conf(p) == True{} : Bool}
  {W.text(W.configs(w), p) == W.text(w, p) : Maybe<&2, String>}

def cw.text(w, p, ep):
  match w:
    case W.World{_ps, _cwd, +rs}:
      Equal.cong(Maybe<&2, W.Answer>, Maybe<&2, String>, W.text.got, W.answer.in(W.configs.go(rs), W.Contents{p}),
        W.answer.in(rs, W.Contents{p}), cw.in(rs, p, ep))

# and so are those of a directory's candidates
law cw.texts:
  for ds: List<&2, String>
  for +w: W.World
  {Plan.texts.at(Config.chain(ds), W.configs(w)) == Plan.texts.at(Config.chain(ds), w)
    : List<&2, Maybe<&2, String>>}

def cw.texts(ds, w):
  match ds:
    case Nil{}:
      Equal.cong(Maybe<&2, String>, List<&2, Maybe<&2, String>>, z => [z], W.text(W.configs(w), "/bolt.bend"),
        W.text(w, "/bolt.bend"), cw.text(w, "/bolt.bend", {==}))
    case Con{+d, +rest}:
      +p = Config.root(d <> rest, "") ++ "bolt.bend"
      +more = Plan.texts.at(Config.chain(rest), W.configs(w))
      %cw.texts(rest, w) : {W.text(W.configs(w), p) <> more == W.text(w, p) <> _ : List<&2, Maybe<&2, String>>}
      %cw.text(w, p, cw.named(Config.root(d <> rest, ""))) : {W.text(W.configs(w), p) <> more == _ <> more
        : List<&2, Maybe<&2, String>>}
      {==}

# and its config
law cw.near:
  for +w: W.World
  for +dir: String
  {Plan.conf.near(W.configs(w), dir) == Plan.conf.near(w, dir) : Config.Config}

def cw.near(w, dir):
  match w:
    case W.World{+ps, +cwd, +rs}:
      +ds = Config.home(cwd, dir)
      +it = {W.World{ps, cwd, rs} : W.World}
      Equal.cong(List<&2, Maybe<&2, String>>, Config.Config, Config.nearest,
        Plan.texts.at(Config.chain(ds), W.configs(it)), Plan.texts.at(Config.chain(ds), it), cw.texts(ds, it))

# found in the table or not
law cw.find:
  for cs: List<&2, Plan.Conf>
  for +w: W.World
  for +dir: String
  {Plan.conf.find(cs, W.configs(w), dir) == Plan.conf.find(cs, w, dir) : Config.Config}

def cw.find(cs, w, dir):
  match cs:
    case Nil{}:
      cw.near(w, dir)
    case Con{Plan.Conf{+d, +cfg}, +rest}:
      Equal.cong(Config.Config, Config.Config, z => Lazy.stop(Config.Config, String.eq(d, dir), cfg, _u => z),
        Plan.conf.find(rest, W.configs(w), dir), Plan.conf.find(rest, w, dir), cw.find(rest, w, dir))

# so findings are graded alike
law cw.grade:
  for +cs: List<&2, Plan.Conf>
  for +w: W.World
  for fs: List<&2, F.Finding>
  {Plan.grade(cs, W.configs(w), fs) == Plan.grade(cs, w, fs) : List<&2, F.Graded>}

def cw.grade(cs, w, fs):
  match fs:
    case Nil{}:
      {==}
    case Con{F.Finding{+path, +line, +col, +len, +rule, +msg}, +rest}:
      +f = {F.Finding{path, line, col, len, rule, msg} : F.Finding}
      +more = Plan.grade(cs, W.configs(w), rest)
      +got = Plan.config.at(cs, W.configs(w), path)
      %cw.grade(cs, w, rest) : {List.append(&2, F.Graded, Rules.graded(got, [f]), more)
        == List.append(&2, F.Graded, Rules.graded(Plan.config.at(cs, w, path), [f]), _) : List<&2, F.Graded>}
      %cw.find(cs, w, Config.dir_of(path)) : {List.append(&2, F.Graded, Rules.graded(got, [f]), more)
        == List.append(&2, F.Graded, Rules.graded(_, [f]), more) : List<&2, F.Graded>}
      {==}

# a source is read down to the same
law cw.kept:
  for +cs: List<&2, Plan.Conf>
  for +w: W.World
  for +rs: Plan.Roles
  for ss: List<&2, Src.Src>
  {Plan.keeps.srcs(cs, W.configs(w), rs, ss) == Plan.keeps.srcs(cs, w, rs, ss) : List<&2, Plan.Kept>}

def cw.kept(cs, w, rs, ss):
  match rs:
    case Plan.Roles{+run, +own}:
      match ss:
        case Nil{}:
          {==}
        case Con{Src.Src{+path, +text, +toks, +tree, +bound, +items}, +rest}:
          +s = {Src.Src{path, text, toks, tree, bound, items} : Src.Src}
          +more = Plan.keeps.srcs(cs, W.configs(w), Plan.Roles{run, own}, rest)
          +got = Plan.config.at(cs, W.configs(w), path)
          +one = Role.of(run, path)
          +dig = Digest.of.marked(own, s)
          %cw.kept(cs, w, Plan.Roles{run, own}, rest) : {Plan.Kept{Noqa.file(path, toks),
              Rules.on.role.live(got, one, s), dig} <> more
            == Plan.Kept{Noqa.file(path, toks), Rules.on.role.live(Plan.config.at(cs, w, path), one, s), dig} <> _
            : List<&2, Plan.Kept>}
          %cw.find(cs, w, Config.dir_of(path)) : {Plan.Kept{Noqa.file(path, toks),
              Rules.on.role.live(got, one, s), dig} <> more
            == Plan.Kept{Noqa.file(path, toks), Rules.on.role.live(_, one, s), dig} <> more : List<&2, Plan.Kept>}
          {==}

# and what a run kept is graded and silenced alike
law cw.of:
  for +w: W.World
  for +cs: List<&2, Plan.Conf>
  for o: Plan.Outside
  for r: Plan.Run
  {Plan.final.of(W.configs(w), cs, o, r) == Plan.final.of(w, cs, o, r) : List<&2, F.Graded>}

def cw.of(w, cs, o, r):
  match o r:
    case Plan.Outside{+whole, +un, +set, +pkgs} Plan.Run{+marks, +found, +digests}:
      +fs = List.concat(&2, F.Finding, [un, found, set, Rules.project.digests(digests, pkgs)])
      +got = Plan.grade(cs, W.configs(w), fs)
      %cw.grade(cs, w, fs) : {Plan.after(marks, whole, got, z => Plan.grade(cs, W.configs(w), z))
        == Plan.after(marks, whole, _, z => Plan.grade(cs, w, z)) : List<&2, F.Graded>}
      Equal.cong(List<&2, F.Graded>, List<&2, F.Graded>, z => List.append(&2, F.Graded, Noqa.keep(marks, got), z),
        Plan.grade(cs, W.configs(w), Plan.noqa(marks, whole, got)), Plan.grade(cs, w, Plan.noqa(marks, whole, got)),
        cw.grade(cs, w, Plan.noqa(marks, whole, got)))
