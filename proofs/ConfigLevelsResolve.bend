# proofs of laws/ConfigLevelsResolve.bend
import Base
import ../src/lazy/lazy.bend as Lazy
import ../src/config.bend as Config
import ../laws/ConfigLevelsResolve.bend as Laws
import ./lemmas/CarriedSearch.bend as CS

def Laws.set_level_none(_name):
  {==}

def Laws.set_level_first(sets, name, n, l, h):
  %Equal.sym(Maybe<&2, Config.Level>, Config.set_level(Config.LevelSet{n, l} <> sets, name),
    Bool.pick(Maybe<&2, Config.Level>, String.eq(n, name), Some{l}, Config.set_level(sets, name)),
    CS.cs.set_level(n, l, sets, name)) : {_ == Some{l} : Maybe<&2, Config.Level>}
  e = Equal.sym(Bool, String.eq(n, name), True{}, h)
  %e : {Bool.pick(Maybe<&2, Config.Level>, _, Some{l}, Config.set_level(sets, name)) == Some{l}
    : Maybe<&2, Config.Level>}
  {==}

def Laws.set_level_skip(sets, name, n, l, h):
  %Equal.sym(Maybe<&2, Config.Level>, Config.set_level(Config.LevelSet{n, l} <> sets, name),
    Bool.pick(Maybe<&2, Config.Level>, String.eq(n, name), Some{l}, Config.set_level(sets, name)),
    CS.cs.set_level(n, l, sets, name)) : {_ == Config.set_level(sets, name) : Maybe<&2, Config.Level>}
  e = Equal.sym(Bool, String.eq(n, name), False{}, h)
  %e : {Bool.pick(Maybe<&2, Config.Level>, _, Some{l}, Config.set_level(sets, name))
    == Config.set_level(sets, name) : Maybe<&2, Config.Level>}
  {==}

def Laws.level_group(_lims, sets, group, rule, l, h_free, h_rule, h_opt, h_group):
  f = Equal.sym(Bool, Config.fixed(rule), False{}, h_free)
  %f : {Lazy.stop(Config.Level, _, Config.Error{}, _u => Config.level.of(sets, group, rule)) == l
    : Config.Level}
  r = Equal.sym(Maybe<&2, Config.Level>, Config.set_level(sets, rule), None{}, h_rule)
  %r : {Maybe.default(&2, Config.Level, _,
    Lazy.stop(Config.Level, Config.opt_in(rule), Config.Off{},
      _u => Maybe.default(&2, Config.Level, Config.set_level(sets, group), Config.default(group))))
    == l : Config.Level}
  o = Equal.sym(Bool, Config.opt_in(rule), False{}, h_opt)
  %o : {Lazy.stop(Config.Level, _, Config.Off{},
      _u => Maybe.default(&2, Config.Level, Config.set_level(sets, group), Config.default(group)))
    == l : Config.Level}
  g = Equal.sym(Maybe<&2, Config.Level>, Config.set_level(sets, group), Some{l}, h_group)
  %g : {Maybe.default(&2, Config.Level, _, Config.default(group)) == l : Config.Level}
  {==}

def Laws.level_default(_lims, sets, group, rule, h_free, h_rule, h_opt, h_group):
  f = Equal.sym(Bool, Config.fixed(rule), False{}, h_free)
  %f : {Lazy.stop(Config.Level, _, Config.Error{}, _u => Config.level.of(sets, group, rule)) == Config.default(group)
    : Config.Level}
  r = Equal.sym(Maybe<&2, Config.Level>, Config.set_level(sets, rule), None{}, h_rule)
  %r : {Maybe.default(&2, Config.Level, _,
    Lazy.stop(Config.Level, Config.opt_in(rule), Config.Off{},
      _u => Maybe.default(&2, Config.Level, Config.set_level(sets, group), Config.default(group))))
    == Config.default(group) : Config.Level}
  o = Equal.sym(Bool, Config.opt_in(rule), False{}, h_opt)
  %o : {Lazy.stop(Config.Level, _, Config.Off{},
      _u => Maybe.default(&2, Config.Level, Config.set_level(sets, group), Config.default(group)))
    == Config.default(group) : Config.Level}
  g = Equal.sym(Maybe<&2, Config.Level>, Config.set_level(sets, group), None{}, h_group)
  %g : {Maybe.default(&2, Config.Level, _, Config.default(group)) == Config.default(group) : Config.Level}
  {==}
