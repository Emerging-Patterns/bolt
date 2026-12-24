# proofs of laws/LevelOwn.bend
import Base
import ../src/lazy/lazy.bend as Lazy
import ../src/config.bend as Config
import ../laws/LevelOwn.bend as Laws

def Laws.level_own(_lims, sets, group, rule, l, h_free, h):
  f = Equal.sym(Bool, Config.fixed(rule), False{}, h_free)
  %f : {Lazy.stop(Config.Level, _, Config.Error{}, _u => Config.level.of(sets, group, rule)) == l : Config.Level}
  e = Equal.sym(Maybe<&2, Config.Level>, Config.set_level(sets, rule), Some{l}, h)
  %e : {Maybe.default(&2, Config.Level, _,
    Lazy.stop(Config.Level, Config.opt_in(rule), Config.Off{},
      _u => Maybe.default(&2, Config.Level, Config.set_level(sets, group), Config.default(group))))
    == l : Config.Level}
  {==}
