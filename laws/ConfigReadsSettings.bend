# A bolt.bend sets a rule or a group to a level by a def whose body is one
# string, on the def's own line or under it: `def doc() -> String: "off"`, and a limit by one whose body is a
# number (laws/ConfigLimitsResolve.bend). Each such def is one setting, read
# in file order: its name, and its word, the string with its quotes dropped
# or the number as written. One whose body holds neither has an empty word,
# which is no level's, so it grades as error
# (laws/ConfigUnknownLevelIsError.bend) and is not passed over. A config is
# those settings, each at the level its word names, in the same order, so the
# first setting of a name is the one that grades
# (laws/ConfigLevelsResolve.bend reads them from the front).
import Base
import ../src/config.bend as Config
import ../src/syntax/lex.bend as Lex
import ../src/syntax/tree.bend as Tree
import ../src/syntax/bind.bend as Bind

# LAW: a token that opens and closes with a quote is read without them
law unquote_strips_quotes:
  for +t: String
  for e: {Bool.and(String.starts_with(t, "\""), String.ends_with(t, "\"")) == True{} : Bool}
  {Config.unquote(t) == String.take(String.drop(t, 1n), (String.length(t) - 2n : Nat)) : String}

# LAW: any other token is read as it is
law unquote_keeps_bare:
  for +t: String
  for e: {Bool.and(String.starts_with(t, "\""), String.ends_with(t, "\"")) == False{} : Bool}
  {Config.unquote(t) == t : String}

# LAW: each setting gives its name the level its word names, in file order
law levels_in_order:
  for n: String
  for w: String
  for line: U32
  for rest: List<&2, Config.Setting>
  {Config.levels(Config.Setting{n, w, line} <> rest) == Config.LevelSet{n, Config.of_word(w)} <> Config.levels(rest)
    : List<&2, Config.LevelSet>}

# LAW: a bolt.bend's text is read as the levels of its settings, and its
# limits
law parse_reads_settings:
  for +text: String
  {Config.parse(text) == Config.Config{Config.levels(Config.settings(text)), Config.limits(text)} : Config.Config}

# LAW: a def's setting comes before the settings of the defs after it: the
# settings are in file order
law settings_in_file_order:
  for +kids: Tree.Node
  for body: Tree.Node
  for rest: Tree.Node
  {Config.settings.go(Tree.NCons{Tree.Stmt{Tree.SDef{}, kids, body}, rest})
    == List.append(&2, Config.Setting,
      Config.setting(Bind.declared(kids), Config.first_word(Config.value(kids, body)), Tree.line(kids)),
      Config.settings.go(rest)) : List<&2, Config.Setting>}

# LAW: a def's body is what its line holds after the header's `:`, then the
# lines under it
law value_reads_both:
  for kids: Tree.Node
  for body: Tree.Node
  {Config.value(kids, body)
    == List.append(&2, Lex.Tok, Tree.leaves(Config.past_colon(kids)), Tree.leaves(body)) : List<&2, Lex.Tok>}

# LAW: what follows the `:` is all there is after it
law past_colon_takes_rest:
  for t: String
  for l: U32
  for c: U32
  for rest: Tree.Node
  {Config.past_colon(Tree.NCons{Tree.Leaf{Lex.Tok{Lex.TColon{}, t, l, c}}, rest}) == rest : Tree.Node}

# LAW: a bracket before it is passed over whole, a `:` inside it too
law past_colon_skips_brackets:
  for o: Lex.Tok
  for kids: Tree.Node
  for e: Maybe<&2, Lex.Tok>
  for rest: Tree.Node
  {Config.past_colon(Tree.NCons{Tree.Group{o, kids, e}, rest}) == Config.past_colon(rest) : Tree.Node}

# LAW: a named def that returns no string and no number is a setting all the
# same, its word empty
law setting_without_word:
  for n: String
  for +line: U32
  {Config.setting(Some{n}, None{}, line) == [Config.Setting{n, "", line}] : List<&2, Config.Setting>}
