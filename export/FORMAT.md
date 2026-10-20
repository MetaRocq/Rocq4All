# The `rocq4all` dialect of the lean4export 3.1 NDJSON format

Status: normative. Dialect `rocq4all`, dialect version `1`, base format lean4export `3.1.0`.

This document specifies the files that the verified Rocq printer writes
(`ExportJsonEnv.print_env`, `ExportJsonTerm.print_term_file`) and that the
verified Rocq parser reads (`ExportJsonEnv.parse_env`, `ExportJsonTerm.parse_term_file`),
both in `export/theories`. The Rocq definitions are the reference. If this text
and the code disagree, the code is right and this text has a bug. The round-trip
theorems are listed in section 13.

The dialect extends lean4export's format 3.1.0 (lean4export's `format_ndjson.md`, read by
its `Export/Parse.lean`). It shares that format's lexical layer, its three tables of names,
levels and expressions, and the records that mean the same thing in Lean and Rocq. It adds
records under new tags for the parts of Rocq's Template syntax that Lean does not have.

"Writer" means any program that produces a file of this dialect. "Reader" means the Rocq
parser. MUST, MUST NOT and MAY are used in the RFC 2119 sense.

## 1. Lexical layer

- A file is NDJSON: one JSON value per line, each line ends with `\n` (0x0A). Every line
  is a JSON object.
- Strings are byte strings. A string stands for its sequence of bytes, and the format does
  not require UTF-8. Writers escape exactly like Lean's `Json.compress`:
  - `"` becomes `\"`, `\` becomes `\\`, LF becomes `\n` and CR becomes `\r`;
  - every other byte below 0x20 becomes `\u00xx`, with lowercase hex;
  - 0x7F and every byte from 0x80 up are written raw.

  So a UTF-8 identifier such as `λ` appears as its raw bytes, and a byte that is not valid
  UTF-8 appears raw too.
- Numbers are nonnegative decimal integers of any size (`N`). There are no signs,
  fractions or exponents.
- Writers emit compact JSON (no whitespace) and sort the keys of every object, at every
  depth, by byte order (Lean's `String` order).
- Readers are more lenient than writers:
  - they accept whitespace around tokens, keys in any order and leading zeros in numbers;
  - they accept every JSON escape, including `\uXXXX`, which is decoded to UTF-8 (a
    surrogate pair to one code point; a lone surrogate is an error);
  - they skip blank lines, accept blanks (space, TAB, CR, so CRLF files are fine) before a
    line's newline, and accept a missing final newline;
  - they read a line as one JSON value followed by a newline, and JSON whitespace includes
    newlines, so whitespace before the value and a value spread over several lines are
    accepted too. This includes blank lines before the meta line.

  A byte order mark (BOM) is not whitespace, so a file that starts with one is refused.

  Writers MUST NOT emit blank lines: lean4export's reader fails on a blank line, because it
  tries to parse it as a JSON object.

## 2. Files

There are two kinds of file:

- **Term file** (`print_term_file`, `parse_term_file`): term lines only (section 4). It
  has no meta line. Its root is the expression of the **last `ie` line**.
- **Environment file** (`print_env`, `parse_env`): in this order,
  1. exactly one meta line (section 3), the first line of the file. Writers MUST NOT put
     anything before it: no blank line and no BOM;
  2. term lines, then the `univs` header line (section 10);
  3. term lines, then the `retro` header line;
  4. zero or more times: term lines, then one declaration line, `rconst` or `rinductive`
     (section 11).

  The header order is fixed: `univs`, then `retro`, **exactly once each**. The first line
  that is not a term line MUST be `univs`, the second MUST be `retro`, and every later one
  MUST be a declaration. Both header lines are
  required, even for an environment without declarations. A second meta line, `univs` or
  `retro` is an error.

  **Term lines are allowed anywhere** after the meta line: before, between and after the
  header lines and declarations. Trailing term lines that nothing refers to are allowed.
  The header needs term lines before it, because `univs` refers to levels and `retro`
  refers to names.

  Declarations are written oldest first. Every name, level and expression a line refers to
  appears before that line, in post-order. Names and levels are memoized across the whole
  file (sections 6, 7), so the `in`/`il` lines a declaration uses may have been written
  for an earlier declaration or for the header. Expressions are not shared between
  declarations by the writer. The parser conses declarations as it reads them,
  so the parsed `global_declarations` are newest first, as in `Ast.Env`.

A prefix of a file cut at a line boundary is often a valid file. Cut after the `retro` line
or after any declaration, it is an environment with fewer declarations. Cut after any `ie`
line, it is a term file with a different root. Only a cut in the middle of a line is
guaranteed to be refused.

## 3. The meta line

The writer prints exactly this line:

```
{"meta":{"exporter":{"name":"rocq4all-export","version":"1.0.0"},"format":{"dialect":{"name":"rocq4all","version":"1"},"version":"3.1.0"},"rocq":{"version":"9.4"}}}
```

- The meta line is an object with the single key `meta`, whose value is an object
  (`ExportMeta.jdec_meta`). Members are looked up with `assoc`: if a key is repeated, its
  first occurrence wins.
- **Dialect detection**: a file belongs to the `rocq4all` dialect if and only if
  `meta.format.dialect` is present. lean4export never writes that key, and the Lean
  parser (`LeanFormat.parse_lean`) refuses a meta line that has it.
  `ImportUnified.detect_dialect` reads the first line alone and decides by this key;
  `ImportUnified.import_env` then runs the parser of the detected dialect (a Lean export is
  also translated, `LeanTranslate.import_lean`). No file parses in both dialects
  (`ImportUnified.dialects_disjoint`). `pipeline/checker.exe` detects by default; `--rocq`
  or `--lean` declines a file detected as the other dialect.
- The Rocq reader requires `meta.format` to be an object and `meta.format.dialect` to be an
  object whose `name` is the string `"rocq4all"` and whose `version` is the string `"1"`.
  Otherwise the file is a parse error: no dialect (a Lean file), another name or version,
  or a dialect that is not an object. The dialect object is **lenient** like every inner
  object: other keys inside it are ignored and key order does not matter.
- **No other meta member is read.** `exporter`, `format.version`, `rocq` and any unknown
  member are informative and ignored (`ExportJsonEnv.rocq_meta_wf`). The writer emits
  `format.version = "3.1.0"`, `exporter = rocq4all-export 1.0.0` and `rocq.version = "9.4"`.
  Other writers MUST write `format.version = "3.1.0"`.

## 4. Tables, ids and line shapes

Term lines fill three tables:

| key  | table       | ids        | id 0 means                          |
|------|-------------|------------|-------------------------------------|
| `in` | names       | from 1     | the anonymous name (implicit, never a line) |
| `il` | levels      | from 1     | the level zero (implicit, never a line)     |
| `ie` | expressions | from 0     | an ordinary expression line                 |

Id rules (readers):

- The ids of each table MUST be **strictly increasing** in file order: names and levels
  start at 1, expressions at 0. Ids MAY be sparse. A duplicate, decreasing or 0
  `in`/`il` id is an error.
- A record MAY refer only to ids already defined in the right table, or to 0 for names and
  levels. Forward references are errors. Expression lines MAY share sub-expressions (a
  DAG), but the verified printer never shares expressions.
- Every line is resolved when it is read, even if nothing refers to it. A line that does
  not resolve is an error, for example an `il` line `imax`, a level `param` whose name is not
  a single component, or a `const` whose name is not a kername.

Writers emit dense ids (0, 1, 2, ... for expressions, 1, 2, ... for names and levels).

Line shapes are exact at the top level:

- A name, level or expression line is an object with **exactly two keys**: the id key
  (`in`, `il` or `ie`) and one tag, in either order.
- The meta line, header lines and declaration lines are objects with **exactly one key**.
- An extra top-level key, a missing one, two tags, or a **repeated key** is an error.
  `c_object_exact` rejects repeated keys. `c_tagged` accepts only one-key objects.
- Inner objects (the value under a tag, and the objects nested in it) are **lenient**:
  unknown keys are ignored, keys may come in any order, and for a repeated key the first
  occurrence wins. Absent optional keys take their default (section 9).

## 5. Lean-reader rule (compatibility discipline)

lean4export's reader (`Export/Parse.lean`, `parseItem`) skips the meta line. On every other
line it matches the **exact top-level key set**, one of:

- `{in, str|num}`, `{il, succ|max|imax|param}`;
- `{ie, bvar|sort|const|app|lam|forallE|letE|proj|natVal|strVal|mdata}`;
- `{axiom|def|thm|opaque|quot|inductive}`.

It fails on any other key set, and it ignores unknown keys **inside** a tag's object.

Therefore this dialect adds Rocq-only information in exactly two ways:

1. **Extra inner keys** inside a shared tag's object, which a Lean reader ignores
   (`relevance` in binders, `ind` and `npars` in `proj`).
2. **New top-level tags** (`prop`, `ind`, `construct`, `cast`, `case`, `fix`, `cofix`,
   `unsupported`, `univs`, `retro`, `rconst`, `rinductive`), on which a Lean reader fails
   cleanly.

It **never** adds an extra top-level key to a shared record. When a Lean reader reads a Rocq
file, it skips the meta line and reads the shared records with their Lean meaning. It fails
at the first Rocq-only tag, at the latest at the `univs` line. Future versions MUST follow the
same rule. `pipeline/run_tests.sh` tests it against lean4export's own reader when Lean and
lean4export are available (`pipeline/lean_reader.lean`).

## 6. Names

Records (shared with Lean):

```
{"in":i,"str":{"pre":p,"str":s}}        name p, then the string component s
{"in":i,"num":{"i":n,"pre":p}}          name p, then the number component n
```

A Lean name is a list of components, root first, built from the anonymous name 0.

**Kernames: the Num-marker encoding.** A Rocq kername `(mp, id)` is a Lean name with
exactly one `num` component, which marks the end of the base module path:

- `MPfile dp`: the `str` components of `dp`, **root first**, then `num 0`. `dp` is stored
  innermost first, so this is `rev dp`.
- `MPbound dp id k`: `dp` root first, then `str id`, then `num (k+1)`.
- `MPdot mp l`: the name of `mp`, then `str l`.
- The kername `(mp, id)`: the name of `mp`, then `str id`.

So `(MPfile ["Datatypes";"Init";"Corelib"], "nat")` is `Corelib.Init.Datatypes.0.nat`:

```
{"in":1,"str":{"pre":0,"str":"Corelib"}}
{"in":2,"str":{"pre":1,"str":"Init"}}
{"in":3,"str":{"pre":2,"str":"Datatypes"}}
{"in":4,"num":{"i":0,"pre":3}}
{"in":5,"str":{"pre":4,"str":"nat"}}
```

`(MPdot (MPbound ["M"] "X" 3) "N", "c")` is `M.X.4.N.c`.

A reader decodes a kername from a name with exactly one `num` component, at least one
`str` after it (the last one is `id`, the others are `MPdot` labels), and, if the number is
not 0, at least one `str` before it (the last one is the functor parameter's `id`). Any
other name is not a kername. Components may be any byte string, including the empty string.

**Binder names**: `nNamed s` is the one-component name `[str s]`, and `nAnon` is the
anonymous name 0. **Universe level names**: `Level.level s` is `[str s]`, and
`Level.lvar n` is `[num n]`.

Writers memoize names: each distinct prefix is written once (one `in` line per distinct
prefix in the whole file), the first time it is needed.

## 7. Levels and universes

Records (shared with Lean):

```
{"il":i,"succ":l}
{"il":i,"max":[a,b]}
{"il":i,"param":n}       n: a name id, the one-component name of the level
{"il":i,"imax":[a,b]}    Lean only: never written; refused by the Rocq reader
```

- `Level.lzero` is the level 0. `Level.level s` and `Level.lvar n` are `param` of their
  names (section 6).
- A Rocq universe (a nonempty set of `(level, k)` expressions) is written as the
  right-nested `max` chain of `succ^k(level)`, in `LevelExprSet.elements` order. Readers
  flatten `max` chains and rebuild the set with `universe_of_list`, so the order and
  nesting of `max` do not matter to them.
- Universes are written **unshifted** in instances (`const.us`, `ind.us`, `construct.us`,
  `case.pred.us`) and in constraints. In those places the level 0 is Rocq's `Set`.
- Writers memoize levels: each distinct level record is written once.

## 8. Sorts: the shift

A `sort` record refers to a level that is **shifted by one `succ`**:

| Rocq sort        | written as                                                     |
|------------------|----------------------------------------------------------------|
| `SProp`          | `{"ie":i,"sort":0}` (Lean's `Prop`, the level 0)               |
| `Prop`           | `{"ie":i,"prop":null}` (Rocq-only tag)                         |
| `Type@{u}`       | `sort` of the max-chain of `succ^(k+1)(l)` for each `(l,k)` in `u` |

So `Set` = `Type@{Set}` is written `sort (succ 0)`, Lean's `Type 0`. `Type@{max(u+1,Set)}`
becomes `max(succ 0, succ (succ u))`:

```
{"il":1,"succ":0}
{"in":1,"str":{"pre":0,"str":"u"}}
{"il":2,"param":1}
{"il":3,"succ":2}
{"il":4,"succ":3}
{"il":5,"max":[1,4]}
{"ie":0,"sort":5}
```

Reader:

- `sort 0` is `SProp`.
- Otherwise the reader flattens the `max` chain (`imax` is refused). Every leaf MUST have
  at least one `succ`. The reader subtracts one and rebuilds the universe.

The shift is the dialect's own convention. It makes `SProp`, the impredicative
definitionally proof-irrelevant sort, Lean's `Prop`, and every `Type` a successor.

**It is not the Lean→Template translator's reading.** The translator
(`LeanTranslate.v`, which reads Lean files only) reads Lean `Prop` as `SProp` and Lean
`Type` (`Sort 1`) as `Type@{Set+1}`, the successor of `SProp` (`Sort.super`). The dialect
reads the same record, `sort (succ 0)`, as `Set`. The two readings never meet. A file is read
by exactly one of the two parsers, depending on `meta.format.dialect`: `rocq4all` files only
by the Rocq parser, Lean files only by the translator.

## 9. Expressions

### 9.1 Shared records (Lean meaning)

```
{"bvar":n,"ie":i}                                   tRel n
{"ie":i,"sort":l}                                   tSort (section 8)
{"const":{"name":n,"us":[l..]},"ie":i}              tConst kn u        (n: a kername)
{"app":{"arg":a,"fn":f},"ie":i}                     application, one argument
{"forallE":{"binderInfo":"default","body":b,"name":n,"relevance":"irrelevant","type":t},"ie":i}   tProd
{"ie":i,"lam":{"binderInfo":"default","body":b,"name":n,"type":t}}                                tLambda
{"ie":i,"letE":{"body":b,"name":n,"nondep":false,"type":t,"value":v}}                            tLetIn
{"ie":i,"proj":{"idx":k,"ind":j,"npars":p,"struct":c,"typeName":n}}                               tProj
```

- **Applications.** Rocq's `tApp f [a1; ..; an]` (with `f` not an application and
  `n >= 1`) is written as `n` nested binary `app` lines. A reader of `app` with function `F`
  and argument `a` builds `mkApp F a`, so the result always has a head that is not an
  application. Terms with `tApp (tApp ..) ..` or `tApp f []` are not exportable.
- **Binders.** `name` is a binder name id. `relevance` is an extra inner key, either
  `"relevant"` or `"irrelevant"`, and is optional: absent means `Relevant`, and writers
  omit it when the binder is relevant. `binderInfo` and `nondep` are required for Lean
  compatibility. The Rocq reader accepts any of the four values `"default"`, `"implicit"`,
  `"strictImplicit"`, `"instImplicit"` and any boolean `nondep`, and ignores them. Writers
  write `"default"` and `false`. In `letE`, `type` is the type and `value` the body
  definition, so `tLetIn na value type body`.
- **Projections.** `idx` is the field index (`proj_arg`) and `struct` the projected term.
  The extra inner keys are `ind`, the index of the inductive in its mutual block, and
  `npars`. **`typeName` names the mutual block** (its kername), not the projected
  inductive: Rocq's `{| proj_ind := {| inductive_mind := typeName; inductive_ind := ind |};
  proj_npars := npars; proj_arg := idx |}`.
- `natVal`, `strVal` and `mdata` are Lean-only. The Rocq reader refuses them.

### 9.2 Rocq-only records

```
{"ie":i,"prop":null}                                              tSort Prop
{"ie":i,"ind":{"idx":j,"name":n,"us":[l..]}}                      tInd {| inductive_mind := n; inductive_ind := j |} u
{"construct":{"cidx":c,"idx":j,"name":n,"us":[l..]},"ie":i}       tConstruct (n, j) c u
{"cast":{"expr":e,"kind":"cast"|"vmcast"|"nativecast","type":t},"ie":i}   tCast e kind t
{"case":{"branches":[BR..],"ind":{"idx":j,"name":n},"npar":p,
         "pred":{"invert":null|[e..],"names":[B..],"params":[e..],"return":r,"us":[l..]},
         "relevance":"relevant"|"irrelevant","scrut":c},"ie":i}  tCase
   BR = {"body":b,"names":[B..]}        a branch: its context names and body
   B  = {"name":n,"relevance":..}       a binder name id; relevance optional (absent = relevant)
{"fix":{"defs":[D..],"idx":k},"ie":i}                             tFix defs k
{"cofix":{"defs":[D..],"idx":k},"ie":i}                           tCoFix defs k
   D  = {"body":b,"name":n,"rarg":k,"relevance":..,"type":t}     relevance optional
{"ie":i,"unsupported":null}
```

- `case.relevance` is the case's `ci_relevance`. It is **required**, and writers always
  write it.
- `pred.invert` is `null` or the list of index terms (`pinvert`). `names` lists binders in
  the stored (innermost-first) order of Template.
- `unsupported` is written by the total printer for `tVar`, `tEvar`, `tInt`, `tFloat`,
  `tString` and `tArray`. **No reader accepts it.** The checked printer
  (`print_term_file_checked`, `print_env_checked`) refuses such terms instead.

Example: `fun (x : nat) => x` is

```
{"in":1,"str":{"pre":0,"str":"x"}}
... the names of Corelib.Init.Datatypes.0.nat, ids 2-6 ...
{"ie":0,"ind":{"idx":0,"name":6,"us":[]}}
{"bvar":0,"ie":1}
{"ie":2,"lam":{"binderInfo":"default","body":1,"name":1,"type":0}}
```

## 10. Header lines

```
{"univs":{"cstrs":[C..],"levels":[l..]}}
   C = {"l":a,"r":b,"type":"le"|"eq"}
{"retro":{"array":n|null,"float":n|null,"int":n|null,"string":n|null}}
```

- `univs` is the global context set:
  - `levels` are level ids. Each one MUST denote a single level without `succ`. The id 0 is
    `Set` (`lzero`).
  - The sides `a` and `b` of a constraint are level ids, read as unshifted universes
    (section 7). `u < v` is quoted by Rocq as `u+1 <= v` and appears as `le`.
  - Writers list levels and constraints in `elements` order. Readers rebuild the sets, so
    order and duplicates do not matter, and the round trip is up to set equality
    (`canon_env`, section 13).
- `retro` lists the kernames (name ids) of the primitive types `array`, `float`, `int`
  and `string` registered in the retroknowledge, or `null`.

## 11. Declaration lines

```
{"rconst":{"body":e|null,"name":n,"relevance":..,"type":e,"univs":U}}
{"rinductive":{"bodies":[IB..],"finite":"finite"|"cofinite"|"bifinite","name":n,"npars":p,
               "params":CTX,"univs":U,"variance":null|["irrelevant"|"covariant"|"invariant"..]}}
U   = "mono" | {"poly":{"cstrs":[C..],"names":[n..]}}
IB  = {"ctors":[CB..],"indices":CTX,"kelim":"sprop"|"prop"|"any","name":s,"projs":[PB..],
       "relevance":..,"sort":e,"type":e}
CB  = {"args":CTX,"arity":k,"indices":[e..],"name":s,"type":e}
PB  = {"name":s,"relevance":..,"type":e}
CTX = [{"body":e|null,"name":n,"relevance":..,"type":e}..]
```

- `name` of a declaration is a kername name id. The names of bodies, constructors and
  projections (`s`) are plain JSON strings.
- **Relevance is optional in declarations.** Every `relevance` in a declaration (`rconst`,
  `IB`, `PB`, `CTX` entries) defaults to `Relevant` when absent, and writers omit it when
  relevant. The same holds for binders in expressions. The only place where `relevance` is
  always present is `case.relevance` (section 9.2).
- **`IB.sort` is an expression id**, not a level id. Its record MUST be a `sort` or a
  `prop` record, the expression `tSort s` of the body's sort `ind_sort = s`. Any sort is
  allowed, including `SProp` (`sort 0`) and `Prop` (`prop`). An id whose expression is
  not a sort is an error.
- `U`: `"mono"` is `Monomorphic_ctx`. `poly` is `Polymorphic_ctx (names, cstrs)`, where
  `names` are binder name ids (universe names carry no relevance) and `cstrs` are as in
  `univs`.
- Contexts (`params`, `indices`, `args`) are in Template's stored order (innermost first).
  `body` is `null` for an assumption.
- `kelim` is `ind_kelim` (`IntoSProp`, `IntoProp`, `IntoAny`).

## 12. Writer canonical form

What `print_env`/`print_term_file` emit, and what a writer of this dialect SHOULD emit:

- Keys sorted and output compact (section 1). Dense ids. Declarations oldest first. Each
  record written right after the records it refers to (post-order).
- Names and levels memoized across the whole file. Expressions not shared.
- `"us":[]` for empty instances. `relevance` omitted when relevant, except in
  `case.relevance`. `binderInfo` is `"default"` and `nondep` is `false`.
- The meta line exactly as in section 3.

A complete small file, the environment of `nat` (`ExportTests.example_file`):

```
{"meta":{"exporter":{"name":"rocq4all-export","version":"1.0.0"},"format":{"dialect":{"name":"rocq4all","version":"1"},"version":"3.1.0"},"rocq":{"version":"9.4"}}}
{"univs":{"cstrs":[],"levels":[0]}}
{"in":1,"str":{"pre":0,"str":"Corelib"}}
{"in":2,"str":{"pre":1,"str":"Array"}}
{"in":3,"str":{"pre":2,"str":"PrimArray"}}
{"in":4,"num":{"i":0,"pre":3}}
{"in":5,"str":{"pre":4,"str":"array"}}
... float, int, string likewise (ids 6-19) ...
{"retro":{"array":5,"float":9,"int":15,"string":19}}
{"bvar":0,"ie":0}
{"bvar":0,"ie":1}
{"bvar":0,"ie":2}
{"bvar":1,"ie":3}
{"forallE":{"binderInfo":"default","body":3,"name":0,"type":2},"ie":4}
{"il":1,"succ":0}
{"ie":5,"sort":1}
{"ie":6,"sort":1}
{"in":20,"str":{"pre":1,"str":"Init"}}
{"in":21,"str":{"pre":20,"str":"Datatypes"}}
{"in":22,"num":{"i":0,"pre":21}}
{"in":23,"str":{"pre":22,"str":"nat"}}
{"rinductive":{"bodies":[{"ctors":[{"args":[],"arity":0,"indices":[],"name":"O","type":0},{"args":[{"body":null,"name":0,"type":1}],"arity":1,"indices":[],"name":"S","type":4}],"indices":[],"kelim":"any","name":"nat","projs":[],"sort":5,"type":6}],"finite":"finite","name":23,"npars":0,"params":[],"univs":"mono","variance":null}}
```

In the constructor types, `tRel 0` and `tRel 1` refer to the inductive itself, as in
Template. `nat : Set` is `sort (succ 0)`.

## 13. What is proved

In `export/theories`, closed under the global context (only the primitive types
`PrimInt63.int`, `PrimFloat.float`, `PrimString.string` appear in `Print Assumptions`):

- **JSON** (`ExportJson`): `parse_print_json`, `parse_print_line`, `parse_print_lines`.
- **Terms** (`ExportJsonTerm`):
  - `parse_print_term_file`: an exportable term is read back exactly;
  - `parse_term_file_exportable`;
  - `parse_print_term_file_checked`.
- **Environments** (`ExportJsonEnv`):
  - `parse_print_env_canon`: `parse_env (print_env Σ) = Some (canon_env Σ)` for exportable
    `Σ`; `canon_env` rebuilds the universe sets from their elements;
  - `parse_print_env` (up to `env_equiv`), `print_env_injective`, `env_equiv_dec_spec`,
    `parse_print_env_checked`, `parse_env_exportable`;
  - `parse_print_parse`: everything the parser accepts, printed again, reads back;
  - `parse_env_meta` and `parse_env_has_dialect`: an accepted file starts with a meta line
    that has `format.dialect`. Together with `LeanFormat.parse_lean_meta` and
    `LeanAst.meta_wf_no_dialect`, no file is accepted by both parsers.

Exportable means: no `tVar`, `tEvar` or primitive values, and applications with a head that
is not an application and at least one argument.

## 14. Versioning policy

- `meta.format.version` tracks the lean4export base format. It is `"3.1.0"` and changes only
  when this dialect is rebased on a new lean4export format version.
- `meta.format.dialect.version` (a string, currently `"1"`) **is bumped on any
  incompatible change**: a change that makes a file of the old version unreadable, or
  read with a different meaning, by a reader of the new version, or the other way round.
  Examples are renaming a tag or key, changing a default, changing the sort shift or the
  name encoding, or making an optional key required. Readers refuse any dialect version
  they do not know, so a version mismatch is always a parse error, never a silent
  misreading.
- Compatible additions keep the version: a new optional inner key with a default that keeps
  the old meaning. Old readers ignore it, as inner objects are lenient.
- Every extension follows the Lean-reader rule (section 5): new top-level tags or new inner
  keys, never an extra top-level key on a shared record.
- `meta.exporter` and `meta.rocq` are informative and not read.
