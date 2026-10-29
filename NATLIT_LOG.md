# NatLit implementation log

## WP1 — carrier and extraction

Done:
- `common/theories/NatLit.v` (220 lines, registered in `common/_RocqProject.in`):
  `natlit := NatLit (n : N)`, `to_N`/`of_N` with round-trip and injectivity
  lemmas, the operations through `N` (`succ add sub mul div modulo gcd land
  lor lxor shiftl shiftr pow eqb leb`, each with its `to_N_*` lemma),
  `pred_view` with its spec, `bits := N.size`, the caps (`nat_max_bits = 2^30`,
  `nat_max_count = 2^32`, `fits`), `nat_op` (14 binary operations, NoConfusion,
  EqDec, `ReflectEq`), `nat_result`, `nat_op_eval`, `succ_checked`,
  `nat_op_checked`, and `nat_op_checked_spec`, `succ_checked_spec`,
  `shiftr_large`. No axioms or admits.
- `pipeline/Driver.v`: `Extract Inductive NatLit.natlit => "Z.t"` plus 19
  `Extract Constant` directives (Zarith directly for succ/add/mul/gcd/land/
  lor/lxor/eqb/leb, `pipeline/natlit_glue.ml` (69 lines) for to_N/of_N
  (linear, no stack growth), sub (truncated), div/modulo (by 0 gives 0 / x),
  shiftl, shiftr (0 when the count is at least the number of bits), pow,
  pred_view, bits).
- `pipeline/Inputs.v` extracts the NatLit functions as well; `pipeline/Makefile`:
  `PKGS` gains `zarith`, `SHELL_ML` gains `natlit_glue.ml`, new targets
  `extracted_ref/natlit_ref.ml` and `natlit_tests.exe`, the latter run by
  `make test`.
- Differential test: `pipeline/NatLitRef.v` (16 lines, does not load
  Driver) extracts the same functions plainly into `extracted_ref/`;
  `pipeline/natlit_tests.ml` (196 lines) compares all 19 realized functions
  plus `fits`, `succ_checked`, `nat_op_checked` (all 14 ops) with the
  reference on 0, 1, 2, 2^32-1, 2^32, 2^63-1, 2^63, 2^64, 2^100 and 120 seeded
  random values (all pairs), plus shift/pow counts up to 257; against the
  mathematical value for div/mod by 0, truncated sub, gcd 0 0, shifts by
  2^32..2^100, pow of 0/1 to huge exponents, and the caps at their exact
  boundaries (2^30-bit numbers). 447734 checks, 0 failures, ~20 s.
  Mutation check: breaking `modulo x 0`, `shiftr` large counts, or `bits`
  in the glue gives 1008 / 1443 / 134 failures.

Deviations:
- The plan speaks of both "15 ops incl. succ" and a "14-element
  enumeration". `nat_op` has the 14 binary operations; `succ` is the
  constructor and has its own cap, `succ_checked`.
- `pipeline/NatLitRef.v` registered in `tools/check-build-coverage.py`
  (the coverage check rejects unregistered .v files).
- Extracted names: positives are `Rocq_xI/Rocq_xO/Rocq_xH`, N is `rocq_N`;
  `land/lor/lxor` extract as `rocq_land/rocq_lor/rocq_lxor`.
- The plain extraction makes `natlit` a type alias of `n` (singleton
  inductive), so the reference really computes with `N`.

Build: `make -k -j24 all` exit 0; `make -k -C pipeline test` exit 0
(runtime tests, natlit_tests, run_tests.sh failures: 0, streaming
differential PASS); checker.exe links libgmp (zarith).

## WP2 — environment (retro_nat/retro_bool, cst_nat_op, wellformedness)

Done:
- `Retroknowledge.t` gains `retro_nat`, `retro_bool`. `empty`, `extends`,
  `extendsb`, `extendsT`, `extends_spec`, `extends_refl/trans`, `reflect_t`,
  `merge`, `compatible`, `extends_l_merge`, `extends_merge_idempotent`,
  `extends_r_merge` are extended. The merge lemmas now go through
  per-field helpers (`option_extends_l_merge`, `option_compatible`,
  `option_extends_r_merge`), because the old `repeat destruct` proofs blow up
  (minutes and 4 GB) with 9 fields.
- `constant_body` (common and template `Ast`) gains
  `cst_nat_op : option NatLit.nat_op`, threaded through `map_constant_body`,
  `nl_constant_body`, `eqb_constant_body`, PCUICToTemplate, the declaration
  check, the erasures (`cst_erased`/`constant_equiv` also compare it), the
  Rocq quoter (`metarocq.ast.nat_op` registered), the lean-arena quoters,
  and all record literals.
- `RetroknowledgeWellformed` is a record of the old clause plus
  `natlit_wellformed`. That consists of the staging clause, the Nat shape
  (`natlit_nat_shape`: Type0, no params/indices, `zero : Nat`,
  `succ : Nat -> Nat`), the Bool shape (two nullary constructors, false
  then true), and op typing (`cst_nat_op = Some op` gives type
  `Nat->Nat->Nat`, or `Nat->Nat->Bool` for beq/ble, and requires retro_nat,
  plus retro_bool when needed). `retroknowledge_wellformed_env`, `_nil`,
  `_cons`, `_of_free`, `_arities_env` are extended.
  `prim_scalar_decl`/`prim_array_decl` are parametrized by the nat-op tag.
- JSON export (moved here from WP7, coordinator decision (B)): the retro line
  always prints `"bool"` and `"nat"` (null today). rconst gains an optional
  `"natOp"` with the 14 tags add sub mul pow gcd mod div beq ble land lor
  xor shiftLeft shiftRight (omitted when None, like `quot`). FORMAT.md, the
  codec proofs (`c_retro`, `c_rconst`, `prints_retro`, `prints_rconst`,
  `dinv_rconst`, `retroW`, `rconstW`) and all fixtures are updated. No
  hand-written reader in pipeline/ or tools/ parses retro keys.

Deviations (approved by the coordinator):
- Staging moved from WP3 into WP2 and extended to `retro_bool`. Live shape
  clauses would make env-check soundness (`_nil` for an arbitrary `retro`)
  false. So `natlit_wellformed` carries `retro_nat = None /\ retro_bool = None`,
  and the env check declines a raw environment that registers Nat or Bool
  (`natlit_staged` test at the base of `direct_global_declarations`).
  Completeness theorems get the staged fact from `hretro`
  (`natlit_staged_env`). `TemplateDirectDeclarationTests.environment_accepts_empty`
  now assumes `natlit_staged retro = true`, since it is false otherwise.
  Every such place is tagged `NATLIT-STAGING: removed in WP6`
  (`git grep NATLIT-STAGING`).
- The env check does not decline `cst_nat_op <> None`. While staged, the op
  clause is vacuous (it binds only under `retro_nat = Some _`), so no
  decline is needed. Env-check behaviour is otherwise unchanged.
- `TemplateToPCUIC.v` (plan's WP2 file list) does not exist at that path.
  No template->PCUIC constant translation needed changing.
- The Ast record change touched about 44 files, as in precedent 32955023f.

### Open for WP6
- Remove every `NATLIT-STAGING` item and implement the shape checks.
- Risk: `retroknowledge_wellformed_arities_env` (pcuic/theories/PCUICPrimitiveFree.v)
  re-declares each inductive with its constructors stripped (arities only).
  If `kn = retro_nat` or `retro_bool`, the Nat/Bool shape clauses fail for
  the arities env. Today this is discharged by the staging clause; WP6 must
  either keep constructors there or weaken that instance's use site.

Build: `systemd-run --user --scope -q -p MemoryMax=30G -p MemorySwapMax=0
make -k -j8 all` exit 0; `make -k -j8 -C pipeline && make -k -C pipeline test`
exit 0 (natlit_tests 447734 checks 0 failures; run_tests failures: 0;
streaming differential PASS). No new Admitted/admit/Axiom/TEMP.
Diff vs WP1: 44 files, +509 / -221.
