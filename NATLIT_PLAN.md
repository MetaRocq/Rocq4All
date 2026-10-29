# PLAN-natlit: Nat and String literals in Rocq4All, grounded in Lean's kernel

Status: plan only (read-only review, 2026-10-29). Target: a follow-up PR to PR #8 on top
of `roundtrip-strong-rebased` (worktree `Rocq4All-rsr-clean` at `e074d49a0`). Lean sources
at `5371d44`; CSLib export produced by Lean 4.34.0 (`293d5d0c`, per the export's meta line).
All file:line references below were re-checked at these commits. Scratch material (scan
scripts, outputs, verified notes) is under `natlit-plan/scratch/` (`notes-1..4.md`,
`scan-nonested.out`, `natops_bodies.out`, `first_strval.out`, `strval_escapes.out`).

## 0. Recommendation in five lines

1. Keep report 2's skeleton (dedicated `natlit` carrier, `tNat` leaf in both ASTs, only
   literal-to-constructor rules in the specification, ops in the computational layer) but
   fix its two structural mistakes: the op hook sits in `whnf_step`'s `tApp` case before the
   head is reduced, and `NatOpsAgree` is a per-environment hypothesis of the two final
   theorems, not an entry of `direct_kernel_assumptions` (there it would be false for some
   well-formed environments and make every theorem vacuous).
2. Every op result and every imported literal is capped (Lean's `g_nat_max_size`); an
   over-cap result makes the executable decline. The computational relation keeps delta as
   the mathematical fallback so that `DeepNormalizationIn` stays satisfiable; the
   executable never takes that path. Completeness therefore carries one resource hypothesis.
3. Literals are never folded or expanded by reduction. They are normal forms; constructor
   views (`Nat.zero`, `succ` chains over literals) are read by a value view in op operands,
   iota, fix guards and the normal-form comparison (Lean's `is_nat_lit_ext`, `is_def_eq_offset`).
4. Strings: the importer expands `strVal` into `String.ofList [Char.ofNat (lit c) ...]`,
   eagerly; no kernel change; round trip with an `xe_str` clause.
5. Ten work packages, about 8.1k lines (7k to 10k) without the optional discharge of
   `NatOpsAgree` for structural ops (WP10, about 0.8k more). No scoping hypothesis
   (`nat_literal_free`) anywhere: `PCUICSafeConversionView.v` is in the proof cone of the
   extracted checker, so it gets real literal cases.

## 1. The design

### 1.1 Carrier and extraction (`common/theories/NatLit.v`, `pipeline/Driver.v`, `pipeline/natlit_glue.ml`)

- `Inductive natlit : Set := NatLit (n : N)`; `to_N`, `of_N`; `NatLit_inj`.
- Operations, exactly Lean's accelerated set (type_checker.cpp:37-52, `reduce_nat` :672-703):
  `succ add sub mul pow gcd mod div beq ble land lor xor shiftLeft shiftRight`. Each is a
  one-line definition through `to_N` with its lemma `to_N (op a b) = N.op (to_N a) (to_N b)`
  by `reflexivity`. Not included: `log2` (report 2 lists it; Lean's kernel does not
  accelerate it) and `pred` (not accelerated by Lean either; `pred_view` is kept as the
  internal helper for the offset view and literal iota).
- Size measure `bits : natlit -> N` (`N.size`), constant `nat_max_bits := 2^30` (Lean's
  default 128 MB, :36), `fits n := bits n <=? nat_max_bits`.
- Guarded evaluation `nat_op_checked : nat_op -> natlit -> natlit -> option nat_result`
  (`nat_result := RNat natlit | RBool bool`), returning `None` when the guard fails:
  - `succ`: `bits a < max` (:675-683 `check_nat_size`);
  - `add`, `mul`: `bits a + bits b <= max` (sufficient; Lean checks the result, :614-628);
  - `pow`: `k < 2^32` (Lean's `get_count_arg` :308-313) and `(max 64 (bits a)) * k <= max`
    (Lean's `size_in_bytes(base) * k`, :630-645);
  - `shiftLeft`: `k < 2^32` and `bits a + k <= max` (:647-660);
  - `shiftRight`: if `k >= bits a` the result is `0` without calling the glue; else the
    shift (so `Z.to_int` only ever sees `k < 2^30`);
  - `sub gcd mod div land lor xor beq ble`: no guard (results never grow), as in Lean.
  All guards are evaluated in Rocq on `bits` *before* the extracted op runs. `Z.to_int`
  is applied only to arguments already bounded by `2^32` in Rocq.
- Extraction (next to Driver.v:75-82): `Extract Inductive natlit => "Z.t"` with the
  matcher glue, `Extract Constant` for `to_N of_N add sub mul div modulo gcd land lor lxor
  shiftl shiftr pow eqb leb succ pred_view bits` (19 directives), `PKGS` gains `zarith`
  (pipeline/Makefile:34). Glue: `of_n`, `to_n` (`N` <-> `Z.t`, about 15 lines). `N`,
  `positive`, `nat` are untouched; `parse_decimal` and all JSON code extract as today.
- The importer builds one literal per `natVal` DAG node (759 in CSLib) with `of_N`.

### 1.2 Syntax: `tNat (n : natlit)` as a leaf of both term types

`PCUICAst.v:270-307` and Template `Ast.v:295-316`, with `trans (tNat n) = tNat n`
(PCUICToTemplate.v:27-61, TemplateToPCUIC). Not a fifth `prim_tag`: `primitive_constant`
(Environment.v:1139-1145) and `primitive_invariants` (:1152-1161) describe *constants* of
type `Type0` with no body, while `Nat` is an inductive with two constructors and the
literal is convertible to constructor applications; prims are inert values everywhere
(`cumul_prims` :346-360, `nfPrim*`), literals are not. A leaf constructor keeps that
difference explicit. Cost: `tPrim` is matched in 34 pcuic files (about 167 arms), 20
safechecker files (about 63), 3 setmodel, 14 arms in UntypedSafeChecker (8,069 lines,
100 files, built by the top-level Makefile:156); Template `tInt` in 12 safechecker and 4
export files. Most arms are the inert-leaf one-liner.

### 1.3 Environment: two retro fields and one constant field

- `Retroknowledge.t` (Environment.v:80-93) gains `retro_nat : option kername` (the `Nat`
  inductive) and `retro_bool : option kername` (the `Bool` inductive, for `beq`/`ble`
  results, Lean's `g_bool_true`/`g_bool_false` :29). `empty`, `extends`, `extendsb`, `eqb`,
  `merge`, `compatible` (:95-188) get the two fields (precedent 32955023f, Environment.v +219).
- `constant_body` gains `cst_nat_op : option nat_op` (next to `cst_quot`, Environment.v:520;
  `nat_op` is the 14-element enumeration, `succ` is the constructor). This is the quotient
  precedent (`cst_quot` keyed rules, 994f55c6d/eff783433/3f0aa1cf5): the op step and its
  side conditions become a property of the head constant found by the same lookup delta
  performs, the env check's shape test is per declaration like `quot_schema` (:661-682), and
  no list-valued retro field needs `extends`/`merge` lemmas. Deviation from report 2
  (`retro_nat_ops : list (nat_op * kername)`), justified by the measured precedent.
- `RetroknowledgeWellformed` (PCUICPrimitiveFree.v:72) gains: `retro_nat = Some kn` implies
  `kn` is an inductive in `Type0`, no parameters, no indices, constructors exactly
  `zero : Nat` and `succ : Nat -> Nat` (indices 0 and 1); `retro_bool = Some kn` implies two
  nullary constructors `false`, `true` (indices 0 and 1, Prelude.lean:107-111); a constant
  with `cst_nat_op = Some op` has type `Nat -> Nat -> Nat` (or `-> Bool` for `beq`/`ble`,
  `Nat -> Nat` for `succ`, which the importer never registers since `Nat.succ` is a
  constructor) and requires `retro_nat` (and `retro_bool`) to be set. `PrimitiveFree`
  (:16-20, `retroknowledge = empty`) automatically excludes literal environments from the
  set model, exactly as it already excludes every Lean import with `Quot`.

### 1.4 Specification (`PCUICTyping.v`, `PCUICCumulativitySpec.v`)

- `type_Nat : retro_nat Σ = Some kn -> declared_inductive ... -> fits n = true ->
  typing Σ Γ (tNat n) (tInd kn [] [])` (next to `type_Prim` :247-253). The cap is in the
  typing rule, as Lean's `infer_lit` (:315-321) makes an over-cap *source* literal an error.
- `cumul_nat_succ : cumulSpec0 Σ Γ Conv (tNat (n+1)) (tConstruct Nat 1 [] [tNat n]) (tInd Nat)`
  and `cumul_nat_zero : cumulSpec0 Σ Γ Conv (tNat 0) (tConstruct Nat 0 [] []) (tInd Nat)`
  (next to `cumul_Prim` :1065-1073; two new cases in each of the three induction principles
  :1656/:1729/:1746). Nothing else: no op rule (see 1.8), no change to `cumul_fix` :1203,
  `cumul_iota_rel` :1110, `cumul_delta` :1230. A literal in a fix argument or case scrutinee
  is handled in the spec by `cumul_nat_succ` under congruence followed by the existing rule.
- `eq_term`/`compare_term`: `tNat n` vs `tNat m` by `NatLit.eqb`.
- Conservativity: literals are notation for chains, so the universally quantified
  assumptions (`Property1`, `DeepNormalizationIn`, `DeclarativeComparisonInjectivity`)
  remain as plausible as today. The `expand` theorem that makes this formal stays
  deferred (it would be a separate metatheory PR).

### 1.5 Computational relation (`PCUICNormalForms.v`, `PCUICDeepNormal.v`, `PCUICNormalSyntax.v`)

Normal forms: `nfNat (n : natlit)`; `normal_form_eqb` (:82-136) gets, with the retro's
`Nat`/`Bool` kernames as parameters:
`nfNat n, nfNat m => eqb n m`; `nfNat (n+1), nfConstruct Nat 1 [] [a] => eqb' (nfNat n) a`
and symmetric; `nfNat 0, nfConstruct Nat 0 [] [] => true` and symmetric. This is
`is_def_eq_offset` (:1043-1051) at the normal-form level and keeps the function structural.

Syntactic views (new, in `PCUICNormalSyntax.v` next to `quot_mk_spineb` :87):
- `nat_value_of Σ t : option natlit`: `tNat n`; `tConstruct Nat 0 [] []` (Lean's
  `is_nat_lit_ext` :607); `tConstruct Nat 1 [] [t']` with `nat_value_of t' = Some m`.
- `nat_op_spine Σ t : option (kername * nat_op * term * term)`: `t = mkApps (tConst kn []) [a; b]`
  with `cst_nat_op = Some op` and exactly two arguments (Lean requires `nargs == 2`, :684).
- `nat_arg_normal`: an operand is nat-normal when it is a nat value, or whne, or
  `tConstruct Nat 1 [] [t']` with `t'` nat-normal (Lean's `whnf` of the `succ` argument,
  :675-683 via :732).

Rules added to `normal_derivation` (:112):
- `dn_whnf_nat`: `tNat n` is whnf; normal form `nfNat n` (as `dn_whnf_prim` :312).
- `dn_nat_op_arg`: for an op spine, step the first operand that is not nat-normal (a
  weak-head step of the operand, or a step under a `succ` head, left to right). Mirrors
  `dn_fix_arg` :170-179 and `dn_quot_lift_arg` :196-204.
- `dn_nat_op`: both operands nat values `a`, `b`, `nat_op_checked op a b = Some r`: step to
  `tNat r` or to `tConstruct Bool k [] []`.
- `dn_nat_op_delta`: both operands nat-normal and not (both values with a fitting result):
  unfold the head constant in place (`mkApps (subst_instance body) [a; b]`). This is the
  mathematical fallback (Lean falls back to `unfold_definition`, :735-738); the executable
  never takes it for an over-cap value pair (1.6).
- `dn_step_app` (:223-226) gets the side condition `nat_op_spine Σ (tApp f a) = None`, so
  delta on a registered op can only happen through `dn_nat_op_delta` (determinism). The
  precedent is `quot_eliminator_headb Σ f = false` on `dn_whne_app` :245-248.
- `dn_iota_nat`: case on scrutinee `tNat n`: `n = 0` takes branch 0 with no fields,
  `n = m+1` takes branch 1 with field `tNat m` (Lean's `nat_lit_to_constructor`,
  inductive.cpp:1359-1366, fired from inductive.h:94-95). `dn_iota` :129 is unchanged.
- `dn_fix_lit`: `dn_fix` :163-169 with the recursive argument a nat value instead of
  `is_constructor` (Lean's recursor rule applies since `Nat.rec` is imported as a `tFix`
  over `tCase`, LeanTranslate.v:1142-1186). `is_constructor` (PCUICCases.v:389) itself is
  unchanged so the spec is untouched.
Over-cap: no rule fires except `dn_nat_op_delta`; the relation stays total and
deterministic (`normal_derivation_step_unique`, PCUICDeepNormalDeterminism.v:614, gets the
three-way case split value/normal/stepping, as the fix rules have).

Soundness (PCUICNormalSound.v): `dn_nat_op` needs `cumulSpec0 (op (tNat a) (tNat b)) result`,
supplied by the hypothesis `NatOpsAgree Σ` (1.8) threaded as `hQuot : QuotReductRetyping Σ`
was in 3f0aa1cf5; `dn_iota_nat` and `dn_fix_lit` are `cumul_nat_succ`/`cumul_nat_zero` plus
the existing rule; `dn_nat_op_delta` is `cumul_delta` under congruence.
Completeness (PCUICNormalComplete.v, PCUICNormalComparisonInduction.v): the eqb offset case
closes `cumul_nat_succ`/`cumul_nat_zero`; a spec derivation going through `cumul_delta` on a
registered op is matched by `dn_nat_op` only under `NatOpsAgree Σ` (the chain normal form
of the unfolded body is eqb-equal to `nfNat r` by the offset case).

### 1.6 Executable checker (`TemplateConversion*.v`, `TemplateStaged*.v`, `PCUICSafeConversionView.v`)

- `template_partial_shortcut` (TemplateConversionPartial.v:38-90): `tNat n, tNat m =>
  NatLit.eqb n m` next to :83-86. This is Lean's `quick_is_def_eq` Lit case (:821-822) and
  is what makes two copies of an expanded string compare in O(length).
- `whnf_step` (:351-378), `tApp` case (:366-370): *before* `call_whnf Γ f` (which would
  delta-unfold the op), test `nat_op_spine` on the syntactic spine. If it is an op spine:
  normalize each operand to nat-normal (whnf, then recursively under `succ`), then
  `nat_op_checked`: `Some r` returns the literal (or Bool constructor); both values but
  `None` returns `None` (the existing failure channel of `whnf_step`: the checker declines,
  as Lean throws `kernel_exception` from `check_nat_size`); otherwise fall through to the
  existing code (delta on the head). Report 2 and report 4 place this hook in
  `p_application_step` :308-337; that is too late, the head is already unfolded there.
- Fix guard: `p_application_step` :331 and TemplateStagedHeadProgress.v:173-176 accept a nat
  value as the recursive argument (`dn_fix_lit`).
- `p_case_step`: literal scrutinee (`dn_iota_nat`).
- Value comparison: `TemplateConversionSplitValues.v` (prim precedent :3384-3516) gets the
  three offset cases; `PCUICSafeConversionView.v` (14,713 lines, 37 `tPrim` references,
  imported through TemplateConversionHeadRanks.v:14) gets the same literal cases. It cannot
  be scoped out by a `nat_literal_free` hypothesis without scoping the extracted checker's
  own proofs, which report 2 overlooked.
- The staged layer (`TemplateStagedReduction.v`, `TemplateStagedHeadProgress.v:108+`,
  `TemplateStagedReaders.v`) gets one case per new `dn_` rule, as 3f0aa1cf5 did for quot.

### 1.7 Direct checker and env check

- `template_direct_infer` (TemplateDirectCheck.v:207-240): `tNat n` at `tInd Nat [] []` when
  `retro_nat = Some Nat` and `fits n` (pattern :231-233, `direct_scalar_literal` :174-179).
- `TemplateDirectEnvCheck.v`: shape checks of 1.3 (precedent :79-110, quot :676 and
  :1833-1843 in EnvironmentTyping.v); `retroknowledge_wellformed_env_of_decls` :126,
  `shape_sound` :156, `shape_complete` :183 extended. One retroknowledge serves all prefixes
  (EnvironmentTyping.v:1925), so, as for quot, the registered inductives must be declared
  before the first literal and the op constants before their first use; the importer
  guarantees it for Lean exports (CSLib: `Nat` is declaration 1, `Nat.add` at line 2195).

### 1.8 Trust story for the operations

Decision: trust by name, as Lean does (`g_nat_add` etc.), but stated as a per-environment
hypothesis `NatOpsAgree Σ` of the two final theorems, and shrunk later by WP10.

```
Class NatOpsAgree (Σ : global_env_ext) := nat_ops_agree :
  forall Γ kn cb op a b r, lookup_constant Σ kn = Some cb -> cb.(cst_nat_op) = Some op ->
  nat_op_checked op a b = Some r ->
  cumulSpec0 Σ Γ Conv (mkApps (tConst kn []) [tNat a; tNat b]) (term_of_result Σ r) (type_of_result Σ r).
```

Why not report 2's placement "next to `DeepNormalizationIn`/`Property1`": those are
universally quantified in `direct_kernel_assumptions` (TemplateDirectKernelEnvironment.v:
160-164, `forall Σ, wf Σ -> ∥ ... ∥`). A well-formed environment that registers a constant
named `Nat.add` whose body multiplies exists, so a universal `NatOpsAgree` would be false,
the record unsatisfiable, and `check_template_kernel_environment_sound` vacuous. Why not an
op rule in `cumulSpec0`: in the same crafted environment the spec would then prove
`2 ≡ 3`, making `Property1` (constructor injectivity) false for a well-formed environment,
again contradicting the universal assumptions. Why not inside `wf`: the checker cannot
decide the agreement for the well-founded ops, so it could not establish `wf`.

What the hypothesis means operationally: for CSLib it holds because the registered
constants are Lean's Prelude definitions, which are correct on literals (the same fact Lean
trusts). It is trivially true for every environment with no registered op (all Rocq inputs).

Shrinking it (WP10): for the ops defined by structural recursion in Lean's Prelude
(exported bodies verified in `natops_bodies.out`: `add sub mul pow shiftLeft beq ble` are
`Nat.brecOn` over the second argument; `pred` via `Nat.pow.match_1`), the env check can
verify the defining equations at registration with the ordinary conversion checker on open
terms (`add x zero ≡ x`, `add x (succ y) ≡ succ (add x y)`, `sub x (succ y) ≡ pred (sub x y)`
with `pred` as a checked helper, `mul x (succ y) ≡ add (mul x y) x`, `pow x (succ y) ≡
mul (pow x y) x`, `shiftLeft x (succ y) ≡ shiftLeft (mul 2 x) y`, `beq`/`ble` four and three
equations). No literal operand occurs in these equations, so no op step fires while
checking them, and by induction over the declaration list (ops registered earlier are
already proved to agree) a generic metatheorem `nat_op_agree_of_equations` (induction on
the second literal using `cumul_nat_succ`, `substitution_cumulSpec0_0`, transitivity)
derives the literal equations. The hypothesis then only covers `div mod gcd land lor xor
shiftRight` (`div`/`mod` are fuel-based `.go` definitions; `gcd` is `WellFounded.fix` on a
`PSigma`; `land/lor/xor` are `Nat.bitwise` with a `_unary` well-founded body; `shiftRight`'s
step is `(n >>> m) / 2`, so it depends on `div`). A second metatheorem for the fuel shape
could later add `div`, `mod`, `shiftRight`; `gcd` and the bitwise ops stay trusted by name.

### 1.9 Importer, strings, round trip, Rocq dialect

- `XNat s` (LeanTranslate.v:945-952): `tNat (of_N (parse_decimal s))` for every literal; the
  100000 chain cap and `Nat.iter succ` go away. Decline when `fits` fails (Lean's `infer_lit`).
  Registration: `retro_nat := Nat`, `retro_bool := Bool` and `cst_nat_op` on the 14 Lean
  names (`Nat.add` ... `Nat.shiftRight`) when they are declared, in `import_of_ires`
  (:1366-1376, where `retro_quot` is set).
- `XStr s` (:953): decode the bytes as UTF-8 (the JSON layer already resolves all escapes;
  CSLib has 15,506 `strVal` lines, 3 with `\u` escapes, 68 with raw non-ASCII bytes, 702 with
  other escapes), decline on invalid UTF-8, and build
  `mkApps (tConst String.ofList []) [cons (Char.ofNat (tNat c1)) (... nil)]` with
  `List.cons`/`List.nil` at universe level 0 and `Char` as the element type, exactly
  `string_lit_to_constructor` (inductive.cpp:1368-1380). The four names are resolved with
  the existing `reference` machinery (:900-916) and must be declared earlier; CSLib declares
  `String.ofList` at line 93199 and its first `strVal` at line 93200.
- Round trip: `canon_x` (LeanNorm.v:362-367) keeps `XNat` as is and expands `XStr` the same
  way (so `norm_lean f` contains expansions); `nat_chain` :347, `xe_nat` (LeanEquiv.v:172),
  `contract_chain` :218, `chain_equiv` :440, `read_nat_chain` (LeanReadbackTerm.v:841-847,
  :925-937) are deleted; `xe_str : xequiv (XStr s) (str_expansion s)` is added; readback
  maps `tNat n` to `XNat` and prints expansions as they are (re-folding optional, not
  planned). `lean_admissible` (LeanAdmissible.v:76-80) stops excluding `XStr` and big `XNat`.
- Rocq JSON dialect: `natVal` tag in `ExportJsonTerm.v` (:415-419; today `tInt` etc. print
  `unsupported` :112/:1040), `exportable` admits `tNat`, the `retro` line (FORMAT.md:355-369)
  gains `nat`, `bool` and per-constant `natOp`. Required, not optional: `unified_main`
  prints the checked environment (`out = print_env Σt`, TemplateExportPipeline.v:430-445)
  and `lean_checked_exportable` (TemplateLeanRoundtrip.v:642-657) is proved today through
  `no_primitive_types_retro_spec`, which no longer covers a `Σt` containing `tNat`.

### 1.10 Deviations from report 2

| Report 2 | This plan | Why |
|---|---|---|
| `NatOpsAgree` listed with the universal kernel assumptions | per-environment hypothesis of soundness and completeness; WP10 shrinks it | universal version is false for some wf Σ (1.8) |
| `retro_nat_ops : list (nat_op * kername)` | `cst_nat_op` field on `constant_body` plus `retro_nat`, `retro_bool` | quot precedent; one lookup shared with delta; per-declaration shape check |
| `beq`/`ble` without a Bool retro field (read the codomain off the type) | `retro_bool` checked by the env check | explicit and 20 lines; Lean fixes `Bool.true`/`Bool.false` by name |
| `dn_nat_succ_collapse` (fold `succ lit` to `lit`) | no fold; value view + offset eqb | a fold rule puts a side condition on `dn_whnf_construct`/`nfConstruct` everywhere; the view touches only new rules |
| op hook in `p_application_step` | hook in `whnf_step`'s `tApp` case before `call_whnf Γ f` | the head is already unfolded in `p_application_step` (:366-370) |
| caps only on `pow` exponent and shift amount | every result and every literal capped; over-cap declines | user correction; Lean :298-321, :614-660 |
| `log2` accelerated | not accelerated | not in Lean's kernel (:37-52) |
| `nat_literal_free` scoping of SafeConversionView, UntypedSafeChecker, setmodel | no scoping hypothesis; real cases | SafeConversionView is in the proof cone; UntypedSafeChecker is built; setmodel is already excluded by `PrimitiveFree` and needs only absurd arms |
| exporter changes optional-ish | required | `lean_checked_exportable`, `unified_main` print path |
| `Nat.zero` not a literal; no shortcut cases; delta before ops | adopted (user corrections 1 to 4) | Lean :607, :821, :1057-1068 |

### 1.11 Scaling beyond literals (item 5)

Measured on `cslib-nonested.ndjson` (128,107 declarations after the fragment's own drops;
`scan-nonested.out`):

| quantity | value |
|---|---|
| expression DAG nodes (export) | 13.34 M |
| sum of per-declaration tree sizes (what the importer builds) | 181.4 M (13.6x) |
| declarations with tree > 1e6 nodes / > 1e7 | 11 / 1 (one theorem: 7,423 DAG nodes, 64.0 M tree nodes) |
| literal DAG nodes / tree-weighted occurrences | 635 / 806,346 |
| succ-chain nodes the *current* importer creates for them | 179.97 M |
| strings in the fragment | 0 (all dropped with their dependents) |
| full export: `strVal` DAG nodes / bytes / longest | 15,504 / 335,926 / 3,854 (report 3, consistent with `nonested.stats`) |

Consequences: literals as leaves remove about half of today's tree (the chains); string
expansion adds about 8 Template nodes per code point per occurrence, a few million nodes
in total, under 3% of the tree. The real scaling problem is pre-existing and literal
independent: no `whnf`/`infer`/def-eq cache anywhere (grep over `TemplateStaged*`,
`TemplateConversion*`, `pipeline/*.ml`), and tree terms (importing the fragment alone took
9:07 wall and 6.5 GB before it declined). Verdict: the literal work is independent of a
future sharing/caching effort. The only interface is that `tNat` is a leaf compared by
value (any hash-consed representation keeps that) and that string expansions are built once
per DAG node by the importer (a sharing importer would share them like any subterm).
No coordination on representation is needed; do the sharing work separately.

### 1.12 What CSLib forces (item 4)

Running the checker is not possible yet: the full export declines on nested inductives
(`run-rsr`, 7:47, 3.84 GB) and the fragment declines on an unexported dependency
(`ByteArray.IsValidUTF8`, my run, 9:07, 6.5 GB). So the demand is measured statically on
the fragment (outermost applications whose argument is literal-like; `scan-nonested.out`)
and by reading the exported bodies (`natops_bodies.out`):

| consumer | count (declarations) | op it forces, dynamically |
|---|---|---|
| `OfNat.ofNat Nat n (instOfNatNat n)` numerals | everywhere | operands must be whnf'd (projection, `instOfNatNat n = OfNat.mk n n`) before an op fires, as Lean does (:616-617) |
| `Nat.land`, `Nat.shiftRight` (`_sparseCasesOn`, `106722 >>> k &&& 1`) | 11,079 (2,797) each | `shiftRight`, `land` (`land` is `Nat.bitwise`, well-founded: unary would be hopeless) |
| `Nat.decEq/decLe/decLt`, `instDecidableEqNat`, `Eq`/`LT`/`LE` on literals | 982 / 153 / 318 / 775; 16,565 / 3,913 / 3,675 | `beq`, `ble` (`decEq` matches on `Nat.beq`; `decLe` is `dite (Nat.ble n m = true)`; `decLt n m = decLe (succ n) m`: a `succ` chain over a literal operand) |
| `HPow` (`BitVec.ofNatLT`, `UInt32.size = 4294967296 ≡ 2^32`) | 1,168 (741) | `pow` |
| `HMod`, `HDiv` (`Fin.ofNat'`, `BitVec.ofNat`, `String.utf8EncodeChar`, `UInt8.ofNat`) | 869 (371), 416 (190) | `mod`, `div` (fuel-based `.go`) |
| `Nat.gcd` | 55 (29) | `gcd` (well-founded) |
| `Char.ofNat` (every expanded string character) | 15,504 strings | `ble` through `Nat.isValidChar` (`n < 55296 ∨ (57343 < n ∧ n < 1114112)`) |
| `Nat.pred` 17, `Nat.log2` 4, `Nat.bitwise` 7, `Nat.testBit` 62 | small | not accelerated by Lean either; `log2` and `testBit` reduce to `div`/`ble`/`shiftRight`/`land` |

All 14 Lean ops are demanded; none can be deferred. Dynamic counts will come from WP11.

## 2. Mechanism table

Lean lines are in `src/kernel/type_checker.cpp` unless noted. Verdicts: *equivalent*
(already matched, or matched by construction), *add cheaply* (a local addition),
*structural gap* (needs new rules or proofs in the relation or executable).

| # | Lean mechanism | Rocq4All counterpart | Verdict |
|---|---|---|---|
| 1 | literal typing with source cap: `infer_lit` :315-321, `check_nat_size` :298-303, `g_nat_max_size` :35-36 | `type_Nat` new (PCUICTyping.v next to `type_Prim` :247-253); `template_direct_infer` TemplateDirectCheck.v:231-233 pattern; importer cap | add cheaply |
| 2 | literal is whnf: `whnf_core` returns `Lit` :476/:500 | `dn_whnf_nat`, `nfNat` new (PCUICDeepNormal.v `dn_whnf_prim` :312, PCUICNormalForms.v :36-39) | add cheaply |
| 3 | `is_nat_lit_ext` :607 (`Nat.zero` counts as 0), `is_nat_zero` :1025 | `nat_value_of` view new (PCUICNormalSyntax.v next to `quot_mk_spineb` :87) | add cheaply |
| 4 | `reduce_nat` succ case :675-683 (fold `Nat.succ` of a literal-valued whnf) | no fold rule; `nat_value_of` reads `succ` chains, operands are normalized under `succ` (`nat_arg_normal`) | structural gap, small |
| 5 | binary ops: `reduce_bin_nat_op` :614-628, `reduce_nat` :684-700, run in `whnf` :732 after `whnf_core` and before `unfold_definition` :735-738 | `dn_nat_op_arg`, `dn_nat_op`, `dn_nat_op_delta`, side condition on `dn_step_app` :223-226 (template: `dn_quot_lift` :186, `dn_quot_lift_arg` :196, but quot constants have no body); executable hook in `whnf_step` `tApp` case :366-370 | structural gap |
| 6 | `reduce_bin_nat_pred` :662-670 (`beq`/`ble` to `Bool.true`/`Bool.false`, `g_bool_true` :29) | `dn_nat_op` with `RBool` result and `retro_bool` | add cheaply (with 5) |
| 7 | caps on results and counts: `reduce_pow` :630-645, `reduce_shiftLeft` :647-660, `get_count_arg` :308-313, `check_nat_size` :298-303, `LEAN_NAT_MAX_SIZE` :1268-1280 | `NatLit.fits`, `nat_op_checked` (new, NatLit.v); executable returns `None` on over-cap; `nat_max_bits` is a constant, not an env var | add cheaply |
| 8 | `lazy_delta_reduction` :1055-1075: offset :1057, then `reduce_nat` on both sides :1060-1066 (fvar-free or eager), then delta :1068 | relation priority (5) plus `normal_form_eqb` offset cases; no fvar-free restriction needed (operands are closed values) | equivalent once 5 and 9 exist |
| 9 | `is_nat_succ` :1029-1041, `is_def_eq_offset` :1043-1051 | `normal_form_eqb` PCUICNormalForms.v:82-136: `nfNat (n+1)` vs `nfConstruct Nat 1 [] [a]`, `nfNat 0` vs `nfConstruct Nat 0 [] []`; same cases in TemplateConversionSplitValues.v (prim precedent :3384-3516) and PCUICSafeConversionView.v | add cheaply |
| 10 | `quick_is_def_eq` :802-826, `Lit` case :821-822; structural equality in expr_eq_fn.cpp:50 | `template_partial_shortcut` TemplateConversionPartial.v:83-86 gets `tNat`; `eq_term` value case | add cheaply |
| 11 | `nat_lit_to_constructor` inductive.cpp:1359-1366 in recursor reduction (inductive.h:94-95; `Nat.zero` for 0 :1362) | `dn_iota_nat` new next to `dn_iota` :129; `p_case_step` | add cheaply |
| 12 | same, when the recursor is `Nat.rec` | `Nat.rec` imports as `tFix` over `tCase` (LeanTranslate.v:1142-1186): `dn_fix_lit` next to `dn_fix` :163-169; executable guard TemplateConversionPartial.v:331, TemplateStagedHeadProgress.v:173-176; `is_constructor` PCUICCases.v:389 unchanged | add cheaply |
| 13 | projections on literals: `reduce_proj_core` :420-422 (string literals only) | none needed: strings are expanded at import; `dn_proj` :155 unchanged | equivalent |
| 14 | `string_lit_to_constructor` inductive.cpp:1368-1380, fired from inductive.h:96-97, :420-422, `try_string_lit_expansion` :1106-1117 at :1200; `g_string_mk = String.ofList` :1303 | importer expansion of `XStr` (LeanTranslate.v:953), eager; literal-vs-literal equality is the shortcut on identical expansions | equivalent outcome (eager instead of lazy) |
| 15 | `try_eta_struct_core` :856-872 at :1197 | `cumul_eta_record` PCUICCumulativitySpec.v:1330-1341, `eta_record` :570-575; `template_eta_record` TemplateConversion.v:114 | equivalent (report 4 was wrong) |
| 16 | `is_def_eq_proof_irrel` :899-906 at :1163 | `cumul_iota_irrel` :1161, SProp import | equivalent |
| 17 | `Bool.true` reflection :1142-1146 (full whnf of an fvar-free `t` against `Bool.true`) | deep normalization normalizes `Nat.ble a b` to a constructor before comparing | equivalent |
| 18 | `is_delta` :555-563 unfolds theorems too | importer gives theorems bodies (LeanTranslate.v:304) | equivalent |
| 19 | `unfold_definition` :589-601 and the same-definition argument shortcut :1000-1012 | `whnf_step` tConst case :359-365; no same-head shortcut (pre-existing) | equivalent for literals |
| 20 | caches: `m_whnf` :724-740, `m_infer_type` :332-356, def-eq caches :908-945, `succeeded_before` :802; hash-consed DAG | none (grep `TemplateStaged*`, `TemplateConversion*`, `pipeline/*.ml`); importer builds trees (13.6x) | structural gap, pre-existing and literal independent (1.11) |
| 21 | GMP small-nat fast path (runtime object.h:322, object.cpp:1600-1616, :1660-1664) | Zarith (unboxed small ints, GMP above) | equivalent |
| 22 | `Nat.zero` constant `g_nat_zero` :37 used by `nat_lit_to_constructor` | `tConstruct Nat 0 [] []` by index, checked by the env check | equivalent |
| 23 | `m_eager_reduce` :180 / fvar-free guard :1060 | not needed | equivalent |
| 24 | kernel exception on over-cap (`check_nat_size` throws) | executable `None` (decline) from `whnf_step`; relation falls back to delta mathematically | add cheaply; completeness hypothesis `NatBounded` (§4) |

## 3. Work packages

Each package ends with a green `make -k` (no new admits, axioms, `TEMP` markers), all
previously proved theorems still proved, and the listed new ones. Line counts are
net additions, estimated from the measured precedents (quot: 32955023f +292, 994f55c6d
+398, eff783433 +1165, 3f0aa1cf5 +1269; primitive restoration merge 651531c67 +5281/-880).

| WP | goal | depends on | lines |
|---|---|---|---|
| 1 | carrier, ops, caps, extraction, glue, differential test | none | 290 |
| 2 | retro fields, `cst_nat_op`, wellformedness | 1 | 350 |
| 3 | `tNat` in both ASTs, typing, spec rules, all match arms | 2 | 1,200 |
| 4 | normal forms, views, relation rules, determinism, soundness, completeness | 3 | 1,850 |
| 5 | executable checker (partial, staged, split, view, untyped) | 4 | 2,400 |
| 6 | direct checker, env check, final theorems (drop staging clause) | 5 | 650 |
| 7 | Rocq JSON `natVal`, exportability, FORMAT.md | 3 (parallel to 4-6) | 400 |
| 8 | importer Nat literals, chain removal, Lean round trip | 6, 7 | 550 |
| 9 | importer strings, round trip | 8 | 550 |
| 10 | discharge `NatOpsAgree` for structural ops (optional, recommended) | 8 | 800 |
| 11 | validation at CSLib scale (scratch only) | 9 | 0 |

Total: about 8.2k lines without WP10 (range 7k to 10k), 9k with it.

### WP1: carrier and extraction

- Files: `common/theories/NatLit.v` (new), `pipeline/Driver.v` (next to :75-82),
  `pipeline/natlit_glue.ml` (new), `pipeline/Makefile` (:34-35), `pipeline/export_tests.ml`.
- Content: 1.1. Plus a differential test: extract `NatLit` a second time without the
  directives into the test binary and compare the 19 remapped functions with the
  un-remapped ones on edge values (`0, 1, 2^32-1, 2^32, 2^63-1, 2^63, 2^64, 2^100`) and
  random values, including the guards (`div`/`mod` by 0, truncated `sub`, `gcd 0 0`,
  `shiftRight` by more than `bits`).
- Exit gate: build green; `checker.exe` links with zarith; differential test passes.
  No theorem changes (no AST touched).

### WP2: environment

- Files: `common/theories/Environment.v` (:80-188, :520), `common/theories/EnvironmentTyping.v`
  (:1833-1843 area, :1925), `pcuic/theories/PCUICPrimitiveFree.v` (:72-120),
  `template-pcuic/theories/PCUICToTemplate.v`, `TemplateToPCUIC.v` (constant field),
  `export/theories/ExportJsonEnv.v` (retro line prints `None` fields as today).
- Exit gate: green; `Retroknowledge.extends/merge/compatible` lemmas for the new fields;
  `retroknowledge_wellformed_env_nil/_cons` (PCUICPrimitiveFree.v:93-96) extended.

### WP3: syntax, typing, specification

- Files: `pcuic/theories/PCUICAst.v:270-307`, `Syntax/PCUICInduction.v`, `PCUICReflect.v`,
  `PCUICPosition.v`, `PCUICOnFreeVars.v`, `PCUICNamelessDef.v`, `PCUICAnnotationSkeleton.v`,
  `PCUICSigmaCalculus.v`, `PCUICEquality.v`, `PCUICCumulSize.v`, `PCUICWfUniverses.v`,
  `PCUICTyping.v:247`, `PCUICCumulativitySpec.v` (:1065, :1656, :1729, :1746),
  `PCUICAnnotatedCumulTyping.v`, `PCUICAnnotatedTypingUnique.v`, `PCUICAlphaAdmissible.v`,
  `Typing/*` (inversion), `template-rocq/theories/Ast.v:295-316` and `Constants.v:183`,
  every downstream `match` (safechecker 20 pcuic-side and 12 Template-side files, export 4,
  `UntypedSafeChecker` 14 arms, `setmodel` 3 files, closed by `hfree` as at
  ModelSound.v:2992/:3153).
- Staging device: in this package the executable's `tNat` arms return `None` and
  `RetroknowledgeWellformed` carries the clause `retro_nat = None`, so no well-formed
  environment contains a literal yet, and every theorem keeps its current meaning. The
  clause is deleted in WP6. This replaces report 2's scattered `nat_literal_free`
  hypothesis by one clause in one place with a fixed removal point.
- Exit gate: green; new `inversion_Nat`, lifting/substitution/closedness/`eq_term`
  lemmas for `tNat`; the three cumulSpec0 induction principles have the two new cases;
  all existing theorems hold.

### WP4: normal forms and computational relation

- Files: `pcuic/theories/Conversion/PCUICNormalForms.v` (:12-47, :82-136),
  `PCUICNormalSyntax.v` (views), `PCUICDeepNormal.v` (:112-320), `PCUICDeepNormalDeterminism.v`
  (:140-378 step lemmas, :614, :662, :709), `PCUICNormalCertificate.v` (+ `CertificateRename`),
  `PCUICNormalSound.v`, `PCUICNormalComplete.v`, `PCUICNormalComparisonInduction.v` (:46),
  `PCUICNormalInjectivity.v`, `PCUICComputationalNormal{Certification,Comparison,Sound}.v`.
- Order inside: views and `dn_step_app` side condition first, rebuild Determinism (risk 2),
  then soundness with `hNat : NatOpsAgree Σ` confined to the sections that use `dn_nat_op`,
  then completeness.
- Exit gate: green; `normal_derivation_step_unique`, `weak_head_step_unique`,
  `red_whnf_unique` hold; soundness and completeness of the relation hold; the statement
  of `DeepNormalizationIn` (PCUICNormalCertificate.v:954-958), `Property1`,
  `DeclarativeComparisonInjectivity` and `direct_kernel_assumptions` are textually unchanged
  (checked by grep: `NatOpsAgree` must not appear in them).

### WP5: executable checker

- Files: `safechecker/theories/TemplateConversion.v` (:243-254, :263-285),
  `TemplateConversionPartial.v` (:38-90, :308-337, :351-378), `TemplateConversionPartialProofs.v`,
  `TemplateConversionHeadRanks.v`, `TemplateConversionSimulations.v` (:383-386),
  `TemplateConversionSplit{Values,Types,Neutrals,Totality,Tests}.v`, `TemplateStagedReduction.v`,
  `TemplateStagedHeadProgress.v` (:108-320), `TemplateStagedReaders.v`, `TemplateStagedConversion.v`,
  `PCUICSafeConversionView.v` (+ `PCUICSafeConversionComplete.v`, `PCUICSafeConversionHeadProgress.v`),
  `UntypedSafeChecker/` (same literal cases: value, offset, iota, fix guard, op hook).
- Exit gate: green; staged totality and simulation theorems hold;
  `template_source_surface_step_sound`; a test in `TemplateConversionSplitTests.v` shows
  `Nat.pow 2 100` converting to its literal, `Nat.add x Nat.zero` unfolding, and
  `Nat.pow 2 (2^40)` declining (`None`), never unfolding.

### WP6: direct checker, env check, final theorems

- Files: `TemplateDirectCheck.v` (:174-179, :207-240), `TemplateDirectCheckCasts.v`,
  `TemplateDirectEnvCheck.v` (:72-230), `TemplateDirectKernelEnvironment.v` (:160-200),
  `TemplateDirectKernelCompleteness.v` (:119-125), `PCUICPrimitiveFree.v` (delete the staging
  clause), `DirectTests.v`.
- Exit gate: green; `check_template_kernel_environment_sound` and `_complete` in their §4
  forms, with the no-op corollaries; a fixture with `Nat`, `Bool`, `Nat.add`, `Nat.pow`, the
  literal `4294967296` and `rfl : 4294967296 = 2^32` is accepted; the crafted fixture
  (`Nat.add` defined as multiplication) is accepted too and is the documented witness for
  the per-environment status of `NatOpsAgree`.

### WP7: Rocq JSON dialect

- Files: `export/theories/ExportJsonTerm.v` (:105-118, :415-419, :1040), `ExportJsonEnv.v`,
  `ExportJsonCodec.v`, `TemplateErase.v`, `TemplateContract.v`, `TemplateExportSupport.v`
  (:87), `DialectSpec.v`, `FORMAT.md` (:312, :355-369, :630-641, :924-937), `ExportTests.v`.
- Exit gate: green; `unified_roundtrip_rocq` (TemplateExportPipeline.v:375) holds with
  `natVal`; print/parse tests with literals; `exportable_env` admits `tNat`.

### WP8: importer, Nat literals, Lean round trip

- Files: `export/theories/LeanTranslate.v` (:898-957, :1282, :1366-1376), `LeanTranslateRun.v`,
  `LeanNorm.v` (:347, :362-367, :645-656, :846-847, :1466-1467, :1526-1529), `LeanNormProps.v`,
  `LeanEquiv.v` (:172, :218-224, :440, :748), `LeanReadbackTerm.v` (:841-847, :925-937),
  `LeanReadback*.v`, `LeanBack*.v`, `LeanAdmissible.v` (:76-153), `LeanErase.v`,
  `safechecker/theories/TemplateLeanRoundtrip.v` (:572-657), `TemplateExportPipeline.v`
  (:430-445), the Lean test files, `FORMAT.md`.
- Exit gate: green; `lean_roundtrip_proved`, `unified_roundtrip_lean`, `lean_checked_exportable`
  hold; `checker.exe --lean` accepts a hand-made export with `UInt32.size`-style literals
  and `decide`-style proofs (`Nat.ble 1114112 4294967296 = true` by `rfl`); importing the
  CSLib fragment builds no chains (time and RSS recorded against 9:07 / 6.5 GB).

### WP9: importer, strings

- Files: `LeanTranslate.v` (:953; UTF-8 decoder, expansion), `LeanTranslateRun.v`, `LeanNorm.v`,
  `LeanNormProps.v`, `LeanEquiv.v` (`xe_str`), `LeanAdmissible.v`, `LeanBackSpec.v`,
  `TemplateLeanRoundtrip.v`, tests. The JSON layer already decodes every escape, including
  `\u` surrogate pairs, to UTF-8 bytes (ExportJson.v:17-24, `push_utf8` :419-423); invalid
  byte sequences must decline in the importer.
- Exit gate: green; the round-trip theorems hold on string-bearing inputs; fixture with
  `"abc"`, a `\u` escape, a raw non-ASCII character, and `rfl : "a" = String.ofList ['a']`
  accepted; a string used before `String.ofList` is declared, and invalid UTF-8, decline.

### WP10: discharge `NatOpsAgree` for the structural ops (recommended follow-up)

- Files: `pcuic/theories/Conversion/PCUICNatOpsEquations.v` (new metatheorem
  `nat_op_agree_of_equations`), `TemplateDirectEnvCheck.v` (equation checks at registration,
  using the direct conversion on open contexts), `TemplateDirectKernelEnvironment.v`,
  `TemplateDirectKernelCompleteness.v` (hypothesis becomes `NatOpsAgreeWF`), `LeanTranslate.v`
  (`Nat.pred` as checked helper).
- Exit gate: green; `NatOpsAgree_of_checks : env check accepted -> NatOpsAgreeWF Σ ->
  NatOpsAgree Σ`; final theorems restated with `NatOpsAgreeWF` (seven ops); CSLib's
  `Nat.add/sub/mul/pow/shiftLeft/beq/ble` pass the equation checks.

### WP11: validation at scale (scratch only)

Build a counting variant of the glue, re-cut a self-contained fragment (keep
`ByteArray.IsValidUTF8` and the string dependents), run it, record op-step counts per op,
largest literal, time and RSS in `DEVELOPMENT-NOTES.md`.

## 4. Final theorem statements after the work

Notation: `NatOpsAgree Σ` as in 1.8; `nat_ops_agree_template checked := forall cf Σ,
trans_global_env Σ = Some checked -> @NatOpsAgree cf Σ` (`trans` is injective on the
checker's image, `Σt = kernel_env_view raw`, so this names one environment);
`no_nat_ops checked` is the decidable "no constant has `cst_nat_op`"; `NatBounded Σ` is
"no normal derivation certifying a declaration of Σ contains a `dn_nat_op_delta` step whose
two operands are nat values" (the derivations are unique by determinism, so this is a
property of Σ).

**Checker soundness** (TemplateDirectKernelEnvironment.v:198-200 today):
```
Theorem check_template_kernel_environment_sound {gc} {tgc} sprop raw certificate checked :
  check_template_kernel_environment sprop raw certificate = Some checked ->
  nat_ops_agree_template checked ->
  ∥ ∑ (cf : checker_flags) Σ, @wf cf gc Σ * (trans_global_env Σ = Some checked) ∥.
Corollary ..._sound_noops : no_nat_ops checked = true -> (the current statement).
```
Hypotheses: `certificate` = `direct_kernel_assumptions` (:160-164: `Property1`,
`DeepNormalizationIn`, `DeclarativeComparisonInjectivity`, each `forall Σ, wf Σ -> ...`),
unchanged; reason: PCUIC metatheory (normalization, injectivity) is not formalized; the
literal rules are conservative (literals are notation for chains), so their plausibility is
unchanged; removal: PLAN.md's own program, outside this PR. `nat_ops_agree_template checked`,
new; reason: agreement of a registered body with the primitive is undecidable in general
(well-founded ops) and false for crafted environments, so it cannot be universal and cannot
be checked; removal plan: WP10 turns it into `NatOpsAgreeWF` (only `div mod gcd land lor xor
shiftRight`), a later fuel metatheorem removes `div mod shiftRight`; `gcd` and the bitwise
ops stay trusted by name, as in Lean, unless someone formalizes Lean's `WellFounded.fix`
reduction. The corollary recovers today's statement for every Rocq input and every Lean
input without registered ops.

**Checker completeness** (TemplateDirectKernelCompleteness.v:119-125 today):
```
Theorem check_template_kernel_environment_complete {cf} {gc} {gcc} {tgc} {tgco} {tgob}
    (assumptions : direct_kernel_assumptions) Σ raw (valid : wf Σ)
    (erased : trans_global_env Σ = Some raw) (hretro : retroknowledge_wellformed_env Σ)
    (hnat : NatOpsAgree Σ) (hbound : NatBounded Σ)
    (certificate : direct_kernel_environment_certificate use_sprop) :
  check_template_kernel_environment use_sprop raw certificate = Some raw.
Corollary ..._complete_noops : no registered op in Σ -> (the current statement).
```
`hnat`: completeness also needs it, because the relation takes the op step where the
spec may unfold (1.5); same removal plan. `hbound`: new resource hypothesis; reason: a
well-formed environment can type `Nat.pow 2 (tNat (2^40))`, whose result exceeds every cap,
and the executable must decline it rather than compute unary (user decision; Lean throws);
it is false for such environments, so it cannot be proved; removal: none, it is inherent in
a capped checker (Lean's `LEAN_NAT_MAX_SIZE`); mitigation: it is exactly what acceptance
reports, so `check = Some raw` implies it under the other hypotheses (prove this converse as
a lemma so the hypothesis is visibly tight), and it is vacuous without registered ops.

**Pipeline soundness** (TemplateExportPipeline.v:206-211): statement unchanged
(`unified_main ... = CheckAccepted out -> exists raw Σt, import_env s ↦ ImportOk raw /\
check ... = Some Σt /\ exported_check s Σt out`). Its proof needs WP7 (`tNat` exportable).
Composing with soundness to obtain `wf` requires `nat_ops_agree_template Σt`.

**Lean round trip** (TemplateExportPipeline.v:430-445, TemplateLeanRoundtrip.v:572-576):
statements unchanged. `lean_admissible f = true` is weaker than today (strings and literals
of any size admitted; `XProj` still excluded, LeanAdmissible.v:26). The conclusions
`back_lean f Σt = Some (norm_lean f)` and `lean_equiv f (norm_lean f)` now cover literal
leaves and string expansions (`norm_lean` expands `strVal`). No `NatOpsAgree`: these
theorems do not mention typing. `lean_checked_exportable` (:642-657) keeps its statement with
a new proof through `tNat` exportability.

**Universal assumptions**: `DeepNormalizationIn` (PCUICNormalCertificate.v:954-958),
`Property1` (PCUICNormalInjectivity.v:80), `DeclarativeComparisonInjectivity`
(PCUICNormalComparisonInduction.v:46): statements unchanged; the relation they quantify
over has the new rules.

**Set model**: `ModelSound` keeps `hfree : PrimitiveFree Σ` (:2410); the new arms are absurd
under it. Literal environments stay outside the set model exactly as every quotient
environment does today (`PrimitiveFree` means `retroknowledge = empty`); when the set model
drops that hypothesis, `tNat n` interprets as `g_ctor` iterated (ModelInterp.v:111-135) and
`cumul_nat_succ/zero` are definitional; `NatOpsAgree` would then be the consistency
theorem's hypothesis, which is the right place for trust by name.

## 5. Trusted base delta

Added:
1. `Extract Inductive natlit => "Z.t"` with the matcher glue (1 directive).
2. `Extract Constant` for `to_N of_N add sub mul div modulo gcd land lor lxor shiftl shiftr pow
   eqb leb succ pred_view bits` (19 directives), each claiming agreement with the Rocq
   definition on all inputs (`N.div x 0 = 0`, `N.modulo x 0 = x`, truncated `sub`,
   `Z.numbits = N.size`); the WP1 differential test checks them on edge values.
3. `pipeline/natlit_glue.ml`: `of_n`, `to_n` (about 15 lines).
4. Libraries: zarith 1.14 and libgmp, linked into `checker.exe` (next to `rocq-runtime.kernel`).
5. The claim that no `Z.to_int` can overflow: every count passed to the glue is bounded by
   `2^32` in Rocq first (`nat_op_checked`), and `shiftRight` by more than `bits` returns 0
   without calling the glue.
6. Assumptions on theorems: `NatOpsAgree` (per environment; WP10 shrinks it to seven ops),
   `NatBounded` (completeness only). No new universal kernel assumption.

Unchanged: the three universal kernel assumptions, the guard checkers, `rocq-runtime.kernel`
for Int63/Float/PString, the extraction of everything else. Not trusted (verified Rocq):
`parse_decimal`, `fits`, the caps, the op dispatch, the UTF-8 decoder, the string expansion,
the shape checks.

## 6. Risks and cheap probes

1. **Split/staged proofs blow up** (PartialProofs, SplitValues, SafeConversionView; the quot
   step cost +1269 lines). Probe (1 day, before WP4): add the `tNat` arms and the `whnf_step`
   hook returning `None`, build `TemplateConversionPartialProofs.v` and
   `TemplateConversionSplitValues.v`, count broken lemmas; above 60 the estimate doubles.
2. **Determinism with the `dn_step_app` side condition and the three-way operand split.**
   Probe (half day, first step of WP4): write `nat_op_spine`, `nat_arg_normal`, the side
   condition, rebuild `PCUICDeepNormalDeterminism.v` before any soundness work.
3. **`NatOpsAgree` leaking into a universally quantified section** (vacuity). Probe: after
   WP4 and WP6, grep every `Context`/`Class` for `NatOpsAgree`; it may appear only in the
   `dn_nat_op` soundness and completeness sections and in the two final theorems; the
   crafted-`Nat.add` fixture must be accepted by the checker.
4. **`PCUICSafeConversionView.v` (14.7k lines) needs deep literal support.** Probe: list
   what `TemplateConversionHeadRanks.v:14` actually uses from it; if only head-rank
   definitions, the literal cases are shallow (do this in the WP3 build).
5. **Glue semantics mismatch** (`Z.rem`, `Z.div` by 0, `Z.gcd 0 0`, `numbits`, `shift_left`
   with a large count). Probe: the WP1 differential test.
6. **String decoding.** Probe done: CSLib has 3 `\u` escapes, 68 raw non-ASCII, 702 other
   escapes; the JSON layer decodes them (ExportJson.v:17-24, :419-423). Remaining: an
   invalid-byte fixture must decline (WP9 test).
7. **Memory and time at CSLib scale** (pre-existing: 6.5 GB / 9:07 to import the fragment
   as trees). Probe after WP8: import the fragment again; chains vanish (180M nodes), so RSS
   should drop; if it does not, the tree duplication dominates and the sharing effort is the
   next project, independent of this one.
8. **Operand normalization cost without caches** (every `OfNat.ofNat` spine is re-whnf'd
   per occurrence). Probe: WP11 counters on the fragment; compare with the static 50k op
   sites; if operand steps exceed op steps by more than 10x, add a literal-spine shortcut
   in `whnf_step` for `OfNat.ofNat Nat (tNat n) (instOfNatNat (tNat n))` (10 lines).
9. **Declaration order assumptions** (`Nat`, `Bool`, op constants, `String.ofList`,
   `Char.ofNat`, `List.cons/nil` before use). Probe done for CSLib (`first_strval.out`:
   `String.ofList` 93199, first `strVal` 93200; `Nat.add` 2195). A decline test for a
   reordered export goes in WP8/WP9.
10. **Well-founded definitions unfolding through theorem bodies** (`Nat.bitwise` used
    directly at 7 sites, `gcd` if a proof unfolds it manually). Behaviour matches Lean
    (`is_delta` :555 unfolds theorems; the importer keeps theorem bodies, LeanTranslate.v:304).
    Probe: fixture `rfl : Nat.bitwise or 5 3 = 7`; pre-existing, not a literal issue.

## 7. Corrections to the four earlier reports

Report 1 (superseded, still cited):
- `reduce_nat` is at type_checker.cpp:672-703, not :608-635 (:608-612 is `get_nat_val`).
- `is_def_eq_offset` is at :1043-1051, not :961.

Report 2:
- `NatOpsAgree` cannot be listed "next to `DeepNormalizationIn`/`Property1`" in
  `direct_kernel_assumptions`: those are universally quantified over `wf Σ` and the
  agreement is false for some well-formed environments; the record would be unsatisfiable.
- `log2` is not accelerated by Lean's kernel (:37-52, :684-700); `pred` neither.
- `p_application_step` is not where delta happens and is too late for the op hook:
  `whnf_step` (TemplateConversionPartial.v:366-370) reduces the head before calling it;
  delta is in the `tConst` case :359-365.
- `PCUICSafeConversionView.v` is "not extracted" but it is in the proof dependency cone of
  the extracted checker (imported by `TemplateConversionHeadRanks.v:14`, used by the split
  and staged proofs), so it cannot be scoped out by `nat_literal_free`.
- `UntypedSafeChecker` is built by the top-level Makefile (:156), so it cannot be scoped out
  either (8,069 lines, 14 `tPrim` arms).
- "the set model's statement is untouched" is true but moot: `PrimitiveFree`
  (`retroknowledge = empty`, PCUICPrimitiveFree.v:16-17) already excludes every Lean import
  with quotients from the set model.
- `TemplateStagedHeadProgress.v` fix guard is at :173-176, not :143-174.
- `dn_nat_succ_collapse` (fold) is replaced by views (design, not a factual error).
- The scan numbers (759 literals, 124 above 100000, 80 declarations) are consistent with
  `nonested.stats`; the dynamic-demand claims (`UInt32.ofNatLT`, `Fin.ofNat'`, `decide`)
  are confirmed by the exported bodies.
- "`Nat.decLe n m := dite (Nat.ble n m = true)`", "`decLt n m = decLe (succ n) m`",
  "`decEq` matches on `Nat.beq`" confirmed from the exported bodies.

Report 3:
- Prelude line numbers do not match `5371d44`: `String.ofList` is at Prelude.lean:3703 (not
  3560), `structure String` at :3683 (not 3540), `Char.ofNat` at :3016, `UInt32.size` at :2735.
  The definitions themselves are as described and confirmed in the export (`String.ofByteArray`,
  `List.utf8Encode` present; Lean 4.34.0).
- `try_string_lit_expansion_core` is :1106-1111 and `try_string_lit_expansion` :1113-1117,
  fired at :1200 (the report's :1107-1108 points inside the core).
- "about 5 nodes per character": the expansion costs about 8 Template nodes per code
  point (`List.cons Char` application spine, `Char.ofNat` application, the literal).
- Strings in CSLib contain `\u` escapes (3), raw non-ASCII bytes (68) and other escapes
  (702); the report did not say how escapes are handled. The JSON layer already decodes
  them (ExportJson.v:17-24, :419-423).

Report 4:
- Structure eta exists: `cumul_eta_record` PCUICCumulativitySpec.v:1330-1341, `eta_record`
  :570-575, executable `template_eta_record` TemplateConversion.v:114. The row "pre-existing
  gap" is wrong.
- `is_nat_lit_ext` is at :607, not :581.
- `get_count_arg` is :308-313 (not :309-318); `infer_lit` :315-321 (not :320-325);
  `g_nat_max_size` :35-36 (not :30-36; :29 is `g_bool_true`); `reduce_nat` ends at :703
  (not :700); `lazy_delta_reduction` is :1055-1075 (not :1055-1067); `quick_is_def_eq` is
  :802-826 (not :802-820); `whnf_core` is :468-549 (not :490-548); def-eq caches :908-945
  (not :920-945); `is_def_eq_offset` :1043-1051 (not :1049).
- "the natlit op step goes in the same `match`" as the `cst_quot` dispatch in
  `p_application_step`: wrong placement, see the report 2 item above.
- `Nat.zero` as literal 0, shortcut cases, caps on every result, offset before delta:
  adopted (user corrections), and the cap must also cover the importer's literals (the
  report says so) and `succ` (:675-683).
- "Lean's fvar-free restriction is unnecessary for us": confirmed (operands are closed values).
- "no caches anywhere in `TemplateConversion*`/`TemplateStaged*`": confirmed by grep.

User-supplied corrections: all four adopted (1.5, 1.6, 1.1, 2 rows 3, 7, 9, 10).
