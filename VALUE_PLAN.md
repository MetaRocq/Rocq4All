# The value-level driver — plan (spec v6)

Branch `lazy-value` (worktree `../Rocq4All-value`, from `lazy-port` at
`a00e62a5e`).  Spec: `lazy/theories/ValueSpec.v` (`VALUE_ENGINE`, **v6**
since 2026-10-21, type-checks in `make lazy`), next to `EngineSpec.v`'s
`LAZY_ENGINE`, which stays as reviewed.  v5 → v6 (§2.5–2.6): WP-V2 found
v5 unsatisfiable (G4: clauses over every value; G5: the context not tied
to the program) and WP-V4 found four gaps (G1 weakening, G2 closures, G3
a `decode_case` bug, G6 cofixpoints) plus the fast test; v6 states every
operational clause under an abstract invariant `holds P Γ v t` with a
context discipline `ctx_ok P Γ`, drops `whnf`'s δ flag (a thunk forces at
the flags of its creation), folds the cofixpoint-under-projection step
into `unfold1`, and gives case frames their predicate names.  **The
driver is WP-V4's block over `VALUE_ENGINE`** (`ValueDriverSound.v` Part
2, `value_compare`); WP-V1's own prototype driver is dropped (two
soundness bugs, V4 packet §4) and V1 becomes the ENGINE instance that
benchmarks V4's block.  Probe: `lazy/bench/ValueProbe.v` (+ `ProbeRows.v`),
results in §7.  Conventions as in `LAZY_PORT_PLAN.md`: **verified** = read
or run here (file:line); **proposal** = this plan; one Opus run per WP,
Fable review against the acceptance line.

References, both hard constraints (user, 2026-10-20): Rocq's kernel
`~/research/coq/kernel/conversion.ml` (`ccnv` :377, `eqappr` :384,
`eqwhnf` :393, `convert_stacks` :800, `convert_under_context` :881) and
`cClosure.ml` (`fterm` :83-106, `stack_member` :199-209, `zip` :686,
`get_args` :798, `eta_expand_stack` :818, `knh` :1367, `knr` :1871,
`whd_stack` :2198, `unfold_ref_with_args` :2228); il2's machine
(`lazy/il2/`, moved as is) and il2's own design of this very thing, goal C
/ architecture B (`proof-lazy-vm-compute/il2/DESIGN.md` §43, the plan
`~/research/computation/PLAN-verify-conversion.md` §3.2, its measured
prototype `~/research/computation/rocq-conv/kernel/il2proto.ml`, RC0
packet: 0.48–1.18x of Rocq's kernel conversion time on stdlib / Equations
/ MetaRocq / BB5, 69.2 M calls checked against stock with one disagreement
class, `il2/gates/RC0-packet.md` §6).  Every departure from either is
listed in §8 and in `ValueSpec.v` Part C.

---

## 0. Summary

- **The problem** (verified, `../Rocq4All-lp-B2/lazy/bench/RESULTS.md`):
  the engine is 0.85 ms standalone on mul30 and 1051 ms behind the driver
  (old driver 8.6 ms); on every value-comparing row the term boundary
  costs a front end + readback per layer (3603 engine calls on mul30,
  front end 1032 ms of 1051; `trbw` 59 s of 59 s on B1_search_proofs).
- **The design** (proposal, §2): the driver compares il2 values.  `load`
  once per problem (environment, context, the type and both sides);
  `whnf` = the kernel's `whd_stack` on values, at δ off first (compare
  heads, then unfold by an oracle: `unfold1`) and at δ on against a rigid
  head; `view` = the kernel's `(fterm, stack)` read off the accumulator
  nest; binders entered with fresh LEVELS (kernel `FRel 1`/`el_lift`, il2's
  fresh atoms); η, record η and SProp irrelevance stay TYPE-DIRECTED as in
  Rocq4All's driver today (the kernel's relevance marks are not needed:
  deviation 2); the driver's own two heads (irrelevant case, cofix under
  projection) as in E1, with `plug` = `zip`.  No readback at run time;
  `decode` (= D3's `trbw` + `il_to_tterm` with a level clause) only in the
  spec.
- **Reused as is** (§3): the whole machine and its proofs (A1/A2), the
  front end (B1) and its facts (D2), the readback facts (D3), C1–C3, and
  D4's origin chain, which becomes `whnf_origin` (VL1) once stated at a
  depth with level atoms.  **Redone**: the driver block (E1's five
  functions, now on values, kernel-shaped) and its verdict proofs; E1's
  term-level block and `LazyEngineM : LAZY_ENGINE` stay as theorems.
- **First milestone = speed** (WP-V1, unverified prototype on B2's
  harness, ≥ 1x the old driver on value rows, against Rocq's `lazy`).
  The in-Rocq probe (§7) already shows the shape: with the term boundary
  gone, mul30 is 0.084 s against the old driver's 2.08 s and the
  term-level engine driver's 39.8 s (same `vm_compute` evaluator), add200
  0.054 s against 17.9 s; what remains slow is `load` on big literal
  values (B2's quadratic `leaves_at`), fixed in WP-V1.
- **Work packages** (§4): V1 prototype+bench, V2 the origin chain at depth
  (critical path), V3 the other clauses, V4 driver soundness, V5 driver
  completeness and fuel consistency, V6 lazy δ/sharing refinements by the
  numbers, V7 extraction.  Three executors from day 0: V1, V2, V4 (V4 is a
  functor over `VALUE_ENGINE`, so it needs no instance).

---

## 1. Verified facts this plan rests on

### 1.1 M1's numbers (`lp-B2` `90d4845cd`, `lazy/bench/RESULTS.md`)

- Lazy engine faster than the old driver on 3 rows only (E2_tauto 324x;
  B3_search_free and kchain20k where old times out); slower on every
  value-comparing row by 2.4x (zmul) to > 2000x; 14 rows time out where
  old finishes.  The machine's run is ≤ 1 % of the engine time on every
  row with more than a few calls.
- Causes, measured apart (§"Bottlenecks"): (1) `trbw` decodes whole
  environments recursively (75–90 % of every timed-out row in
  `IL.strip`/`IL.isubst`); (2) `leaves_at` quadratic on right-nested
  values (84–97 % of the front end on numeral/list rows,
  `LazyFront.v:238-270`); (3) the engine called on terms already in
  weak-head shape (75 % of calls on numeral rows); (4) the
  Σ-proportional front end, 74–81 s per call on a 2000-declaration
  environment; (5) sharing lost at the term boundary: a value of size n
  costs n front ends and every forced thunk is re-run.  (5) is the one
  only a value-level interface removes; (1) disappears with it (no
  readback); (2)–(4) are absorbed by `load` once per problem.
- `eold` (E1's block over `template_whnf`) is within ±5 % of the old
  driver on every row: the block and wrapper cost nothing.

### 1.2 What the lazy port already has (branch `lazy-port` `a00e62a5e`)

- Machine: `ILLazyMachine.eval/apply/whnf/tlink` (`lazy/il2/ILLazyMachine.v:283-566`)
  with values `tvalue` (`:67-103`); `whnf_sound` (`ILLazySound.v:1665`),
  `apply_sound` (`:1651`), `force_val_sound` (`:1657`), `eval_mono`
  (`ILLazyMono.v:535`, order `tle` `:45`), `eval_halts` (`ILLazyTerm.v:2665`).
  Flags `ILRed.flags` with `f_delta : nat -> bool` per atom (`ILRed.v:48-55`);
  `ihead`'s `ih_delta g : f_delta F g = true -> ihead F (Iatom g) (glob g)`
  (`:170`); `ired` = `clos_refl_trans (cred F)` (`:201`), `cred` any
  position (`:175-199`).  The machine takes `F` as a parameter at every
  call: δ off is a flags value, not a code change (probe P2).
- Front end: `lazy_front p Σ Γ t` (`LazyFront.v:631`), `lazy_prog`
  (`:575-588`: tables, readings, `lp_F = lazy_flags body`, `lp_gcode`,
  `lp_code`), hypotheses as atoms `AHyp j` with δ bodies from Γ
  (`atom_body` `:502`), `trans_at lvl π d t` (`:458`), `leaves_at`
  (`:238`), the closure with bound `front_bound n` (`:566`).
- Readback: `trbw` (`LazyReadback.v:77`, never forces, reads the
  thunk's ghost), `il_to_tterm tb d` (`:220`; an atom outside the
  table reads back as `tVar "#lazy"`).
- Proof chain for L1 (`LazyEngineImpl.reduce_origin_proof`,
  `LazyEngineImpl.v:59`; the D1 review's list, `LAZY_PORT_PLAN.md:1381-1389`):
  `whnf_sound` → `trbw_sound` → `ired_trans` → `reds_origin` →
  `il_to_tterm_strip_trans` → `trbw_whnf_t` → `whnf_s_origin`.  L2:
  `trbw_mono` + `whnf_mono`/`tlink_mono` (`LazyEngineProofs.v:50-70`).  L3:
  `sn_cred_code` + `acc_red1t` + `eval_halts` + `trbw_total`.
- Driver on the engine (E1): `TemplateConversionEngine.v` (the block,
  `engine_whnf_step` `:194`, `engine_focus` `:111`, `engine_driver_step`
  `:149`, `engine_plug` `:95`), the generic level lemmas
  (`TemplateConversionLevel*.v`, 67 lemmas / 2002 lines copied from the
  old block's), `EngineDriver.v` (`engine_focus_step_sound` `:188`,
  `engine_focus_stuck_whne` `:319`, the three verdict theorems `:520-560`).
  Per the E1 notes, the generic proofs consume from the reducer ONLY the
  origin (`level_heads`), readiness and fuel monotonicity
  (`LAZY_PORT_PLAN.md:1487-1503`), but they are stated for the block's
  own term-level step functions: a value-level block cannot instantiate
  them (§3).
- The driver's typed comparison (what a value driver must replicate,
  `safechecker/theories/TemplateConversion.v`): `template_compare_with`
  (`:307`: syntactic fast path, then `Sort.is_sprop s` ⇒ `Some true`),
  `template_compare_step` (`:389`: head of the TYPE first; product ⇒ both
  sides applied to `tRel 0` under `vass`; `tInd` with `template_eta_record`
  ⇒ record η through the constructor's telescope; else heads: sorts via
  the universe oracle, products, or `neutral`), `template_compare_neutral_level`
  (`TemplateConversionLevel.v:38-120`: rel/const/ind/construct by equality
  + instances; `tApp` by `neutral` on heads then arguments at the
  inferred head type's products; projections; cases with `pinvert`:
  parameters and indices along the inductive telescope, scrutinees at the
  inductive, return types as types, branches at their motive; fix/cofix
  blocks by `template_compare_recursive_block`), `template_infer_step`
  (`:451`), `template_sort_step`.

### 1.3 Rocq's kernel, the parts the value driver copies

- `ccnv`: `fast_test` (`compare_under` on `FCLOS` code + environment,
  `:307-370`) then `eqappr`; `eqappr`: `whd_stack` at `betaiotazeta` on
  both sides (`:387-389`), then `eqwhnf`.
- `eqwhnf` (`:393-797`): sorts (empty stacks), rels (irrelevance by
  marks), `FFlex`/`FFlex` same key ⇒ instances + `convert_stacks` (with
  the typed-mode mask `get_ref_mask`), on failure unfold ONE side by
  `Conv_oracle.oracle_order` and `whd_stack` at `betaiotazeta` again, or
  if only one side unfolds, `whd_stack` with ALL δ (`:451-481`);
  projections (unfold first, `:483-534`); λ/λ, Π/Π under
  `push_relevance`; η on the fly (λ vs anything, `eta_expand_stack`,
  `:561-580`); `FFlex` vs rigid ⇒ "full weak-head reduction" with all δ
  (`:583-603`), record η against a constructor (`eta_expand_ind_stack`);
  inductives/constructors by instances (cumulativity, `MustExpand` ⇒ η
  of the inductive) + stacks; fix/cofix blocks (`mk_clos` of types and
  bodies under `usubs_liftn n`); irrelevance cases.
- `convert_stacks` (`:800-866`): same shape (`compare_stack_shape`),
  right to left, `Zlcase` compares instances, parameters, return clause
  under its context (`convert_under_context` with `esubst_of_context`,
  `:881-912`) and branches.
- `knh`/`knr`: the frames `ZcaseT`/`Zproj`/`Zfix` pushed on the stack,
  `get_nth_arg` for the recursive argument, `get_args` for β; `whd_stack`
  skips `kni` on `Ntrl` heads.

### 1.4 il2's goal C (architecture B), the design this plan instantiates

- `PLAN-verify-conversion.md` §3.1 B: "weak-head mode: not a new
  evaluator — `whnf` exists"; "δ one atom at a time: run the evaluator at
  `F_noδ` (every constant an atom), conversion's `unfold1 g v` replaces the
  blocking `TAid g` by the slot's value and re-runs the blocked
  accumulator (the prototype's `unfold`/`refresh`, `il2proto.ml:811-899`);
  soundness: one `hr_delta` step at the blocking position, then
  `whnf_sound`; `red_F` monotone in flags"; "η, records, SProp: a λ against
  a non-λ applies both to a fresh variable (`Taccu (TAid (base+k)) []`), a
  record constructor against a neutral compares fields with `TAproj`
  atoms"; the measure for totality without fuel (not needed here: the
  driver is fuelled, as Rocq4All's is).
- `il2proto.ml`: `conv` (`:1545`, `==`, `fast_eq`, `whnf` both, `eqwhnf`),
  `eqwhnf` (`:1565`: flex keys through the frames, `cmp_neutral`, else
  unfold by the oracle with write-back `upd`), `unfold_full` (`:1647`),
  `rigid0` (`:1679`: λ/λ, λ/other by `apply v [fresh]`, Π/Π, constructor
  views, `eta_record`, accumulators, fix values), `cmp_neutral`/`cmp_atom`
  (`:1758-1930`), `unfold`/`unfold_in`/`refresh` (`:916-1006`), fresh
  levels `fresh st d na` (`:1427`).  C291: without the δ write-back one
  stdlib file does not finish (`RC0-packet.md`, DESIGN §43); C293: spines
  right to left; C298: ghost kept, lazy translation.

---

## 2. The value-level driver (proposal)

### 2.1 Representation

- `prog` = `LazyFront.lazy_prog` for the goal list `[A; t; u]` (type, two
  sides) plus the loaded context `Γ0` and the level base `lp_ng` (atoms
  `≥ lp_ng` are binder levels).  **Hypotheses stay B1's `AHyp j` atoms**
  (de Bruijn index at the loaded depth); V2's tables-at-depth `tb_at T ng
  k` reads them at `k` more binders (`AHyp (j + k)`) and reads the binder
  levels `ng + i` back as `AHyp (k - 1 - i)` (`ValueDepth.v`, V2 §3), so
  `il_to_tterm` is unchanged.  A let-bound hypothesis keeps its δ body in
  `lp_body` (so `unfold1` and, at δ on, the machine unfold it: kernel
  `RelKey`).  Binders the driver enters are atoms `lp_ng + k` without
  bodies (`f_delta` false by `lazy_flags`; `twa_id` holds; `gget G g =
  None` never matters since no CODE mentions them).
- `value` = `tvalue`.  Thunks keep the ghost (C298: within noise; it is
  what `decode` and the fast test read).
- Two flag sets of ONE program: `lp_F P` (δ on at every atom with a body)
  and `nodelta (lp_F P)` (probe P2); `tlink` at δ off makes every slot an
  accumulator (`tlink_slot`'s else branch), the δ slots are a second table
  `slot g := whnf F0 … (lp_gcode P g) []` memoised in the program (il2's
  `G_δ`; the kernel's `Table`).
- `decode P d v := il_to_tterm (tb_at (lp_tb P) (lp_ng P) (d - #|Γ0|)) 0 =<< trbw v`
  (V2's `vdecode`), with `tb_at`'s `tb_atom_of` sending an atom `≥ ng +
  (d - #|Γ0|)` to a leaf `il_to_tterm` does not read back (G1: `None` on
  a level at or above the depth; the V3 fix of V2 §4's underflow).

### 2.2 The operations (= `VALUE_ENGINE`'s parameters), instance side

| spec | instance (all existing code unless marked NEW) | kernel |
|---|---|---|
| `load n Σ Γ [A;t;u]` | `lazy_front (front_bound n) Σ Γ` over a goal LIST (NEW: `trans_at` of each goal; the closure started from all their leaves; `leaves_at` with an accumulator, B2 bottleneck 2); each goal value the THUNK of its code (V2's `vgoal`), at the instance's flags (δ off for `LazyValueOps`, on for `EagerValueOps`); the loaded context recorded in `prog` | `inject`, `create_tab` |
| `inject P d env t` | `Tthunk (None, trans_at … #|env| t, env) (delay …)` after `leaves_at` ⊆ tables (NEW: a membership check, D2's `tbl_mem`) | `mk_clos` |
| `fresh P d` | `Taccu (TAid (lp_ng P + d - #|Γ|)) []` | `FRel 1` + `el_lift` |
| `whnf n P v` | V2's `vwhnf`: `let w := force_val v in if is_bot w then None else Some w` — NO δ flag: a thunk forces at the flags it was created with (il2's `mkthunk` closes over `F`), so the value's mode (δ on/off) is the instance's (`load`'s), not the call's; "full δ" is the driver's `unfold1` loop (2.4) | `whd_stack` at `betaiotazeta` |
| `apply n P v args` | `apply F mr n G v args` (`ILLazyMachine.apply`), `None` on `Tbot` | `get_args`, `mk_clos (usubs_lift e)` |
| `unfold1 n P v : option (option value)` | probe P2's `unfold1` (NEW, 20 lines): at `Taccu (TAid g) args` with a body, `apply (slot g) args`; through `TAswitch`/`TAproj`/`TAfix` by re-running the frame on the unfolded scrutinee (`eval (Icase ci pars pr (Irel #|env|) brs) (env ++ [sc']) args`, `eval (Iproj p (Irel 0)) [sc']`, `apply fn (pre ++ r' :: args)`); PLUS (G6) the cofixpoint under a projection frame (`TAproj p` on the `ACofix` encoding: the body closure applied to the block's components, then the projection re-run); `Some None` when the bottom of the spine is rigid (no bodied atom, no cofix under proj), `None` on fuel | `unfold_ref_with_args` + `whd_stack`; `knr`'s `FCoFix` row under `Zproj` |
| `view P v` | probe P1's `vspine` (NEW, 15 lines) + the head cases: `Tblock`/`Taccu (TActor r)` ⇒ `HConstruct` + `FApp`; `Tclos` ⇒ `HLambda` (domain thunk, the nest as the body closure); `Tprod` ⇒ `HProd`; `Tfix`/`Tpap (Tfix) false` ⇒ `HFix` + `FApp` (bodies as closures `Tclos (nest of #|mfix| lams over fd_body) rho`); `TAid g` ⇒ `HLevel`/`HConst` by the table; `ASort`/`AInd` atoms ⇒ `HSort`/`HInd`; frozen `TAswitch` ⇒ `HCase` with the predicate names (G3; from the IL's `cinfo`/the branch contexts, or recorded by the front end); `TAswitch` on a relevant inductive ⇒ `FCase` with names; `ACofix` encoding ⇒ `HCoFix` (under `FProj` it is `unfold1`'s redex, no `HProjCoFix`) | `fterm_of`, `pure_stack` |
| `plug n P K v` | probe P1's `vzip` followed by the frames' re-run as in `unfold1` (NEW, shares its code) | `zip` + `knr` |
| `fast P v w` | V1's `vfast_eq`: structural equality of thunk code + environment (the ghost), `==`-free (NEW, 20 lines) | `fast_test`/`compare_under` |
| `decode P d v` | `trbw` + `il_to_tterm (tb_at (lp_tb P) (lp_ng P) (d - d0)) 0` (V2's device; spec only), answering `None` on an atom `≥ lp_ng P + (d - d0)` (G1) | `term_of_process` |
| `head P v` | the bottom of the accumulator nest (`vspine`'s head), M3 | the `hd` of `whd_stack` |
| `ctx_ok decls P Γ` | `∃ Δ, Γ = Γ0(P) ,,, Δ ∧ assumptions Δ` (`Γ0(P)` the loaded context and its `decls`, recorded in `prog`) | — |
| `holds Σ decls P Γ v t` | `ctx_ok decls P Γ ∧ ∃ δ, vrep_at P Γ δ v t ∧ decode P #|Γ| v = Some (trans t)` (V2's `vrep`, stated over `Σ`/`decls`: `twf` at the value's flags + a `tdec` that is the strict code of a typed term convertible to `t`) | — |
| `holds_clos Σ decls P Γ c Δ b` | "`c` is a closure (`Tclos` of `#|Δ|` lams) whose body under the levels of `Δ` holds `b`": the instance may define it by its consuming clauses | — |

### 2.3 The driver, function by function against `conversion.ml`

**The driver is WP-V4's block** (`lazy/theories/ValueDriverSound.v` Part 2:
`vreduce`, `vcompare`, `vtypes`, `vtelescope`, `veqappr`, `veqwhnf`,
`vfinal`, `vrigid`, `vneutral`, `vframes`, `vargs`, entry `value_compare`),
a functor over `VALUE_ENGINE` (proved sound for acceptance with exactly
the 36 driver assumptions, `lv-V4` 9ec7424f5); V1's `ValueDriver.v`
prototype is dropped (its singleton step reused the case's predicate as
the fields' motive, and it walked `tInd`/`tConstruct` arguments
unsaturated: V4 packet §4).  Extraction instantiates the functor with the
engine instance.  Budget-fuelled mutual block as the term driver, one
function per kernel function (names below are the kernel's; V4's are in
parentheses where they differ):

| value driver | kernel | Rocq4All driver it replaces | notes |
|---|---|---|---|
| `vcompare n Γv A s v1 v2` | `ccnv` | `template_compare_with` + `template_compare_step` | fast path: `fast P v1 v2` (`fast_decode` + `template_syntactic_sound`); `Sort.is_sprop s ⇒ Some true` (irrelevance by the TYPE's sort, deviation 2); then the full-δ head of the type `A` (`vreduce` = `whnf` + the `unfold1` loop): `HProd` ⇒ η both sides: `apply v1 [x]`, `apply v2 [x]` with `x := fresh P d` (`apply_holds` + `fresh_holds`), compare at `apply cod [x]` (`closure_enter_holds`) under `Γv ,, (na, dom)` (`holds_lift` for the sides); `HInd` with `template_eta_record` ⇒ record η through the constructor telescope (`vtelescope`, `closure_inst_holds` along the products) with `vproj p v` as the kernel's `eta_expand_ind_stack`; else `veqappr` |
| `veqappr n Γv v1 v2` | `eqappr` + `eqwhnf` | the head cases of `template_compare_step` + `template_compare_neutral_level` | `whnf` both (`whnf_holds`: heads modulo δ); `view` both; same flex key (`HConst c`/`HLevel l` at the bottom of the frames) ⇒ `vneutral` (heads + frames) and on `Some false` unfold ONE side by the oracle (`unfold1 = Some (Some _)`, `unfold1_holds`), loop; one side rigid (`unfold1 = Some None`, `unfold1_rigid`) ⇒ the full-δ loop on the other (the kernel's `unfold_full`), then `vrigid`; both rigid ⇒ `vrigid` |
| `vrigid` | `eqwhnf`'s rigid cases | `compare_heads` | `HSort`/`HSort` by `universes.(template_sort_compare)` (empty frames); `HProd`/`HProd` domains as types, codomains under a fresh level (`closure_enter_holds`); `HInd`/`HInd`, `HConstruct`/`HConstruct` by equality + instance oracle, then the arguments along the DECLARED telescope (V4's `vsplit_args`/`vtelescope`: `cumul_Ind`/`cumul_Construct` premises; never an unsaturated `tInd`); `HFix`/`HFix` by `template_compare_recursive_block` on the views (types, then bodies entered with `#|mfix|` fresh levels at the lifted types); `HCoFix` likewise; `HLambda` never meets a head here (η was done at the type); the driver head `HCase` (irrelevant): `vdriver_step` (2.5) then `plug` (`plug_holds`) and `vreduce` again, exactly E1's `engine_whnf_step`; anything else `Some false` |
| `vneutral n Γv (h1,K1) (h2,K2)` | `convert_stacks` | `template_compare_neutral_level` | heads: `HLevel l`/`HLevel l'` ⇒ `l = l'`; `HConst`/`HConst` ⇒ kername + instances; frames pairwise from the head outwards, the arguments of `FApp` at the head's inferred type (`vinfer` + `vapply_type`: the type's full-δ head, `HProd` ⇒ compare at `dom`, continue at `apply cod [arg]` by `closure_inst_holds`), `FCase` as the driver's case comparison (instances, telescope of parameters+indices, scrutinees at the inductive, return clauses entered with `#|pnames|` fresh levels as types, branches entered under their (assumption) contexts at the motive — let-bound fields: V5's scope), `FProj` by equality, `FFix` by comparing `fixapp` values then the hole |
| `vinfer n Γv v` | (none: the kernel is untyped) | `template_infer_step` | on `view (whnf true v)`: `HLevel l` ⇒ `Γv`'s type; `HConst c u` ⇒ `inject` of the declared type at `u`; `HInd`/`HConstruct` ⇒ declared types; `HSort s` ⇒ `tSort (super s)` injected; `HProd` ⇒ sorts; `HLambda` ⇒ a product by inferring the body under a fresh level; `HFix` ⇒ `dtype`; frames: `FApp` by `vapply_type`, `FCase` by the motive applied (`apply pred (pinv ++ [c])`), `FProj` by `inject (proj_type) (c :: params)`, `FFix` by the fixpoint's type applied |
| `vsort n Γv A` | — | `template_sort_step` | `vinfer`, `whnf true`, `HSort` |
| `vreduce n Γv v` | `whd_stack` with all δ + the driver's own step | `engine_whnf_step` | `whnf`, then `unfold1` until `Some None` (`unfold1_rigid`: the head is `whnf_s`, no δ-redex, no cofix under proj), then `view`; the driver head `HCase` at the bottom of the frames ⇒ `vdriver_step`, `plug`, again |

Budget: as the term driver, budget `S n` runs the engine at fuel `n` and
the sub-operations at `n`; the engine's fuel is the machine's depth fuel.
Oracle: `template_universe_comparison` as today plus an unfolding order
`kername -> kername -> bool` (default: newer declaration first, the
kernel's default `Conv_oracle` without user weights; deviation 3).

### 2.4 Forcing and the two flag sets

A thunk's suspension runs the machine at the flags captured at its
creation (`mkthunk n G p e` closes over `F` of the enclosing `eval`); a
thunk created inside a δ-off run forces at δ off.  So `whnf` has no δ
flag (v6): it is `force_val`, and the kernel's "full weak-head reduction"
is the driver's loop `unfold1` until `Some None` (`delta_loop`, prototype
`:964`; `unfold_full`, `:1647`).  Two instances of `VALUE_ENGINE` differ
only in `load`'s flags: `LazyValueM` (values built at δ off, lazy δ by
the loop) and `EagerValueM` (δ on: `whnf` already gives `whnf_s`,
`unfold1` is `Some None` at once); WP-V1 measures both through the same
functor.  Everything stays within `apply`/`eval`/`unfold1`; no new
machine rows.

### 2.5 The driver's one head on values, and v6's invariant

- Irrelevant case (`HCase`, singleton ι, `cumul_iota_irrel`): guard = the
  motive at the stored indices against the branch's declared type
  (`template_motive_application`/`template_branch_application` on values:
  `apply pred (pinv ++ [c])` vs `inject (branch type) (params…)`), decided
  by `vcompare` on types; result = the branch closure applied to the
  field values built as `make_projections` does (the FIELD's type as the
  motive, relevance `Irrelevant` — V4's finding 1 on V1's prototype),
  then `plug K` (`plug_holds`) and `vreduce`.  Reuses E1's
  `engine_focus_step_sound`/`engine_focus_stuck_whne` (term-level facts
  about `whne_s`, applied to the decodes).  V4's block answers `None`
  here today (LIMIT); it is V5's.
- Cofix under projection: no longer a driver head (G6): `unfold1` does
  it (`cumul_cofix_proj`, `cofix_projection_comparison_sound` as E1).
- **The invariant** (`holds`, `ctx_ok`, `holds_clos`, `ValueSpec.v` Part
  B): every value the driver carries is `holds P Γ v t` for the annotated
  term it stands for, at the driver's current context Γ (the loaded
  context plus the assumptions it entered, `ctx_ok`).  Produced by
  `load_holds`, `inject_holds`, `fresh_holds`; carried under binders by
  `holds_lift`; transformed by `whnf_holds`, `apply_holds`,
  `unfold1_holds`, `closure_enter_holds`, `closure_inst_holds`,
  `plug_holds`; descended into children by `view_holds` (with
  `view_means` for the terms); its `decode` is the term (`holds_means`).
  Rigidity of a head after the δ loop: `unfold1_rigid`; progress:
  `unfold1_progress`.
- **v6.2 (WP-V3 run 1's G8–G11, `WP-V2.md` §8):** `view_holds` now yields
  `view_of P Γ t h K (head P v)`, the kernel's `(hd, stk)` read against
  the ANNOTATED parent `t` (one rule per head/frame: `head_of`,
  `frames_of`, `case_of`, `block_of`), so the children hold the parent's
  own subterms (`holds_clos` at `[vass na sA A]`, `fix_context`,
  `case_predicate_context`/`case_branch_context`) — no "equal erasures ⇒
  convertible" anywhere; `head_holds` folded in; `plug_holds` takes
  `frames_of t0' K t'`.  v6.3 (review): `app_frame` (an unapplied
  inductive/constructor has no `FApp` frame), `holds_conv_ctx` (held in
  a convertible program context: V4's product case), `closure_subst_holds`
  (k-ary instantiation along a `subslet`; `closure_inst_holds` dropped
  as its k = 1 instance).  `inject_holds` takes `subslet Σ Γ ts Ξ` and
  `typing (Γ,,,Ξ) t T` (G10).  Totality is one clause, `load_total`, for
  the loaded goals relative to the load fuel, with `wf_local Σ Γ`
  (G8/G9); `whnf_total`/`apply_total` are gone (no verdict theorem
  consumed them).  **δ mode:** V3's instance is eager (every value built
  at δ on); the spec needs nothing more for a lazy (δ-off) instance —
  `holds` is abstract with the flags inside, `whnf_holds`'s `whnf_s +
  flex_head` and the `unfold1` clauses fit both — so `LazyValueM` is a
  second instance (V6) whose only new proofs are `unfold1`'s δ step and
  V2's `whnf_origin_at_off_full` as `whnf_holds`.  Whether it is needed
  is V1's measurement (kernel parity on real libraries came from lazy δ
  in il2's RC0; B2's rows may not show it).

### 2.6 Why v6 is satisfiable and not vacuous (the sanity check)

- **G5 excluded.** v5's `fresh_means` + `whnf_total` + VL1 at every
  context of the right length forced `O ≅ S O` (V2 §4).  In v6
  `fresh_holds` requires `ctx_ok decls P Γ`, and `ctx_ok` is produced only
  by `ctx_ok_load` (the LOADED context) and `ctx_ok_push` (one more
  assumption): the instance's `ctx_ok decls P Γ := ∃ Δ, Γ = Γ0(P) ,,, Δ ∧
  assumptions Δ`; `holds Σ decls P Γ v t := ctx_ok decls P Γ ∧ ∃ δ,
  vrep_at …` (v6.1: the predicates take `Σ`/`decls`, as V2's `vrep_at`
  does — G7; `view`/`plug`/`head` are stated on weak-head values only).  `[x := O]` and `[x := S O]` cannot both be `Γ0(P) ,,,
  Δ` with Δ assumptions (equal lengths force Δ = [] and the two contexts
  equal).  V2's theorems already take exactly this premise
  (`assumptions Δ`, `prog_at_ext`).
- **G4 excluded.** No clause quantifies over "every value whose decode is
  t": every operational clause takes `holds`, which the instance defines
  as V2's `vrep` (`twf` + a `tdec` that is the code of a typed term), the
  precondition of `force_val_sound`.  A dishonest thunk is not `twf`.
- **Not vacuous.** `load_total` + `load_holds` + `holds_means`: every
  typed problem loads into held values decoding to its sides;
  `whnf_total`/`apply_total` + `whnf_holds`/`apply_holds`: the operations
  answer and keep the invariant.  An instance with `holds := False` (or
  `ctx_ok := False`) cannot prove `load_holds` (resp. `ctx_ok_load`)
  unless `load` never answers, against `load_total`.  WP-V4's acceptance
  theorem needs, per its `Print Assumptions`, only `load_means`,
  `inject_means`, `fresh_means`, `whnf_origin`, `apply_means`,
  `unfold1_means` and the four GAPS: each has its v6 counterpart stated on
  `holds` (the port is `means → holds` in the invariant `vctx_ok` and the
  `lv_*` lemmas; the GAPS module disappears).
- **V2's instance satisfies what it proved**: `whnf_holds` ⇐
  `whnf_origin_at` (δ on) / `whnf_origin_at_off_full` (δ off), both
  returning the invariant; `load_holds` ⇐ `load_rep1` + `load_means1`
  (per goal); `holds_lift` ⇐ `vrep_weaken` + G1 on `vdecode` (the
  `tb_at` underflow fix, V3); `holds_ctx`/`holds_means` by definition;
  `whnf_idem`: `force_val` of a forced `twf` value is itself.

### 2.6 Fuel, answers, verdict theorems

Same three statements as E1 (`template_direct_verdict_engine`,
`_certified_agreement_engine`, `_fuel_consistent_engine`, `EngineDriver.v:520-560`)
for `isconv_template_direct_value L fuel Γ A s t u :=` (load `[A;t;u]`;
`vcompare`), with `L : VALUE_ENGINE`.  `None` = undecided (budget, fuel,
unsupported view), never a rejection.

---

## 3. Reused versus redone

| asset | status | how |
|---|---|---|
| A1/A2 machine + FixRel + `whnf_sound`/`apply_sound`/`eval_mono`/`eval_halts` | **reused as is** | every operation is `eval`/`apply`/`force_val` at one of two flag values; `unfold1`/`plug` re-run frames through `eval` of `Icase`/`Iproj` code and `apply` |
| B1 front end (`LazyFront`) | **reused**, small edits | goal LIST, hypotheses renumbered bottom-up, accumulator `leaves_at` (equality lemma to the old one so D2 stays) |
| B1 readback `trbw`/`il_to_tterm` | **reused** + one clause | levels `≥ ng` read back as `tRel`; `trbw` unchanged |
| C1 `red1t`/`origin_syntactic`, C2 `red1a_cumul`, C3 `acc_red1t`/`whnf_s_origin`/`head_ready_of_whnf_s` | **reused as is** | they are about Template/annotated terms at any context `Γ`; the value driver's binders are ordinary context extensions `Γ ,,, Δ` |
| D1 `LazyReflect` (`ired_trans`, `sn_cred_code`, `front_hyps`) | **reused** through a tables record at depth (`tb_d`) | V2: the leaf facts for level atoms (no body, `f_delta` false, `glob` unused); expected to be the `fo_leaf` cases of `leaf_ok` for atoms without bodies, which exist for assumption hypotheses today |
| D2 `LazyFrontFacts/Total/Env/Ok/Wf` (`front_ok`, `lazy_front_total`, `env_front_trans`, `pfrag_typed`) | **reused**, extended | goal lists (a conjunction over the goals); level renumbering is a bijection on atoms |
| D3 `LazyReadbackFacts/Whnf/Trans` (`trbw_sound`, `trbw_mono`, `trbw_total`, `ihnf`, `trbw_whnf_t`, `il_to_tterm_strip_trans`) | **reused** | `trbw` unchanged; `il_to_tterm'` agrees with `il_to_tterm` on level-free terms (one lemma) |
| D4 chain (`reduce_origin_proof`, `reduce_mono_proof`, `reduce_total_proof`) | **reused as the proof skeleton** of VL1/VL2/VL3 | the front-end facts come from `load`'s instead of `reduce_front`'s; the chain is restated at depth `d` |
| E1 `EngineDriver` spine lemmas (`engine_focus_step_sound`, `engine_focus_stuck_whne`, `whnf_s_split`) | **reused** | term-level, about `whne_s` of the decodes |
| E1 `TemplateConversionLevel*` (67 generic lemmas) | **partly reusable** | those about typing of the comparison's constituents (telescope origin `template_apply_type_telescope_origin`, readers' origins, `level_neutral_shape`) transfer as facts about decodes; those that compute the term-level step functions do not; V4 lists which |
| E1 block `TemplateConversionEngine.v` and the term-level verdicts | **kept as theorems**, not the product | the term-level driver remains the reference for differential tests and B2's "eold"/"elazy" rows |
| `LazyEngineM : LAZY_ENGINE` (M2) | **kept** | `LAZY_ENGINE` stays as reviewed; `VALUE_ENGINE` is the second interface |
| B2 harness (`lazy/bench/*`, copied here) | **reused** | one more side `evalue`; `BenchAll.v`/`BenchExtract.v` must point at E1's `engine_compare` (E1 review) — V1 |
| WP-V2 `ValueDepth.v`/`ValueOrigin.v` (`tb_at`, `front_ok_at`, `force_step`, `vrep`, `whnf_origin_at`, `whnf_origin_at_off_full`, `vrep_weaken`, `load_rep1`, `ired_mono_flags`, `iflex_flex`) | **reused as the instance of v6** | `whnf_holds`, `load_holds`, `holds_lift` with a thin wrapper (§4 V2') |
| WP-V4 `ValueDriverSound*.v`, `ValueDriverVerdict.v` (the block + acceptance soundness) | **reused as THE driver** | ported from v5 + GAPS to v6 (§4 V4') |
| **redone**: the driver's completeness, the extraction (E2 was never done) | V5, V7 | kernel-shaped, §2.3 |

---

## 4. Work packages

Each: one Opus run, builds with `opam exec --switch=plazy-dev -- make -j8
lazy` (and `make safechecker` if a safechecker file changes; prefer
`lazy/`), no `Admitted`, no new `Axiom` (the spec's are module-type
fields), a packet `lazy/gates/<WP>.md` (what was done, statements
verbatim, deviations, `Print Assumptions`).  Build seeding: rsync the
`.vo/.vok/.vos/.glob/.aux` from `../Rocq4All-value`, `touch -d @$(date +%s)`
everything, `configure.sh local` under the switch (`LAZY_PORT_PLAN.md`
WP-A1/D1 notes).  Never `destruct (reduce_front …)`/`lazy_front` in a
hypothesis (kernel stack overflow, WP-D4 review): use `reduce_inv`-style
interface lemmas; keep `LazyFront.closure`/`front_bound` opaque in proofs.

### WP-V1 (re-scoped, v6) — the speed milestone: the engine instance, V4's block extracted and measured (M1')

Deliverables: (a) `lazy/theories/ValueEngine.v`: the instance's
DEFINITIONS of §2.2 for v6 (`load` over a goal list, `inject`, `fresh`,
`whnf` = V2's `vwhnf`, `apply`, `unfold1 : … -> option (option value)`
with the cofix-under-projection step, `view` with predicate names,
`plug`, `fast`, `decode` through `tb_at`), as `Module Type VALUE_OPS`
parameters-only modules `LazyValueOps` (values built at δ off) and
`EagerValueOps` (δ on); no `Admitted` anywhere — the proof WPs add the
`<: VALUE_ENGINE` modules.  V1's own `ValueDriver.v` is DROPPED: the
driver is V4's block (`ValueDriverSound.v` Part 2), instantiated through
a `Module` functor application over an ops module (the clauses are
`Prop`/`Type` fields never computed: extraction needs the operations
only — package the ops as a module satisfying a `VALUE_ENGINE` whose
proof fields are `Admitted` ONLY in a throwaway `lazy/bench/` file, never
under `lazy/theories/`).  (b) `lazy/theories/ValueDriverTests.v`: E1's
`EngineDriverTests.v` shapes by `vm_compute` through V4's `value_compare`
(β, cofix under projection via `unfold1`, singleton = `None` today,
`Some true`/`Some false`/`None`) against the old block.  (c)
`lazy/bench/`: `BenchAll.v`/
`BenchExtract.v`/`harness.ml` pointed at E1's `engine_compare` (drop
lp-B2's `old_engine`, use `fun n Σ => template_whnf Σ universes n`) and
extended with sides `evalue` (V4's block over `LazyValueOps`) and
`evalue-eager` (over `EagerValueOps`), timing `load` apart from the
comparison; the same rows as B2 (all of `BenchRows.v`,
including the 2000-declaration `mr_*` rows inside Rocq and, if the
extraction now fits, extracted); medians of 7, `Gc.full_major`, verdict
agreement on every row, peak RSS, `Rocq lazy` column kept.  Cheap wins on
the path: `leaves_at` with an accumulator (`leaves_at_acc`, with the
lemma `leaves_at_acc = leaves_at` or a note that V3 proves it), the
environment translated once per problem (that is `load`), no engine call
on weak-head-shaped terms (no longer exists: the driver reads the view).
*Acceptance:* identical verdicts on every row (old / eold / elazy /
evalue / evalue-eager); `lazy/bench/RESULTS-value.md` with the table and
the split load / compare; **≥ 1x the old driver on every value row**
(mul30, mul100, map200, add200, fact8, share_beta, shared_let, church_*,
A1–A3, C1, C2, D, mr_*), and the ratio to Rocq's `lazy` per row; an
explicit list of rows below 1x with the profile's top symbols (perf, as
B2).  *Reviewer:* same extracted driver code on all sides and it is V4's
block (no second driver); the value driver's verdicts on the undecided
pairs are `None`; the oracle default is the kernel's; the δ-eager/lazy
difference is reported per row; no readback in the measured path (grep
the extracted driver for `trbw`/`il_to_tterm`: absent); rows that V4's
block answers `None` on (LIMITs: case/proj/fix frames, fix blocks, the
singleton step) are listed, not hidden.  *Estimate:* 2–3 days.  Depends
on: V4's block (`lv-V4`), the v6 spec.

### WP-V2 — DONE on `lv-V2` (9277d8869), to be wrapped for v6 (V2', ≤ 0.5 day)

V2 delivered `ValueDepth.v`/`ValueOrigin.v` (packet `lazy/gates/WP-V2.md`):
`whnf_origin_at` (δ on, `whnf_s`), `whnf_origin_at_off_full` (δ off,
`whnf_s + vflex_head`), `load_rep1`/`load_means1` (one goal),
`vrep_weaken`, `tb_at`/`front_ok_at`, `ired_mono_flags`, `iflex_flex`;
driver-set axioms only.  **V2' (with V3):** define the instance's
`ctx_ok`/`holds` (§2.2), derive `whnf_holds` from the two theorems
(unpack `holds`: the `∃ δ` picks the theorem), `load_holds` from
`load_rep1`+`load_means1` over the goal list (per goal), `holds_lift`
from `vrep_weaken` + G1 on `vdecode` (make `tb_at`'s `tb_atom_of` send an
atom `≥ ng + k` to a leaf that `il_to_tterm` does NOT read back, so that
`decode` is `None` there), `holds_ctx`/`holds_means` by definition,
`whnf_idem`, `fresh_holds` (`tb_at_level` + `twa_id`), `ctx_ok_load`/
`ctx_ok_push`.  The original V2 text follows for the record.

`lazy/theories/ValueOrigin.v`: VL0a (`load_means`), VL1 (`whnf_origin`
for both `delta`), the tables-at-depth device: for a context `Γ ,,, Δ`
with `#|Δ| = k` binder levels, a tables record `tb_d` whose `tb_atom
(AHyp j)` is the level atom (the hypotheses of `Γ` and the `k` binders
read as `AHyp` by `trans_at`), with `front_ok` for it (D2's `leaf_ok` for
atoms without a body: `fo_leaf`'s assumption case), so that D1's
`ired_trans` and D3's `il_to_tterm_strip_trans`/`trbw_whnf_t` apply
verbatim; `ired` monotone in flags (`ired_mono_flags : (forall g, f_delta
F g = true -> f_delta F' g = true) -> … -> ired F t u -> ired F' t u`, by
induction on `cred`/`ihead`) for `delta = false`; D3's `ihnf` with δ-off
atoms yields `flex_head` (a `whne_t`-like lemma: the IL head normal form
at δ off is `whnf_t` or has a δ-atom at the bottom).  *Acceptance:*
`load_means` and `whnf_origin` with `VALUE_ENGINE`'s statements verbatim
(instantiate the module type's section with the definitions of V1, or
with their own copies if V1 is not merged yet — the definitions are fixed
in §2.2 and the probe); `Print Assumptions` ⊆ the driver set.
*Reviewer:* no change to `lazy/il2`; D1/D3 files untouched or edits
listed; `tb_d`'s hypothesis facts are stated, not assumed (no new
`Axiom`); the `delta = false` case does not weaken `whnf_s` for `delta =
true`.  *Estimate:* 3–4 days (two runs: (i) the device and `delta = true`,
(ii) `delta = false`).  Depends on: the spec; V1's definitions (copy if
needed).

### WP-V3 — the remaining v6 clauses, and the instance modules

`lazy/theories/ValueOps.v`, on V2's `vrep` as `holds`: `inject_holds`
(D2's `tbl_mem`, `load_rep1`'s thunk argument), `apply_holds`
(`apply_sound` through V2's `force_step` core, the witnesses' congruence
along the spine), `closure_enter_holds`/`closure_inst_holds` (G2: the
instance's `holds_clos` as "`Tclos` of `k` lams over a body whose `tdec`
is the strict code of `b` under the levels": `apply_sound` + `td_clos` +
`dsubst`; for the view's case predicate/branch closures and fix bodies
the view BUILDS the closure from the frame's IL code and environment —
V3 fixes the construction so that its `tdec` is right), `unfold1_holds`
(`ih_delta` at the blocking position + `apply_sound`/`eval_sound` for the
frame re-run — "re-running a frame on an `ired`-reduct of its scrutinee
gives an `ired`-reduct", by `cred`'s congruences; the cofix case by
`rt_cofix_proj`'s origin as E1's `cofix_projection_comparison_sound`),
`unfold1_rigid` (V2's `ihnf_nodelta_split` + `canon_whnf_ihnf`, and "the
instance declines only when no bodied atom/cofix-proj is at the bottom"),
`unfold1_progress`, `view_means` (equational on `trbw`: `vspine`/`vzip` as
the probe, G3's names), `view_holds` (subvalues of `twf` are `twf`; the
child's `tdec` is the parent's subterm; `trbw_sound`), `plug_holds`,
`fast_decode`, the mono clauses (`eval_mono` + `trbw_mono`), the total
clauses (D2's totality over goal lists, `eval_halts`), `leaves_at_acc =
leaves_at`.  Then `Module LazyValueM <: VALUE_ENGINE` and `EagerValueM <:
VALUE_ENGINE` (transparent ascriptions, as D4's review required) over
V1's ops with V2' wrappers.  *Acceptance:* every `VALUE_ENGINE` field
proved, both modules type-check; `Print Assumptions` ⊆ the driver set;
no clause weakened (statements verbatim).  *Reviewer:* `view_means` is by
computation on `trbw`'s clauses; `holds_clos`'s instance is not
circular with the driver (it mentions `apply`, never `value_compare`);
`unfold1_rigid`'s "declines only on rigid" is proved, not assumed.
*Estimate:* 4–5 days (two or three runs: (i) `inject`/`apply`/closures,
(ii) `unfold1`'s three clauses, (iii) `view`/`plug`/`fast`/mono/total +
the modules).  Depends on: V1's definitions; V2'.

### WP-V4 — DONE on `lv-V4` (9ec7424f5) for v5 + GAPS; port to v6 (V4', 1–2 days) then the LIMITs (V4'')

V4 delivered the block and `template_direct_acceptance_sound_value` /
`template_direct_verdict_value` (the latter under V5's rejection
hypothesis) with exactly the 36 driver assumptions plus the functor
fields (packet `lazy/gates/WP-V4.md`).  **V4' (port):** drop
`VALUE_ENGINE_GAPS`; the invariant `vctx_ok` and the `lv_*` facts carry
`holds` instead of `means` (then `holds_means` where a decode is read);
`decode_lift` → `holds_lift`; `apply_closure_means` →
`closure_enter_holds`/`closure_inst_holds` (the fresh-entry form derives
the old statement with `fresh_holds` + `holds_lift`); `view_means_x` →
`view_means` (G3 is in `decode_case` now) + `view_holds` for the
children's `holds`; `whnf delta` → `whnf` + the `unfold1` loop with
`unfold1_rigid` at its exit (`vreduce`); `unfold1 : option (option _)`;
`fast` + `fast_decode` for the value fast path.  *Acceptance:* the two
theorems with the same 36 assumptions and no second functor parameter.
**V4'' (LIMITs, after V4'):** `FProj`/`FCase`/`FFix` frames, `HFix`/
`HCoFix` blocks (`closure_enter_holds` with `fix_context`), the singleton
step (`plug_holds`, `make_projections` as the rule), consecutive `FApp`
frames normalised, `HInd`/`HConstruct` with arbitrary frames.
*Estimate:* 3–4 days.  *Reviewer (both):* the functor never unfolds `L`'s
parameters; no `decode` in the extracted block; the oracle quantified.

### WP-V5 — driver completeness and fuel consistency

`ValueDriverComplete.v`: `Some false ⇒ ¬ cumulSpec0` (discharging V4's
`rejections` hypothesis: E1's `template_direct_certified_agreement_engine`
shape, under `DeepNormalizationIn` as today) and
`template_direct_fuel_consistent_value`, a corollary of the verdict and
agreement theorems (two decided answers to one typed problem are both
true-iff-convertible), as E1's `template_direct_fuel_consistent_engine`
is — not a use of the mono clauses (which remain for the engine's own
account).  **LIMIT (spec v6.3, C4):** case contexts with lets
(`case_branch_context` with let-bound `cstr_args`, `case_predicate_context`
with let-bound `ind_indices`) cannot be entered by `closure_enter_holds`
(assumption-only) and Rocq4All has no `expand_lets` conversion lemma for
another clause; the value driver answers `None` on such cases (the term
driver handles them via `inst_case_branch_context`).  Recorded as a
LIMIT, not a clause; V1 reports the rows it hits.  The δ-lazy
loop's completeness: a `Some false` is issued only on two heads on which
`unfold1` answered `Some None`, i.e. two `whnf_s` heads with no δ-redex
and no cofix under projection (`unfold1_rigid`), the case the term-level
proof handles; `unfold1_progress` + `whnf_total` show the loop reaches
them at some fuel.  Branch contexts with let-bound fields (out of
`closure_enter_holds`'s scope) are handled here: either a clause for
let-contexts (the closure binds them itself) or the kernel's
`esubst_of_context` on the term side.  *Acceptance:* the two theorems,
same axioms.  *Estimate:* 3–4 days.  Depends on: V4', the spec.

### WP-V6 — refinements by the numbers (conditional)

From V1's table: (a) δ write-back (il2 C291: the kernel's `Zupdate`;
here a `CELL` next to `Thunk` with `get/set` and the law "the written
value is an `ired`-reduct of the cell's decoding", threaded through
`unfold1`; VL1c's statement unchanged) — only if V1 shows a row where the
lazy-δ side loses to the old driver because of re-unfolding; (b) a session
across problems (il2 `TransSession`, the `G_δ` slots per Σ) — only if
`load` dominates on the `mr_*` rows; (c) right-to-left spines (C293) and
the fast test on thunk code+env — free, in V1 already; (d) lazy
translation of codes (C298: EAGER 0.85x vs 0.74x) — only if `load`
dominates on small problems.  *Acceptance:* each item measured before and
after, on B2's rows; proofs updated or the item dropped.  *Estimate:*
2–4 days per item.  Depends on: V1's numbers (M1'), V3 for the proofs.

### WP-V7 — extraction of the verified value driver (E2's role)

`lazy/extract/`: the verified `isconv_template_direct_value LazyValueM`
extracted with B2's directives (`Thunk` as `Lazy.t`, numerals as `int`,
the `Tthunk` ghost kept), `TRUSTED.md` as E2 planned, B2's benchmarks
re-run on the verified build (same numbers as V1 within noise: same
code).  *Estimate:* 1–1.5 days.  Depends on: V3, V4.

### Later: the VM

Unchanged from `LAZY_PORT_PLAN.md` Phase V, except that `VM_ENGINE`'s
`decide` gets a value-level twin: the VM's strict readback compares
against `decode` of the lazy value (`eqE` modulo annotations) — the
completeness on its fragment (V3/V4 of the old plan) is then stated on
values.  Not planned here.

### Reviewer checklist (every WP)

- `grep -n "Admitted\|admit\." lazy/theories/*.v lazy/il2/*.v` empty;
  `grep -n "^Axiom\|^Parameter"` outside `EngineSpec.v`/`ValueSpec.v`
  empty.
- `EngineSpec.v` unchanged; `ValueSpec.v` unchanged unless the WP says so
  (then the change is re-reviewed as a spec change).
- `Print Assumptions` as the WP states; statements verbatim in the packet.
- `lazy/il2` unchanged (diff against `lazy-port`), or the edits listed.
- For V1: same extracted code on all sides; medians not best-of; the
  verdict column complete.

---

## 5. Schedule (2–3 executors)

```
(v6, 2026-10-21; V2 and V4 done for v5)
now ──┬─ V1 engine ops + V4's block extracted + bench [M1'] ──▶ V6 (by the numbers) ─┐
      ├─ V2' wrap + V3 remaining clauses ──▶ LazyValueM/EagerValueM ───────────────┼─▶ V7 extraction
      └─ V4' port to v6 ──▶ V4'' LIMITs ──▶ V5 completeness ───────────────────────┘
```

- **Wave 1 (start now, three worktrees from `lazy-value` at the v6
  commit):** V1 (needs V4's block: merge `lv-V4`'s files or read them;
  the ops modules are V1's), V2'+V3 (one executor; V2's files merged
  from `lv-V2`), V4' (port; `lv-V4`'s files merged).
- **Wave 2:** V4'' (LIMITs), V5 (after V4'), V6 (from V1's table).
- **Wave 3:** V7 (after V3 + V4'').
- Critical path: V3 (4–5 days) → V7; in parallel V4' (1–2) → V4'' (3–4)
  → V5 (3–4).  Total remaining ≈ 15–20 agent-days plus reviews; **M1'
  (the measured block) at day 2–3 of wall time.**

---

## 6. The speed milestone — what WP-V1 must answer

1. Per row: old / eold / elazy / evalue-lazy / evalue-eager (ms, medians),
   the split load / compare, `Rocq lazy`.  Target ≥ 1x old on every value
   row; report every miss with a profile.
2. Is lazy δ worth it on this corpus (evalue-lazy vs evalue-eager)?  On
   il2's corpora it decided whole-library parity; B2's rows are mostly
   closed computations where it may not show.  Keep both knobs.
3. Does `load` dominate on the `mr_*` rows (2000 declarations)?  Decides
   V6 (b)/(d).
4. Memory: peak RSS and `Gc.allocated_bytes` per row (B2's columns); the
   ghost kept.
5. Verdict agreement on every row including the undecided pairs and the
   non-convertible ones.

---

## 7. Probe results (verified, `lazy/bench/ValueProbe.v`, `vm_compute`, 2026-10-20)

All by `vm_compute` in one Rocq process (`lazy/bench/ValueProbe.v`; the
log is the compile output).  Machine depth fuel 100000 (a suspension
inherits the fuel of its creation, so a numeral of n layers needs > n:
fact8 failed at 20000), old-driver budget 65536, unary.  Same evaluator
on every side, so the ratios are meaningful, the absolute times are not
(bytecode, not extracted OCaml).

**P1 — the kernel view on il2 values** (verified): `vspine` flattens the
accumulator nest into the kernel's `(head, stack)` (frames `Zapp`,
`ZcaseT`, `Zproj`, `Zfix` from `TAswitch`/`TAproj`/`TAfix`), `vzip` is
`zip`; **lemma `vzip_vspine : vzip (fst (vspine v acc)) (snd (vspine v
acc)) = vzip v acc`, Qed** (10 lines, `fix` on the value).  So `view`
and `plug` are definitions on the existing `tvalue`, no new constructor.

**P2 — lazy δ on il2 values without readback** (verified, `p2_ok`): the
existing machine run at `nodelta (lp_F P)` (every slot an accumulator,
`tlink_slot`'s else branch) on `Nat.mul 30 30` stops at the atom `mul`
applied to two blocks; a 20-line `unfold1` (the slot's δ-off value
applied to the arguments, frames re-run by `eval` of the `Icase`/`Iproj`
code on the unfolded scrutinee, `apply` of the fixpoint on the unfolded
recursive argument) gives the atom `add` applied (a different atom), and
a second step a constructor.  The kernel's `whd_stack` at `betaiotazeta`
+ `unfold_ref_with_args`, with il2's `eval`/`apply` only.

**P3 — η / binders on values** (verified, `p3_ok`): the closure `fun x
=> Nat.add x 0` applied to a fresh level `Taccu (TAid (lp_ng P + 0)) []`
evaluates its body under the variable: the view's head is the level,
the frames are its empty `Zapp`, the `Zfix` of `Nat.add` stuck on it and
`Zapp [0]`.  No machine change; irrelevance needs nothing here (decided
by the type's sort in the driver).

**P4 — speed, a 30-line value comparator against both term drivers**
(verified; `run_value` = `load` of `h l r` under one hypothesis, `whnf`,
then constructor blocks compared field by field with forcing —
`convert_stacks` on `FConstruct`, nothing else):

| row | load | value (load + compare) | old driver | term engine driver (elazy) |
|---|---|---|---|---|
| mul30 | 0.075 s | **0.084 s** | 2.08 s | 39.8 s |
| mul30_neq | | `Some false` ✓ | | |
| add200 | 0.051 | **0.054** | 17.9 | |
| share_beta | 0.132 | **0.302** | 2.13 | |
| zmul | 0.020 | **0.021** | 0.039 | |
| rev10 | 0.021 | 0.022 | 0.009 | 1.01 |
| map200 | 1.66 | 1.75 | 0.26 | |
| fact8 | 42.3 | 45.5 (`Some false`, see below) | `None` in 59 s (budget) | |

Reading: with the term boundary gone the comparison itself is 9 ms on
mul30 (old 2080 ms: **25x**; elazy 39800 ms: **470x**), 3 ms on add200
(old 17 900 ms), 170 ms on share_beta (old 2130).  Where the value side
is slower (rev10, map200, fact8) it is ALL `load`: 1.66 s of 1.75 on
map200, 42 s of 45 on fact8 — B2's bottleneck 2, the quadratic
`leaves_at` on a right-nested literal value (40320 layers for fact8; the
old driver reads such a literal in place).  That is the cheap win WP-V1
takes first (accumulator `leaves_at`); it is on the path, not a design
question.  fact8's `Some false` from the 30-line comparator is under
diagnosis (FactProbe, below); the engine's own answer on `fact 8` by
`LazyEngine.reduce` is checked there.

**fact8's `Some false`** (open, not blocking): a chain walk of the value
(scratch, not committed) was stopped by the machine's memory pressure
before it answered; the working hypothesis is
the depth fuel along the 40320-layer spine (a suspension inherits the
fuel of its creation, several units per layer: 100000 is not enough),
i.e. `Tbot` inside the value, which the 30-line comparator reports as
`false` where the real driver answers `None` (fuel).  Either way it is a
fuel question of the probe, not a shape the design cannot handle; V1's
harness runs with the extracted `int` fuel.

---

## 8. Departures from the references, with reasons

From Rocq's kernel:
1. **No `FLIFT`/`Zshift`/`Zupdate`.**  Values carry no lifts (levels for
   binders, closures for the rest) and the sharing the update marks give
   is the thunk's (`Lazy.t`); the kernel's `fast_test` on `FCLOS` is
   available on thunks' ghost code+env.
2. **No relevance marks.**  Rocq4All's conversion is typed: proof
   irrelevance is `Sort.is_sprop` of the common type's sort
   (`template_compare_with`), η is the typed product step, record η the
   type's inductive — all decided before heads are compared, so `whnf`
   needs no `FIrrelevant`/`skip_irrelevant_stack`/`irr_flex`, no
   `eta_expand_stack` at head-compare time, and no λ/λ case.  (The kernel's
   typed mode, `get_ref_mask`, is the same idea for constants' arguments.)
3. **The unfolding oracle is the driver's parameter**, not the engine's;
   any order is sound (VL1c); default = the kernel's default order.
4. **FixRel** (user decision Q1): no unfolding on an irrelevant recursive
   argument; the kernel has no such rule.
5. **No `FCaseInvert`**: Rocq4All's `cumul_iota_irrel` is the driver's
   singleton step on `HCase`.
6. **Cofixpoints inert**, unfolded by `unfold1` under a projection only
   (Q2, G6); the kernel unfolds under case too, which Rocq4All's theory
   forbids ("Case analysis forbids CoFinite scrutinees").
6'. **`whnf` has no δ flag** (v6): il2's thunks force at the flags of
   their creation; the kernel's `whd_stack` with all δ is the driver's
   `unfold1` loop (`unfold1_rigid` at its exit).
7. **Typed argument comparison** (`convert_stacks` compares all arguments
   by `ccnv CONV`): Rocq4All compares at the declared/inferred product
   types (needed for SProp arguments and for the spec's typed
   congruences); kept.

From il2 (`il2proto.ml`, DESIGN §43, PLAN-verify-conversion):
8. **Hypotheses are B1's `AHyp` atoms read through V2's tables-at-depth
   `tb_at`** (no renumbering after all: V2 §3), binder levels are atoms
   `≥ lp_ng`; not the prototype's `ALevel`/`ARelDef`/`VIrr` constructors:
   no new `tvalue`/`tatom` constructor, so `ILLazyMachine`/`ILLazySound`
   stay untouched (the port's rule since A1).
8'. **The invariant is abstract in the interface** (`holds`, v6): il2's
   goal-C plan states `conv_sound` on `tdec`/`twf` directly; here the
   driver's proofs never unfold the instance (V4 is a functor).
9. **No δ write-back in v1** (C291 made it v1 for il2 on stdlib): B2's
   corpus is not stdlib; measured in V1 (lazy vs eager δ, and re-unfolding
   counts), promoted to V6 (a) only on a loss, il2's own rule (plan §6 (b)).
10. **Fuel, not well-founded recursion**: Rocq4All's driver is fuelled
    (`None` = undecided) and its verdict theorems are stated so; il2's
    goal C aims at a total `conv` under `NormalizationIn`.  Totality of
    the operations (VL3) is kept so that a later fuel-free driver can be
    built on the same spec.
11. **Weak-head `decode`** (D3's `trbw`), not il2's strong `trb`.
12. **Typed driver** (Rocq4All's `cumulSpec0` at a type), not il2's
    untyped `cumulK` with relevance/universe oracles.

---

## 9. Open questions (none blocking the first wave)

- Q-V1: oracle default — the kernel's `Conv_oracle` default compares
  declaration age via `Constant.t` order; here declarations are a list,
  "later in Σ unfolds first" is the natural reading.  V1 picks it; the
  verdicts are order-independent.
- Q-V2: whether `inject`'s leaf check should decline (as planned) or
  `load` should preload all of Σ's declaration types (eager translation of
  every declaration: simpler proofs, more load time on big Σ).  V1
  measures the `mr_*` rows both ways if cheap; otherwise decline.

## WP-V4 notes

(Executor's record. The packet is `lazy/gates/WP-V4.md`.)

1. **Spec v5 is not enough for driver soundness.** Three clauses are added as
   the second functor parameter `VALUE_ENGINE_GAPS (L)` and are proposed for
   spec v6:
   - G1: `decode` weakening.
   - G2: applying a view's closure.
   - G3: a corrected case decoding. v5's `decode_case` has `pcontext := []` and
     `preturn :=` the λ-nest, so `view_means` is unprovable on any typed case;
     **WP-V3 must not try to prove v5's `view_means` as stated**.

   G6 is also needed: no operation unfolds a cofixpoint. `plug_means` has the
   G3 problem too.
2. **WP-V1's driver is not over `VALUE_ENGINE`.** Its uncommitted
   `ValueDriver.v` uses `vfast_eq`, `vthunk`, `Taccu`-building, `vview`/`vhd`
   and the atom tables. The functor proves a block with V1's shapes, written on
   the interface (packet §4 table). To verify V1's code, make it an instance of
   this block, or add the missing operations to the spec, with clauses.
3. **Soundness finding in V1.** `vcase_step`'s projections reuse the case's
   motive, where `make_projections` uses the field's type at relevance
   `Irrelevant`. The reduct is not the rule's reduct.
4. **Inductive and constructor arguments** walk the declared telescope. PCUIC
   nodes are saturated, so the arity-spine with `cur` has no typed meaning.
5. **Result.**
   - Acceptance soundness for any oracle, with E1's 36 axioms plus the `L`/`X`
     fields.
   - The `template_verdict` form takes V5's rejection theorem as a hypothesis.
6. **Remaining.**
   - run ii: `FProj`/`FCase`/`FFix` frames, `HFix`/`HCoFix` blocks;
   - run iii: the singleton step (with `make_projections`' motives) and the
     cofix step (needs G6).

   Each extension replaces a LIMIT `None` in the block and adds a case to
   `lv_frames`/`lv_neutral_step`.

## WP-V1 notes

Branch `lv-V1` (worktree `../Rocq4All-v1`, from `lazy-value` e26151911;
merged: lazy-value 8cca364bb (spec v6.3), lv-V4 b26f00ae1).  PROTOTYPE,
definitions only, unverified; numbers in `lazy/bench/RESULTS-value.md`,
packet `lazy/gates/WP-V1.md`.

**What was built (final shape, after the 2026-10-21 redirection: the
deliverable is the ENGINE, the driver is V4's block).**
- `lazy/theories/ValueEngine.v`: the engine's definitions — `vload` (goal
  list, linear `leaves_acc`, δ closure extended by declared types,
  lazy/eager mode, memoised δ-off slots, a δ-on table, memoised declared
  types and declarations), `vinject`/`vinject_at` (leaf-checked `trans_at`;
  free indices = the context's levels), `vfresh`, `vapply`, `vwhnf`,
  `vunfold1` (one δ-off step at the blocking atom, frames re-run),
  `vunfold_on` (δ-on full weak head from the blocking atom), `vview`
  (`vspine`), `vplug`, `vfast_eq` (code + environment restricted to the
  code's free variables), `vdecode` (spec only, not extracted).
- `lazy/theories/ValueEngineView.v`: the v6.1–v6.3 shapes — `view` in
  `vhead`/`vframe` (case frames with `pnames`), `head`, `unfold1 : option
  (option value)` (δ, else cofix under projection, else rigid), `plug`,
  `fast`; `Module Type VALUE_OPS` (= `VALUE_ENGINE`'s operations) and the
  modules `LazyValueOps` (the kernel's lazy δ), `EagerValueOps`,
  `LazyOnValueOps` (prototype extension: `unfold1` = δ-on full weak head).
  V3 can ascribe `LazyValueOps` (+ invariant and proofs) to `VALUE_ENGINE`.
- `lazy/bench/BenchV4Block.v`, generated by `gen_v4block.py`: V4's block
  (`ValueDriverSound.v` Part 2) VERBATIM in a functor over `VALUE_OPS`.
  Not the functor application itself: a `VALUE_ENGINE` module packaging
  the clauses as throwaway axioms does not extract ("prod has a Prop
  instance": `spec_env`/`origin`).  The block's text is identical at
  9ec7424f5…b26f00ae1 for the v6 shapes (regenerated, `diff` empty).
- `lazy/theories/ValueDriver.v`: WP-V1's first driver, kept as the
  measured PROTOTYPE EXTENSION (`evproto`) of V4's block: fast test,
  projection/case/fixpoint frames (fast test on the blocks), the two driver
  heads (the singleton step only without fields, after V4's review found
  that the field projections reused the case's motive), cached
  declarations.  After the review its inductive/constructor arguments walk
  the declared telescope.  `ValueDriverTests.v` tests it (lazy/eager/old
  agree).
- `make lazy`: everything WP-V1 adds builds; `ValueDriverVerdict.v` (V4's
  WIP at b26f00ae1 on v6.3) does not, which is V4's.

**Deviations from the kernel (conversion.ml/cClosure.ml).**
1. Lazy δ is the kernel's on the head: δ-off machine runs, flex/flex with
   the same key compares stacks first, then ONE side is unfolded by the
   default oracle (`dep_order` at `l2r = false`: a let-bound variable first,
   otherwise the right side), flex vs rigid is fully reduced.  The full
   weak head ("conversion to a rigid term", `whd_stack all`) is a δ-ON
   machine run from the blocking atom (`vunfold_on`, slots of a δ-on
   table): the suspensions it creates force at δ on later, where the
   kernel would force them at the flags of the later call (13).  Without
   it, fact8 took 657 ms instead of 68 ms (driver-level unfolding per
   layer).
2. A program has ONE mode for all its values (a thunk captures its flags):
   lazy (δ off everywhere, the kernel's) or eager (δ on, the plan's knob;
   `vunfold1` always declines).
3. No δ write-back (il2 C291; V6 (a)): `vunfold1` returns the new value.
4. No `Zupdate`/lifts (values carry levels and closures) — as planned.

**Deviations from il2 / the plan.**
5. Hypotheses stay B1's `AHyp j` atoms (level `#|Γ|-1-j` in the view);
   binders are atoms `ng + k` (plan §2.1 renumbering not needed to run).
6. The δ closure also follows declared TYPES (constants' types, an
   inductive's arity/contexts/constructor types/projection types; the
   inductive of every constructor, case and projection leaf), so the
   driver's type reading finds its leaves; `vinject` still checks every
   leaf against the tables and declines (`None`) otherwise (Q-V2: decline,
   with the types preloaded).
7. Declared types are injected once per program (memoised per atom and per
   constructor entry); declarations are cached per atom/entry.
8. The fast test reads the thunk's ghost code and environment: the ghost
   must stay in the extraction (`Extraction Implicit Tthunk` impossible
   while the fast test exists).
9. Bench extraction: `bytestring.String.compare`/`eqb` test physical
   equality first (Rocq's `KerName.equal` does); same answers, applied to
   every side.  The harness has `ROCQGC=1` (Rocq's `set_gc_policy`).

**fact8.**  The probe's `Some false` was the probe's 30-line comparator,
not a property of values: `vconv_nf`'s fuel case is `| 0 => false`, and with
three fuel units per constructor layer 40320 layers need ~121k > `cmp_fuel =
100000`.  `fact 8 = 40320` is convertible (Rocq: `Eval vm_compute` = 40320;
the old driver extracted answers `Some true` in 4.8 s, lp-B2 and here).  The
value sides all answer `Some true` on fact8 and `Some false` on fact8_neq
(RESULTS-value.md); no wrong verdict.

**Answers to §6.**  See RESULTS-value.md §"Answers".
7. **Porting to spec v6** (`holds P Γ v t`, coordinator heads-up after the
   run). The proofs touch `means` only through the toolkit of
   `ValueDriverSound.v` Part 1 and through `vctx_ok`, so the port is
   mechanical:
   - Make `vctx_ok`/`lv_*` take `holds` where they now take `L.means`.
   - `means_lift`/`means_fresh` become `holds_lift`/`fresh_holds`.
   - The entry point uses `load_holds`.
   - Every clause use (`whnf_origin`, `apply_means`, `inject_means`,
     `unfold1_means`, `view_means_x`, `apply_closure_means`) produces and
     consumes `holds`. `holds_means` gives the `decode` equation where the view
     inversions need one.
   - G1 disappears into `holds_lift`. G2 and G3 must still be in v6.

### WP-V4' notes (port to v6, `lv-V4` be71ab191)

1. **Port done.** The packet header in `lazy/gates/WP-V4.md` lists the clauses
   used. Print Assumptions = the 36 driver assumptions plus the
   `VALUE_ENGINE` fields only.
2. **Spec remarks from the port:**
   - `inject_holds` needs the injected term's typing. It is available at
     every use: telescope types, record projections, constant types.
   - `vprod_clos_any` is needed for the right product codomain. It is
     entered under the LEFT binder, through `view_holds`' freedom in `Δ`.
   - The fast test needs `template_syntactic_sound`'s context
     (`hComparison guards compatible`) inside the block's proof.
3. **V4'' remainder** (not started): see the packet header.

### WP-V4'' notes

1. **Done.** Generalised frames (with the frame-decode inversion),
   projection frames, `vnorm`, inductive/constructor heads on normalised
   frames, fix/cofix blocks (with `head`), and the M1/M2 port. The packet
   header has the list.
2. **G8 (spec).** Case frames and the singleton step need a k-argument
   closure instantiation clause (the motive at `indices ++ [c]`); see the
   packet. They answer `None` until then.
3. **For the block's users** (V1's benchmark, V5):
   - `vfinal`/`vrigid`/`vneutral` take values.
   - Heads compare on `vnorm`ed frames.
   - The level head's `cur` is `inject [] (tRel …)`.
   - The projection's `cur'` is `inject [cur] (tProj p (tRel 0))`.
