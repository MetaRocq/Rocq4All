# WP-KP plan: kernel parity for the verified value engine

Branch `lv-KP` (worktree `../Rocq4All-kp`, from lv-V67 @ 20d8ae3ea = lv-V7 +
V6a + fixes 2/3; the executors start from the MERGED state below).  Switch
`plazy-dev`.  Planner: Fable, 2026-10-22.  Executors: Opus (three branches);
reviewer: Fable.  Nothing is pushed.  Input: the attribution
`lazy/gates/perf/REPORT-rocq-kernel.md` (committed with this plan).

Goal (user): the verified value engine as the checker's conversion
(`checker.exe --engine=lazy|eager`, bench sides `vlazy`/`veager`) from 3–8x
behind Rocq's kernel conversion to ~1–1.5x.  Binding: the final statements
(`unified_main_bounded_sound` byte-identical, `template_direct_verdict_lazy/_eager`)
and assumptions (36 / 40 / 41 for `run_checker_*`) unchanged; no new trusted
extraction directive; fuel consumed by matching only, no bounds, no fuel
search; proofs, not hypotheses; close to the kernel (`kernel/conversion.ml`,
`cClosure.ml`) and il2, deviations justified.

**Base for execution.**  lv-V67 (fixes 2, 2b, 3: 4394f4fff) with lv-V7-front
(fix 1, 2592fbeb6) and lv-V7-decl (WP-FFix, 1b37b5652 + its packet commit)
merged in.  Step 0 of branch A does the merge into `lv-KP` (expected
conflicts: `lazy/bench/_build` and `extracted/` — regenerate; LazyFront.v
between fix 1 and WP-FFix is already linear).  Everything below is written
against that state; line numbers are lv-KP @ 20d8ae3ea unless marked.

## 0. Findings the plan rests on

F1. **What the report measured and what KP targets.**  The report profiles
the PROTOTYPE (`evalue-on`, int build, ROCQGC=1).  KP's object is the
verified block (`ValueDriverBlock` over `LazyValueOperations`, ValueLazy.v:69).
After fixes 2/3 its run phase is the prototype's (results/v7-fix23-after.tsv:
mul100 cmp 18.4 vs 16.0 ms, fold10_delta 0.22 vs 0.07 lazy / 0.07 eager), and
its load is fix 1's (WP-V7 §10: mul100 1072 → 10 ms).  The report's shares
transfer; the verified instance is WORSE at one point (F2).  Kernel numbers
(CONV−REFL, ms): mul100 4, fact8 20, church_exp 18, shared_let 8, A1 5.
Ours (ROCQGC, load / run): 7.1/7.9, 28.4/34.0, 13.2/21.9, 14.8/17.2, 4.8/10.2.

F2. **The verified `inject` is linear in the tables.**  `VGInject.vinject`
(VGInject.v:76-81) runs `leaves_at` (the quadratic one, not `leaves_acc`),
`memb_at` = `existsb` over the LISTS `l_atoms`/`l_ctors`/… with string
equality per leaf (VGInject.v:43-53), `trans_at`, `iclosed`, `ifix_ok`, then
one `Tthunk`.  Called per constructor layer by `vtelescope`
(ValueDriverBlock.v:468) and per `HConst` neutral (:583-584).  The prototype
uses the EnvMap-keyed `leaf_in` (ValueEngine.v:234); the verified one is
slower on big tables (A1).  Item 2 takes `inject` off the hot path; 2d fixes
the rest.

F3. **Where kernel names are compared.**  Load: `LazyIndex.index` is
`EnvMap.t` = `FMapAVL` over `Kername.OT` (Kernames.v:313), whose `compare`
is MODPATH FIRST (Kernames.v:228: `compare_cont (ModPathComp.compare mp mp')
(IdentOT.compare id id')`): every AVL node on a search path whose key shares
the file (`Corelib.Init.Datatypes.{nat,bool,list,…}`) costs a full modpath
walk before the idents differ; the bucket is then scanned with `eqb` =
`compare … = Eq` (Kernames.v:299), a second full walk.  Per `tConstruct`
occurrence of the goal: `st_leaf` twice (`Lctor`, `Lind`; LazyFront.v:330-338
via `ladd`), `tb_ctor` once in `trans_at` (:367, :450); per atom occurrence:
`aset_mem` in `closure_step` (:539) and `tb_atom` (:442).  Run:
`template_lookup` (TemplateConversion.v:52, a list scan with `eqb`) 2x per
layer, the driver's `eqb c c'`/`eqb i i'`/`vkey_eqb` on hits (full walks),
and `vinject`'s `memb_at`/`trans_at` (F2).  Bytestrings are Rocq inductives
in both builds (no directive: pipeline/Driver.v:79-111, BenchExtract.v); a
Rocq-level hash of a kername costs about one successful compare, so hashing
is not the fix (item 1 uses the ORDER and the structure instead).

F4. **Views and weak heads per constructor layer** (both sides constructors
of `nat`, type `nat`): `vcompare` (:413): `vreduce true A` (whnf + `unfold1`
loop) + 2 views of `A'` + `template_inductive`; `veqappr` (:482): per side
`vreduce false` = `whnf` + `vsingleton`'s `whnf` + view (:343-351); `veqwhnf`
(:504): 2 views; `vrigid` (:548): 2 views; `vneutral` (:567): `whnf` + 2
views (+ `vreject`'s 2 on `Some false`).  Total ≈ 10 `view`s and 7 `whnf`s
per layer, each `view` = `VGView.vspine` (VGView.v:259-310): for a `Tblock`
`tb_ctor_of` (a positive-map `arr_get`), `tblock_pars np bt` = `firstn np
(snd (spine bt))` — `spine` walks and allocates the WHOLE spine even for
`np = 0` (ILLazyMachine.v:140) — `map vsusp`, `++`, `cons_app`, a pair.
`whnf` = `vwhnfc` (VGWhnf.v:200): force + `vloop` + `vstep`'s
`vcofix_possible` walk.  The kernel computes `(hd, stk)` once per
`whd_stack` and passes it down (`eqappr`'s `appr1/appr2`).  The spec allows
passing views down: `whnf_idem` (ValueSpec.v:739) and `whnf_fix` (:756) say a
re-taken head is the same value, hence the same view.

F5. **The pipeline is unary.**  `checker.exe` extracts `nat` as Rocq's `nat`
(Driver.v: only the Thunk and `infinite_fuel` directives; WP-V7 D2), the
bench as `int` (BenchExtract.v:71-73).  Unary costs the report cannot see:
`Nat.leb ng g` in `atom_view` (VGView.v:194) and `vhead_val` (VGSteps.v:266)
per view of a constant/inductive head (O(ng), ng = atoms loaded, hundreds on
A1 after WP-FFix), `Pos.of_succ_nat g` in `gget`/`arr_get` per δ and per
reading (ILLazyMachine.v:197, LazyIndex.v:34).  WP-V7 §8's "unary = int"
was measured when the readbacks were 99 % of the run.  Step 0b re-measures;
item 6 (binary indices, WP-V7 step 7, branch `lv-V7-gidx-wip`) is
conditional on it.

F6. **The spec may change.**  `ValueSpec.v` is ours (reviewer checklist:
"unchanged unless the WP says so, then re-reviewed as a spec change");
`EngineSpec.v` is not touched.  Item 2 is a spec change (v6.15), equational
only (every new clause says "equals a term-level lookup or `inject`").

F7. **Why not the kernel's untyped constructor comparison (item 2, option b).**
The spec is typed: `vneutral_construct_sound` (ValueDriverSoundB.v:613-640)
concludes by `cumul_Construct` from a `cumul_ctx_inst` whose arguments are
compared AT the telescope's types; `vcompare` needs the type only for
`Sort.is_sprop` (already decided from the binder's relevance, :468-469), η
at a product (:423-428) and record η (:429-437).  The kernel does η on the
fly (`eta_expand_stack`, `eta_expand_ind_stack` on a constructor-vs-rigid
mismatch, conversion.ml:664-684) and never compares two different-headed
neutrals at a record type by η; the spec does (`vcompare`'s `HInd` case
projects both sides).  So an untyped path may only ever answer `Some true`;
"untyped first, typed on failure" re-runs the typed walk from the top at each
nested η position (2^depth), and "η on the fly" means re-proving V4/V5 against
a typed congruence (`cumul_Lambda` needs the codomain type) — weeks, for the
7 % "whnf of the type" that item 2's shared type thunks remove anyway.
**Decision: (a) caching, as declaration views on values (D2).**

## 1. Decisions

- D1 (item 0): Rocq's GC policy is set in `pipeline/main.ml` (the shell; not
  extracted code, not a directive: nothing enters the trusted base) and is
  the bench default (`ROCQGC=0` opts out).  All KP numbers are under it.
- D2 (item 2): declaration views on VALUES (`decl_of`, `tele`, `dinject`,
  `lookup`), built once per program at `load`, keyed by the table entry
  the value carries (kernel: the `pconstructor`/`table_key` inside the
  fconstr and `Table.lookup`, cClosure.ml:452; il2: the atom tables).
  Typed driver order kept (plan §8 deviation 2 and 7 stand).
- D3 (item 1): names at load are made cheap by (a) an ident-first order for
  the index maps and (b) fewer lookups per occurrence; no hashing, no
  pointer equality, no lazy translation (the latter is the follow-up KP-L, §6).
- D4 (item 3): views computed once per weak head and passed down (the
  kernel's `(hd, stk)`), justified by `whnf_idem`/`whnf_fix`; `tblock_pars 0`
  without a spine walk (il2 edit, listed).
- D5 (items 4–6): conditional on step 0b's and the post-2/3 profile; item 5
  (thunk layout) is deferred unless `Tthunk` allocation ≥ 5 % after 2/3.
- D6 (scope): the per-problem translation of the goal and the δ closure
  (kernel: none) stays.  KP's acceptance is run ≤ 1.5x and total ≤ 2x the
  kernel on every report row (§4); "~1–1.5x total" on numeral rows needs
  KP-L (§6), not planned here.

## 2. Items, in execution order

### Item 0 — GC policy (branch A, 0.25 d)

- `pipeline/main.ml`: at the start of `let () =` (:149), `Gc.set { (Gc.get ())
  with Gc.minor_heap_size = 32*1024*1024; Gc.space_overhead = 120 }`
  (sysinit/coqinit.ml:21-25), unless `OCAMLRUNPARAM` is set (Rocq's
  `init_gc`, coqinit.ml:33).  Header comment: runtime policy, same for all
  engines.  `Driver.v` untouched.
- `lazy/bench/harness.ml:212-218`: default = Rocq's policy; `ROCQGC=0` =
  OCaml's defaults.  `run.sh`/`README.md`/`RESULTS-value.md`: a note that
  numbers before KP were default-GC.
- Acceptance: `make -C pipeline test` 0 failures, verdicts identical for
  `R4A_ENGINE=`/`lazy`/`eager`; WP-V7 §5's timing table re-run (old/lazy/eager,
  medians of 3) in the packet; grep: no `Gc.` outside main.ml/harness.ml.

### Step 0b — baseline and the unary question (branch A, 0.5 d, measurements only)

- On the merged base, int build, ROCQGC default: `harness run ROW vlazy 9`
  and `veager` for the report's rows (mul100, fact8, church_exp, shared_let,
  A1_fin_proofs) + mul30, fold10_delta, map200, A2_fin_proj, E2_tauto,
  D_pfilter: the KP baseline (load / run columns).  Record the 1-min load.
- `make -C lazy/bench unary` (BenchExtractUnary.v), the same rows: the
  unary/int ratio of the run phase.  **If ≥ 1.3x on any row, item 6 is
  activated**; report it to the coordinator at once (it is the checker's
  real cost).
- perf attribution of the baseline as the report §1 (buckets by leaf symbol:
  driver / machine / names / run-time translation / positive maps / Lazy /
  GC; the report's scripts are not in the repo — a 40-line awk/python over
  `perf report --no-children -g none` suffices; commit it under
  `lazy/gates/perf/tools/`).

### Item 1 — kernel names at load (branch A, 2 d)

Design (`lazy/theories/LazyIndex.v`, `LazyFront.v`):
1a. **Ident-first order.**  `Module KernameIdentFirst`: `compare (mp,id)
    (mp',id') := compare_cont (IdentOT.compare id id') (ModPathComp.compare
    mp mp')`, an `OrderedType` (the same proof shape as `KernameComp`,
    Kernames.v:221-252); `Module IMap := FMapAVL.Make KernameIdentFirst.OT`;
    `index := IMap.t (list (A * nat))`, `aset` likewise; `idx_of`, `bucket`,
    `idx_fill`, `aset_*` over `IMap`.  The three `EnvMap.empty` in
    LazyFront.v (:325, :556, and ValueEngine.v's) and LazyFrontFacts.v's two
    become `LazyIndex.idx_empty`/`aset_empty`.  Lemmas `bucket_add`,
    `bucket_fill` (LazyIndex.v:97-110) re-proved with `IMap`'s facts
    (`FMapFacts.WProperties IMap`); statements unchanged.
1b. **Fewer lookups per occurrence.**  (i) `st_leaf`'s `Lind i false` from
    a `tConstruct` (`leaves_acc`, LazyFront.v lv-V7-front:300) is added only
    when the ctor is NEW: `ladd_ctor` returns whether it added, and adds
    `(i,false)` to `st_inds` then; the leaf list keeps `Lind` (spec), the
    fold skips it after a `Lctor` hit — equal to the old fold because
    `ladd` of a member is the identity (`ladd` tests `aset_mem` first,
    LazyIndex.v; `ladd_fst_in`, LazyFrontFacts.v:247).  (ii) a one-entry
    memo in the fold (`st_leaves prev ls S`: skip `l` when `eqb_leaf l
    prev`), same lemma.  Both are proof-local to `fold_left st_leaf`
    (`clo_st`, LazyFrontFacts.v:505; `Inv_step`).
1c. `memb_at` (VGInject.v:43) over the program's SETS: `lazy_prog` keeps the
    `lstate`'s asets (`lp_sets`, built where `mklists` is, LazyFront.v:608),
    `memb_at` = `aset_mem`; `memb_at_sound` (VGInject.v:59) via
    `aset_mem` ↔ `In` facts.  Eager twin `ValueInject.v`.
Kernel/il2: the kernel has no load; il2's `intern` hashes in OCaml.  Both
unavailable (no directive, no store); the order change is the pure analogue
of "compare the discriminating part first".
Acceptance: load-phase samples in `Bytestring.cmp`+`Kernames.compare`+`eqb`
≤ 25 % (from 60–75 %); load ≤ 0.55x baseline on the five rows (mul100 ≤ 4,
fact8 ≤ 16, church ≤ 7.5, shared_let ≤ 8, A1 ≤ 3 ms); `make lazy` green;
`Print Assumptions` unchanged; verdicts of `results/ffix.tsv`'s rows unchanged.
Risk: `LazyFrontTotal.v` unfolds `aset` 12 times (closure cost bounds): if
it unfolds `EnvMap` internals, port those lemmas to `IMap` (same API).

### Item 2 — declaration views: the type-directed layer at O(1) (branches B + C, 4–5 d)

**Spec (v6.15, `ValueSpec.v`, Part A after `head` :408; branch B, day 1, before
anything else — B and C both code against it).**

```
(* kernel: the fconstr's own key (FFlex (ConstKey …), FConstruct (pctor, args)),
   Table.lookup (cClosure.ml:452); il2: the atom tables (il2proto intern). *)
Parameter decl_of : prog -> value -> option (nat * Ast.Env.global_decl).
Parameter lookup  : prog -> kername -> option Ast.Env.global_decl.
Inductive dref := DCtor (w : value) | DInd (w : value) | DRec (w : value)
                | DConstTy (w : value) | DProjTy (w : value) (p : nat).
Parameter tele    : prog -> dref -> option Ast.Env.context.
Parameter dinject : prog -> dref -> nat (*j*) -> nat (*d*) -> list value -> option value.
```
Clauses (Part C, under `spec_env`; `head_name (HConst c _) = Some c`,
`HInd i _`/`HConstruct i _ _` ↦ `inductive_mind i`, else `None`;
`decl_term d := match decl_body d with Some b => b | None => decl_type d end`):
- `lookup_eq : ctx_ok P Γ -> lookup P c = template_lookup declarations c`.
- `decl_of_eq : ctx_ok P Γ -> view P w = (h, K) -> head_name h = Some c ->
  exists r, decl_of P w = option_map (fun D => (r, D)) (template_lookup declarations c)`.
- `decl_handle : view P v = (h, _) -> view P w = (h', _) -> decl_of P v = Some (r, _)
  -> decl_of P w = Some (r, _) -> vhead_key h = vhead_key h'` with
  `vhead_key : vhead -> option (nat * kername * nat * Instance.t)` (kind, name,
  k, u): equal handles, equal heads (the kernel's pointer equality).
- `tele_ctor : ctx_ok P Γ -> view P w = (HConstruct i k u, _) ->
  (tele P (DCtor w) = Some tel <-> exists md cd, template_constructor declarations i k
  = Some (md, cd) /\ tel = template_constructor_telescope i u md cd)`;
  `tele_ind` (`HInd`, `template_inductive_telescope u md id`); `tele_rec`
  (`HInd`, `nth_error ind_ctors 0 = Some cd`, `template_constructor_telescope i u md cd`).
- `dinject_tele : tele P r = Some tel -> nth_error tel j = Some decl ->
  dinject P r j d env = inject P d env (decl_term decl)`;
  `dinject_const : view P w = (HConst c u, _) -> template_lookup declarations c
  = Some (ConstantDecl cb) -> dinject P (DConstTy w) 0 d env = inject P d env (subst_instance u cb.(cst_type))`;
  `dinject_proj : view P w = (HInd i u, _) -> template_inductive declarations i = Some (md, id)
  -> nth_error id.(ind_projs) p = Some pd -> dinject P (DProjTy w p) 0 d env = inject P d env (subst_instance u pd.(proj_type))`.
No new semantics: every clause is an equation with an existing operation
or a term-level lookup; `holds`/`decode` untouched.  Prose: the kernel and
il2 correspondences above, and why values are the keys (the view carries no
handle; a value does).

**Driver (`ValueDriverBlock.v`; branch B, days 2–4 with the proofs).**
- `vtelescope n Γv values tel inj j xs ys` (:455): `inj : nat -> nat -> list
  value -> option value` (j, d, env) replaces the two `L.inject` calls;
  `inj_of tel := fun j d env => match nth_error tel j with Some decl =>
  L.inject P d env (decl_term decl) | None => None end` — the old text is
  the new one at `inj_of tel`.  Hot callers: `vneutral` `HInd` (:598) →
  `let* tel := L.tele P (DInd w1) in vtelescope … tel (fun j d env =>
  L.dinject P (DInd w1) j d env) 0 …`; `HConstruct` (:605) with `DCtor w1`;
  `vcompare` record η (:429-437) with `L.decl_of P A'` for `md`/`id` and
  `DRec A'`.  Cold callers (`vcase_step` :214-232, `vcase_frame` :254-271,
  `vsingleton`, `vbranch_type`, `vfield_types`) keep `inj_of` over
  `template_*` but read the declaration by `vinductive P i := let* D :=
  L.lookup P (inductive_mind i) in …` (lemma `vinductive_eq : ctx_ok ->
  vinductive P i = template_inductive declarations i`), likewise
  `vplain_frame` (:290-302).  `vneutral` `HConst` (:581-585): `L.decl_of P w1`
  for `cb`, `L.dinject P (DConstTy w1) 0 #|Γv| []` for the type.  `vframes`
  `FProj` (:682-686): `L.dinject P (DProjTy ty' p.(proj_arg)) 0 #|Γv| (cur ::
  …)`.
- Head equality by handle first: `vsame P w1 w2 (t : bool) := match
  L.decl_of P w1, L.decl_of P w2 with Some (r, _), Some (r', _) => Nat.eqb r r'
  || t | _, _ => t end`, used at `vkey_eqb k1 k2` (:522), `eqb c c'` (:579),
  `eqb i i'` (:594, :603); `true` by `decl_handle`, `false` is the old test.
- `value_compare` (:744) unchanged.

**Proofs (branch B).**  `lv_telescope` (ValueDriverSoundB.v:58-161) and the
completeness telescope lemmas (CompleteB.v, CompleteC.v:vtelescope ×8,
CompleteC2.v) take `inj_ok tel inj := forall j decl d env, nth_error tel j
= Some decl -> inj j d env = L.inject P d env (decl_term decl)`; the cached
injectors satisfy it by `dinject_tele`.  `vneutral_{ind,construct}_sound`
(SoundB.v:569, :613), `lc_neutral_step` (CompleteB.v:625), `lc_compare_step`
(:539, record case), `vneutral` `HConst` (SoundC/E), `vframes` `FProj`
(SoundE/F, CompleteC3) rewrite `tele_*`/`decl_of_eq`/`dinject_*`/`lookup_eq`
and proceed as today.  Statements of the verdict theorems unchanged.

**Instance (branch C, days 2–3; `VGInstance.v`, new `ValueDeclCache.v`
(shared), `VGDecl.v`, `ValueDecl.v`; `ValueLazy.v`/`ValueEager.v` export).**
- Cache built at `load` from `P0 : lazy_prog` and `decls`, pinned by an erased
  `vp_dcache_eq` (the `vp_Gon` pattern, VGInstance.v:56-79): per ctor entry
  `r` (`l_ctors`): the `InductiveDecl`, `(md, cd)`, the precomputed
  `template_constructor_telescope`, per position `j` the code
  `trans_at decls tb lvl strict_policy j t_j` if `leaves_at … j t_j` has no
  `AHyp`/`Lbad` leaf, all leaves are members, `iclosed j`, `ifix_ok` (else
  "uncached": keep `t_j`, run `vinject` at use); for `j = 0` (env `[]`) the
  SHARED thunk `Tthunk (None, c, []) (delay (fun _ => whnf F mr n G c []))`
  (= `vsusp P c []` by the erased equations: forced once per program, the
  kernel's `ref_value_cache`).  Per atom `g` with `AInd i u`: the decl,
  `(md, id)`, the inductive telescope (+ codes/shared thunk), the record
  telescope (ctor 0), the projection types' codes; with `AConst c u`: the
  decl, the type's shared thunk.  Handles: `2*r` (ctor entries), `2*g+1`
  (atoms).  `lookup`: a per-program `IMap` (item 1a) over the loaded
  `l_atoms`/`l_inds` names, falling back to `template_lookup` on a miss
  (clause by `idx_find_of`).
- `decl_of P w`: the entry read off the value as `vspine` reads it
  (`Tblock r`/`Taccu (TActor r)` → `2*r`; `Taccu (TAid g)` with `g < ng` →
  `2*g+1`; through `TAclos`/`TAapp` as `vspine` descends): a `vhandle`
  fixpoint mirroring `vspine`'s path (VGView.v:259-275), proved jointly
  with `vspine` (`vhandle_spine : vspine v acc = (HConstruct (tb_ctor_of T r), _)
  -> vhandle v = Some (2*r)` and the atom cases).
- The clauses: `dinject_tele` needs **`icode_depth_irrel`**: `trans_at Σ
  (tb_at T ng k) lvl π j t = trans_at Σ (tb_at T ng k') lvl π j t` and
  `memb_at Ls k l = memb_at Ls k' l` when the leaves of `t` at `j` have no
  `AHyp` (`tb_at` changes only `tb_atom (AHyp _)` and `tb_atom_of`,
  ValueDepth.v:238-247): one induction on `t` (LazyFrontFacts' `trans_at`
  lemmas are the pattern).  `tele_*`: by construction from `tb_ctor_of`/
  `tb_atom_of` and `lz_constructor` = `template_constructor`
  (`TemplateRed.tred_lookup` = `template_lookup`: check, else one lemma).
- 2d: `memb_at` via sets (item 1c) is the same file; branch A does it if
  C has not yet (coordinate: A owns VGInject.v:43-70 only).
Kernel/il2: the fconstr carries `pconstructor`/`table_key`; `Table.lookup`
is O(1) and memoised; declared types are `mk_clos`ed on demand.  Here the
same, precomputed at `load` because the atom numbering is fixed there
(WP-FFix §3 deviation, kept).
Acceptance (post-2, pre-3): run-phase samples under `template_lookup`,
`template_constructor_telescope`, `template_inductive_telescope`, `vinject`/
`icode`/`memb_at`/`leaves_at`, `Kernames.compare`/`eqb` ≤ 2 % together
(from 28–43 % + part of the 11–21 % names); run ≤ mul100 5.8, fact8 25,
church 17, shared_let 13, A1 6.5 ms (the report's §5.3 projection +10 %);
`make lazy` green; `Print Assumptions`: the 36 / 40 / 41, identical lists;
`git diff -- TemplateExportPipeline.v ValueDriverLazy.v ValueDriverEager.v`
empty (statements), ValueSpec.v diff = the additions above; `ValueDriverTests.v`,
`repro/v6a_run.v` same answers; `make -C pipeline test` identical verdicts.
Risks: (i) the spec change is re-reviewed (equational, no `holds` change);
(ii) `decl_handle` needs the atom table injective on the view's data — not
needed: `2*r = 2*r'` gives `r = r'` and the heads are both `tb_ctor_of T r`;
(iii) `lz_constructor` vs `template_constructor` may differ on malformed
blocks: the clause is stated with `template_*` and the cache uses it too.
Estimate: spec 0.5 d; driver + proofs 3–4 d (B); instance 2 d (C).

### Item 3 — spine and view plumbing (3a branch C 0.5 d; 3b branch B 1.5–2 d, after item 2)

3a. `ILLazyMachine.tblock_pars` (:140): `match np with 0 => [] | _ => firstn np
    (snd (spine t)) end`; lemma `tblock_pars_eq` (= the old definition) used
    wherever a proof unfolds it (ILLazySound.v 13 sites, ILLazyTerm.v 22,
    ILLazyTermBase.v 8, ILLazyInv.v 3, VGView/ValueView 2 each): `rewrite
    tblock_pars_eq` at the top of those proofs or `unfold` → `rewrite`.  il2
    edit, listed.  Kernel: `FConstruct` args are an array; no walk.
3b. **Views once.**  `veqwhnf` (:504) computes `hK1 := L.view P w1`, `hK2`
    once; `vrigid`/`vneutral` take `(w1, hK1) (w2, hK2)` and do not call
    `L.view` on them; `vneutral`'s `L.whnf n P w1` (:573) stays (the plug
    clauses need it) and its view is `hK1` by `whnf_fix` (the re-taken head
    is `w1` itself: `vreduce`'s answer is `whnf`'s, `whnf_idem`);
    `vreject` takes the views; `vcompare` views `A'` once (`vplain` + match
    on the same `hK`); `vsingleton` views `w0` once (already).  Target: 3
    views per layer (A', w1, w2).  Proofs: `vrigid`/`vneutral` lemmas gain
    `hK1 = L.view P w1` hypotheses in place of computing it (SoundA 9,
    SoundB 14, SoundC 10, CompleteA 16, CompleteB 29, CompleteA2 6 `L.view`
    mentions; mechanical).  Kernel: `eqappr` receives `appr1/appr2`.
Acceptance: `vspine`+`atom_view`+`cons_app`+`tb_ctor_of` run-phase samples
≤ 1/3 of post-2; run ≤ mul100 5.2, fact8 23, church 16, shared_let 12, A1 6.

### Item 4 — machine metadata (branch C, 0.5–1 d, conditional)

Do only if, after 2/3, `FMapPositive.find` + the `mr_*`/`cr_*` closures +
`has_let` are ≥ 4 % of the run.  Then: `mreadings` gains `mr_shape : nat ->
nat * nat` (ILMachine.v:200; `lazy_mreadings`, LazyFront.v:384-386, builds it
from the same `mi`; `mr_npars`/`mr_arity` kept as its projections), `eval`'s
`Iapp` row (ILLazyMachine.v:301-318) binds the shape once (`let '(np, ar)
:= mr_shape mr r` — C47 allows a `let` every branch needs), `iota_br` (:260)
reads one `cr_shape`; `has_let` unchanged.  Proofs: ILLazySound.v's
`destruct (… =? mr_npars mr r + mr_arity mr r)` sites (:1185, :1255-1263)
and ILLazyTerm/Base follow the `let` (zeta by `cbn`).  Kernel:
`ci_cstr_nargs`.  Not done: arities inside the instruction (an IL syntax
change across il2).  Acceptance: those samples ≤ 1.5 %.

### Item 5 — thunk layout (deferred; branch C measures, 0.25 d)

`Tthunk ((None, p), e) (lazy …)` ≈ 17 words (ILLazyMachine.v:413).  Under
Rocq's GC policy the run does 0 minor GCs on the report's rows; allocation
is a bump.  Measure `Tthunk`/`mkthunk` self+alloc after 2/3; if ≥ 5 % of the
run, the only cheap move is flattening the ghost triple into three fields
of `Tthunk` (−6 words; a mechanical pattern edit at the 60 `Tthunk` sites,
il2 + lazy/theories).  `Extraction Implicit` of the ghost is out: the
readback reads it (`vstep_rb`, `pap_dom`, `cofix_body`) and it is a new
extraction directive.  Not planned unless the number says so.

### Item 6 — binary indices (conditional on step 0b; separate WP)

If the unary build's run is ≥ 1.3x the int build's on a row, the checker's
cost is F5's and the answer is WP-V7 step 7 (`lv-V7-gidx-wip` 7f2414056, il2
converted; lazy/theories half done; WP-V7 §8): pure Rocq, no directive.  It
is 3–5 days and conflicts with everything; it is NOT in KP's budget —
report the number, the coordinator decides (KP-G).  Until then the bench
(int) is KP's yardstick and the pipeline's timings (WP-V7 §5 table) are
reported as they are.

### Item 7 — integration (branch B, 1 d)

Merge A, C into B's branch (order: A, then C, then B's own), re-extract
(`make -C lazy/bench coq && ./build_harness.sh`; `make -C pipeline`), the
final measurements (§4), `lazy/gates/WP-KP.md` (commits, design as built,
deviations, `Print Assumptions` lists, the §4 table against the kernel, the
attribution before/after per bucket, `make test` timings), FINAL.md
paragraph, VALUE_PLAN.md WP-KP note, RESULTS-value.md section.

## 3. Parallelisation (three executors, disjoint files)

| branch | executor | items | files owned |
|---|---|---|---|
| `lv-KP-A` | A | 0, 0b, 1 (1a, 1b, 1c), 2d if first | pipeline/main.ml; lazy/bench/{harness.ml,run.sh,README.md,RESULTS-value.md}; lazy/gates/perf/tools/; lazy/theories/{LazyIndex,LazyFront (§4-5, §7 fold only),LazyFrontFacts,LazyFrontTotal,LazyFrontOk,LazyFrontEnv}.v (EnvMap sites), VGInject.v:43-70 + ValueInject.v (memb_at) |
| `lv-KP-B` | B | 2 (spec, driver, proofs), 3b, 7 | lazy/theories/{ValueSpec,ValueDriverBlock,ValueDriverSound*,ValueDriverComplete*}.v |
| `lv-KP-C` | C | 2 (instance), 3a, 4, 5-measure | lazy/theories/{VGInstance,ValueInstance,VGDecl (new),ValueDecl (new),ValueDeclCache (new),ValueLazy,ValueEager,VGView,ValueView}.v, lazy/il2/*.v, LazyFront.v:384-386 only (item 4), lazy/_RocqProject.in (append) |

Sequencing: day 1 B writes the spec (v6.15 text + clauses) and commits it on
`lv-KP-B`; C branches `lv-KP-C` from that commit; A starts at once (item 0,
0b, then 1).  B's driver/proofs and C's instance proceed against the spec;
C finishes the instance before 3a/4; B does 3b after its proofs are green;
B integrates.  Wall: ≈ 6 days (critical path B: 0.5 + 3–4 + 1.5–2 + 1).

## 4. Global acceptance (the packet's table; int build, ROCQGC default, `harness run ROW SIDE 9`, medians, vlazy AND veager, 1-min load logged)

| row | kernel conv (report) | run ≤ (1.5x) | total ≤ (2x) | load ≤ (0.55x baseline) |
|---|---|---|---|---|
| mul100 | 4 | 6 | 8 | 4 |
| fact8 | 20 | 30 | 40 | 16 |
| church_exp | 18 | 27 | 36 | 7.5 |
| shared_let | 8 | 12 | 16 | 8 |
| A1_fin_proofs | 5 | 7.5 | 10 | 3 |

Plus: every verdict of `results/ffix.tsv` and v7-fix23-after.tsv unchanged
(vlazy, veager); the attribution table of the report §4 redone after KP
(type-directed overhead ≤ 0.3 ms on mul100, ≤ 1.5 on fact8; names ≤ 3 % of
the run); `Print Assumptions`: checker 40, theorems 36, `run_checker_*` 41,
identical sorted lists to lv-V67's (`repro/v6a_pa.v`); `make -C pipeline test`
0 failures, identical verdicts, all three engines; no `Admitted`, no new
`Axiom`/`Parameter` outside ValueSpec.v's Part A; `lazy/il2` diff = 3a (+4)
only, listed; ValueSpec.v diff = Part A/C additions + prose.  If the machine
is loaded differently from the report's session, re-measure the kernel side
in the same session (report §1: `change (v = v)` after `Optimize Heap`,
CONV−REFL; the inputs are the bench rows' terms, 10 lines each).

## 5. Risks

1. **Spec review** (item 2): v6.15 is equational, but it adds a `dref`
   type and four operations to the interface both instances must satisfy;
   the reviewer checks that no clause constrains `holds`.
2. **Proof ripple of 3b**: CompleteB.v has 29 `L.view` sites; if the
   hypothesis form fights `vcomplete_all`'s mutual induction (CompleteB.v:780),
   fall back to computing the view in the driver but ONLY in `veqwhnf` and
   passing it (vrigid/vneutral still take values + views: same statements).
3. **Depth independence** (`icode_depth_irrel`): if `LazyFront.trans_at`'s
   `case_view`/`ctx_trans` read `tb_atom` on `AHyp` through branch
   contexts, the "no `AHyp` leaf" premise must cover them (`leaves_at` lists
   them: it does, :253-262).
4. **Merge conflicts**: LazyFront.v (A: §4-5/§7 fold; C: :384-386) — C's edit
   is two lines; `_RocqProject.in` appends.  A rebases onto the merged base
   after step 0 only.
5. **The numbers are shared-machine single sessions**: medians of 9, load
   logged, both sides in one session if in doubt.
6. **Unary** (F5/item 6): if 0b shows the gap, KP's bench targets still hold
   but the checker does not reach them; said so in the packet.
7. Not a showstopper, stated: D6 (per-problem translation) caps numeral
   rows near 1.5–2x total; the fix is KP-L.

## 6. Out of scope, named (follow-ups)

- **KP-L, lazy translation**: interpret `Ast.term` nodes on first entry
  (il2 C298 "lazy translation of codes", the kernel's `knht` on `constr`),
  so that the goal is not walked at load; needs an `Iterm`-like code
  constructor or a translating `eval` row; a spec change at `load`.
- **KP-S, a session across problems** (WP-V6 (b), il2 `TransSession`): the
  δ closure and tables shared by every conversion of one environment (the
  kernel's `Table` per env); needs stable atom numbering under extension
  (WP-FFix's "everything injectable loaded" becomes "loaded on first use").
- **KP-G, binary indices** (item 6), if 0b says so.
