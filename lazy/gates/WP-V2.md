# WP-V2 packet (run 1): VL1 `whnf_origin` at depth, on level atoms

Branch `lv-V2` (from `lazy-value` `e26151911`).  New files only:
`lazy/theories/ValueDepth.v` (the device, 404 lines) and
`lazy/theories/ValueOrigin.v` (the chain, VL1, VL0a for one goal, 975 lines),
wired after `LazyEngineImpl.v` in `lazy/_RocqProject.in`.
`git diff lazy-value --stat`: those three files.  `lazy/il2`, `EngineSpec.v`,
`ValueSpec.v` and every D1/D2/D3/C3/D4 file are unchanged.  `make lazy`
is green under `plazy-dev`.

WP-V1 (`lv-V1`) had no commit while this ran, so V2 is stated over its own
copies of the plan §2.2 definitions, kept apart in `ValueOrigin.v` Part 4
(`vdecode`, `vwhnf`) and Part 6 (`vgoal`, `vload1`), so that a re-target is
a `reflexivity`, or one lemma if V1's shapes differ (see §6).

## 1. Result in one paragraph

VL1 holds for the value engine's `whnf` at every depth the driver reaches
(the loaded context extended by the assumption binders `fresh` enters),
for both values of `delta`, with `ValueSpec`'s conclusion: δ on with
`whnf_s` (`whnf_origin_at`), δ off with `whnf_s + flex_head`
(`whnf_origin_at_off_full`).  It holds for the values the engine builds, which keep a
**representation invariant** `vrep`: `load` establishes it (`load_rep1`),
`whnf` keeps it (both conclusions return it), and it survives more binders
(`vrep_weaken`).  The verified chain is reused verbatim, through the
tables-at-depth device `tb_at` and its `front_ok_at`.  **VL1 as written in
`ValueSpec.v` cannot be proved** for this instance, or for any instance
that also satisfies `fresh_means` and `whnf_total`: it quantifies over
every value and every context of the right length.  §4 gives the two
counterexamples and the spec v6 fix this work supports.

## 2. Statements (verbatim)

### Part 1: flags (`ValueOrigin.v`)

```coq
Definition flags_le (F F' : flags) : Prop := (* β ζ ι fix: implication; δ, proj: pointwise *)
Theorem ired_mono_flags F F' : flags_le F F' -> forall t u, ired rd glob F t u -> ired rd glob F' t u.
Definition nodelta (F : flags) : flags := mkflags (f_beta F) (f_zeta F) (f_iota F) (f_fix F) (fun _ => false) (f_proj F).
Lemma nodelta_le F : flags_le (nodelta F) F.
```
Proved by induction on `ihead` and `cred`.

### Part 2: the L1 chain on an arbitrary value (`Section Core`, any tables/context with `front_ok`)

```coq
Definition canon (t : Ast.term) : IL.il := LazyFront.trans_at decls tb lvl LazyFront.strict_policy 0 t.

Lemma force_step F' (Hle : flags_le F' F) s B v x :
  typing Σ Γ s B -> Forall L (LazyFront.leaves_at lvl decls 0 (trans s)) ->
  ILLazyInv.twf F' mr glob v -> ILLazyDecode.tdec v (canon (trans s)) ->
  ILLazyMachine.force_val v <> ILLazyMachine.Tbot ->
  LazyReadback.trbw (ILLazyMachine.force_val v) = Some x ->
  (ILLazyInv.twf F' mr glob (ILLazyMachine.force_val v) /\ ILLazyInv.is_thunk (ILLazyMachine.force_val v) = false) /\
  ∥ ∑ r u, (ILLazyDecode.tdec (ILLazyMachine.force_val v) (canon (trans r)) /\ x = canon (trans u) /\
        Forall L (LazyFront.leaves_at lvl decls 0 (trans r)) /\ Forall L (LazyFront.leaves_at lvl decls 0 (trans u))) ×
      cumulSpec0 typing Σ Γ Conv s r B × cumulSpec0 typing Σ Γ Conv r u B × typing Σ Γ r B × typing Σ Γ u B ∥.

Definition vrep_t (v : ILLazyMachine.tvalue) (t : term) : Type :=
  ∑ s B, (ILLazyDecode.tdec v (canon (trans s)) /\ Forall L (LazyFront.leaves_at lvl decls 0 (trans s))) ×
    cumulSpec0 typing Σ Γ Conv s t B.
Definition vrep (F' : ILRed.flags) (v : ILLazyMachine.tvalue) (t : term) : Prop :=
  ILLazyInv.twf F' mr glob v /\ ∥ vrep_t v t ∥.

Theorem force_origin t A v x :
  typing Σ Γ t A -> vrep F v t ->
  ILLazyMachine.force_val v <> ILLazyMachine.Tbot ->
  LazyReadback.trbw (ILLazyMachine.force_val v) = Some x ->
  ∥ ∑ u, (LazyReadback.il_to_tterm tb 0 x = trans u) × cumulSpec0 typing Σ Γ Conv t u A ×
      EngineSpec.whnf_s Σ Γ u × typing Σ Γ u A × vrep_t (ILLazyMachine.force_val v) u ∥ /\
  ILLazyInv.twf F mr glob (ILLazyMachine.force_val v).
(* force_origin_off: the same at vrep (nodelta F), without whnf_s *)
```

The links, in order: `ILLazySound.force_val_sound` (A2),
`LazyReadbackFacts.trbw_sound` (D3), `ired_mono_flags` (here, δ off only),
`LazyReflect.ired_trans` (D1, via `front_ok_hyps`),
`LazyEngineTyped.reds_origin` (C3 glue), `il_to_tterm_strip_trans` (D3),
`trbw_whnf_t` with `LazyEngineFrag.obl_*` / `LazyEngineTyped.typed_*` (D4),
`whnf_s_origin` (C3): the list of `reduce_origin_proof`, with `run_sound`
replaced by `force_val_sound`.  Two steps are new.  (i) The witness `s`
of the invariant has some type `B`, not `t`'s `A`; `conv_at` moves the
conversion to `A` with the annotated syntax's uniqueness of typing
(`typing_unique_path`, `conversion_along_cumul_path`).  (ii) `force_step`
returns two reducts, because the forced value's DECODING (`tdec`) and its
READBACK (`trbw`) differ: `trbw` β-reduces a partial application
(`trbw_pap`), `tdec` does not (`td_pap`).

### Part 3: the device (`ValueDepth.v`)

```coq
Definition tb_at (T : tables) (ng k : nat) : tables :=
  mktables
    (fun a => match a with
              | AHyp j => if Nat.ltb j k then ng + (k - 1 - j) else tb_atom T (AHyp (j - k))
              | a => tb_atom T a
              end)
    (tb_ctor T) (tb_ind T) (tb_inst T) (tb_proj T)
    (fun g => if Nat.ltb g ng then match tb_atom_of T g with AHyp j => AHyp (j + k) | a => a end
              else AHyp (k - 1 - (g - ng)))
    (tb_ctor_of T) (tb_ind_of T) (tb_inst_of T) (tb_proj_of T).

Definition L_at (L : leaf -> Prop) (k : nat) (l : leaf) : Prop :=
  match l with
  | Latom (AHyp j) => j < k \/ (k <= j /\ L (Latom (AHyp (j - k))))
  | l => L l
  end.

(* Section FrontAt: HE : env_ok Σ, FO : front_ok Σ Γ lvl T rd glob F body L,
   Hng : forall a, L (Latom a) -> tb_atom T a < ng, Hbody : forall g, ng <= g -> body g = None *)
Theorem front_ok_at Δ k : #|Δ| = k -> Forall (fun d => B.decl_body d = None) Δ ->
  LazyFrontOk.front_ok Σ (Δ ++ Γ) lvl (tb_at T ng k) rd glob F body (L_at L k).

(* Section Agree: HE : env_ok Σ, HA : tb_agree tb1 tb2 (equal off AHyp) *)
Theorem tr_closed_agree : forall lvl π t X, T.closedn X t = true ->
  trans_at Σ tb1 lvl π X t = trans_at Σ tb2 lvl π X t.
Theorem tr_lift2 : forall lvl t n k d1 d2, lift_all n k d1 d2 ->
  trans_at Σ tb1 lvl strict_policy d1 (T.lift n k t) = trans_at Σ tb2 lvl strict_policy d2 t.
Theorem lv_lift_sh : forall lvl t d n, leaves_at lvl Σ d (T.lift n d t) = map (lsh n) (leaves_at lvl Σ d t).
Lemma tb_at_level T ng k i : i < k -> tb_atom_of (tb_at T ng k) (ng + i) = AHyp (k - 1 - i).
Lemma tb_at_shift T ng k m : lift_all (tb_at T ng (m + k)) (tb_at T ng k) m 0 0 0.
```

### Parts 4–6: the engine's `whnf`, VL1 at depth, `load` for one goal (`ValueOrigin.v`)

```coq
Definition vdecode (d : nat) (v : ILLazyMachine.tvalue) : option Ast.term :=
  match LazyReadback.trbw v with
  | Some x => Some (LazyReadback.il_to_tterm (tbd d) 0 x)
  | None => None
  end.
Definition vwhnf (delta : bool) (n : nat) (v : ILLazyMachine.tvalue) : option ILLazyMachine.tvalue :=
  let w := ILLazyMachine.force_val v in
  if ILLazyMachine.is_bot w then None else Some w.
Definition tbd (d : nat) : LazyFront.tables := ValueDepth.tb_at (LazyFront.lp_tb P) (LazyFront.lp_ng P) (d - #|Γ0|).
Definition Ld (d : nat) : LazyFront.leaf -> Prop := ValueDepth.L_at L0 (d - #|Γ0|).

(* Section Loaded: P, Γ0, L0 with HE, FO0 (front_ok at Γ0 for lp_tb P), Emr, Hng, Hbody *)
Theorem prog_at_ext Δ : assumptions Δ -> prog_at (decls := decls) P tbd (Γ0 ,,, Δ) (Ld #|Γ0 ,,, Δ|).

Theorem whnf_origin_at Δ n t A v v' :
  assumptions Δ ->
  vrep_at (Σ := Σ) (decls := decls) P tbd (Γ0 ,,, Δ) (Ld #|Γ0 ,,, Δ|) true v t ->
  typing Σ (Γ0 ,,, Δ) t A -> vdecode tbd #|Γ0 ,,, Δ| v = Some (trans t) ->
  vwhnf true n v = Some v' ->
  ∥ ∑ u, (vdecode tbd #|Γ0 ,,, Δ| v' = Some (trans u)) × cumulSpec0 typing Σ (Γ0 ,,, Δ) Conv t u A ×
      EngineSpec.whnf_s Σ (Γ0 ,,, Δ) u ∥ /\
  (exists u, vdecode tbd #|Γ0 ,,, Δ| v' = Some (trans u) /\ vrep_at (Σ := Σ) (decls := decls) P tbd (Γ0 ,,, Δ) (Ld #|Γ0 ,,, Δ|) true v' u).

Theorem whnf_origin_at_off Δ n t A v v' :     (* the same at delta = false, origin half, with the invariant kept *)
  ... ∥ ∑ u, (vdecode tbd #|Γ0 ,,, Δ| v' = Some (trans u)) × cumulSpec0 typing Σ (Γ0 ,,, Δ) Conv t u A ∥ /\ ...

(* Section LoadedOff, same hypotheses *)
Theorem whnf_origin_at_off_full Δ n t A v v' :
  assumptions Δ ->
  vrep_at (Σ := Σ) (decls := decls) P tbd (Γ0 ,,, Δ) (Ld #|Γ0 ,,, Δ|) false v t ->
  typing Σ (Γ0 ,,, Δ) t A -> vdecode tbd #|Γ0 ,,, Δ| v = Some (trans t) ->
  vwhnf false n v = Some v' ->
  ∥ ∑ u, (vdecode tbd #|Γ0 ,,, Δ| v' = Some (trans u)) × cumulSpec0 typing Σ (Γ0 ,,, Δ) Conv t u A ×
      (EngineSpec.whnf_s Σ (Γ0 ,,, Δ) u + vflex_head Σ (Γ0 ,,, Δ) u) ∥.

Theorem vrep_weaken Δ Δ' delta v t :
  wf_local Σ (Γ0 ,,, Δ ,,, Δ') ->
  vrep_at (Σ := Σ) (decls := decls) P tbd (Γ0 ,,, Δ) (Ld #|Γ0 ,,, Δ|) delta v t ->
  vrep_at (Σ := Σ) (decls := decls) P tbd (Γ0 ,,, Δ ,,, Δ') (Ld #|Γ0 ,,, Δ ,,, Δ'|) delta v (lift0 #|Δ'| t).

Definition vgoal (n : nat) (P : LazyFront.lazy_prog) : ILLazyMachine.tvalue :=
  ILLazyMachine.Tthunk (None, LazyFront.lp_code P, []) (Thunk.Thunk.delay (fun _ => LazyEngine.reduce_run n P)).
Definition vload1 (n : nat) (Σ : Ast.Env.global_declarations) (Γ : Ast.Env.context) (t : Ast.term) :=
  match LazyEngine.reduce_front n Σ Γ t with Some P => Some (P, vgoal n P) | None => None end.

(* Section Load1: wfΣ hInj translated, Henv : env_raw decls, ht : typing Σ Γ t A,
   Hl : vload1 n decls (trans_local Γ) (trans t) = Some (P, v) *)
Theorem load_means1 : vdecode tbd #|Γ| v = Some (trans t).
Theorem load_rep1 : vrep_at (Σ := Σ) (decls := decls) P tbd Γ (Ld #|Γ|) true v t.
(* and l1_FO, l1_HE, l1_mr, l1_ng, l1_body: Section Loaded's hypotheses for this P, L0 := tbl_mem (lp_lists P) *)
```

`Henv : env_raw decls` is D4's standing hypothesis, which `EnvRawWf.env_raw_of`
discharges from `wf Σ`.

### Parts 7–8: the δ-off normality (`ValueOrigin.v`)

```coq
Inductive iflex : il -> Prop :=          (* Section Flex, Variables rd F *)
| ifl_atom g args : f_delta F g = true -> iflex (mkIApps (Iatom g) args)
| ifl_proj p c args : iflex c -> iflex (mkIApps (Iproj p c) args)
| ifl_case ci pars pr c brs args : iflex c -> iflex (mkIApps (Icase ci pars pr c brs) args)
| ifl_fix mfix i d args a :
    nth_error mfix i = Some d -> nth_error args (fd_rarg d) = Some a -> iflex a ->
    iflex (mkIApps (Ifix mfix i) args).
Theorem ihnf_nodelta_split x :
  LazyReadbackFacts.ihnf rd (nodelta F) x -> LazyReadbackFacts.ihnf rd F x \/ iflex x.
Lemma canon_whnf_ihnf {w B} : typing Σ Γ w B -> Forall L (LazyFront.leaves_at lvl decls 0 (trans w)) ->
  LazyReadbackFacts.ihnf rd F (canon (decls := decls) tb (trans w)) -> ∥ EngineSpec.whnf_s Σ Γ w ∥.
(* vflex_head = ValueSpec's flex_head, constructor for constructor *)
Theorem iflex_flex c : iflex F c -> forall w B, typing Σ Γ w B ->
  Forall L (LazyFront.leaves_at lvl decls 0 (trans w)) -> c = canon (decls := decls) tb (trans w) ->
  ∥ vflex_head Σ Γ w ∥.
```

`ihnf` depends on δ in `ihn_atom` only.  The δ-off readback (`trbw_hnf` at
`nodelta F`) is either `ihnf` at `F`, and then `whnf_s` (D3's
`ihnf_whnf_t` with D4's obligations: a δ-off value is not `twf` at `F`, so
`trbw_whnf_t` itself does not apply), or `iflex`, which `iflex_flex`
carries to `flex_head` on the source.  The transfer inverts the strict
translation (`ts_atom_spine`, `ts_spine_inv`, `ts_inv_proj`/`ts_inv_case`/
`ts_inv_fix`) and the erasure (`origin_spine`, `tred_*_inv`), and reads
the body off `fh_delta`.

### Print Assumptions

`whnf_origin_at`, `whnf_origin_at_off`, `whnf_origin_at_off_full`,
`load_means1`, `load_rep1`, `vrep_weaken`, `front_ok_at`, `iflex_flex`: the primitive-type axioms (`PrimInt63`, `PrimFloat`,
`PrimString`, `Uint63Axioms`, `FloatAxioms`, `PrimStringAxioms`),
`ProofIrrelevance.proof_irrelevance`, `PCUICCumulativitySpec.guard_checking`,
`PCUICGuardCondition.guard_checking_correct`.  This is the driver set.
`ired_mono_flags`: closed under the global context.  There is no `Admitted`
or `admit`, and no new `Axiom`/`Parameter` (grep is empty outside
`EngineSpec.v`/`ValueSpec.v` and the pre-existing `ENV_RAW` module type).

## 3. How `tb_at` works

The front end names a free variable by its de Bruijn INDEX: a free `tRel k`
at depth `d'` is `AHyp (k - d')`.  So a hypothesis of the loaded context is
`AHyp j` at the loaded depth and `AHyp (j + k)` after `k` more binders.
Its atom does not change: the value carries the atom, not the name.
`tb_at T ng k` is the tables record at `k` binders below the loaded
context.  The binder at index `j < k` has level `d0 + (k - 1 - j)` and
is the atom `ng + (k - 1 - j)` (no δ body: `lazy_flags`, `Hbody`).  An
index `j >= k` is `T`'s `AHyp (j - k)`.  Every other field is `T`'s.  The
readback runs the inverse (`tb_at_level`: the atom `ng + i` reads back as
`AHyp (k - 1 - i)`, i.e. `tRel (d - 1 - (d0 + i))`, exactly
`fresh_means`'s `tRel (d' - 1 - d)`).  So the plan's level clause of
`il_to_tterm'` is D3's own `AHyp` clause, read through `tb_at`, and
`il_to_tterm` is unchanged.  `front_ok_at` is WP-D2's `front_ok` at
`Δ ++ Γ` for `tb_at`, with the leaf predicate `L_at`.  After it, D1, D3,
C3 and D4's obligations apply verbatim at every depth.

The one non-trivial obligation is `fh_glob` for a let-bound hypothesis: its
δ code `lp_glob P g` is fixed once by `load` as
`ts_T 0 (lift (S j) 0 b)`, and at depth `k` it must be
`ts_{tb_at k} 0 (lift (S (j + k)) 0 b)`.  That is `tr_lift2`, D1's
`tr_lift` with two tables.  The cases' branch contexts inside the body
come from the declarations and are translated with the table, so they
need `tr_closed_agree`: closed terms read the same with tables that agree
off `AHyp` (closedness from D2's `env_ok`, `eo_view`).  `lv_lift_sh` moves
the leaves.  The same lemmas give `vrep_weaken` (`tb_at_shift`).

## 4. Spec gaps (VL1 as stated is not provable)

**G4: VL1 quantifies over every value.**  `whnf_origin` takes any `v` with
`means P #|Γ| v t`, that is `decode P #|Γ| v = Some (trans t)`.  The
evaluator's soundness (`force_val_sound`) holds only for well-formed values
(`twf`, whose thunk clause says the suspension forces to a reduct of the
thunk's ghost), and for forcing it is UNIVERSAL in the value's decoding
(`tdec`), which is not the readback (`trbw`) that `decode` uses.
Counterexamples for `value := tvalue` and plan §2.1's `decode`:
- **a dishonest thunk**: `Tthunk (None, code_of_t, []) (Thunk.delay (fun _ => w))`
  for any `w`.  Its decode is `t` (`trbw` reads the ghost), and `whnf`
  answers `w`, which need not be convertible to `t`;
- **a readback that is not the decoding**: a value whose `trbw` is a
  β-reduct of its `tdec` (a partial application inside a thunk's
  environment).  Then `means v t` holds for the reduct `t`, but the
  forcing's soundness starts from the `tdec`.  Without confluence of the IL
  calculus, which il2 does not have, the result relates to `t` only
  through a common typed ancestor.

Neither `twf` nor "the decoding is the code of a typed term" can be
decided from the value (thunks are functions), so `decode` cannot filter
them out.  `value` cannot carry them as a proof either: both depend on
the program (`glob`, readings, flags), and `value` does not.

**G5: VL1 does not tie `Γ` to the program.**  `whnf` sees `P` and `v`, not
`Γ`.  So VL1 must hold at every `Γ` of length `d`, whether its
declarations are let-bound or assumptions.  With `fresh_means` and
`whnf_total` the module type is unsatisfiable (when conversion is
consistent, i.e. `O ≢ S O` at `nat`).  Take `v := fresh P 0`, which
decodes to `tRel 0` at depth 1.  Take `Γ1 := [x := O : nat]` and
`Γ2 := [x := S O : nat]`, both of length 1.  `whnf_total` at `Γ1` gives an answer `v'`, and the same `v'` serves at
`Γ2` (`whnf` does not take `Γ`).  VL1 at `Γ1` gives `u1` with `means v' u1`,
`whnf_s Γ1 u1` and `u1 ≅ tRel 0 ≅ O`.  So `u1` is not `tRel 0`
(`ws_rel` requires `decl_body = None`), and by canonical forms (Property1)
`u1`'s head is `O`.  VL1 at `Γ2` gives `u2` with `means v' u2`,
`whnf_s Γ2 u2` and `u2 ≅ S O`, so `u2`'s head is `S`.  But
`trans u1 = trans u2 = decode v'`, and heads survive the erasure: a
contradiction.  The same argument works with a let-bound hypothesis of the
LOADED context read at an assumption context of the same length.

**What v6 needs (proposal, supported by this WP's theorems).**  Replace
`means` in the hypotheses of the operational clauses by a representation
predicate of the instance, keep `means` as its consequence, and give every
clause both directions:

```coq
Parameter holds : prog -> context -> value -> term -> Prop.   (* "v represents t at Γ" *)
Axiom holds_means : forall P Γ v t, holds P Γ v t -> means P #|Γ| v t.
Axiom load_holds  : spec_env -> ... load ... = Some (P, vs) -> All2 typing ts As -> Forall2 (holds P Γ) vs ts.
Axiom whnf_origin : spec_env -> forall delta n P Γ t A v v',
  typing Σ Γ t A -> holds P Γ v t -> whnf delta n P v = Some v' ->
  ∥ ∑ u, holds P Γ v' u × cumulSpec0 typing Σ Γ Conv t u A × whnf_d delta Γ u ∥.
Axiom holds_lift : (* G1 of WP-V4, on holds *) forall P Γ Δ v t, assumptions Δ -> wf_local Σ (Γ ,,, Δ) ->
  holds P Γ v t -> holds P (Γ ,,, Δ) v (lift0 #|Δ| t).
Axiom fresh_holds : forall P Γ na A, (* Γ ,, vass na A well formed *) holds P (Γ ,, vass na A) (fresh P #|Γ|) (tRel 0).
```

The instance: `holds P Γ v t := ∃ Δ, Γ = Γ0(P) ,,, Δ ∧ assumptions Δ ∧
∃ δ, vrep_at P tbd Γ (Ld #|Γ|) δ v t ∧ vdecode tbd #|Γ| v = Some (trans t)`.
`Γ0(P)` is the loaded context; `load` records it, or records the list of
its let bodies, which is all `whnf` depends on.  This WP proves the
`whnf_origin` clause at δ on (`whnf_origin_at`) and at δ off
(`whnf_origin_at_off_full`),
`load_holds` for one goal (`load_rep1` + `load_means1`) and `holds_lift`
(`vrep_weaken`).  The δ of the existential is the flag set the value was
BUILT at, because a thunk forces at the flags of its creation (§6).

WP-V4's G1 (`decode_lift`, `lv-V4` `55224953b`) is `holds_lift` without
the invariant.  It needs `decode` to refuse levels at or above the depth.
`vdecode` does not yet: `tb_at`'s `tb_atom_of` sends an atom `≥ ng + k` to
`AHyp (k - 1 - (g - ng))`, which underflows to `AHyp 0` (§6, V3).

Also: VL0a (`load_means`) has no typing premise, but the decode of an
untyped goal can differ from it (e.g. an empty `tCoFix`, which `pfrag`
excludes and the readback does not restore).  `load_means1` takes
`typing Σ Γ t A`; v6 should add the premise, as `load_total` already has.

## 5. Remainder

1. **Spec v6** (§4): the `holds` refactoring.  This is a spec change and
   must be reviewed as one.  Once it lands, `whnf_origin` for the module is
   `whnf_origin_at` / `whnf_origin_at_off_full`, unpacking `holds`.
2. **`whnf true` on a value BUILT at δ off** (plan §2.4's `delta_loop`,
   V1's `vunfold_all`): the origin of each `unfold1` step is VL1c (WP-V3),
   and the δ-off steps are `whnf_origin_at_off_full`.  The exit (no further
   unfold) is `whnf_s` once `unfold1` declining on a `flex_head` term is
   excluded (VL1d, V3).
3. **Re-target to V1's `ValueEngine.v`** (uncommitted on `lv-V1` when this
   ran): see §6.
4. `load` over a goal LIST: `load_means1`/`load_rep1` are one goal over
   WP-B1's `reduce_front`.  The list version is the same per goal, given
   the list front end's `front_ok`/`front_facts` (D2 over a list: V3).

## 6. What V3 (and V1) must know

- **Value flags.**  A thunk forces at the flags of its creation, so
  `whnf delta` cannot choose the flags of an existing value.  `vwhnf` is
  `force_val`.  VL1 is proved for a value built at the flag set `delta`
  names (`vrep_at … delta`).  `whnf true` on a δ-off value is
  `force_val` then `delta_loop`, whose origin is VL1c (V3) and whose
  `whnf_s` exit needs item 1 above.  `twf (nodelta F)` and `twf F` are
  incomparable.
- **`decode` is `trbw` + `il_to_tterm (tb_at (lp_tb P) (lp_ng P) (d - d0)) 0`.**
  V1's `ValueEngine.decode` should be this, or equal to it by
  `reflexivity`.  `fresh P d := Taccu (TAid (lp_ng P + (d - d0))) []`
  (the probe's `level`) matches `tb_at_level`.  For WP-V4's G1, `decode`
  must answer `None` on an atom `≥ lp_ng P + (d - d0)`.  A check on
  `atoms_of` of the readback, or `tb_atom_of` sending such atoms to an
  atom that reads back as `None`, does it; with that, `decode_lift` is
  `tb_at_shift` + `tr_lift2` on the readback.
- **The loaded value is the THUNK of the code** (`vgoal`), not its run.
  Otherwise `decode` is a reduct of the goal and `load_means` fails.  This
  is plan §2.2's `inject` shape.  `load_rep1`'s proof of the thunk
  invariant (inverting `tdec` on `Tthunk`, then `whnf_sound`) is the
  template for `inject`.
- **Hypotheses stay B1's `AHyp`** in the tables: no renumbering in
  `leaves_at`/`atom_body`/`il_to_tterm` is needed.  The depth is entirely
  in `tb_at`.  `load` over a goal list only has to give `front_ok` at the
  loaded context, plus `fo_atom_lt` (`Hng`) and `fo_body` (`Hbody`), as
  `l1_*` do for one goal.
- **V1's draft `ValueEngine.v`** (read in `../Rocq4All-v1`, uncommitted,
  2026-10-21 00:22) differs in two places.  (a) `vdecode` rewrites atoms
  to `Irel` first (`il_levels`), then `il_to_tterm (vp_tb P) 0`.  The
  re-target lemma is `il_to_tterm tb 0 (il_levels ng nhyp D hyp 0 u) =
  il_to_tterm (tb_at tb ng (D - nhyp)) 0 u` on readbacks whose atoms are
  table atoms or binder atoms `< ng + (D - nhyp)`, by induction on `u`.
  Alternatively V1 adopts `tb_at`, and the lemma is `reflexivity`.  (b) In
  lazy mode the goal values are `mkthunk (nodelta Fd) …`, i.e. built at δ
  OFF.  `load_rep1` carries over with `vrep (nodelta F)` (`whnf_sound` at
  `nodelta F`; `link_ok`'s δ obligation is vacuous there).  `whnf true`
  is then item 2 of §5.
- **Never destruct `reduce_front`** in a hypothesis: `vload1_inv` is the
  interface (D4 rule).
- For `apply_means` / `unfold1_means`: `force_step` is the reusable core.
  `ILLazySound.apply_sound` / `eval_sound` give `tdec` + `ired` of the
  result from the `tdec`s of the inputs, then `canon_ired`, `conv_at`,
  `vrep_t` for the result.  The inputs' `vrep` provide the `tdec`s, which
  are the CODES of typed terms convertible to their meanings.  So
  `apply_means` needs `mkApps s_f s_args` typed, a congruence through the
  witnesses (`cumul_App`-style along the spine).

## 7. WP-V2' (spec v6): the invariant clauses on the instance

File `lazy/theories/ValueInstance.v` (lv-V2, after merging `lazy-value`
`c5f2c96ec`).  lv-V1 (`b3b893ce1`) is still v5-shaped (`whnf` with a δ
flag, `decode` via `il_levels`), so the clauses are stated over V2's own
copies of the operations: `vprog` (the front end's program + its
declarations, loaded context, fuel, goal), `vload` (one goal: WP-B1's
`reduce_front`, the goal value `vgoal`; any other list is declined),
`vfresh`, `vwhnf'` (= `force_val`, no δ flag), `vdec` (= `vdecode` at
`vtbd P d = tb_at (lp_tb) (lp_ng) (d - #|vp_ctx P|)`).

Definitions: `vctx_ok decls P Γ := vp_decls P = decls ∧ reduce_front … =
Some (vp_P P) ∧ ∃ Γ0 Δ, Γ = Γ0 ,,, Δ ∧ trans_local Γ0 = vp_ctx P ∧
assumptions Δ`, and `vholds Σ decls P Γ v t := vctx_ok decls P Γ ∧ ∃ δ,
vrep_at … Γ (vL P #|Γ|) δ v t ∧ vdec P #|Γ| v = Some (trans t)`.

Proved, with v6's statement modulo G7 below: `holds_ctx`, `holds_means`,
`ctx_ok_load`, `ctx_ok_push`, `whnf_idem`, `fresh_holds`, `load_holds`
(per goal; lists of length ≠ 1 are declined by `vload`), `whnf_holds`
(conclusion `whnf_s + vflex_head`), and `holds_lift` (with `spec_env`).
Print Assumptions (all): the driver set (prim types, `proof_irrelevance`,
`guard_checking`, `guard_checking_correct`).

`holds_lift` needs NO change to `tb_at`.  The readback of a held value is
itself the canonical code of a typed reduct (`trbw_sound` +
`canon_ired`), so it reads back one level deeper as the lifted term
(`tb_at_shift` + `tr_lift2` + `canon_back`).  A level at or above the
depth never occurs in a held value.  The `tb_atom_of` underflow fix is
needed only for v5's invariant-free `decode_lift`.

**G7 (new spec gap).**  v6 declares `ctx_ok`, `holds` and `holds_clos` as
`Parameter`s OUTSIDE `Section Spec`, so they cannot depend on `Σ` or on
`declarations`.  Then `whnf_holds` is false for any instance with
`load_holds`.  Load `P` from declarations `D1` (with `c := 0`) to get
`holds P Γ v (tConst c)`.  Then in a `Σ` translating to `D2` (with
`c := 1`), `whnf_holds` asks `tConst c ≅ 0`.  Fix, as in `ValueInstance.v`:
- `ctx_ok : global_declarations -> prog -> context -> Prop`, which lets
  `ctx_ok_load` pin `prog_decls P = declarations`;
- `holds` and `holds_clos` take `{cf} (Σ : global_env_ext) (declarations)`,
  since the invariant says "typed in `Σ`";
- `holds_lift` takes `spec_env`, because weakening and `canon_ired` use
  `wf Σ`.

The other clauses keep their premises.

Remaining for V3: the module ascription `LazyValueM <: VALUE_ENGINE` after
the G7 fix.  `flex_head` is ValueSpec's inductive and `vflex_head` is its
copy (identical constructors).  Re-target onto V1's v6 operations once
they land: `vwhnf'`/`vdec`/`vfresh` are the plan §2.2 definitions.
`load` over a goal list.

## 8. WP-V3 run 1 (spec v6.1, `lazy-value` `33cc6f040` merged)

lv-V1 (`b3b893ce1`) still has no v6-shaped operations modules (its
`ValueEngine.v` has `whnf` with a δ flag, decode via `il_levels`, the v5
view).  So V3 keeps V2's own operations (`ValueInstance.v`, `ValueOps.v`).
The bridge V1 owes is plan §2.2: `whnf` = `force_val`, `decode` through
`tb_at`, values thunks of codes.

**Re-indexed to v6.1** (`ValueInstance.v`).  `holds` is now at the EAGER
flags only: `vholds … := vctx_ok ∧ vrep_at … true v t ∧ vdec …`.  The
instance builds every value at `lp_F` (δ on), which is plan §2.2's
`EagerValueOps`; lazy δ is a V6 refinement.  `whnf_holds` is
`force_origin`'s branch.

**Proved this run** (Print Assumptions: the driver set):
- `load` over a goal LIST.  The front end runs once on
  `goal_of ts = tApp (tSort type0) ts`, a syntactic carrier that is never
  typed; each goal's value is `vthunk n P (vcode P d t)`.
  `ctx_ok_load` and `load_holds` hold for every list; `load_mono`;
  `load_total_ne` for nonempty lists.
- `apply`: `vapply` is the machine's `apply` at `vlink n`.  `apply_holds`
  goes through `rep_of_ired` (the generic "a machine result holds" lemma:
  `trbw_sound` + `canon_ired` twice) and a typed congruence along the
  annotated spine, `cv_mkApps` (`cumul_App` with the spine's own
  annotations, moved between types by `typing_unique_path`).  `apply_mono`
  uses `tle_refl`: the machine's order is reflexive on EVERY value, because
  recursion through `Thunk.force th` is structural.  This makes all the
  mono clauses routine.
- `whnf_mono` (forcing reads no fuel); `fast := false` with `fast_decode`.

**Remaining, with blockers (new spec gaps G8–G11):**
- **G8, totality.** `whnf_total`/`apply_total` are false for any instance
  whose suspensions keep the fuel of their creation (il2's machine).  A
  value loaded at a small fuel is held, yet forcing it is `Tbot` at every
  `whnf` fuel.  Proposal: totality relative to the load fuel,
  `∃ n0, ∀ n ≥ n0, load n … = Some (P, vs) → …`, as V5 uses it.
- **G9, `load_total` on `[]`.** No typing premise gives `wf_local Γ`, so the
  front end's `env_front` is not available.  Proposal: add `wf_local Σ Γ`
  or `ts <> []` (the driver loads `[A; t; u]`).
- **G10, `inject_holds`.** The environment's witnesses are convertible to
  its meanings, not equal to them, so the result's witness is
  `subst0 ss t` and conversion needs `typing_subst_congr`
  (PCUICSubstCongr) with `t` typed under the environment's telescope.
  The clause gives only `typing (subst0 ts t)`.  Proposal: add
  `typing Σ (Γ ,,, Ξ) t T` and `subslet Σ Γ ts Ξ` (the driver has them:
  declared types are typed in their declaration contexts).
- **G11, `view_holds` (and through it `holds_clos`, `closure_*_holds`,
  `plug_holds`, `head_holds`).** It quantifies over EVERY typed `s` whose
  erasure is the child's decode.  For an instance whose invariant ties a
  value to a witness by conversion (every natural one), that needs "equal
  erasures, both typed ⇒ convertible".  In Rocq4All this is
  `TemplateConversionCoherence.typed_erasure_heterogeneous_conversion`,
  under `DeepNormalizationIn` and comparison injectivity, outside the
  driver set.  Proposal: state `view_holds` for the ANNOTATED subterms of
  the parent's term at the view's positions (a relation `vparts t h K` that
  inverts `t` along `view_means`).  The instance then carries an
  annotated-reduction invariant (witness `r` with `r →*a t`, componentwise
  on a weak-head spine) instead of a conversion.
- **Not blocked, next run:** the `view`/`head`/`plug` definitions on
  `tvalue` and `view_means` (equational on `trbw`/`il_to_tterm`;
  blocks: params as thunks of `tblock_pars` in `prho`; `Tpap` of a closure
  normalized to the closure of `drop_lams`; fixpoint and case bodies as
  λ-nest closures).  `unfold1` at δ on is the cofix-under-projection step
  only.  `unfold1_rigid` needs `flex_head t → iflex (canon t)` (the
  converse of `iflex_flex`) against δ-on `ihnf`.  `unfold1_progress` and
  `unfold1_holds` need the step's origin (`cumul_cofix_proj`, red1t's
  `rt_cofix_proj`).  Also `unfold1_mono`/`plug_mono`.  The
  `Module LazyValueM <: VALUE_ENGINE` ascription waits on G8–G11.

## 9. WP-V3 run 2 (spec v6.3, `lazy-value` `8cca364bb` merged)

New file `lazy/theories/ValueView.v`.  It is green, with no `Admitted`;
Print Assumptions is the driver set.

**Done.**
- **The view on `tvalue`** (`vspine`/`vview`).  The accumulator nest is
  flattened, innermost frame first.  Children are the values' own values,
  suspensions of their codes in their environments (`vsusp`), or closures
  of a body under its binders (`vclos`).  The return-clause closure
  (`case_pred`) carries the whole case code in its first binder's domain,
  so `plug` can re-run a case frame.  The structure follows `app_frame`
  (C1).  A fixpoint stuck on an irrelevant recursive argument is a head
  (FixRel), as in V1's draft.
- **The spec's decode of a view over any decode** (`xdecode_*`, verbatim),
  with equations for every head and the case frame (`dec_case_frame`,
  `head_lam`/`head_fix`/`head_prod`, `cofix_split_ok`).
- **`vspine_means`: the walk decodes, for every value shape.**  The
  hypothesis is a well-formed forced value whose readback is the code of a
  typed term.  Typing is used only for variable ranges, the cofix
  encoding, and the scrutinee or recursive-argument subterms.
- **`view_means_env`**: VL4 on held weak-head values, under `spec_env`
  (`held_canon`: a held value's readback is the code of a typed term with
  the held term's erasure).

**Gap: `view_means` has no `spec_env` premise.**  My proof reads typing
through `wf Σ` (`canon_ired`, `typed_rel`).  The instance can close it
without a spec change: `holds` carries `∥ spec facts ∥ ∨ v is a fresh
level`, since `fresh_holds` is the only producer without `spec_env`.
Adding the premise to the clause is cleaner.

**Remaining.**
- **The `holds` refactor** to the reviewer's componentwise annotated
  reduction (`r →*a t`).  It needs new `red1a` metatheory, none of which
  exists:
  1. `red1a` under `lift`, for `holds_lift`.
  2. `red1a` under substitution with reducing substitutions, for
     `inject_holds`.  `red1a` reduces erased positions only, so `subst0 ss t`
     does NOT reduce to `subst0 ts t` when a variable occurs in an
     annotation (the `A`/`B` of `tApp`, the codomain of `tLambda`, a
     projection's `pars`).  The witness must instead be a MIXED
     substitution (`s` at erased occurrences, `t` at annotation ones), and
     its typing needs a replacement lemma beyond `typing_subst_congr`.
  3. **`holds_conv_ctx`.**  Two contexts `Γ0`, `Γ0'` with the same erasure
     (both `ctx_ok`) and different annotated let bodies make a `ra_rel`
     step at `Γ` unreachable at `Γ'`.  The fix: the invariant
     existentially carries the context of the reduction (`conv_ctx` to the
     current one), with conversions moved by `context_conversion_typing`.
  4. Componentwise inversion of `reds_a` on stuck spines.  A held
     weak-head value must have no cofix under projection at a blocking
     position, otherwise `ra_cofix_proj` breaks the inversion.  So `whnf`
     should run the cofix-under-projection step itself (kernel `knr`).
     That step needs the front end to allocate the encoding atoms
     `ACofix meta j` for EVERY component of a mutual block.  WP-B1 only
     allocates the occurring index (**G12**, a front-end change).
- **Then the clauses:** `view_holds` (children at the annotated
  subterms), `closure_enter_holds`/`closure_subst_holds` (`holds_clos` as
  apply statements, proved for each closure kind), `plug_holds`, `vplug`
  (definition from `case_pred`'s domain, `FFix`'s pap, `FProj`'s entry)
  and `plug_mono`, `unfold1` at δ on (`Some None` once `whnf` runs the
  cofix steps) with `unfold1_rigid` (the converse of `iflex_flex`) and
  `unfold1_progress`, `load_total` (relative fuel, with `eval_halts`), and
  the module ascription.

## 10. WP-V3 run 3 (metatheory route; spec v6.3)

Commits on lv-V2: `a8c55a1bc` (the reduction invariant), `7870b00a9`
(`vplug`, `load_total`), then this packet's commit (`head`, `unfold1`,
G13/G14).  `make lazy` is green.  No Admitted, no new Axiom, no
DeepNormalizationIn.

### Done

- **`ValueRep.v` (new).**  `reds_a` (many `red1a` steps), `reds_trans`,
  `reds_cumul` (a reduct is convertible and keeps the type: `red1a_cumul`
  + `cumul_typing`), `reds_origin_a` (C3's `red1t_origin` step by step),
  `canon_ired_a`.  `rep_t v t := ∑ r B, (tdec v (canon (trans r)) ∧ leaves)
  × typing r B × reds_a r t`, which is the reviewer's witness.
  `rep_of_ired_a` gives a machine result's readback as the code of a
  reduct `u`, together with `rep_t w u`.
- **`vholds` switched to the reduction invariant**:
  `ctx_ok ∧ twf v ∧ ∥rep_t v t∥ ∧ vdec v = Some (trans t)`.  Every clause
  is re-proved on it: holds_ctx/means, whnf_idem, fresh_holds,
  load_holds, whnf_holds, apply_holds, holds_of_ired, collect,
  held_canon and view_means_env.  `holds_lift` is proved under `M_a`
  (below).
- **`ValueSteps.v` (new).**
  - `vplug` (frames re-run innermost first: `FApp` apply; `FProj` the
    projection code on `[h]`; `FFix` apply of the pending fixpoint;
    `FCase` the case code carried by `case_pred`, on `rho ++ [h]`).
  - `plug_mono` in the spec's exact form.
  - `vhead_val` (the spec's `head`), with `vhead_twf`.
  - `vhead_whnf`: the head of a forced `twf` value is its own weak head,
    which is the second conjunct of `view_holds`.
  - `vunfold1`: the cofix-under-projection step.  It applies the
    component's body to `cofix_comps` (atom `tb_atom (ACofix meta j)` on
    the encoding, for every `j`) and the rest, then runs `vplug` on the
    frames and `force_val`.  Otherwise it returns `Some None`, since
    `whnf` is at δ on.
  - `unfold1_mono_dec` (see G13).
  - `load_total` in v6.3's relative form: `reduce_front_total` plus
    `eval_halts_c` on `sn_cred_code (acc_red1t …)` per goal, then the
    maximum height.

### The M-lemmas (exact statements, for the metatheory WPs)

- **M-a** (`ValueInstance.M_a`, used by `holds_lift`):
  `forall Γ Δ t u, EngineSpec.red1a Σ Γ t u -> EngineSpec.red1a Σ (Γ ,,, Δ) (lift0 #|Δ| t) (lift0 #|Δ| u)`.
  Only assumption-only `Δ` is used; a premise `assumptions Δ` is
  acceptable.
- **M-e** (`unfold1_rigid`, `view_holds`): annotation coherence of two
  reducts with one erasure,
  `forall Γ r A t w, typing Σ Γ r A -> reds_a Σ Γ r t -> reds_a Σ Γ r w -> trans t = trans w -> whnf_s Σ Γ w -> whnf_s Σ Γ t`.
  It is needed because `red1a` freezes annotations, so the order of steps
  can leave `a` vs `a'` in an annotation, and `ws_fix_irrel` reads
  `aa_sdom`.
- **M-b** (`inject_holds`, `closure_subst_holds`): if the closure
  witnesses are retyped by type uniqueness, the existing
  `typing_subst_congr` may suffice.  Still to confirm when `holds_clos` is
  written.
- **M-c** (`holds_conv_ctx`):
  `forall Γ Γ' t u, conv_context Γ Γ' -> red1a Σ Γ t u -> red1a Σ Γ' t u`,
  plus `typing` transport (`context_conversion_typing`).
- **M-d** (G12, `unfold1_holds`): every `ACofix meta j` with
  `j < #|meta|` is loaded when one is.

### New spec findings

- **G13 (`unfold1_mono`).**  The clause equates the two decodes with no
  premise.  `trbw_mono` only goes `Some ⇒ Some`, and
  `trbw v' = None ⇒ trbw v'' = None` along `tle` is not available (D3).
  The proved form, `unfold1_mono_dec`, has the premise
  `vdec v' = Some u -> vdec v'' = Some u`, as `whnf_mono`, `apply_mono`
  and `plug_mono` do.  The driver only uses it on held values, where
  `holds_means` gives the premise.
  **Fix:** add the premise to `unfold1_mono`.
- **G14 (`unfold1_rigid` / `unfold1_progress` are false).**  Neither
  `fh_fix` nor `ch_fix` requires the recursive argument to be relevant.
  il2 does not force an irrelevant recursive argument (`twa_fix`), and
  `whnf_s` treats the application as neutral (`ws_fix_irrel`).
  **Counterexample:**
  - `Σ ∋ c := stt : sUnit`, with `sUnit : SProp` and one constructor `stt`.
  - `t := mkApps (tFix [f : sUnit → nat := λx.0, rarg 0] 0) [tConst c]`,
    with `aa_sdom` of the argument irrelevant.
  - `whnf_s t` holds (`ws_fix_irrel`), and so does `flex_head t`
    (`fh_fix` + `fh_const`).
  - The instance's weak head is `Taccu (TAfix ⟨thunk of c⟩ (Tpap fix [] true)) []`.
    Its view is `HFix`, so `unfold1` answers `Some None` at every fuel.
  - So `unfold1_rigid` (`flex_head t -> False`) fails, and so does
    `unfold1_progress` (no step).  The same holds for `ch_fix` with a
    cofix projection in the irrelevant position.

  **Fix (proposed):** `fh_fix`/`ch_fix` take
  `nth_error args narg = Some a -> isSortRel a.(aa_sdom) Relevant`, as
  `ws_fix_stuck` vs `ws_fix_irrel` already split.  Alternative: the
  instance forces the irrelevant argument in `unfold1`, which costs a
  separate frame kind.
- The `view_means` `spec_env` gap (run 2) is still open.

### Remainder (unblocked, not done)

- `holds_clos` and `closure_enter_holds` / `closure_subst_holds`, as
  `apply` statements through `reds_cumul` + `typing_subst_congr`.
- `unfold1_holds`, after M-d.
- `unfold1_rigid` / `progress`, after G14 and M-e.
- `view_holds` / `plug_holds`, after M-e.
- `holds_conv_ctx`, after M-c.
- `inject`.
- The ascription `LazyValueM <: VALUE_ENGINE`.

## 11. WP-V3 run 5 (takeover, 2026-10-21; spec v6.7 merged)

`make lazy` is green. There is no Admitted and no new Axiom. `Print Assumptions whnfc_holds` and `holds_conv_ctx` give the driver set: guard_checking(_correct), proof_irrelevance and the primitives. `DeepNormalizationIn` does not appear.

### Done

- **M-c (`Red1aCtx.v`).**
  - `holds` now carries the context of its witness reduction existentially: `ValueInstance.rep_c := ∑ Γr, ctx_ok P Γr × wf Γ × wf Γr × conv_ctx Σ Γ Γr × rep_t Γr …`.
  - Why: `red1a`'s δ step on a let reads THE context's body, and two `ctx_ok` contexts may differ there.
  - Consumers read the witness at Γ by context conversion (`rep_c_conv`).
  - `holds_lift` extends both contexts (`conv_ctx_app_same`).
  - **`holds_conv_ctx` is proved** (`conv_ctx_trans`).
  - Also proved: `whnf_s_conv_ctx`.
- **M-b consumer (`Red1aSubst.v` §6, merged from lv-Mb).** `held_subst`/`held_at` now take, at assumption positions, the CONVERSION form `typing r B × cumulSpec0 Γ Conv r t B` instead of `reds_a` (M-c's existential context). The proofs only ever used `reds_cumul`. Approved by the coordinator; note for the review: the lemma's shape moved.
- **M-d (front end).**
  - `leaves_at` emits `Latom (ACofix meta j)` for every `j < #|mfix|`.
  - Proofs adjusted in LazyReflect, LazyReadbackTrans, LazyFrontEnv, LazyFrontTotal, ValueDepth and ValueView. No statement changed.
- **G12: the cofixpoint step in `whnf` (`ValueCofix.v`, `ValueWhnf.v`).**
  - `vwhnfc n P v`: force, then at most `n` times (`vloop`/`vstep`):
    - read the forced value back;
    - `credex`: find a projected cofixpoint at the bottom of the code's spine (application head, projection argument, scrutinee of a NON-frozen case, relevant recursive argument);
    - replace it by the unfolded body;
    - force the thunk of the new code, at the program's fuel.
  - Departure from the kernel's in-place `knr` contraction: the readback re-evaluates the frames from their codes. Cofixpoint projections are rare on the measured corpus.
  - The lemmas:
    - `tcredex_red1t`: a step is `rt_cofix_proj` under congruences.
    - `credex_ts`: the code-level step commutes with the strict translation, given the leaves' tables facts (`tables_facts`).
    - `tcredex_leaves`: the leaves stay loaded (M-d).
    - `cofix_head_fires`: a typed `cofix_head` term makes `tcredex` fire.
  - **`whnfc_holds`** is v6.4's VL1 in full: the held answer's term is `whnf_s` with no `cofix_head`.
  - Also proved: `whnfc_idem`, `whnfc_mono` (the values do not depend on `n`).
- **`unfold1` (eager instance, `ValueWhnf.v` part E).**
  - Values are built at δ on and `vwhnfc` fires the cofixpoint steps, so `unfold1` always declines.
  - `unfold1c_rigid` is proved: `whnfc_holds` + M-e (`whnf_s_erasure`) + `flex_whnf`. `flex_whnf` says a `whnf_s` term has no v6.7 `flex_head`; it needs G15.
  - `unfold1c_progress` (contradictory premise), `unfold1c_holds` and `unfold1c_mono` are proved.
- **Spec finding G15** (fh_case/ch_case through an irrelevant case). Accepted and applied as v6.7.

- **`inject` (`ValueInject.v`).**
  - `vinject P d env t` is the thunk (`vsusp`) of `t`'s strict code at depth `#|env|` over `env`. It answers `None` unless every leaf is loaded (`memb_at`, sound for `vL`) and the code is scoped. These are run-time checks, not proof inputs.
  - **`inject_holds` (v6.6.1) is proved.**
    - `env_witnesses` builds the third-way witnesses: an assumption's own witness, and `subst0 rs' b` at a let (by `env_lets` and `tr_subst`). Each comes with its `tdec`, leaves and `twf`.
    - `held_at_typing` (Red1aSubst §6) types `subst0 rs t` and converts it to `subst0 ts t`.
    - The held term is the thunk's readback (`holds_of_ired` at the identity reduction).
- **`holds_clos` (`ValueInject.v` §4).**
  - `vholds_clos` is defined as the two `apply` statements, which the spec allows. It mentions only `apply`, `fresh` and `holds`.
  - `closure_enter_holds` and `closure_subst_holds` are its projections. Proving these statements for each closure the view builds is therefore `view_holds`' obligation.
- **`view_means_c`**: VL4 at `vwhnfc`, from `view_means_env`.
- **Print Assumptions** of `holds_conv_ctx`, `holds_lift`, `whnfc_holds`, `whnfc_idem`, `unfold1c_rigid`, `unfold1c_progress`, `view_means_c`, `inject_holds` and `apply_holds`: `guard_checking`, `guard_checking_correct`, `proof_irrelevance` and the primitive-type axioms only.

### Remaining (for the ascription `EagerValueM <: VALUE_ENGINE`)

The instance's operations are fixed:
- `whnf` = `vwhnfc`, `apply` = `vapply`, `inject` = `vinject`, `unfold1` = `vunfold1c`;
- `view` = `vview`, `head` = `vhead_val`, `plug` = `vplug`;
- `fast` = `vfast`, `decode` = `vdec`, `holds_clos` = `vholds_clos`.

Every clause is proved except these three:

1. **`view_holds`** (the largest item).
   - (a) A spine-inversion lemma for `reds_a`. The witness `r` of a forced value has a frozen spine: no bodied head, relevant cases and recursive arguments neutral, no cofix-proj at the bottom (`vstep` = `Some None`). Every `red1a` step from `r` is then inside a component, and the shape is kept. So `t` has the same spine, and the children are reducts of the witness's children, at `Γr` or its binder extensions (M-c).
   - (b) The children's `holds`: their `tdec` is the sub-code, their typing is subterm typing, and their decode comes from `view_means`' equations plus injectivity.
   - (c) `vholds_clos` for each closure kind:
     - the λ value itself (`apply_holds` + `holds_lift` + `fresh_holds` + β);
     - the dummy-domain closures `vclos` of block bodies and case branches, and the case predicate. These go by `apply_sound` with environment witnesses, as `env_witnesses`.
   - (d) `vhead_val`'s readback has no `credex` redex, so `vwhnfc` fixes it.
2. **`plug_holds`**: frame by frame. Use `apply_holds` for `FApp`/`FFix`; for `FProj`/`FCase`, `eval_sound` on the frame's code over its environment. Carry the conversion along `frames_of` with the congruences (`cv_app` style).
3. **`load_total` for `vwhnfc`.** Each loop step is ≥ 1 `red1a` step along one chain from the goal, so `SN` (Acc) bounds the loop. The thunks run at the load fuel, so take `n0` ≥ the halting heights along the chain (`eval_halts_c`) and the chain's length. Readbacks are fuel-independent above the heights (`trbw_mono`).

Then:
- the module `EagerValueM` (transparent), with the mirror inductives `vflex7`/`vcofix_head` placed as the module's `flex_head`/`cofix_head`;
- `LazyValueM` (δ-off build with a real `unfold1`), which reuses everything except `unfold1_*`.

Superseded and kept for history: `ValueSteps.vunfold1` (the v6.3 cofix step in `unfold1`) and `ValueInstance.whnf_holds` (force only; it is now the first step of `whnfc_holds`).

### Departures (from Rocq's kernel / il2's engine)

- **The cofixpoint step goes through a readback and a re-evaluation** (`ValueCofix.credex`, `ValueWhnf.vstep`), where the kernel's `knr` [FCoFix] row under [Zproj] (`cClosure.ml:1900-1910`) contracts in place.
  - Steps: the forced value is read back (`trbw`); the projected cofixpoint at the bottom of the code's spine is unfolded on the code; the thunk of the new code is forced.
  - Why: il2's machine keeps cofixpoints inert (WP-B1's encoding) and has no cofixpoint rule. On codes, the step's soundness is a Template-level lemma (`credex_ts` + `tcredex_red1t` + C3's `red1t_origin`). No machine invariant changes.
  - Cost: performance only, and only on a cofixpoint under a projection. The step is O(size of the spine's code). The frames are re-evaluated from their codes, and the frames' arguments lose their forced state: they are re-suspended as their codes. Values without a projected cofixpoint at the bottom pay one readback per `whnf` call. Measure with V1; a refinement (contracting in place on the value) is a V6 candidate.

## 12. WP-V3 run 6 (takeover of run 5, 2026-10-21; spec v6.7)

Branch `lv-V2`, append-only.  `make lazy` green at every commit; no
Admitted, no new Axiom.

### Done (item 1 (a): the frozen spine)

- **`Red1aSpine.v` (new, term level).**
  - `red1a_bodies`/`reds_bodies`: a step reads its context's let bodies
    only (`same_bodies`).  Needed because a body steps under the binder's
    CURRENT type while the type steps too (λ, Π, fix bodies, case return
    clause and branches); on let-free binder contexts any two contexts of
    one length have the same bodies (`same_bodies_assumptions`).
  - `fix_spine_step`: a step of `mkApps (tFix m i) args` whose recursive
    argument is not a relevant constructor (`fix_nf`) is in the block or in
    one argument.
  - **Lemma A/B (`frozen_step`)**: `whne_s r`, no `vcofix_head r`, `red1a r
    u` ⇒ `u` is `whne_s`, has no `vcofix_head`, same bottom constructor
    (`hkind`).  (`flex_head` needs no hypothesis: `whne_s` excludes it.)
    Proof by induction on `whne_s`; wf Σ only (declaration injectivity).
  - Componentwise reductions (`reds_*_inv` / `reds_*_frozen` /
    `reds_app_rigid`): λ, Π, `tInd`, `tConstruct`, `tFix`/`tCoFix`
    (`fix_comp`), frozen applications, rigid applications (`rigid`: sort,
    Π, ind, constructor, cofix heads), frozen projections, frozen cases
    (`case_comp`: params, indices, the return clause under its context
    when let-free, the branches under theirs when let-free).  The let
    pattern of a case context does not depend on the parameters
    (`inst_ctx_assumptions`).
- **`ValueFrozen.v` (new).**
  - `fne_t`: the erasure of "frozen" (`whne_t` with the projected cofixpoint
    excluded at the relevant spine positions).
  - `frozen_erase` (typed frozen ⇒ `fne_t` erasure), `frozen_origin` (typed
    + `fne_t` erasure ⇒ frozen; via `whne_s_origin` and `fne_tcredex` +
    `cofix_head_fires`).
  - `tdec_fne`: for a forced well-formed value, `fne_t (img (trbw v))` ⇒
    `∥fne_t (img T)∥` for its decoding `tdec v T`.  This is how the
    WITNESS (whose code is `tdec`, not the readback) is shown frozen: the
    held term `t` is frozen (`held_whnf_s` + `vstep = Some None` +
    `credex_ts`), `img (trbw v) = trans t`, so `trans r` is `fne_t`.

### Also done (ValueViewHolds.v, item 1 (b)–(d) started)

- (b) mirror inductives `vcase_of`, `vframes_of`, `vblock_of`,
  `vhead_of`, `vview_of`, `vapp_frame` (with `Local Unset Elimination
  Schemes`: Rocq spends minutes generating their recursors; they are only
  constructed).
- (c) `cw`, `holds_of_cw`, `args_cw`; `frame_app` (an `FApp` frame from a
  componentwise argument list).
- (d) `VHn` (statement) and its projection case `vh_proj`, the template
  for the other cases.  Red1aSpine §5 added `frozen_app_head`,
  `frozen_proj_inner`, `frozen_case_inner`, `frozen_fix_arg`, `args_reds`,
  `reds_mkApps_frozen`, `reds_mkApps_rigid`.
- Print Assumptions (`reds_case_frozen`, `tdec_fne`, `frozen_origin`,
  `vh_proj`): the driver set only.

Pitfalls met (for the successor): `inversion` on `tdec`/`tdecs` whose
index is `cnn r` is slow and loses equations under `subst`; state a Prop
`exists` package by inversion first (as `vh_proj`'s `Hd2`).  Conclusions
in `Type` (`fne_t`, `vframes_of`) cannot be reached by inverting Prop
facts: squash (`tdec_fne` is `∥…∥`) or keep the goal Prop (`VHn` is
squashed).

### Remaining, with the plan (precise; successor: continue at (d))

1. **`view_holds`** — new file `ValueViewHolds.v` (after `ValueInject`).
   - (b) Mirror inductives over `vholds`/`vholds_clos`: `vcase_of`,
     `vframes_of`, `vblock_of`, `vhead_of`, `vview_of`, constructor for
     constructor as `ValueSpec` (the module re-declares the spec's and
     converts).
   - (c) The child-witness package `cw P Γ Γr c rc sc` := `twf c`, `tdec c
     (canon (trans rc))` + leaves of `rc`, `typing Σ Γr rc _`, `reds_a Γr rc
     sc`, `∃U, trbw c = Some U ∧ img U = trans sc`; `cw` + the context facts
     (`vctx_ok P Γ`, `vctx_ok P Γr`, wf, `conv_ctx Γ Γr`) give `vholds P Γ c
     sc`.  Children's `tdec`/leaves come from the code inversions of the
     WITNESS `r` (as `vspine_means` does for the readback: `ts_spine_inv`,
     `ts_inv_proj`, `ts_inv_case`, `ts_atom_spine`, `ts_inv_fix`,
     `origin_spine`, `tred_*_inv`, `tpos_mkApps_inv`); the target side
     `sc` comes from `Red1aSpine` on `r →* s`, and its readback equation
     from the parent's by Template injectivity of `img` on spines
     (`img_spine_nonatom`, `trans_mkApps`), no leaves needed on `s`.
   - (d) [`VHn`, `vh_proj` DONE] `VHn w`: for `w` forced, `cw … w r s`, `frozen Γr r`,
     `vframes_of P Γ s acc t` ⇒ `∥vview_of P Γ t (fst (vspine P w acc))
     (snd (vspine P w acc)) (vhead_val P w)∥`, by the cases of `vspine`:
     `TAid` (level/const atom; the other atoms and the non-accumulator
     shapes contradict `fne_t (trans r)` exactly as the bad heads of
     `tdec_fne`; plan for `TAid`: `ts_atom_spine`/`ts_atom_head` on `cnn
     r`, cofix/sort/ind heads contradict `frozen r` via `whne_hkind`; the
     rel/const head does not step (invert `red1a` on `tRel`/`tConst` against
     `ws_rel`/`ws_const`); the head's image `img (Iatom g) = trans h` by
     `canon_back` at `Γr` shows the atom is not a cofix atom, then
     `img_atom_spine` + `tmkApps_inj` give the arguments' images; the level
     arithmetic of `atom_view` as in `vs_id`; head value `Taccu (TAid g)
     []` held with witness `h` itself), `TAproj` (DONE: recursion, `reds_app_frozen` +
     `reds_proj_frozen`), `TAswitch` (frozen: `HCase` head; else recursion
     with the `FCase` frame; `reds_case_frozen`), `TAfix` (relevant:
     recursion with `FFix`; irrelevant: `HFix` head with `pre ++ r ::
     args`), `Tfix`, `Tpap (Tfix) _ false` (`HFix`).
   - (e) Top level per value shape (as `vs_*`): neutral shapes ⇒ `frozen r`
     (above) then `VHn`; `Tclos` λ (`reds_lambda_inv`; body closure by
     `apply_holds` + `holds_lift` + `fresh_holds` + β); `Tprod`
     (`reds_prod_inv`); `Tblock`/`TActor` (`reds_construct_inv`, `vo_construct`);
     sort/ind/cofix atoms (`reds_app_rigid`, `reds_ind_inv`,
     `reds_cofix_inv`); `TAapp` (rigid).
   - (f) **Under-applied λ (`Tpap` λ-heads): the witness is a β-redex /
     fix-redex, not frozen.**  Its `HLambda` body closure is `v` itself
     (`apply_holds` on `holds v t`, fine), but the DOMAIN child
     `vsusp A (rev args ++ rho)` has `tdec` = the domain under the
     UNREDUCED arguments; a witness would need "a reduction of a
     β-redex nest to a λ passes through the β-reduct" (standardization).
     Planned DEPARTURE instead: `vspine` builds that domain as `vsusp A' []`
     with `A'` the domain of the readback code (closed; `trbw` already
     computed it).  Then the witness is `t`'s own domain with `rs_refl`.
     `vs_pap` (view_means) changes by one equation (same image).  Cost:
     the domain loses the forced state of the arguments' thunks; only for
     an under-applied closure's domain.  Not yet applied.
   - (g) The closure lemma `CL` (Π codomain, fix bodies `vclos #mfix b rho`,
     case predicate `case_pred` and branches `vclos k b rho`): for a
     closure whose apply with `k` arguments evaluates code `b` in `rev
     args ++ rho`, a body witness `b_r` under `Γr ,,, Δ_r` (let-free) with
     `canon (trans b_r) = dsubst (tdecs rho) k b`, `b_r →* b_t` under it,
     `Δ_r` reducing to `Δ` componentwise ⇒ `vholds_clos P Γ c Δ b_t`.
     (1) fresh arguments: witness `b_r` itself at `Γr ,,, Δ_r`; (2)
     arguments `vs` held at `ts`: witness `subst0 (rev ws) b_r` (`ws` the
     arguments' witnesses), code by `icode_subst`-style composition, typing
     and conversion by Red1aSubst §6 (`held_at_typing`), as
     `inject_holds`.  Machine side: unfold `vapply` on a λ-nest closure to
     the body's `whnf`, `whnf_sound`.
   - (h) `vhead_val`'s readback has no `credex` redex (it is a spine
     suffix of `v`'s), so `vwhnfc` fixes it.
2. **`plug_holds`** — no spec change needed, but two INSTANCE changes
   (settled by analysis, not yet applied):
   - The obstacle: for an `FCase` frame over a NEUTRAL new head, the
     result is a stuck match whose `holds` needs a TYPED witness with the
     result's code.  With the current `vplug` (re-run of the case code
     carried by `case_pred`, over the case node's environment `rho`), that
     code is built from `tdec`-codes of `rho`, i.e. from `v`'s witness's
     case components; typing `tCase ci p_r r_x brs_r` needs `p_r`
     coherent with the new scrutinee's type, i.e. `p_r ≡ p` for the
     driver's `frames_of` predicate `p` — two typed terms with one
     erasure, not available.  The frames' own `p`/`brs` are typed (they
     are subterms of the typed `t'`), but their codes are READBACK codes,
     and `frames_of`'s `preturn`/branch bodies are tied to the frame's
     closures only by `holds_clos`'s apply statements, which give no
     erasure.
   - Fix (instance-internal; the spec lets the instance define
     `holds_clos`): (i) `vholds_clos P Γ c Δ b` additionally states the
     closure's decode, `xdecode_closure (vdec P) #|Γ| #|Δ| c = Some (trans
     b)` (view_holds proves it from the same facts as the children's
     decodes); (ii) `vplug`'s `FCase` re-runs `Icase` built from the
     READBACK codes of the frame's parameters, predicate and branches
     (closed codes, empty environment) on the new head.  Then the witness
     is `tCase ci p r_x brs` with the frame's own `p`/`brs` (typed, since
     `tCase ci p t0' brs` is a subterm of `t'` and `r_x ≡ t0'`), its code
     is the re-run code, and `rep_of_ired_a` + `cv`-congruences carry the
     conversion through the remaining frames.  Departure: the re-run
     loses the sharing of the case's environment (re-suspended readback
     codes); `plug` runs only on the driver's irrelevant-case step.
   - `FApp`/`FFix`: `apply_holds`.  `FProj`: witness `tProj p .. r_x`.
3. **`load_total` for `vwhnfc`** (plan of §11 unchanged).
4. **Ascription** (plan of §11 unchanged; mirror inductives of 1 (b)).

V6 candidate (performance, flagged by run 5): guard `vstep`'s readback by
a value-level test "is there a projected cofixpoint at the bottom of the
value spine" (`TAproj p w` with `w = Taccu (TAid g) _`, `g` a cofix atom,
through the frames `credex` walks).  Not done; to be proposed after the
ascription.

## 13. WP-V3 run 7 (takeover of run 6, 2026-10-21; spec v6.7)

Branch `lv-V2`, append-only.

### Instance changes (commit `0e55f94e8`; `make` green, no Admitted)

- **Tpap domain (`ValueView.pap_dom`)**: the view of an under-applied
  λ-nest (`Tpap (Tclos ..) args false`, `Tpap (Tfix ..) args true`) is
  `HLambda na (pap_dom v) v` with `pap_dom v = vsusp A' []`, `A'` the
  domain of v's READBACK code (closed, stripped).  `vs_pap` adapted
  (`head_pap`).  The domain's witness is then the held term's own domain
  (`rs_refl`).
- **`vholds_clos` third clause (`ValueInject.v` §4)**: `∃U, trbw c = Some
  U ∧ drop_lams #|Δ| U = trans_at decls (vtbd P #|Γ|) lvl strict #|Δ|
  (trans b)` (the closure's canonical readback).  Instance-internal (the
  spec lets the instance define `holds_clos`); `closure_*_holds` are
  still projections.  view_holds must prove it per closure; plug_holds
  reads it to type the plugged case.
- **`vplug` FCase (`ValueSteps.plug_frame`)**: forces `dsubst es 0
  (Icase ci pars pr (Irel #|rho|) brs)` in `[h]`, `es = trbws rho`, with
  `(ci,pars,pr,brs,rho) = case_code pred` (was: the code in `rho ++
  [h]`).  `plug_frame_mono` adapted.

### Departures (added)

- **Under-applied λ domain re-suspended from the readback** (`pap_dom`).
  Kernel: the domain of a partially applied λ is the closure `FCLOS (A,
  subs)` sharing the arguments.  Here the domain is a fresh suspension of
  a readback code: the arguments' forced state is not shared with the
  domain, and the readback (O(size of v)) is paid when the domain is
  forced.  Only on under-applied closures' domains (conversion of two
  such λ's compares domains).  Why: a typed witness for the code-domain
  over the UNREDUCED arguments needs standardization (a β-redex nest
  reducing to a λ passes through its β-reduct).
- **Plugged case re-run on readback codes** (`plug_frame` FCase).
  Kernel: `zip` rebuilds the `ZcaseT` with its closure environment
  shared.  Here the case's environment is replaced by its readback codes
  (closed), so its thunks' forced state is lost (re-suspended codes) and
  the readback of `rho` is paid per plug.  `plug` runs only on the
  driver's irrelevant-case step.  Why: the witness of the plugged case
  must be typed with the driver's `frames_of` predicate/branches; only
  canonical codes of those (vholds_clos' readback clause, held_canon of
  the parameters) give a typed witness with the re-run code.

### Work split (run 7, helpers in parallel; files)

- `ValueViewHolds.v`: VHn cases `vh_id`, `vh_aclos`, `vh_aapp`,
  `vh_actor`, `vh_alet`, the contradictory non-accumulator shapes.
- `ValueClosHolds.v` (new): the closure lemma CL (vclos, case_pred, Π
  codomain; the three vholds_clos clauses).
- `ValuePlugHolds.v` (new): plug_holds frame by frame (`vframe_ok`,
  one-frame lemma, `plug_prefix_holds` for any list of view frames, so a
  prefix clause is a corollary).
- `ValueLoadTotal.v` (new): `load_total_c` for `vwhnfc`.
- `ValueHeadFixed.v` (new): `vhead_fixed_c` (item 1 (h)).

### For the spec agent (v6.8, the prefix plug)

`ValuePlugHolds.v` (in progress) proves plug_holds frame by frame:
`vframe_ok P F` (instance predicate, true of every frame of `snd (vview
P v)` for a held forced `v`, hence of every innermost-first prefix);
a one-frame lemma; `plug_prefix_holds`: for ANY list `K1` of
`vframe_ok` frames, `holds P Γ x t0' -> frames_of P Γ t0' K1 t1 ->
typing Σ Γ t1 A -> plug n P K1 x = Some v' -> ∥origin P Γ t1 A v'∥`.
A clause with `K = K1 ++ K2` (view frames) and `plug n P K1 x` is
then a corollary; no instance change needed.

### State (run 7, later)

- Spec v6.8 (`plug_prefix_holds`) and v6.9 (`frames_letfree` premise on
  both plug clauses; run 7's spec finding: with a let in the predicate
  or branch context `case_of` does not tie `preturn` to the frame, and
  plug_holds is false there) merged.
- **Done**: `ValueLoadTotal.load_total_c` (VL3 for vwhnfc);
  `ValuePlugHolds.plug_prefix_holds_c`/`plug_holds_c` (frame by frame:
  `vframe_ok`, `view_frames_ok`, one-frame lemmas `plug_app/fix/proj/
  case`, `vplug_frames_origin`; over the mirror `pframes_of` with
  `frames_letfree`); `ValueHeadFixed.vhead_fixed_c` (item 1 (h));
  `ValueClosHolds` CL (`CL_vclos(_forced)`, `CL_case_pred`,
  `CL_prod_cod`, `CL_susp`, hypothesis package `clos_wit`; the leaves
  of the target body are a hypothesis: reduction does not preserve
  loaded leaves, take them from the parent's `held_canon`);
  ValueViewHolds VHn cases `vh_id`, `vh_pap` (modulo its stuck-fix
  case), and the contradictory shapes (`vh_aclos`, `vh_alet`,
  `vh_aapp`, `vh_prod`, `vh_actor`, `vh_block`, `vh_clos`, `vh_thunk`,
  `vh_bot`).
- **Instance changes (more)**: vholds_clos' readback clause also states
  the body's loaded leaves; `vclos` (k > 0) wraps its body in `Iforce`
  (CL finding: a λ body — every fixpoint body, a branch returning a
  function — would be absorbed by `bind_nest` into an under-applied
  nest with dummy `Ictor 0` domains, no typed term's code).  Departure
  cost: one `Iforce` step per closure entry; `strip` erases it, so
  decodes/readbacks are unchanged.
- **Remaining for view_holds**: VHn for `TAswitch` (frozen: HCase head
  with `vcase_of` by CL_case_pred/CL_vclos; else FCase frame + recursion),
  `TAfix` (relevant: FFix + recursion; irrelevant: HFix), `Tfix` and
  `Tpap (Tfix ..) _ false` (HFix, `vblock_of` by CL_vclos); the top
  level per shape (§12 (e)); assembly `view_holds_c`.
- Ascription `ValueEager.v` being drafted (all clauses but view_holds
  available).
- **Instance change (approved by the coordinator)**: `vspine`'s relevant
  `TAfix` frame is `FFix (Tpap (Tfix mfix rho i) pre false)` (was the
  accumulator's own `Tpap .. pre true`, which is not `twf` since
  `#|pre| = rarg`; counterexample `x : nat ⊢ (fix f (n:nat) : nat := 0)
  x`, view `(HLevel x, [FFix fp])`, no `frames_of`).  tdec/decode ignore
  `skip`.  Plug then re-enters through `enter_fix`'s recursive-argument
  test, the kernel's `zip` semantics.  Cost: one rarg test per FFix plug.
- **Ascription finding (tooling)**: `Module _ <: VALUE_ENGINE` ran out of
  memory (>12 GB) even for a verbatim Axiom copy of the module type.
  Minimal repro (imports PCUICAst only): `gates/repro/subtyping_blowup.v`
  (>40 s; possible upstream Rocq bug in Subtyping.check_inductive's
  universe-inferring conversion: fresh levels of Type-valued definitions
  used by constructors at a NON-uniform term argument, `b x : A x -> B
  n`).  Not fixed by template=no, Auto Template Polymorphism off,
  Minimization ToSet off, or opaque ascription; fixed by a named global
  universe: spec diff proposed (`Universe value_u.`, `case_of`/
  `block_of : Type@{value_u}`; full check then 11.9 s, 1.2 GB).
- **Instance-internal**: holds/holds_clos sealed in the module behind an
  opaque signature with an equation (transparent vholds made scheme
  generation for frames_of/head_of/view_of OOM).

### State (run 7, end of the afternoon) and plan for a successor

- Spec v6.10 merged (`whnf_fix` = `ValueWhnf.whnfc_fix`; `unfold1_rigid`
  at an independent fuel = `unfold1c_rigid_m`).
- `ValueEager.v`: module `EagerValueM` (transparent; holds/holds_clos
  sealed with `holds_def`/`holds_clos_def`), every v6.10 clause except
  `view_holds` and `whnf_idem` (placeholders as comments).  Ascription
  (`Module EagerValueM_check : VALUE_ENGINE := EagerValueM.`, commented
  out) needs the spec's `value_u` annotation (proposed to the
  coordinator) and the same annotation on the module's copies of
  `case_of`/`block_of`.
- `whnf_idem`: the spec clause has no spec_env; `whnfc_idem` used it
  only for "the post-cofix-step value is twf/not a thunk".  In progress
  (`ValueIdem.v`): code-level proof (readbacks of twf values closed and
  ifix_ok, credex preserves both, so the re-forced thunk is twf).
  Fallback (instance change, O(1)): vwhnfc answers None on a thunk
  result.
- `view_holds`: `ValueViewHolds.vh_all` (VHn for every value; `VHn` now
  also takes `trbw w = Some (cnn s)` and the leaves of `trans s`),
  `view_of_frozen`, `view_holds_split` (neutral ⇒ the view; else v is
  held at a rigid u0).  In progress: the rigid shapes (sort, Π, λ incl.
  Tpap λ-heads with `pap_dom`, ind, constructor, cofix atom spine), then
  `view_holds_c` (with `vhead_fixed_c`), then the ValueEager clause.
- Then: uncomment the ascription; `LazyValueM` (δ-off build with a real
  unfold1; see ValueEager.v's end comment: re-prove whnfc_holds,
  load_holds, inject/apply_holds, view_means/view_holds, the plug clauses
  and load_total at δ-off flags; the flex_head converters become live).
- `whnf_idem` DONE without spec_env (`ValueIdem.whnfc_idem_nohs`, code
  level; no instance change).  Spec v6.11 (`value_u`) merged; scratch
  ascription with view_holds as the only Axiom passes (9.8 s).
- `view_holds`: `ValueViewHolds.view_holds_c_nc` (every head but
  HCoFix; rigid shapes `rigid_sort/ind/ctor/prod/clos/lam_rb`,
  `lam_clos` via `beta_apply`).
- **Instance change (in progress, approved pattern)**: `atom_view`'s
  ACofix components' bodies become `vclos #|meta| (drop_lams #|meta| U)
  []`, U the readback of the encoding's body argument.  Finding: the
  encoding's closures `hole_lams k na (Iatom hole) (ts k body)` have
  arity k+1 when the body is a λ, so apply with k args gives a Tpap
  whose decode has the hole atom as a domain (no typed term's code);
  counterexample `cofix f (n : nat) : Stream := Cons n (f (S n))`.
  DEPARTURE cost: one readback per cofix-head view; the bodies' forced
  state is not shared (kernel: FCLOS of the body).
- Next (successor): the cofix case, `view_holds_c`, the ValueEager
  view_holds clause (mirror → module converters), uncomment the
  ascription, Print Assumptions; then LazyValueM.

### Ascription DONE (run 7)

- `ValueEager.EagerValueM_check : VALUE_ENGINE := EagerValueM` (spec
  v6.11) compiles (11.9 s, 1.2 GB).  `make` green; no Admitted, no new
  Axiom.  Print Assumptions (view_holds, plug_prefix_holds, load_total,
  whnf_holds via the checked module): guard_checking,
  guard_checking_correct, proof_irrelevance, primitive types;
  whnf_idem: guard_checking only.
- Cofix-head departure applied (`ValueView.cofix_body`/`cofix_bodies`:
  `vclos k (drop_lams k U) []`, U the readback of the body argument);
  `rigid_cofix` proves the case; `view_holds_c` has no HCoFix premise.
- **Next: `LazyValueM`** (δ-off build with a real unfold1): see
  ValueEager.v's end comment.  Known issue for it: `ValueSteps.vunfold1`
  /`cofix_step` re-encode components with `cofix_enc ds`, which now gets
  the new body values (not the encoding's `hole_lams` closures), so the
  re-encoded components no longer read back canonically; take the
  encoding from the accumulator's own arguments (those `vhead_val`
  keeps) instead.  Does not affect EagerValueM (`vunfold1c` declines).

## 14. WP-V3 run 8 (LazyValueM; takeover of run 7, 2026-10-21; spec v6.12)

Decisions taken without Fable (user's instruction), with their costs.

- **v6.12 merged** (`f3d667b86`, merge `e3bf4a99d`): `vo_fix` with
  `fix_lead_ok`, `ho_fix` removed.  EagerValueM is re-proved first
  (ValueViewHolds' mirror + `fix_head_view`, ValueEager's copies),
  before any lazy work touches shared files.
- **D1 (flags as program data).**  The generic engine's `vprog` carries
  `vp_delta : bool`; the machine runs at `vF P := if vp_delta P then
  lp_F else nodelta lp_F` (`vthunk`/`vlink` take the flags).  `vctx_ok`
  and the front-end facts are unchanged: they speak of the δ-on SOURCE
  program (`front_ok` at `lp_F`).  Every machine result is sound at
  `vF P` and lifted to `lp_F` by `ired_mono_flags` (`vF ≤ lp_F`).  So no
  clause statement changes and no mode argument is threaded.
  Kernel: one `infos` with `RedFlags` per conversion; same shape.
- **D2 (copies, then factor).**  The generic files are NEW copies
  `VG*.v` of `Value*.v` (lv-V2 stays green: EagerValueM is untouched
  while they are built).  When `LazyValueM` checks, EagerValueM moves to
  the generic module at `vp_delta = true` and the old files go (one
  proof per clause for both instances).  Cost: double compile time
  meanwhile.
- **D3 (normality, generic).**  `whnf` answers `(whnf_s + flex_head) ×
  ¬cofix_head` for both modes: δ off by `ihnf_nodelta_split` then
  `canon_whnf_ihnf`/`iflex_flex` (V2's Parts 7–8).
- **D4 (unfold1 = the kernel's `unfold_ref_with_args` + `whd_stack`).**
  `ValueUnfold.unf`: structural descent on the accumulator nest to the
  blocking bodied atom (`TAid g`, `f_delta lp_F g`), replaced by the δ-off
  value of its body code `whnf F' (lp_gcode g) []` applied to the spine;
  the frames above re-run from the accumulators' OWN code and
  environments (`TAswitch`: `eval (Icase … (Irel #|env|) brs) (env ++
  [sc'])`; `TAproj`; `TAfix r (Tpap fn pre true)`: `apply fn (pre ++ r' ::
  args)`), as V1's probe; then `whnf` (force + cofix loop).  `unfold1 n P
  v := match unf with None => Some None | Some w => whnf (if not ⊥) end`.
  Not via `plug` (whose `FCase` re-suspends readbacks and needs
  `frames_letfree`, C4): `unfold1` has no let-free limit.
  **Departure (cost):** the body's δ-off weak head is recomputed at each
  unfold of the same constant (the kernel caches the constant's body
  fconstr in `infos` and shares its reductions).  Cheap for the common
  bodies (`fix`/λ: one closure), repeated work for constants whose body
  has a long δ-off weak-head reduction.  Remedy later: a δ-off slot table
  of thunks built once per load (gtab_ok shape as `tlink_slot`).
- **The known issue** (`ValueSteps.vunfold1`/`cofix_step` re-encoding the
  cofix from the view's new bodies) is MOOT: the cofix-under-projection
  step stays in `whnf`'s loop (`vstep`, on the readback), `unfold1` never
  calls `cofix_step`; those definitions are dropped from the copies.
- Work split (helpers, own files): v6.12 for Eager (ValueViewHolds.v,
  ValueEager.v); `ValueUnfold.v` (U1 sound, U2 decline ⇒ readback not
  `iflex`, U3 `iflex` ⇒ steps, U4 mono, U5 δ-off link ok, U6 termination
  under SN); base copies VGInstance/VGOps/VGView/VGSteps/VGWhnf.  Then
  in parallel: VGInject, VGFrozen, VGLoadTotal, VGHeadFixed, VGIdem →
  VGClosHolds → VGPlugHolds, VGViewHolds (after the v6.12 change) →
  `ValueLazy.v` (module + ascription).
- **Spec finding F-prog (sent to main, 2026-10-21):** `unfold1_progress`
  is false for an instance that shares the value's thunks: il2's thunks
  capture their creation fuel (`mkthunk n`), the clause fixes `P` (hence
  `vp_fuel`).  Counterexample: SN; `c a`, `c` bodied, forcing `a` needs
  depth D; load at the least fuel whose δ-off whnf answers: `Taccu (TAid
  c) [th_a]`, `th_a` captured below D; every `unfold1 n'` forces `th_a`
  at its own fuel: `Tbot`.  Instance fixes cost a full traversal per
  unfold (re-evaluate the readback, or re-fuel every thunk).  Proposed:
  conclusion `unfold1 n P v <> Some None` (no SN), totality from the
  driver's reload at a larger fuel.  Meanwhile: sharing `unfold1`, the
  decline-free form proved.
- **v6.12 + v6.13 done for EagerValueM** (292f76ab1 ValueViewHolds:
  mirror `vvo_fix`, `VHn` with `lead_free acc`; d6c6c6319 + 247fb7ace
  ValueEager: copies, `frames_lead_m`, v6.13 `unfold1_progress` as the
  contrapositive of `unfold1_rigid`).  v6.13 (7671a07cc, merge
  ebc5f9a6b) is F-prog's fix: `unfold1 n P v <> Some None`, no SN, own
  whnf fuel m.  For LazyValueM: the contrapositive of its rigid proof
  (U2: decline ⇒ the readback is not `iflex` ⇒ `whnf_s`).
- **ValueUnfold.v done** (48de8c0ac, bb911d3be, 70a827fd9, 88f9ccbdb;
  closed under the global context): `unf F F' mr gcode n G v`, U1
  `unf_sound`, U2 `unf_decline`, U3 `unf_progress` (never declines on an
  `iflex` readback, every n G), U4 `unf_mono` + `unf_none_iff`, U5
  `link_off_ok`.  Changes vs the plan: a thunk is FORCED (answer `Some
  (force th)`): under `TAfix` the recursive argument stays an unforced
  thunk (fix off / irrelevant), its readback can be `iflex`, and
  declining there would break U2; `Tbot` propagates; every result goes
  through `force_val`.  Consequence: one `unfold1` call may only force
  (the decode is unchanged); the driver's δ loop then steps next call.
- **VG base done** (4a1790918, f946c6859 VGInstance, 2ed611559 VGOps,
  526828cf9 VGView, 45b3ffd2b VGSteps, ae03f9506 VGWhnf): `vF`, `vholds`
  at `vF P`, `vload delta …` (load clauses take `delta` first),
  `holds_of_ired` takes the run at `vF P`; generic `whnfc_holds` answers
  `(whnf_s + vflex_head) × ¬vcofix_head`.  GAP: V2's `vflex_head` lacks
  the spec's relevance conditions (`vflex7`); converter needed: typed
  `vflex_head w → whnf_s w + vflex7 w` (irrelevant case/fix ⇒
  `ws_case_irrel`/`ws_fix_irrel`) — file VGFlex.v.
- Fan-out (run 8, in flight): A = VGInject → VGClosHolds → VGPlugHolds;
  B = VGFrozen (first) → VGHeadFixed, VGIdem, VGLoadTotal → VGViewHolds
  (bodied `TAid` bottoms at δ off: HConst/HLevel views); C = VGFlex
  (`vflex_split`: typed vflex_head ⇒ whnf_s + vflex7); D = VGUnfold1
  (`vunfold1` = unf, ⊥ ⇒ None, then vwhnfc; clauses holds/rigid/
  progress (v6.13, contrapositive)/mono).  Then ValueLazy.v: copy of
  ValueEager.v over VG*, load := vload false, unfold1 := vunfold1,
  whnf/unfold1 clauses through vflex_split; ascription; then Eager moves
  onto VG at delta = true and the old Value{Instance..Idem}.v go.
- **Done:** A (VGInject fb7e30054, VGClosHolds 73824c35c, VGPlugHolds
  809d1e490; only internal `apply_clos_sound` now at `vF P`); C (VGFlex
  4e01d21d5, `vflex_split`, wf Σ only); D (VGUnfold1 74f5ae80c, four
  clauses, driver set).  D's DEPARTURE, accepted: `vunfold1` answers
  `None` unless the answer reads back (`trbw w' = Some _`): `unfold1_mono`
  has no premise on `v`, and a value with a hidden inner `Tbot` (non-
  strict `tle` position) has no readback at fuel n but may cofix-step and
  diverge at n'.  Cost: one readback of the answer per call — the same
  order as `vwhnfc`'s own last `vstep`, which already reads it back
  (could be shared).  Alternative not taken: a bot-strict ILLazyMono.
- **Done:** B (VGFrozen 23086b7a3, VGHeadFixed 1be9eea5b, VGIdem
  5b310a8b1, VGLoadTotal be4f007e2, VGViewHolds b0dc8a68e).  OPEN:
  `view_holds` at δ off on a BODIED bottom atom (HConst/HLevel): the rep
  witness is not `whne_s`, so `Red1aSpine.frozen` does not make its
  reduction componentwise; per child only `r_i →*a u_i`, `trans u_i =
  trans t_i`.  VGViewHolds has `view_holds_c_on` (δ on) and
  `view_holds_c_gen` (view or δ-off flex).  Route in flight (helper F):
  SELF-WITNESS — `tdec` mirrors `trbw` (S1 `trbw_tdec`), so a held `v`'s
  readback is `canon (trans t)` and `t` is its own witness (`rs_refl`)
  (S2); children then hold t's own subterms (S3).  No frozen witness.
- **ValueLazy.v** (9f31fcd40): `LazyValueM`, every clause but
  `view_holds` (placeholder `view_holds_split_m`: the clause or a
  δ-off `vflex_head` term).  Scratch ascription with view_holds
  admitted: 89 s, 1.77 GB (Eager 11.9 s; not investigated); whnf_holds,
  unfold1_{holds,rigid,progress}, load_total: driver set.  To finish:
  view_holds from F's mode-free `view_holds_c` (as ValueEager's
  `view_of_m`), then `Module LazyValueM_check : VALUE_ENGINE :=
  LazyValueM.` + Print Assumptions.
- **Self-witness route FAILS** (helper F, no commit): S1 `trbw_tdec` is
  false on paps: `pap_ok` allows `Tpap (Tclos t rho) args false` with
  `0 < #|args| < arity` (β on); `trbw` answers the β-reduct (a λ),
  `td_pap` only the redex.  Checked counterexample:
  scratchpad `cx/CX.v` (`pv_twf`, `trbw_pv`, `S1_false`).  S2 false: `r =
  c ((λx y.x) a)`, `t = c (λy.a)` (β-reduct), `v = Taccu (TAid c)
  [pap]`: holds v t, but no `tdec v (canon (trans t))`.

### State at hand-back (run 8) and the plan for a successor

LazyValueM is complete except `view_holds` (ValueLazy.v 9f31fcd40;
ascription line absent; scratch ascription with view_holds admitted
passes, 89 s / 1.77 GB).  EagerValueM_check green (v6.13).  No Admitted
committed anywhere.

The ONE open case: `view_holds` on a δ-off weak head whose spine bottom
is a bodied atom (VGViewHolds `view_holds_c_gen`'s third disjunct).
Children need `holds a_i t_i` at t's OWN annotated subterms; the rep
witness `r` is flex, so `r →*a t` may fire head δ and is not
componentwise.  Options, in the order I would try:
- **R1 (δ-free witness, follows the kernel).**  At `vp_delta = false`
  the instance's held terms are reached from their witness WITHOUT δ,
  except at `unfold1`'s head step: rep at δ off = `∃ r, … × reds_a^nd r
  t` (annotated reduction without δ/let-variable unfolding), the
  unfold1 witness re-chosen after its head δ (U1 must expose `canon r
  →δ X1 →nodelta* U`).  Then a δ-blocked flex spine is frozen under
  δ-free reduction (the analogue of `Red1aSpine.frozen`) and the eager
  componentwise proof applies.  Needs: reflection of IL `ired (nodelta
  F)` to a δ-free Template chain (LazyReflect step by step) and
  `red1t_origin` keeping the step kind (C3); every holds-producing
  clause at δ off keeps the δ-free form (load/inject/fresh: refl;
  apply/closures/plug/whnf: machine runs at nodelta).  Multi-day.
- **R2 (pap-free self-witness).**  S1 for values with no partial pap at
  the positions `tdec` reads (args, envs, fields, prod domains,
  scrutinees, recursive argument; not inside forced thunks): a new
  reachability invariant carried by `holds` (plausible under
  `lazy_policy`: delayed args/lets unless values or atoms).
- **R3 (annotation transport)** `r →*a w`, `trans w = trans t` ⇒ `∃ r'`,
  `trans r' = trans r`, `r' →*a t`: likely FALSE (a β-duplicated
  argument can carry different annotations at its occurrences in t).
If none is accepted, a v6 LIMIT (view_holds at δ off only on rigid
heads, the driver unfolding a flex pair before comparing) would remove
the kernel's "same constant, compare args first" step: a real
performance departure.

## 15. WP-V3 run 9 (LazyValueM view_holds, R1; takeover of run 8, 2026-10-21; spec v6.13)

Decision (user): **R1**, the kernel's discipline: at δ off the witness
reduction of a held value fires no δ (no constant, no let-variable of the
context).  If R1 turns out infeasible: report before R2.

### Design R1-nb (decided; costs recorded)

- **δ-free = reduction in the body-stripped environment.**  `nb Σ`: Σ
  with every constant's `cst_body := None`; `nbc Γ`: Γ with every
  `decl_body := None`.  A δ-free annotated step is `red1a (nb Σ) (nbc Γ)`
  (under binders the context grows as usual: a LOCAL let may still
  unfold, which is not δ of the kernel's `RedFlags.fDELTA` on a global
  or a section/context variable; the frozen spine never goes under a
  binder).  Ast side alike: `nb_t decls`, `nbc_t Γt`.
  Kernel: `conversion.ml` at `RedFlags` without δ reduces in the same
  environment and never consults a body; reduction in the stripped
  environment is that reduction by definition (`CClosure`'s
  `ref_value_cache` answers `None` for every constant).  Why not a
  δ-flagged copy of `red1a`/`red1t`: the reflection (LazyReflect
  Section Reflect, 600 lines), the origin (OriginSyntactic, 350 lines)
  and the frozen-spine theory are generic in the environment, so the
  stripped one INSTANTIATES them; a flagged copy would duplicate them.
  Cost: transfer lemmas (lookups, the translation's independence of
  constant bodies, `front_hyps`, `translated`, `origin_ready`).
- **The invariant.**  `vholds` keeps its shape; only the witness chain of
  `rep_c` is read in `renv P Σ Γr := if vp_delta P then (Σ, Γr) else
  (nb Σ, nbc Γr)`.  Typing stays at `Σ, Γr`; consumers include the chain
  into `reds_a Σ Γr` (`red1a (nb Σ) (nbc Γ ,,, Δ) ⊆ red1a Σ (Γ ,,, Δ)`).
  `holds_clos` unchanged (closure chains need not be δ-free: every
  value produced from a closure is re-witnessed by its own decoding).
- **Producers at δ off.**  Every holds-producing clause re-chooses the
  witness as the value's decoding `r`; its chain `r →* t` is the
  readback reduction (`trbw_sound` at `twf (vF P)`, `vF P = nodelta lp_F`):
  reflected by `canon_ired_nd` (IL `ired (nodelta F)` ⇒ Template `redt`
  in `nb_t, nbc_t` by `LazyReflect.ired_trans` INSTANTIATED there (with
  `front_hyps` transferred: `fh_delta` holds as both sides are false) ⇒
  `red1a (nb Σ) (nbc Γ)` by `origin_syntactic` at `nb Σ`).
  load/fresh/goal: `rs_refl`.  unfold1: its head δ is in the conversion
  `t ≡ t'` of the clause, not in the new witness chain.  lift/conv_ctx:
  lift at `nb`, Γr kept.
- **view_holds at δ off.**  The decoding `r` of a held δ-off weak head
  `v` is `whne_s (nb Σ) (nbc Γr)` (bodied atoms are rigid there):
  `vflex_head Σ Γ u0 ⇒ whne_s (nb Σ) (nbc Γ) u0` (as is `whne_s Σ Γ`) ⇒
  `fne_t (nb_t) (nbc_t)` (erasure at nb) ⇒ `tdec_fne` (generic in decls)
  ⇒ `whne_s (nb Σ)` of `r` (origin at nb).  Then the frozen-spine
  theory at `(nb Σ, nbc Γr)` makes `r →* t` componentwise and the
  eager VHn proof applies, its chains read in `renv`.

### Work split (files; helpers own their files)

- **N-A `VGNb.v`** (PCUIC): `nb`, `nbc`, `renv`; declared_* transfer;
  `red1a_nb_incl`/`reds_nb_incl`; `translated_nb`; `trans_local_nbc`;
  `origin_ready_nb`; `whne_s_nb` (from `whne_s Σ Γ` and from
  `vflex_head Σ Γ`), no cofix head; `decl_inj` for `nb Σ`.
- **N-B `LazyNb.v`** (Ast): `nb_t`, `nbc_t`; `trans_at`/`leaves_at`/
  `rfrag`/`brfrag`/`case_view` independent of constant bodies; lookups;
  `front_hyps` transfer; `ired_trans_nb`.
- **N-C `VGSpine.v`**: `Red1aSpine` with `wf Σ` replaced by the
  injectivity it uses (`decl_inj`), so it instantiates at `nb Σ`.
- **N-D `VGNbRed.v`**: `canon_ired_nd`, `rep_of_ired_nd`, `whne_s_origin_nb`,
  `frozen_erase_nb`, `frozen_origin_nb`.
- **N-E** the invariant change through VGInstance … VGUnfold1 (one
  agent, sequential: the files depend on each other).
- **N-F** VGViewHolds' Spine section over `renv`; `view_holds_c` for both
  modes; ValueLazy's `view_holds`; ascription.

### Done (run 9; commits f317a84ac … 29413d84e; `make` green incl. ValueEager, no Admitted)

- R1-nb as designed above.  Files: LazyNbDefs/LazyNb (`ired_trans_nb`,
  `front_hyps_nb`, `trans_at_nb`, `leaves_at_nb`), VGNbDefs/VGNb
  (`red1a_nb_incl`, `translated_nb`, `origin_ready_nb`, `whne_s_nb`,
  `vflex_whne_nb` — needs typing: an undeclared inductive under a flex
  case is `vflex_head` but not `whne_s`), VGDeclInj, VGSpine (Red1aSpine
  under `decl_inj`; injectivity was all it used), VGRename (renaming
  with typing in Σ and reduction in Σk), VGNbRed (`canon_ired_nd`,
  `reds_lift_nb'`, `frozen_erase_nb`, `frozen_origin_nb`,
  `flex_frozen_nb`, `whne_frozen_nb`).
- Invariant: `renvb b Σ Γ`, `renv P`, `rep_k`; vholds' chain in `renv P`.
  VGFrozen's Bridge section moved to VGWhnf (import cycle).
- VGViewHolds: Child/Spine/Rigid uniform over `(Σk, Γk) := renv P Σ Γr`;
  `view_holds_c` mode-free (no δ-off escape).  ValueLazy: `view_holds`;
  `Module LazyValueM_check : VALUE_ENGINE := LazyValueM.`; Print
  Assumptions: guard_checking, guard_checking_correct, proof_irrelevance,
  primitive types.  ValueLazy.v: 68.9 s / 1.68 GB (scratch with
  view_holds admitted: 89 s / 1.77 GB; Eager 12 s; the value_u trick was
  not extended — not investigated).
- `Module VDL := ValueDriverVerdict LazyValueM` (scratch, driver files
  copied read-only from lv-final's worktree, identical spec v6.13):
  Print Assumptions of `template_direct_acceptance_sound_value` and
  `template_direct_verdict_value`: 36 each (= term level).  The VDL
  file alone: 214 s / 4.45 GB (functor application over LazyValueM).  Scratch:
  scratchpad `v3l-vdl/`, script `v3l-vdl.sh`, log `v3l-vdl.log`.
- Departures added: δ-off witness chains are read in the body-stripped
  environment (kernel: no body consulted at δ off — same reduction);
  cost: transfer lemmas and copies (VGSpine, VGRename, whne_s_origin_nb).
