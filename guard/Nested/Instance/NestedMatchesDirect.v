(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ConsistencySpec.
From MetaRocq.SetModel Require Import GuardShape PositivityShape ModelAxioms ModelNestedShapeC.
From MetaRocq.SetModel Require Import GuardInst PositivityInst NestedDirectConsistency NestedGuardDirect.
From MetaRocq.SetModel Require Import ModelLeanGuard ReplaySelection.

From MetaRocq.PCUIC Require Import PCUICInduction PCUICRecursionSyntax PCUICFixObligation.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICGuardCorrectProofs
  PCUICNestedStructural PCUICNestedStructuralCorrect PCUICNestedMatches PCUICNestedMatchesCorrect.
From MetaRocq.SetModel Require Import NestedListGuardDirect.

Module NestedMatchesDirect (Import Z : IZFU) (Import C : ChoiceOp Z).
Module D := NestedListGuardDirectCore Z C.
Module R := ModelLeanGuardF Z C D.
Import D R L NestedMatches ClosedBlock.
Set Default Goal Selector "!".
Section Chain.
Context {cf : checker_flags} (Σ : global_env_ext) (g : genv) (env : guard_environment (cf:=cf) Σ g)
  (v : valuation) (γ : nat -> ZFSet) (kn : kername) (j : nat) (md : mutual_inductive_body)
  (decl : declared_minductive Σ.1 kn md) (shape : unary (mkInd kn j) md = true).
Let i := mkInd kn j.
Let U := g.(g_ind) i [] v [].
Let nest := direct_fields g kn md [] v.
Let w := PCUICUnivSubstitutionConv.subst_instance_valuation [] v.

Lemma predecessor (P : AC.fam) id cd pv iv bs x :
  nth_error md.(ind_bodies) j = Some id -> nth_error id.(ind_ctors) 1 = Some cd ->
  #|pv| = md.(ind_npars) -> ctor_fits g w md id pv iv 1 bs -> x ≡ ctor_val id 1 bs ->
  nest_ih nest j 1 P (tenv g w (ctel cd) (penv g w md pv) bs) ->
  let y := nth 0 (g.(g_branch) i 1 [] v [] [] x) ∅ in y ∈ U ∧ P j [] y.
Proof.
  destruct (unary_view _ _ shape) as (np & _ & b & z & s & a & hi & sort & _ & ct & _ & args & hb & ht).
  cbn [inductive_ind] in hi.
  intros h k len fit ex ih y. rw hi in h. injection h as <-.
  rw ct in k. injection k as <-.
  rw np in len. destruct pv as [|p pv]; [|discriminate].
  have br := ge_branch Σ g env i 1 md b [] v [] [] x (conj decl hi) s
    (ltac:(now rw ct)).
  unfold ctor_fits in fit. rw ct in fit. destruct fit as [size [tel _]].
  set (F := tenv g w (ctel s) (penv g w md []) bs).
  have lt : 0 < #|cstr_args s| by now rw args.
  assert (lookup : y ≡ F 0).
  { refine (trans (fequal (fun l => nth 0 l ∅) br) _).
    unfold branch_sem. rw ct. cbn [nth_error].
    rw (branch_fields_rel _ _ _ _ sort) -(eqS_nat _ _ size) (nth_map_seq _ _ _ _ lt).
    exact (fequal (fun l => tenv g w (ctel s) (penv g w md []) l 0)
      (trans (fequal (branch_bs b #|bs|) ex) (dec_ctor_val _ _ _ sort))). }
  split.
  - refine (transpS (fun z => z ∈ U) (sym lookup) _).
    have hr : nth_error (ctel s) 0 = Some a by now unfold ctel; rw args.
    pose proof (tsat_nth _ _ _ _ _ _ _ tel hr hb) as member.
    unfold ctel in member. rw args -interp_strip_up ht in member.
    unfold F, ctel. rw args. refine (transpS (fun X => _ ∈ X) _ member).
    exact (sym (interp_subst_instance g v [] _ _ (ge_ok Σ g env))).
  - refine (transpS (P j []) (sym lookup) _).
    have hole : nest j 1 0 = Some (hole_occ 0 (fun _ => AC.fcode j [])).
    { unfold nest, direct_fields. rw hi ct. cbn [nth_error]. rw args.
      cbn [nth_error]. unfold direct_field. rw hb ht. cbn [ty inductive_mind].
      now rw eqb_refl. }
    exact (hole_ih 0 P _ _ _ j [] (ih 0 _ hole) (eqS_refl _)).
Qed.

Context (d : def sort term) (na : aname) (sa sc : sort)
  (typ : RecursionSyntax.strip_up (dtype d) = tProd na sa sc (ty i) (ty i)) (rel : Sort.is_propositional sc = false).
Let ar := fun _ : nat => 1.
Let fam := fun _ : fnode => j.
Let pars := fun _ : fnode => @nil ZFSet.
Let major := fun t : fnode => pfst t.2.
Let T := fconcl g v γ [d] ar.
Let vals := fvals g v γ [d] ar.
Context (P : AC.fam) (D0 : fnode -> SProp)
  (calls : forall k a y, P k a y -> can_call g v γ [d] ar fam pars major D0 k a y)
  (cases : forall k a y, P k a y -> inspect g kn md [] v 0 nest P k a y).

Definition frame h (ρ : (fnode -> ZFSet) -> nat -> ZFSet) x : SProp :=
  (forall rec, ρ rec 0 ≡ x) ∧ (forall rec, ρ rec h ≡ nth 0 (vals rec) ∅) ∧
  (forall rec k, ρ rec (S h + k) ≡ γ k).

Lemma chain_set t : dsetn g v 1 t γ = dsetn g v 1 (RecursionSyntax.strip_up t) γ.
Proof. induction t; try reflexivity. exact IHt. Qed.

Lemma chain_concl t : dconcln 1 t = dconcln 1 (RecursionSyntax.strip_up t).
Proof. induction t; try reflexivity. exact IHt. Qed.

Lemma recursive_step h ρ x :
  frame h ρ x -> x ∈ U -> P j [] x ->
  branch_ih D0 T (fun rec => app (ρ rec h) (ρ rec 0)) U.
Proof.
  intros [atx [atf _]] mem small.
  assert (hd : fnodes g v γ [d] ar (0, tup [x])).
  { apply fnodes_intro; [exact (le_n _)|]. cbn [fdty nth_error]. unfold ar. rw chain_set typ.
    exact (pair_in_dsetn g v 0 na sa sc (ty i) (ty i) γ x ∅ rel mem empty_in_oneS). }
  pose proof (call_apps g v γ [d] ar fam pars major D0 j [] x 0 [x]
    [vass na sa (ty i)] (ty i) (calls _ _ _ small)
    (ltac:(cbn [fdty nth_error]; unfold ar; cbn [FixShape.strip_prods]; now rw typ)) eq_refl hd (eqS_refl _) (pfst_pair _ _)) as call.
  unfold fconcl in call. cbn [fst fdty nth_error] in call. unfold ar in call. rw chain_concl typ in call.
  refine (branch_eq _ _ _ _ _ call _).
  intros rec. exact (fequal2 app (sym (atf rec)) (sym (atx rec))).
Qed.

Lemma chain_sound t obs
    (zero : interp g v γ (tConstruct i 0 [] []) ∈ U)
    (methods : forall b, In (entry b (step_type i)) obs ->
      interp g v γ b ∈ interp g v γ (step_type i)) :
  Box (forall h ρ x, chain i h t = Some obs ->
    frame h ρ x -> x ∈ U -> (2 <= h -> P j [] x) ->
    inspect g kn md [] v 0 nest P j [] x ->
    branch_ih D0 T (fun rec => interp g v (ρ rec) t) U).
Proof.
  induction t using term_forall_list_ind; constructor; intros h ρ x ok fr mem strict view; try discriminate.
  - cbn [chain] in ok. destruct (_ && _) eqn:enabled; [|discriminate].
    apply andb_prop in enabled as [deep sort]. apply Nat.leb_le in deep.
    apply negb_true_iff in sort. specialize (strict (ltac:(lia))).
    pose proof (recursive_step h ρ x fr mem strict) as rec_ok.
    destruct (end_view _ _ _ _ _ ok) as [[-> [-> _]]|(a & b & c & A & B & m & -> & nr & -> & eq)].
    + cbn [interp]. now rw sort.
    + pose proof (methods m (ltac:(rw eq; now left))) as meth.
      cbn [interp]. rw sort nr.
      refine (branch_eq _ _ _ _ _ (branch_bind D0 T _ U
        (fun y _ => app (interp g v γ m) y) U rec_ok _) _).
      * intros y hy. apply branch_pure.
        exact (InformativeProducts.app_in_pi U (fun _ => U) _ _ meth hy).
      * intros rec. apply fequal2; [|reflexivity]. apply sym.
        refine (trans (interp_lift0 _ _ _ _ _) _). apply interp_ext. exact (sndS (sndS fr) rec).
  - destruct t; try discriminate. destruct n; [|discriminate].
    match goal with l : list (branch term) |- _ => rename l into brs end.
    destruct brs as [|z [|s [|]]]; try discriminate.
    cbn [chain] in ok. destruct (valid_case _ _ _ _ _) eqn:valid; [|discriminate].
    destruct (case_view _ _ _ _ _ valid) as [ei [pu [pars0 [idx [sort [lz [ls zv]]]]]]].
    match goal with ci0 : case_info |- _ => rename ci0 into ci end.
    match goal with H : tCaseBrsProp _ _ |- _ => rename H into arm_ih end. inversion arm_ih as [|? ? _ rest]; subst. inversion rest as [|? ? [_ [ih]] _]; subst.
    apply (inspect_case g kn md [] v 0 nest γ [d] ar P j [] x D0 ρ ci p (tRel 0)
      [z;s] U view sort (fstS fr)).
    intros id k cd pv iv bs hi hk hp _ fit _ ex hyp Q use.
    destruct (unary_view _ _ shape) as (_ & _ & body & cz & cs & a & hi' & nr & _ & ct & _).
    cbn [inductive_ind] in hi'. rw hi in hi'. injection hi' as <-.
    have choices := hk. rw ct in choices.
    destruct k as [|[|[|k]]]; try discriminate.
    + apply (use z); [reflexivity|reflexivity|]. rw zv. exact (branch_pure D0 T _ _ zero).
    + apply (use s); [intros; congruence|reflexivity|].
      destruct (predecessor P id cd pv iv bs x hi hk hp fit ex (sndS hyp)) as [my sy].
      unfold case_scope. rw ei pu pars0 idx ls. cbn [map].
      refine (ih (S h) _ (nth 0 (g_branch g i 1 [] v [] [] x) ∅) ok _ my
        (fun _ => sy) (cases _ _ _ sy)).
      split; [intros rec; reflexivity|]. split.
      * intros rec. rw ctx_env_after. exact (fstS (sndS fr) rec).
      * intros rec k. replace (S (S h) + k) with (1 + (S h + k)) by lia. rw ctx_env_after. exact (sndS (sndS fr) rec k).
Qed.
End Chain.

Lemma matches_solution {gc : GuardChecker} {cf : checker_flags} (Σ : global_env_ext) g (env : guard_environment (cf:=cf) Σ g)
    Γ mf (hp : @fix_prems cf gc Σ g Γ mf) obs
    (checked : check (FixShape.lookup_ind Σ.1) (map canonical_def mf) = Some obs)
    (steps : @guard_obligations gc Σ mf = obs) :
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf)))).
Proof.
  destruct (check_view _ _ _ checked) as
    (d & na & sa & sc & [kn j] & n & s & r & A & B & t & md & l & eq & ar & typ & bod & lk & un & rel & ch & ->).
  destruct mf as [|x [|]]; try discriminate. injection eq as <-.
  cbn [canonical_def dtype dbody rarg] in typ, bod, ar.
  rw RecursionSyntax.strip_up_s_fst in typ.
  apply lookup_ind_Some in lk. cbn [inductive_mind] in lk.
  have decl : declared_minductive Σ.1 kn md := lookup_global_In' _ _ _ lk.
  destruct hp as (_ & _ & hty & hbod & wf & hos).
  rw steps in hos.
  have fin : check_recursivity_kind (lookup_env Σ.1) kn Finite.
  { apply (replay_finite Σ [x] kn md [] wf).
    unfold replay_data, major_type, nargs, fdty. cbn [nth_error].
    rw ar. cbn [FixShape.strip_prods]. rw typ. cbn [RecursionSyntax.obind List.app decl_type ty inductive_mind].
    cbn. now rw lk. }
  destruct (unary_view _ _ un) as (_ & len & _).
  unfold abstract_ind_instance, Instance.of_level_instance in len. rw length_map in len.
  constructor. intros v γ hv hγ.
  set (i := mkInd kn j).
  have mem : forall b U, In (entry b U) (entry (tConstruct i 0 [] []) (ty i) :: l) ->
      Box (interp g v γ b ∈ interp g v γ U).
  { intros b U hin. destruct (All_In_ob _ _ hos _ hin) as [[_ [[_ [h _]] _]] _].
    constructor. exact (h v γ hv hγ). }
  destruct (mem _ _ (or_introl eq_refl)) as [zero].
  assert (methods : forall b, In (entry b (step_type i)) l ->
    interp g v γ b ∈ interp g v γ (step_type i)).
  { intros b hb. destruct (mem b _ (or_intror hb)) as [h]. exact h. }
  assert (major : forall z, fnodes g v γ [x] (fun _ => 1) z ->
    pfst z.2 ∈ g.(g_ind) i [] v []).
  { intros [k e] node. destruct (fnodes_inv _ _ _ _ _ _ node) as [hk [he]].
    destruct k; [|cbn in hk; lia]. cbn [fdty nth_error fst snd] in he.
    rw chain_set typ in he.
    destruct (fstS (in_dsetn_prod _ _ _ _ _ _ _ _ _ _ rel) he) as [y [hy [e' [_ eq]]]].
    exact (transpS (fun z => z ∈ _) (sym (trans (fequal pfst eq) (pfst_pair _ _))) hy). }
  refine (nested_fix_solution g kn md [] v 0 (direct_fields g kn md [] v) γ [x] (fun _ => 1)
    (fun _ => j) (fun _ => []) (fun z => pfst z.2) (fun _ => t)
    (direct_induction g kn md [] v Σ env decl (eq_sym len) fin hv) major _ _ _ _ _).
  - intros [|k] hk; [|cbn in hk; lia]. cbn [fdty nth_error FixShape.relprods]. now rw typ rel.
  - intros z hz P D0 calls cases view.
    destruct (chain_sound Σ g env v γ kn j md decl un x na sa sc typ rel P D0 calls cases t l zero methods) as [run].
    pose proof (major z hz) as valid.
    unfold fconcl, fstep, finner.
    destruct z as [[|k] e].
    2: { destruct (fnodes_inv _ _ _ _ _ _ hz) as [hk _]. cbn in hk. lia. }
    cbn [fst snd fdty nth_error]. rw chain_concl typ.
    refine (run 1 _ (pfst e) ch _ valid _ view).
    + split; [intros rec; reflexivity|]. split; [intros rec; reflexivity|intros rec k; cbn [tenvn scons Nat.add]; replace (S k) with (1 + k) by reflexivity; now rw ctx_env_after].
    + intros h. lia.
  - intros [|k] hk; [|cbn in hk; lia]. cbn [fdbody nth_error]. now rw bod.
  - exact (ordinary_fix_headok Σ g (fun Δ b U => @typing cf gc Σ Δ b U) Γ [x] hty v γ hv hγ).
  - exact (ordinary_fix_bodies Σ g (fun Δ b U => @typing cf gc Σ Δ b U) Γ [x] hbod v γ hv hγ).
Qed.

Lemma open_structural_solution_for {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env) φ (hm : env_model Σ) (hpb : params_below Σ)
    (hbm : nested_blocks_mono Σ) (hu : on_global_univs Σ.(universes))
    (nd : NoDup (map fst Σ.(declarations))) Γ mf
    (hp : @fix_prems cf gc (Σ, φ) (genv_of Σ.(declarations)) Γ mf)
    (agree : @guard_obligations gc (Σ, φ) mf = OpenStructural.obligations Σ mf) :
  Box (forall v γ, satisfies v (global_ext_constraints (Σ, φ)) ->
    sat_ctx (genv_of Σ.(declarations)) v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys (genv_of Σ.(declarations)) v γ mf)
      (fix_bods (genv_of Σ.(declarations)) v γ mf)))).
Proof.
  destruct (NestedStructural.accepts Σ mf) eqn:route.
  - refine (nested_structural_solution_for Σ φ hm hpb hbm hu nd Γ mf hp _).
    rw agree. unfold OpenStructural.obligations. now rw route.
  - have steps : @guard_obligations gc (Σ, φ) mf =
        match check (FixShape.lookup_ind Σ) (map canonical_def mf) with
        | Some obs => obs | None => [FixShape.annotation_mismatch] end.
    { rw agree. unfold OpenStructural.obligations.
      now rw route. }
    destruct (check _ _) as [obs|] eqn:a.
    + have wf0 := wf_univs (cf:=cf) (gc:=structural_guard_checker)
        (pc:=@pcuic_positivity_criterion cf structural_guard_checker) _ Retroknowledge.empty hu.
      pose proof (@gm_guard_environment cf structural_guard_checker (@pcuic_positivity_criterion cf structural_guard_checker) _ (fun _ _ _ => True)
        (fun _ _ _ _ => I) Σ _ φ _ (env_gm _ hm) wf0 eq_refl) as env.
      exact (matches_solution (Σ, φ) _ env Γ mf hp obs a steps).
    + destruct hp as (_ & _ & _ & _ & _ & bad). rw steps in bad.
      inversion bad as [|? ? [[ill _] _]]. exact (False_rect _ (typing_annotation_mismatch ill)).
Qed.

Theorem open_structural_solutions {cf : checker_flags} :
  guard_solutions_at OpenStructural.checker.
Proof.
  intros Σ φ hm hpb hbm hu nd Γ mf hp.
  exact (open_structural_solution_for Σ φ hm hpb hbm hu nd Γ mf hp eq_refl).
Qed.

Definition open_structural_model {cf : checker_flags} :=
  @direct_model_for cf OpenStructural.checker (fun _ _ _ h => h) open_structural_solutions.
Definition open_structural_consistency {cf : checker_flags} :=
  @direct_consistency_for cf OpenStructural.checker (fun _ _ _ h => h) open_structural_solutions.
Definition open_structural_empty {cf : checker_flags} :=
  @direct_empty_for cf OpenStructural.checker (fun _ _ _ h => h) open_structural_solutions.

End NestedMatchesDirect.
