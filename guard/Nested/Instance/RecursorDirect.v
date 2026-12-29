(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.SetModel Require ModelNoInductives.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard PCUICNestedListGuard
  PCUICNestedStructural PCUICNestedStructuralCorrect PCUICGuardCorrectProofs PCUICFixShape.
From MetaRocq.PCUIC Require Import PCUICRecursionSyntax.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ConsistencySpec.
From MetaRocq.SetModel Require Import GuardShape PositivityShape ModelAxioms ModelNestedShapeC.
From MetaRocq.SetModel Require Import GuardInst PositivityInst NestedDirectConsistency NestedGuardDirect.
From MetaRocq.SetModel Require Import NestedFixedPoint RecursorView RecursorStructural.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICListMethod PCUICListMethodCorrect
  PCUICNestedMatches PCUICNestedMatchesCorrect.
From MetaRocq.SetModel Require Import Nonrecursive ReadbackSolves.

Module RecursorDirect (Import Z : IZFU) (Import C : ChoiceOp Z).
Module S := ReadbackSolves.ReadbackSolves Z C.
Module D := S.D.
Import D D.L ClosedBlock NestedListGuard ListMethod MethodStructural.
Set Default Goal Selector "!".

(** The inspected step supplies a reference answer at every valid node.
    Complete an arbitrary partial table with those answers, keeping every
    typed entry. The original step only has to preserve typing on total
    tables and reflect agreement of the inspected step. *)
Lemma reflect_cover (em : em_hyp) (D : fnode -> SProp) B H F
    (cover : nested_le D (nested_lfp (NF.determined D B H)))
    (typed : forall r, (forall t, D t -> r t ∈ B t) -> forall t, D t -> F t r ∈ B t)
    (reflect : forall t, D t -> forall r s,
      (forall c, D c -> r c ∈ B c) -> (forall c, D c -> s c ∈ B c) ->
      H t r ≡ H t s -> F t r ≡ F t s) :
  forall K : SProp, (forall G, nested_le D (nested_lfp (NF.determined D B G)) ->
    (forall r, (forall t, D t -> r t ∈ B t) -> forall t, D t -> G t r ≡ F t r) -> K) -> K.
Proof.
  pose (V := NF.solution D B H).
  pose (fill := fun (r : fnode -> ZFSet) c =>
    choose [(r c ∈ B c, r c); (¬ (r c ∈ B c), V c)]).
  assert (total : forall r c, D c -> fill r c ∈ B c).
  { intros r c hc. exact (safe_in _ _ _ (em _ _) (fstS (NF.solution_step D B H c (cover c hc)))). }
  assert (keep : forall r c, r c ∈ B c -> fill r c ≡ r c).
  { intros r c h. exact (safe_keep _ _ _ h). }
  intros K next. refine (next (fun t r => F t (fill r)) _ _).
  - intros t ht. refine (nested_lfp_least _ _ _ t (cover t ht)).
    intros u [du step]. apply nested_lfp_closed; [apply NF.determined_mono|].
    split; [exact du|]. intros r s e. split; [exact (typed _ (total r) _ du)|].
    refine (reflect u du _ _ (total r) (total s) (sndS (step _ _ _))).
    intros c hc. destruct (e c hc) as [hr eq].
    have hs := transpS (fun z => z ∈ B c) eq hr.
    split; [exact (transpS (fun z => z ∈ B c) (sym (keep r c hr)) hr)|].
    exact (trans (keep r c hr) (trans eq (sym (keep s c hs)))).
  - intros r hr t ht. apply (reflect _ ht _ _ (total r) hr).
    destruct (nested_lfp_unfold _ (NF.determined_mono D B H) t (cover t ht)) as [_ step].
    apply sym. refine (sndS (step r (fill r) _)).
    intros c hc. have dc := fstS (nested_lfp_unfold _ (NF.determined_mono D B H) c hc).
    split; [exact (hr c dc)|exact (sym (keep r c (hr c dc)))].
Qed.

(** Both tables select the same branch. The parameters and indices
    are independent of the recursive slot, so the two branch contexts
    agree outside that slot even before contraction. *)
Lemma case_reflect g v ci p brs k E E' :
  pred_noccur 1 p = true -> k < #|brs| -> ctor_guard k (E 0) ->
  (forall i, (i == 1) = false -> E' i ≡ E i) ->
  interp g v E (tCase ci p (tRel 0) (OriginalCases.branches 1 1 brs)) ≡
  interp g v E' (tCase ci p (tRel 0) (OriginalCases.branches 1 1 brs)) ->
  interp g v E (tCase ci p (tRel 0) brs) ≡ interp g v E' (tCase ci p (tRel 0) brs).
Proof.
  intros hpn hlen hg hE. rw !interp_tCase.
  destruct (Sort.is_propositional (psort p)); [reflexivity|].
  assert (hpv : map (interp g v E') p.(pparams) ≡ map (interp g v E) p.(pparams)).
  { apply map_eqS. unfold pred_noccur in hpn. move/andP: hpn => [hpn _]. move/andP: hpn => [hpn _].
    apply forallb_All in hpn. eapply All_impl; [exact hpn|]. intros t ht. constructor.
    apply (interp_noccur g v t (fun i => i == 1)); [|exact hE].
    intros k' e. have e' : k' = 1 by (apply/eqb_eq; exact e). subst k'. exact ht. }
  assert (hiv : map (interp g v E') p.(pindices) ≡ map (interp g v E) p.(pindices)).
  { apply map_eqS. unfold pred_noccur in hpn. move/andP: hpn => [hpn _]. move/andP: hpn => [_ hpn].
    apply forallb_All in hpn. eapply All_impl; [exact hpn|]. intros t ht. constructor.
    apply (interp_noccur g v t (fun i => i == 1)); [|exact hE].
    intros k' e. have e' : k' = 1 by (apply/eqb_eq; exact e). subst k'. exact ht. }
  have e bs := case_val_args g v E' ci p bs _ _ _ _ _ _ hpv hiv (hE 0 eq_refl).
  intros h. refine (trans _ (sym (e brs))). have same := trans h (e _).
  destruct (nth_error brs k) as [br|] eqn:hk; [|apply nth_error_None in hk; lia].
  have hk' : nth_error (OriginalCases.branches 1 1 brs) k =
    Some {| bcontext := bcontext br; bbody := RecursorView.rule (#|bcontext br| + 1) 1 (bbody br) |}
    by (unfold OriginalCases.branches; rw nth_error_map hk).
  unfold case_val in same |- *.
  refine (trans (case_sel_at2 _ k _ hg _) _); [now rw mapi_length|].
  refine (trans _ (sym (case_sel_at2 _ k _ hg _))); [|now rw mapi_length].
  rw !(nth_mapi_at _ _ _ _ hk).
  apply (S.N.rule_agreement _ _ (#|bcontext br| + 1) 1).
  - intros i hi. unfold ctx_env. destruct (i <? #|br.(bcontext)|) eqn:lt; [reflexivity|].
    apply sym, hE. apply Nat.ltb_ge in lt. destruct (eqb_spec (i - #|br.(bcontext)|) 1); [lia|reflexivity].
  - match type of same with case_sel _ ?xs ≡ case_sel _ ?ys =>
      have l := case_sel_at2 _ k xs hg ltac:(rw mapi_length; unfold OriginalCases.branches; now rw length_map);
      have r := case_sel_at2 _ k ys hg ltac:(rw mapi_length; unfold OriginalCases.branches; now rw length_map);
      have both := trans (sym l) (trans same r)
    end.
    rw !(nth_mapi_at _ _ _ _ hk') in both. exact both.
Qed.

Definition inspected (d : def sort term) :=
  map_def (@id term) (RecursorView.view 0 1) d.

(** Only the original block is assumed to be typed. The inspected
    block supplies the coverage and agreement used by [reflect_cover]. *)
Lemma original_steps g v γ (d : def sort term) (em : em_hyp)
    (steps : list_steps g v γ (inspected d))
    (hok : headok g v γ d.(dtype))
    (body : forall l, #|l| = #|[d]| ->
      (forall k, k < #|[d]| -> nth k l ∅ ∈ interp g v γ (fdty [d] k)) ->
      forall k, k < #|[d]| ->
      interp g v (ctx_env #|[d]| (List.rev l) γ) (fdbody [d] k)
        ∈ interp g v γ (fdty [d] k))
    (hdom : dom_ok g v γ [d]) :
  exS (list ZFSet) (uniqueS (fix_sol 1 (fix_tys g v γ [d]) (fix_bods g v γ [d]))).
Proof.
  apply steps. intros n s r A C ci p bs H hbd rel hp tags cover agree.
  destruct (OriginalCases.recover 1 0 1 d.(BasicAst.dbody) ci p (tRel 0) bs
    ltac:(change (RecursorView.view 0 1 d.(BasicAst.dbody) = tLambda n s r A C (tCase ci p (tRel 0) bs)) in hbd; now rw hbd))
    as [old [str branches]].
  pose (inner := fun _ : nat => tCase ci p (tRel 0) old).
  pose (ar := fun _ : nat => 1).
  pose (F := fstep g v γ [d] ar inner).
  pose (D0 := fnodes g v γ [d] ar).
  pose (B0 := fconcl g v γ [d] ar).
  have shape : forall k, k < #|[d]| -> FixShape.relprods (ar k) (fdty [d] k)
    by (intros [|k] hk; [exact rel|cbn in hk; lia]).
  have strip : forall k, k < #|[d]| -> FixShape.strip_lambdas (ar k) (fdbody [d] k) = Some (inner k)
    by (intros [|k] hk; [exact str|cbn in hk; lia]).
  assert (head : forall k, k < #|[d]| -> headok g v γ (fdty [d] k)).
  { intros [|k] hk; [exact hok|cbn in hk; lia]. }
  have dom : forall t, fnodes g v γ [inspected d] ar t = D0 t by now intros [[|[|]] e].
  have cod : forall t, fconcl g v γ [inspected d] ar t = B0 t by now intros [[|[|]] e].
  refine (reflect_cover em (fnodes g v γ [inspected d] ar) (fconcl g v γ [inspected d] ar) H F cover _ _ _ _).
  - intros a total t ht. rw dom in ht. rw cod. pose (l := fvals g v γ [d] ar a).
    assert (inside : forall k, k < #|[d]| -> nth k l ∅ ∈ interp g v γ (fdty [d] k)).
    { intros k hk. unfold l. rw nth_fvals; [exact hk|].
      apply curn_in; [exact (shape _ hk)|exact (head _ hk)|].
      intros e he. change (a (k,e) ∈ B0 (k,e)). rw -cod. apply total. rw dom. exact (fnodes_intro _ _ _ _ _ _ _ hk he). }
    have len := length_fvals g v γ [d] ar a.
    destruct (fnodes_inv _ _ _ _ _ _ ht) as [hk [he]].
    refine (transpS (fun z => z ∈ _) (finner_body g v γ [d] ar inner shape strip (fun l hl hin k hk => hdom l hl hin k (ar k) (inner k) hk (strip k hk) (shape k hk)) l t len inside ht) _).
    exact (uncn_in g v _ _ _ _ _ (shape _ hk) (body l len inside _ hk) he).
  - intros [[|u] e] ht a b ha hb eq; [|destruct (fnodes_inv _ _ _ _ _ _ ht) as [bad _]; cbn in bad; lia].
    have same := trans (sym (agree a ha _ ht)) (trans eq (agree b hb _ ht)).
    destruct branches as [e1|e1]; subst bs; [exact same|].
    apply (tags (0,e) ht). intros k hk hg.
    unfold OriginalCases.branches in hk. rw length_map in hk.
    unfold F, ar, inner. rw !fstep_outer.
    apply (case_reflect _ _ _ _ _ k _ _ hp hk hg); [|exact same].
    intros [|[|i]] hi; [reflexivity|discriminate|reflexivity].
  - intros G cov eq. refine (Fold.F.fix_sol_nested g v γ [d] ar body inner G shape strip head hdom _ _).
    + intros t ht. refine (nested_lfp_least _ _ _ t (cov t ltac:(now rw dom))).
      intros u [du step]. apply nested_lfp_closed; [apply NF.determined_mono|].
      split; [now rw dom in du|]. intros a b h.
      change (G u a ∈ B0 u ∧ G u a ≡ G u b). rw -cod. apply step. intros c hc.
      rw cod. exact (h c hc).
    + intros a ha t ht. apply eq; [intros c hc; rw cod; apply ha; now rw dom in hc|now rw dom].
Qed.

(** The generated let in a sealed method reduces by definition. *)
Lemma unseal_steps g v γ r b :
    list_steps g v γ (ListMethod.build r (ListMethod.seal r b)) ->
    list_steps g v γ (ListMethod.build r (lift0 3 b)).
Proof.
  intros steps K finish. apply steps. intros n s t A C ci p bs H hbd rel hp tags cover agree.
  cbn [ListMethod.build ListMethod.body BasicAst.dbody] in hbd.
  injection hbd as <- <- <- <- <- <- <- <-.
  pose (d := ListMethod.build r (lift0 3 b)).
  pose (q := ListMethod.build r (ListMethod.seal r b)).
  pose (ar := fun _ : nat => 1).
  have dom : forall t, fnodes g v γ [q] ar t = fnodes g v γ [d] ar t by now intros [[|[|]] e].
  have cod : forall t, fconcl g v γ [q] ar t = fconcl g v γ [d] ar t by now intros [[|[|]] e].
  refine (finish _ _ _ _ _ _ _ _ H eq_refl rel hp _ _ _).
  - intros u hu. exact (tags u ltac:(now rw dom)).
  - intros u hu. refine (nested_lfp_least _ _ _ u (cover u ltac:(now rw dom))).
    intros t [dt step]. apply nested_lfp_closed; [apply NF.determined_mono|].
    split; [now rw dom in dt|]. intros a a' h.
    rw -cod. apply step. intros c hc. rw cod. exact (h c hc).
  - intros f hf u ht.
    assert (good : forall t, fnodes g v γ [q] ar t -> f t ∈ fconcl g v γ [q] ar t).
    { intros t h. rw cod. apply hf. now rw dom in h. }
    destruct u as [[|k] e]; [exact (agree f good (0,e) ht)|destruct (fnodes_inv _ _ _ _ _ _ ht) as [bad _]; cbn in bad; lia].
Qed.

Lemma viewed_list_solution {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env) φ {g : genv} Γ d (em : em_hyp)
    (hp : @fix_prems cf gc (Σ, φ) g Γ [d])
    (hdepth : forall d, PCUICGuardDepth.def_depth d <= @guard_depth gc (Σ, φ) d)
    (steps : forall v γ, satisfies v (global_ext_constraints (Σ, φ)) ->
      sat_ctx g v γ Γ ->
      list_steps g v γ (inspected (canonical_def d))) :
  Box (forall v γ, satisfies v (global_ext_constraints (Σ, φ)) ->
    sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol 1 (fix_tys g v γ [d])
      (fix_bods g v γ [d])))).
Proof.
  constructor. intros v γ hv hγ.
  have sol := original_steps _ _ _ _ em (steps v γ hv hγ).
  assert (head : headok g v γ (canonical_def d).(dtype)).
  { cbn [canonical_def dtype]. rw RecursionSyntax.strip_up_s_fst.
    apply nested_signature_head. exact (nested_prems_headok Σ φ Γ d hp v γ hv hγ). }
  specialize (sol head). match type of sol with ?P -> _ => assert (typed : P) end.
  { intros l len mem k hk.
    have old := nested_prems_bodies Σ φ Γ d hp v γ hv hγ.
    have same : fdbody [canonical_def d] k = fdbody [d] k by now destruct k as [|[|]].
    rw same. refine (transpS (fun X => _ ∈ X) (sym (nested_signature_at _ _ _ _ k))
      (old l len _ k hk)).
    intros j hj. exact (transpS (fun X => _ ∈ X) (nested_signature_at _ _ _ _ j) (mem j hj)). }
  have hdom := dom_ok_canonical _ v γ d (typed_fix_dom_ok (Σ, φ) _ Γ [d] hdepth hp.2.2.2.2.2.2 v γ hv hγ).
  destruct (sol typed hdom) as [l [hl uniq]]. exists l.
  assert (et : fix_tys g v γ [canonical_def d] ≡
            fix_tys g v γ [d]).
  { cbn [fix_tys map]. apply (fequal (fun x => [x])). exact (nested_signature_at _ _ _ d 0). }
  split.
  + exact (fix_sol_ext _ _ _ _ _ _ et (fun k vals => ltac:(reflexivity)) hl).
  + intros l' hl'. apply uniq. exact (fix_sol_ext _ _ _ _ _ _ (sym et) (fun k vals => ltac:(reflexivity)) hl').
Qed.

(** The ordinary nested-list rule and its ambient-method variant supply
    coverage. Use the existing per-block theorem for independent blocks,
    structural recursion and unary matches. *)
Lemma original_recursor_at {cf : checker_flags} {gc : GuardChecker} (em : em_hyp)
    (Σ : global_env) φ g (env : guard_environment (cf:=cf) (Σ,φ) g)
    (nd : NoDup (map fst Σ.(declarations)))
    (nested : forall Γ d, nested_listb Σ [d] = true ->
      (forall ob, In ob (nested_obligations [d]) ->
        on_obligation (Prop_local_conj (fun Δ t T => @typing cf RecursorView.checker (Σ, φ) Δ t T)
          (PtyX (Σ, φ) g)) Γ ob) ->
      Box (forall v γ, satisfies v (global_ext_constraints (Σ, φ)) ->
        sat_ctx g v γ Γ -> list_steps g v γ d)) :
    guard_solutions (Σ,φ) g RecursorView.checker.
Proof.
  intros Γ mf hp.
  pose proof (S.original_recursor_fix (Σ,φ) _ Γ mf hp env em) as basic.
  destruct (Nonrecursive.independent mf) eqn:free; [apply basic; now left|].
  destruct (FixShape.skeleton_accepted Σ (RecursorView.block mf)) eqn:structural;
    [apply basic; right; now left|].
  have valid : @guard_obligations RecursorView.checker (Σ,φ) mf <> [FixShape.annotation_mismatch].
  { intro bad. destruct hp as (_ & _ & _ & _ & _ & obs & _).
    rw bad in obs. inversion obs as [|? ? [[ill _] _]]. exact (typing_annotation_mismatch ill). }
  have eq := S.viewed_obligations (Σ,φ) mf free.
  change (@guard_obligations RecursorView.checker (Σ,φ) mf =
          MethodStructural.obligations Σ (RecursorView.block mf)) in eq.
  unfold MethodStructural.obligations in eq.
  destruct (extra Σ (RecursorView.block mf)) eqn:route.
  - unfold local_env in eq.
    destruct project as [[s a]|]; [|contradiction]. cbn [RecursionSyntax.obind] in eq.
    destruct NestedStructural.dependencies as [small|] eqn:dep; [|contradiction].
    cbn [RecursionSyntax.obind] in eq. unfold MethodStructural.annotated in eq.
    destruct (project _) as [[r b]|] eqn:p; [|contradiction].
    destruct (_ && nested_listb small (proxy r)) eqn:h; [|contradiction].
    apply andb_prop in h as [_ ok].
    have real := valid_sealed _ _ b (NestedLookup.lift_block _ _ (NestedLookup.selected _ _ _ dep) nd _ ok).
    destruct (projected _ _ _ p) as [canon _].
    destruct mf as [|d [|]]; try discriminate.
    have e : inspected (canonical_def d) = build r (lift0 3 b) := f_equal (hd d) canon.
    refine (viewed_list_solution Σ φ Γ d em hp (fun d => le_n _) _).
    have obs : forall ob, In ob (nested_obligations (sealed r b)) ->
      on_obligation (Prop_local_conj (fun Δ t T => @typing cf RecursorView.checker (Σ, φ) Δ t T)
        (PtyX (Σ, φ) g)) Γ ob.
    { intros ob hin. destruct hp as (_ & _ & _ & _ & _ & all & _).
      rw eq in all. exact (All_In_ob _ _ all ob hin). }
    destruct (nested Γ _ real obs) as [run].
    intros v γ hv hγ. rw e. apply unseal_steps. exact (run v γ hv hγ).
  - unfold OpenStructural.obligations in eq.
    destruct (NestedStructural.accepts Σ (RecursorView.block mf)).
    + unfold NestedStructural.obligations in eq. rw structural in eq.
      destruct (NestedStructural.annotated _ _) as [obs|] eqn:a; [|contradiction].
      destruct (NestedLookup.annotated_sound _ _ _ nd a) as [ok same].
      destruct mf as [|d [|]]; try discriminate.
      refine (viewed_list_solution Σ φ Γ d em hp (fun d => le_n _) _).
      rw same in eq. destruct hp as (_ & _ & _ & _ & _ & all & _).
      rw eq in all.
      destruct (nested Γ
        (inspected (canonical_def d)) ok (fun ob hin => All_In_ob _ _ all ob hin)) as [run].
      exact run.
    + destruct (NestedMatches.check _ _) as [obs|] eqn:matched; [|contradiction].
      apply basic. right. right. now exists obs.
Qed.

Theorem original_recursor_direct {cf : checker_flags} {gc : GuardChecker} (em : em_hyp) :
    guard_solutions_at (base:=gc) RecursorView.checker.
Proof.
  intros Σ φ hm hpb hbm hu nd.
  have wf0 := wf_univs (cf:=cf) (gc:=gc)
    (pc:=ModelNoInductives.no_positivity) _ Retroknowledge.empty hu.
  pose proof (@gm_guard_environment cf gc
    ModelNoInductives.no_positivity ModelNoInductives.no_positivity_stable (fun _ _ _ => True)
    (fun _ _ _ _ => I) Σ _ φ _ (env_gm _ hm) wf0 eq_refl) as env.
  exact (original_recursor_at em Σ φ _ env nd
    (@nested_obligation_steps cf gc RecursorView.checker Σ φ hm hpb hbm hu)).
Qed.

(** The original guard, including the two nested list routes, in an
    arbitrary guard environment. Pair induction concerns the set universe
    only. No constructor-field or spine premise is used. *)
Theorem original_recursor_solves {cf : checker_flags} {pc : PositivityCriterion}
    (em : em_hyp) (ind : Fold.pair_induction) :
    @GuardSolves cf RecursorView.checker pc false.
Proof.
  constructor.
  - intros [Σ φ] g [_ wf] env _.
    exact (original_recursor_at em Σ φ g env (NoDup_on_global_decls _ _ _ _ wf)
      (@nested_obligation_steps_with cf _ RecursorView.checker Σ φ g
        (@component_steps_nil cf _ RecursorView.checker Σ φ g env ind))).
  - intros Σ g _ Γ mf [_ [bad _]]. exact bad.
Qed.

Definition original_recursor_generic_model {cf : checker_flags} (em : em_hyp) (ind : Fold.pair_induction) :=
  @production_typing_model cf RecursorView.checker false (original_recursor_solves em ind).
Definition original_recursor_generic_consistency {cf : checker_flags} (em : em_hyp) (ind : Fold.pair_induction) :=
  @production_consistency cf RecursorView.checker false (original_recursor_solves em ind).

Definition original_recursor_model {cf : checker_flags} (em : em_hyp) :=
  @direct_model_for cf RecursorView.checker (fun _ _ _ h => h) (fun _ d => le_n _) (original_recursor_direct em).
Definition original_recursor_consistency {cf : checker_flags} (em : em_hyp) :=
  @direct_consistency_for cf RecursorView.checker (fun _ _ _ h => h) (fun _ d => le_n _) (original_recursor_direct em).
Definition original_recursor_empty {cf : checker_flags} (em : em_hyp) :=
  @direct_empty_for cf RecursorView.checker (fun _ _ _ h => h) (fun _ d => le_n _) (original_recursor_direct em).

End RecursorDirect.
