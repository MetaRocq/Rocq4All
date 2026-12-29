(* Distributed under the terms of the MIT license. *)
(** A local guard for the dependent Rose/List family. The ambient
    declarations use the existing structural checker. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification
  PCUICInduction PCUICFixObligation PCUICUnivSubst PCUICUnivSubstitutionConv PCUICReflect
  PCUICSigmaCalculus.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard PCUICGuardCorrectProofs.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelInterp ModelFix
  ModelNestedListFix ModelNestedMutualListTests NestedFiniteTarget
  NestedMutualDeclarations NestedGenericHeadCapturesTests
  NestedMutualSyntaxTests RecursorFamily ModelRecursorFamily ModelClosedRecursor.
Import MetaRocq.SetModel.Legacy.NestedGenericHeadCapturesTests.NestedFiniteTargetTests MetaRocq.SetModel.Legacy.NestedGenericHeadCapturesTests.NestedPolynomialOpeningTests.

Definition rose_tree := mkInd nm_target 0.
Definition rose_families :=
  [{|ff_name:="tree";ff_constructors:=[("leaf",[]);("node",[(nm_name,1)])]|};
   {|ff_name:="tree_list";ff_constructors:=[("nil",[]);("cons",[(nm_name,0);(nm_name,1)])]|}].
Definition rose_outputs :=
  match nft_list_main_output with
  | Some terms => Some (tInd rose_tree [] [] :: terms) :: npo_emitted
  | None => []
  end.
Definition rose_labels : list (ident * list ident) :=
  [("tree",["leaf";"node"]);("tree_list",["nil";"cons"])].
Lemma rose_read : read_finite_emissions nm_target rose_labels rose_outputs = Some rose_families.
Proof. reflexivity. Qed.

Theorem rose_block_checked {cf : checker_flags} {gc : GuardChecker} Σ :
  on_inductive (lift_typing typing) Σ nm_target (finite_target nm_target rose_families).
Proof.
  apply (finite_target_checked nm_target).
  exact (proj1 (read_finite_emissions_sound _ _ _ _ rose_read)).
Qed.

Module ModelRoseGuard (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Ls := ModelNestedMutualListTests.ModelNestedMutualListTests Z C.
Include ModelClosedRecursor.ModelClosedRecursor Z.
Import L.
Set Default Goal Selector "!".

(** The domain obligations of a typed block in the model. The lemma
    [typed_fix_dom_ok] of [ModelFixSol] is stated in another instance of the
    model functor, so its proof is repeated here over the present one. *)
Section TypedDomains.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (g : genv).

Lemma dom_agree_model m : forall n Δ b T, m <= n -> dom_agree (Pty Σ g) n Δ b T ->
  forall v E, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Δ -> dom_sem g v m T E E b.
Proof.
  induction m as [|m IH]; intros n Δ b T hle h v E hv hE; [exact ttS|].
  destruct n as [|n]; [lia|]. revert h. up_induct T.
  destruct T; try solve [destruct nu]; try solve [intros []].
  destruct b; try solve [intros []].
  intros (p1 & p2 & p3 & p4 & h'). cbn [dom_sem strip_up]. intros a ha.
  have hE' := mkAndS hE (mkAndS ha ttS).
  destruct p2 as [_ hp2]. destruct (box2_fst hp2) as [q2].
  destruct p3 as [_ hp3]. destruct (box2_fst hp3) as [q3].
  destruct p4 as [_ hp4]. destruct (box2_fst hp4) as [q4].
  split; [|split].
  - exact (transpS (fun X => a ∈ X) (interp_lift0 _ _ _ _ _) (q2 v (scons a E) hv hE')).
  - intros hp. split; [exact (q4 v (scons a E) hv hE')|].
    have hs := q3 v (scons a E) hv hE'. rw interp_tSort (interp_sort_prop v _ hp) in hs.
    apply ZFinpower in hs. exact hs.
  - exact (IH n _ _ _ ltac:(lia) h' v (scons a E) hv hE').
Qed.

Lemma typing_mismatch : mismatch_absurd (typing Σ).
Proof.
  intros Γ d. remember (tEvar 0 []) as t eqn:eqt.
  induction d; try discriminate; eauto.
Qed.

Lemma typed_dom_ok Γ mfix :
  (forall d, PCUICGuardDepth.def_depth d <= guard_depth Σ d) ->
  All (fun ob => ((Σ ;;; Γ ,,, fix_context mfix ,,, ob_ctx ob |- ob_term ob : ob_type ob) ×
                  Pty Σ g (Γ ,,, fix_context mfix ,,, ob_ctx ob) (ob_term ob) (ob_type ob))%type)
    (domain_obligations Σ mfix) ->
  forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ -> dom_ok g v γ mfix.
Proof.
  intros hdepth hdom v γ hv hγ. apply dom_depth_ok. intros l hl hin k d m hd hm.
  have h1 := domain_obligations_agree
    (fun Δ t T => ((Σ ;;; Δ |- t : T) × Pty Σ g Δ t T)%type) (guard_depth Σ) Γ mfix (fix_context mfix)
    (fun G h => typing_mismatch G h.1) hdom.
  have h2 := nth_error_all hd h1.
  have h3 := dom_agree_impl _ (Pty Σ g) _ _ _ _ h2 (fun _ _ _ x => x.2).
  assert (hE : sat_ctx g v (ctx_env #|mfix| (List.rev l) γ) (fix_context mfix ++ Γ)).
  { apply sat_ctx_ass_app.
    - exact (fix_context_ass mfix).
    - apply sat_ass_fix_context; [exact hl|]. intros k' hk'.
      have h' := hin k' hk'. unfold fdty in h'.
      destruct (nth_error mfix k') as [d'|] eqn:hd'; [|apply nth_error_None in hd'; lia].
      rw (nth_fix_tys g v γ mfix k' d' hd'). exact h'.
    - refine (sat_ctx_ext _ _ _ _ _ _ hγ). intros i. rw fix_context_length ctx_env_after. reflexivity. }
  have h4 := dom_agree_model m _ _ _ _ (Nat.le_trans _ _ _ hm (hdepth d)) h3 v _ hv hE.
  rw lift_rename in h4.
  apply (dom_sem_rename g v m _ (lift_renaming #|mfix| 0) γ _ _ _) in h4; [exact h4|].
  intros i. rw lift_renaming_spec. unfold shiftn, rshiftk. cbn. rw Nat.sub_0_r ctx_env_after. reflexivity.
Qed.

Lemma prems_dom_ok Γ mfix :
  (forall d, PCUICGuardDepth.def_depth d <= guard_depth Σ d) ->
  fix_prems Σ g Γ mfix ->
  forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ -> dom_ok g v γ mfix.
Proof.
  intros hdepth (_ & _ & _ & _ & _ & _ & hdom). apply (typed_dom_ok Γ mfix hdepth).
  eapply All_impl; [exact hdom|]. intros ob h. exact (h.1, h.2.1).
Qed.
End TypedDomains.

Section Realization.
Context {cf : checker_flags} (Σ : global_env) (modeled : Ls.env_model Σ)
  (wellformed : wf Σ)
  (declared : declared_minductive Σ nm_target (finite_target nm_target rose_families))
  (source : declared_minductive Σ npo_name npo_block)
  (v : valuation) (valid : satisfies v (global_ext_constraints (Σ,Monomorphic_ctx))).
Let env := Ls.genv_of Σ.(declarations).
Let g := mk_genv env.(Ls.g_const) env.(Ls.g_ind) env.(Ls.g_ctor) env.(Ls.g_branch).
Let trees := Ls.finite_completed Σ nm_target v 0.
Let lists := Ls.completed_original_list Σ v trees.

Lemma small : trees ∈ interp_sort v Sort.type0.
Proof.
  exact (Ls.finite_completed_family_small Σ wellformed modeled nm_target rose_families
    declared 0 _ eq_refl v valid).
Qed.

Lemma spines (size : trees ∈ interp_sort v Sort.type0) xs : all_in (fun a => a ∈ trees) xs -> spine xs ∈ lists.
Proof.
  intro inside. apply (Ls.original_list_closed Σ modeled source v valid trees size).
  destruct xs as [|a xs]; [left; reflexivity|].
  right. exists a. split; [exact (fstS inside)|]. exists (spine xs). split; [|reflexivity].
  apply (sndS (Ls.original_list_fixed_point Σ modeled source v valid trees _ size)).
  clear -inside. destruct inside as [_ inside].
  induction xs as [|b xs rec]; [apply Ls.realized_lists_nil|].
  exact (Ls.realized_lists_cons _ _ _ (fstS inside) (rec (sndS inside))).
Qed.

(** The list component of mutual induction carries the actual spine and
    an induction hypothesis for each element. *)
Lemma nested_induction : rose_induction trees.
Proof.
  intros P leaf node.
  pose (payload := fun x => exS (list ZFSet)
    (fun xs => x ≡ spine xs ∧ all_in (fun a => a ∈ trees ∧ P a) xs)).
  pose (Q := fun j x => match j with 0 => P x | 1 => payload x | _ => TrueS end).
  refine (Ls.finite_completed_induction_strong Σ modeled nm_target rose_families declared v valid Q _ 0).
  intros [|[|j]] x step; unfold Ls.finite_algebra in step;
    [| |cbn in step; rw nth_error_nil in step; destruct step].
  - destruct step as [[|[|k]] fields]; cbn in fields; [| |rw nth_error_nil in fields; destruct fields].
    + destruct fields as [[|a rest] [fit code]]; [exact (transpS P (sym code) leaf)|].
      destruct (eqS_S_0 _ (fstS fit)).
    + destruct fields as [values [fit code]]. apply (eqS_nat_elim _ _ _ (fstS fit)). intro len.
      destruct values as [|l [|a rest]]; cbn in len; try discriminate.
      destruct (sndS fit 0 nm_name 1 l eq_refl eq_refl) as [_ [xs [eq ih]]].
      exact (transpS P (sym (trans code (fequal node_value eq))) (node xs ih)).
  - destruct step as [[|[|k]] fields]; cbn in fields; [| |rw nth_error_nil in fields; destruct fields].
    + destruct fields as [[|a rest] [fit code]]; [exists []; exact (mkAndS code ttS)|].
      destruct (eqS_S_0 _ (fstS fit)).
    + destruct fields as [values [fit code]]. apply (eqS_nat_elim _ _ _ (fstS fit)). intro len.
      destruct values as [|a [|l [|extra rest]]]; cbn in len; try discriminate.
      destruct (fstS (Ls.finite_two_values _ a l) fit) as [ha [_ [xs [eq ih]]]].
      exists (a::xs). exact (mkAndS (trans code (fequal (cons_value a) eq)) (mkAndS ha ih)).
Qed.


Let block := finite_target nm_target rose_families.
Let tree_body := hd npo_body block.(ind_bodies).
Lemma tree_registered : declared_inductive Σ rose_tree block tree_body.
Proof. exact (conj declared eq_refl). Qed.

Lemma node_fields t : g.(g_branch) rose_tree 1 [] v [] [] (node_value t) ≡ [t].
Proof.
  destruct (Ls.em_branch Σ modeled rose_tree 1 block tree_body [] v [] [] (node_value t)
    tree_registered) as [branch].
  refine (trans branch _).
  change ([dnth 0 (psnd (node_value t))] ≡ [t]).
  refine (trans (fequal (fun p => [dnth 0 p]) (psnd_pair _ _)) _).
  exact (fequal (fun x => [x]) (dnth_enc 0 [t] ltac:(constructor))).
Qed.

Lemma cons_fields a t :
  g.(g_branch) npo_ind 1 [] v [trees] [] (cons_value a t) ≡ [t;a].
Proof.
  destruct (Ls.em_branch Σ modeled npo_ind 1 npo_block npo_body [] v [trees] []
    (cons_value a t) (conj source eq_refl)) as [branch].
  refine (trans branch _).
  change ([dnth 1 (psnd (cons_value a t)); dnth 0 (psnd (cons_value a t))] ≡ [t;a]).
  refine (trans (fequal (fun p => [dnth 1 p;dnth 0 p]) (psnd_pair _ _)) _).
  refine (trans (fequal (fun y => [y;dnth 0 (enc [a;t])])
    (dnth_enc 1 [a;t] ltac:(constructor))) _).
  exact (fequal (fun x => [t;x]) (dnth_enc 0 [a;t] ltac:(repeat constructor))).
Qed.

(** The two functor instances expose separate [genv] records. Repacking
    the same four projections preserves interpretation and head facts. *)
Lemma repack_interp_box t :
  Box (forall γ, Ls.interp env v γ t ≡ interp g v γ t).
Proof.
  induction t using term_forall_list_ind; constructor; intro γ;
    cbn [Ls.interp interp]; try reflexivity.
  - destruct IHt1 as [a], IHt2 as [b]. destruct Sort.is_propositional.
    + apply propPi_ext; [apply a|intros; apply b].
    + apply InformativeProducts.setPi_ext; [apply a|intros; apply b].
  - destruct IHt1 as [a], IHt3 as [b]. destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [apply a|intros; apply b].
  - destruct IHt1 as [a], IHt3 as [b].
    refine (trans (b _) _). apply interp_ext. intros [|j]; [apply a|reflexivity].
  - destruct IHt3 as [a], IHt4 as [b]. destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (a γ) (b γ)).
  - apply (fequal (g.(g_ind) i u v)). apply map_eqS. eapply All_impl; [eassumption|]. intros x [h]. constructor. apply h.
  - apply (fequal (g.(g_ctor) i n u v)). apply map_eqS. eapply All_impl; [eassumption|]. intros x [h]. constructor. apply h.
  - destruct X as [pars [inds _]], IHt as [scrut]. destruct Sort.is_propositional; [reflexivity|].
    refine (trans _ (case_val_args g v γ ind p l
      (map (Ls.interp env v γ) (pparams p)) _ (map (Ls.interp env v γ) (pindices p)) _
      (Ls.interp env v γ t) _ _ _ (scrut γ))).
    + unfold case_val. apply fequal. apply mapi_eqS. eapply All_impl; [eassumption|]. intros x [_ [h]].
      constructor. intros j. apply h.
    + apply map_eqS. eapply All_impl; [exact pars|]. intros x [h]. constructor. apply h.
    + apply map_eqS. eapply All_impl; [exact inds|]. intros x [h]. constructor. apply h.
  - destruct IHt as [h]. destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (h γ)).
  - apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact X|]. intros d [[h] _]. constructor. apply h.
    + apply nth_map_fun_ext. eapply All_impl; [exact X|]. intros d [_ [h]]. constructor.
      intros vals. apply h.
  - destruct IHt as [h]. apply h.
  - destruct IHt2 as [h]. apply h.
  - destruct IHt as [h]. apply h.
Qed.

Lemma repack_interp γ t : Ls.interp env v γ t ≡ interp g v γ t.
Proof. destruct (repack_interp_box t) as [h]. apply h. Qed.

Lemma repack_head t : forall γ, Ls.headok env v γ t -> headok g v γ t.
Proof.
  induction t; intros γ h; cbn [Ls.headok headok] in h |- *; try exact h.
  - exact (IHt _ h).
  - destruct h as [a b]. split; [exact (IHt1 _ a)|]. intros x hx.
    destruct (b x (transpS (fun X => x ∈ X) (sym (repack_interp γ t1)) hx)) as [sort next].
    split; [exact (transpS (fun X => X ∈ _) (repack_interp _ t2) sort)|exact (IHt2 _ next)].
  - destruct (repack_interp γ t1). exact (IHt3 _ h).
  - exact (IHt3 _ h).
  - assert (et : Ls.fix_tys env v γ mfix ≡ fix_tys g v γ mfix).
    { apply map_eqS. apply All_refl. intros d. constructor. apply repack_interp. }
    assert (eb : forall k vals, nth k (Ls.fix_bods env v γ mfix) (fun _ => ∅) vals ≡
                                nth k (fix_bods g v γ mfix) (fun _ => ∅) vals).
    { apply nth_map_fun_ext. apply All_refl. intros d. constructor. intros vals. apply repack_interp. }
    destruct h as [l [hl hu]]. exists l. split; [exact (fix_sol_ext _ _ _ _ _ _ et eb hl)|].
    intros l' hl'. apply hu. exact (fix_sol_ext _ _ _ _ _ _ (sym et) (fun k vals => sym (eb k vals)) hl').
  - exact (IHt2 _ h).
Qed.

Lemma repack_context Γ γ : sat_ctx g v γ Γ -> Ls.sat_ctx env v γ Γ.
Proof.
  induction Γ as [|a Γ rec] in γ |- *; [exact (fun _ => ttS)|].
  intros [rest [member value]]. split; [exact (rec _ rest)|].
  split; [exact (transpS (fun X => γ 0 ∈ X) (sym (repack_interp _ _)) member)|].
  destruct a.(decl_body) as [b|]; [|exact ttS].
  exact (trans value (sym (repack_interp _ b))).
Qed.

Lemma repack_dom m : forall t γ E body,
  Ls.dom_sem env v m t γ E body -> dom_sem g v m t γ E body.
Proof.
  induction m as [|m rec]; intros t γ E body h; [exact ttS|].
  cbn [dom_sem Ls.dom_sem] in h |- *.
  destruct body; try exact h.
  destruct (strip_up t); try exact h.
  intros a ha.
  destruct (h a (transpS (fun X => a ∈ X) (sym (repack_interp γ _)) ha)) as [inside [proofs tail]].
  split; [exact (transpS (fun X => a ∈ X) (repack_interp E _) inside)|]. split.
  - intros pr. destruct (proofs pr) as [member sub]. split.
    + exact (transp2S (fun x X => x ∈ X) (repack_interp _ _) (repack_interp _ _) member).
    + exact (transpS (fun X => X ⊂ oneS) (repack_interp _ _) sub).
  - exact (rec _ _ _ _ tail).
Qed.

Lemma repack_dom_ok γ mfix : Ls.dom_depth env v γ mfix -> dom_ok g v γ mfix.
Proof.
  intro h. apply dom_depth_ok. intros l hl hin k d m hd hm.
  apply repack_dom. refine (h l hl _ k d m hd hm).
  intros k' hk'. exact (transpS (fun X => nth k' l ∅ ∈ X) (sym (repack_interp γ _)) (hin k' hk')).
Qed.

Context (kn : kername) (d : def sort term) (cb : constant_body)
  (registered : declared_constant Σ kn cb)
  (mono : cb.(cst_universes) = Monomorphic_ctx)
  (type_eq : cb.(cst_type) = d.(dtype))
  (body_eq : cb.(cst_body) = Some (tFix [d] 0))
  (closed : closedu 0 (tFix [d] 0) = true).

Lemma list_sorted γ : headok g v γ d.(dtype).
Proof.
  destruct (on_declared_constant wellformed registered) as [[_ [s [sorted _]]] _].
  rw mono type_eq in sorted.
  destruct (fst (Ls.sound_in Σ Monomorphic_ctx Σ modeled wellformed eq_refl)
    [] _ _ sorted) as [_ [_ ok]].
  exact (repack_head _ _ (ok v γ valid ttS)).
Qed.

Theorem realized_with γ (size : trees ∈ interp_sort v Sort.type0)
    (sorted : headok g v γ d.(dtype)) :
  rose_environment rose_tree npo_ind [] [] kn [] Sort.type0 d g v γ.
Proof.
  refine (mkAndS size (mkAndS _ (mkAndS _ (mkAndS _ (mkAndS _
    (mkAndS node_fields (mkAndS cons_fields (mkAndS (spines size)
      (mkAndS nested_induction (mkAndS sorted _)))))))))).
  - destruct (Ls.em_ctor Σ modeled npo_ind 0 npo_block npo_body [] v [trees]
      (conj source eq_refl)) as [nil]. exact nil.
  - intros a t. destruct (Ls.em_ctor Σ modeled npo_ind 1 npo_block npo_body [] v
      [trees;a;t] (conj source eq_refl)) as [cons]. exact cons.
  - destruct (Ls.em_ctor Σ modeled rose_tree 0 block tree_body [] v [] tree_registered)
      as [leaf]. exact leaf.
  - intro t. destruct (Ls.em_ctor Σ modeled rose_tree 1 block tree_body [] v [t] tree_registered)
      as [node]. exact node.
  - destruct (Ls.em_body Σ modeled kn cb (tFix [d] 0) [] v γ registered body_eq) as [delta].
    destruct (Ls.em_type Σ modeled Monomorphic_ctx kn cb [] v γ registered
      ltac:(rw mono; reflexivity) valid) as [typed].
    rw (closedu_subst_instance [] _ closed) in delta.
    pose proof closed as closed_fix.
    cbn in closed. apply andb_true_iff in closed as [both _].
    apply andb_true_iff in both as [_ both]. apply andb_true_iff in both as [ty _].
    rw type_eq (closedu_subst_instance [] _ ty) in typed.
    pose proof (trans delta (repack_interp γ (tFix [d] 0))) as unfold_body.
    split; [exact unfold_body|]. split.
    { exact (transpS (fun f => f ∈ interp g v γ d.(dtype)) unfold_body
        (transpS (fun X => g.(g_const) kn [] v ∈ X) (repack_interp γ _) typed)). }
    have instance : consistent_instance_ext (Σ, Monomorphic_ctx) cb.(cst_universes) [].
    { rw mono. reflexivity. }
    destruct (Ls.em_body_ok Σ modeled Monomorphic_ctx kn cb (tFix [d] 0) [] v γ
      registered body_eq instance valid) as [hok].
    destruct (Ls.em_body_dom Σ modeled Monomorphic_ctx kn cb (tFix [d] 0) [] v γ
      registered (fun _ _ => le_n _) body_eq instance valid) as [hdom].
    rw (closedu_subst_instance [] _ closed_fix) in hok.
    rw (closedu_subst_instance [] _ closed_fix) in hdom.
    split; [exact (repack_head _ _ hok)|exact (repack_dom_ok _ _ hdom)].
Qed.

Theorem realized γ :
  rose_environment rose_tree npo_ind [] [] kn [] Sort.type0 d g v γ.
Proof. exact (realized_with γ small (list_sorted γ)). Qed.
End Realization.

Section Guard.
Context (kn : kername) (d : def sort term) (name ih : aname) (u : sort)
  (s : RecFamily.signature).

Definition accepts (defs : mfixpoint) :=
  match defs with
  | [outer] => closedu 0 (tFix [d] 0) &&
      rose_check rose_tree npo_ind [] [] kn [] name ih u Sort.type0 s outer d
  | _ => false
  end.

Definition registered_family (Σ : global_env) :=
  declared_minductive Σ nm_target (finite_target nm_target rose_families) /\
  declared_minductive Σ npo_name npo_block /\
  exists cb, declared_constant Σ kn cb /\
    cb.(cst_universes) = Monomorphic_ctx /\
    cb.(cst_type) = d.(dtype) /\ cb.(cst_body) = Some (tFix [d] 0).

(** The four minors are already typed arguments of the recursor. *)
Definition checker : GuardChecker :=
  {| guard := fun kind Σ _ defs =>
       match kind with
       | Fix => registered_family Σ.1 /\ accepts defs = true
       | CoFix => False
       end;
     guard_obligations := fun _ _ => [];
     guard_depth := fun _ d => PCUICGuardDepth.def_depth d |}.

(** The additional nil/cons judgments can also be requested explicitly.
    They follow from the sorted outer type under ordinary weakening.
    The model proof below does not assume weakening for [checker]. *)
Theorem bound_list_obligations {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env_ext) Γ outer T :
  wf Σ -> Σ ⨾ Γ ⊢ outer.(dtype) : T -> accepts [outer] = true ->
  ∑ Δ nil cons,
    (BoundMinors.aligned s outer.(dtype) = Some Δ ×
     nth_error Δ 1 = Some nil × nth_error Δ 0 = Some cons ×
     All (on_obligation (typing Σ) Γ)
       [BoundMinors.project Δ 1 nil; BoundMinors.project Δ 0 cons])%type.
Proof.
  intros wfΣ sorted. cbn [accepts]. intros [_ check]%andb_true_iff.
  unfold rose_check in check.
  destruct (BoundMinors.aligned s outer.(dtype)) as [Δ|] eqn:ok; [|discriminate].
  have ass := fst (snd (BoundMinors.aligned_spec _ _ _ ok)).
  assert (hw : wf_local Σ (Γ ,,, Δ)).
  { unfold BoundMinors.aligned in ok.
    destruct (BoundMinors.peel _ _ _) as [ds|] eqn:p; [|discriminate].
    destruct (RecFamily.same_types _ _); [|discriminate].
    injection ok as <-. exact (BoundMinors.peeled_wf Σ Γ _ _ [] _ T sorted p). }
  destruct Δ as [|cons [|nil ds]]; try discriminate.
  do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  constructor; [exact (BoundMinors.project_typed Σ Γ wfΣ _ 1 nil ass hw eq_refl)|].
  constructor; [exact (BoundMinors.project_typed Σ Γ wfΣ _ 0 cons ass hw eq_refl)|constructor].
Qed.

Theorem checker_type_Fix {cf : checker_flags} (Σ : global_env_ext) Γ defs n outer :
  let P := @typing cf checker Σ in
  All_local_env_c P Γ -> @fix_guard checker Σ Γ defs ->
  nth_error defs n = Some outer ->
  All_def_type_c P Γ defs -> All_def_body_c P (fix_context defs) Γ defs ->
  wf_fixpoint Σ defs = true ->
  All (fun ob => P (Γ ,,, fix_context defs ,,, ob_ctx ob) (ob_term ob) (ob_type ob))
    (@domain_obligations checker Σ defs) ->
  P Γ (tFix defs n) outer.(dtype).
Proof.
  intros P ctx check nth types bodies wf domains.
  exact (@type_Fix cf checker Σ Γ defs n outer ctx check nth types bodies wf All_nil domains).
Qed.

Context {cf : checker_flags} (Σ : global_env) (modeled : Ls.env_model Σ)
  (wellformed : wf Σ).
Let env := Ls.genv_of Σ.(declarations).
Let g := mk_genv env.(Ls.g_const) env.(Ls.g_ind) env.(Ls.g_ctor) env.(Ls.g_branch).
Let Σe := (Σ,Monomorphic_ctx).

Lemma local_hfix_at (φ : universes_decl) (R : context -> term -> term -> Type) Γ defs :
  @fix_guard checker (Σ,φ) Γ defs ->
  All (on_def_type (lift_typing1 (Prop_local_conj R (Pty (Σ,φ) g))) Γ) defs ->
  All (on_def_body (lift_typing1 (Prop_local_conj R (Pty (Σ,φ) g))) (fix_context defs) Γ) defs ->
  (forall v γ, satisfies v (global_ext_constraints (Σ,φ)) -> sat_ctx g v γ Γ -> dom_ok g v γ defs) ->
  Box (forall v γ, satisfies v (global_ext_constraints (Σ,φ)) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|defs| (fix_tys g v γ defs) (fix_bods g v γ defs)))).
Proof.
  intros [family ok] types bodies dom.
  destruct family as (declared & source & cb & registered & mono & type_eq & body_eq).
  change (accepts defs = true) in ok.
  destruct defs as [|outer [|other rest]]; try discriminate.
  apply andb_true_iff in ok as [closed checked].
  refine (rose_hfix rose_tree npo_ind [] [] kn [] name ih u Sort.type0 s outer d
    (Σ,φ) g Γ R checked types bodies _ dom).
  intros v γ hv _. unfold global_ext_constraints in hv. apply satisfies_union in hv as [_ hv].
  exact (realized Σ modeled wellformed declared source v hv
    kn d cb registered mono type_eq body_eq closed γ).
Qed.

Lemma local_hfix (R : context -> term -> term -> Type) Γ defs :
  @fix_guard checker Σe Γ defs ->
  All (on_def_type (lift_typing1 (Prop_local_conj R (Pty Σe g))) Γ) defs ->
  All (on_def_body (lift_typing1 (Prop_local_conj R (Pty Σe g))) (fix_context defs) Γ) defs ->
  (forall v γ, satisfies v (global_ext_constraints Σe) -> sat_ctx g v γ Γ -> dom_ok g v γ defs) ->
  Box (forall v γ, satisfies v (global_ext_constraints Σe) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|defs| (fix_tys g v γ defs) (fix_bods g v γ defs)))).
Proof. exact (local_hfix_at Monomorphic_ctx R Γ defs). Qed.

Lemma checker_dom_ok Γ defs :
  @fix_prems cf checker Σe g Γ defs ->
  forall v γ, satisfies v (global_ext_constraints Σe) -> sat_ctx g v γ Γ -> dom_ok g v γ defs.
Proof. exact (prems_dom_ok (gc:=checker) Σe g Γ defs (fun d => le_n _)). Qed.

Theorem checker_hfix Γ defs :
  @fix_prems cf checker Σe g Γ defs ->
  Box (forall v γ, satisfies v (global_ext_constraints Σe) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|defs| (fix_tys g v γ defs) (fix_bods g v γ defs)))).
Proof.
  intros prems. pose proof (checker_dom_ok Γ defs prems) as dom.
  destruct prems as (_ & ok & types & bodies & _ & _ & _).
  exact (local_hfix _ _ _ ok types bodies dom).
Qed.

(** The local typing-induction case, including scoping, membership and
    the unique solution required by [headok]. *)
Lemma local_pty (R : context -> term -> term -> Type) Γ defs n outer :
  @fix_guard checker Σe Γ defs ->
  All (on_def_type (lift_typing1 (Prop_local_conj R (Pty Σe g))) Γ) defs ->
  All (on_def_body (lift_typing1 (Prop_local_conj R (Pty Σe g))) (fix_context defs) Γ) defs ->
  (forall v γ, satisfies v (global_ext_constraints Σe) -> sat_ctx g v γ Γ -> dom_ok g v γ defs) ->
  nth_error defs n = Some outer ->
  Pty Σe g Γ (tFix defs n) outer.(dtype).
Proof.
  intros ok types bodies dom at_n.
  destruct (local_hfix R Γ defs ok types bodies dom) as [solution].
  destruct ok as [_ check].
  change (accepts defs = true) in check.
  destruct defs as [|first [|other rest]]; try discriminate.
  destruct n as [|[|n]]; try discriminate. injection at_n as ->.
  split.
  - destruct (All_nth_error _ _ _ 0 outer types eq_refl) as [_ [s' [[_ [ty _]] _]]].
    destruct (All_nth_error _ _ _ 0 outer bodies eq_refl) as [[_ [body _]] _].
    cbn [wfm forallb length Nat.add]. apply andb_true_iff. split; [|reflexivity].
    apply andb_true_iff. split; [exact ty|exact body].
  - constructor; [|exact solution]. intros v γ hv hγ.
    destruct (solution v γ hv hγ) as [l solved].
    pose proof (fix_val_eq _ _ _ 0 _ solved ltac:(constructor)) as eq.
    exact (transpS (fun f => f ∈ interp g v γ outer.(dtype)) (sym eq)
      (fstS (sndS (fstS solved) 0 ltac:(constructor)))).
Qed.

Theorem checker_pty Γ defs n outer :
  @fix_prems cf checker Σe g Γ defs ->
  nth_error defs n = Some outer ->
  Pty Σe g Γ (tFix defs n) outer.(dtype).
Proof.
  intros prems. pose proof (checker_dom_ok Γ defs prems) as dom.
  destruct prems as (_ & ok & types & bodies & _ & _ & _).
  exact (local_pty _ _ _ _ _ ok types bodies dom).
Qed.

Theorem checker_unfold Γ outer :
  @fix_prems cf checker Σe g Γ [outer] ->
  Box (forall v γ, satisfies v (global_ext_constraints Σe) -> sat_ctx g v γ Γ ->
    let f := interp g v γ (tFix [outer] 0) in
    f ≡ interp g v (ctx_env 1 [f] γ) outer.(dbody)).
Proof.
  intros prems. destruct (checker_hfix Γ [outer] prems) as [solution].
  constructor. intros v γ hv hγ.
  destruct (solution v γ hv hγ) as [l solved].
  pose proof (fix_val_eq _ _ _ 0 _ solved ltac:(constructor)) as eq.
  destruct (fstS solved) as [len components].
  pose proof (sndS (components 0 ltac:(constructor))) as body.
  apply (eqS_nat_elim _ _ _ len). intro size.
  destruct l as [|f [|extra rest]]; cbn in size; try discriminate.
  exact (trans eq (trans body (fequal (fun h => interp g v (ctx_env 1 [h] γ) outer.(dbody)) (sym eq)))).
Qed.

(** Use the existing structural typing relation for the premises only.
    There is no request to type the outer fixpoint with that guard. *)
Lemma ambient_typing Γ t T :
  @typing cf structural_guard_checker Σe Γ t T -> Pty Σe g Γ t T.
Proof.
  intro h.
  destruct (fst (Ls.sound_in Σ Monomorphic_ctx Σ modeled wellformed eq_refl)
    Γ t T h) as [scoped [member ok]].
  split; [exact scoped|]. constructor.
  - intros v γ hv hγ.
    exact (transp2S (fun x X => x ∈ X) (repack_interp Σ v γ t) (repack_interp Σ v γ T)
      (member v γ hv (repack_context Σ v Γ γ hγ))).
  - intros v γ hv hγ.
    exact (repack_head Σ v t γ (ok v γ hv (repack_context Σ v Γ γ hγ))).
Qed.

Theorem ordinary_obligations Γ outer T :
  @typing cf structural_guard_checker Σe Γ outer.(dtype) T -> accepts [outer] = true ->
  ∑ Δ nil cons,
    (BoundMinors.aligned s outer.(dtype) = Some Δ ×
     nth_error Δ 1 = Some nil × nth_error Δ 0 = Some cons ×
     All (on_obligation
       (Prop_local_conj (@typing cf structural_guard_checker Σe) (Pty Σe g)) Γ)
       [BoundMinors.project Δ 1 nil; BoundMinors.project Δ 0 cons])%type.
Proof.
  intros sorted ok.
  destruct (bound_list_obligations Σe Γ outer T wellformed sorted ok)
    as (Δ & nil & cons & al & at_nil & at_cons & obs).
  exists Δ, nil, cons. split; [exact al|]. split; [exact at_nil|]. split; [exact at_cons|].
  eapply All_impl; [exact obs|]. intros ob [typed sorted'].
  split; split; [exact typed|exact (ambient_typing _ _ _ typed)|
                  exact sorted'|exact (ambient_typing _ _ _ sorted')].
Qed.

Theorem ordinary_pty Γ defs n outer :
  let R := @typing cf structural_guard_checker Σe in
  @fix_guard checker Σe Γ defs ->
  All_def_type_c R Γ defs -> All_def_body_c R (fix_context defs) Γ defs ->
  (forall v γ, satisfies v (global_ext_constraints Σe) -> sat_ctx g v γ Γ -> dom_ok g v γ defs) ->
  nth_error defs n = Some outer ->
  Pty Σe g Γ (tFix defs n) outer.(dtype).
Proof.
  intros R check types bodies dom at_n.
  refine (local_pty R Γ defs n outer check _ _ dom at_n).
  - eapply All_impl; [exact (All_def_type_of_c types)|]. intros x h.
    eapply lift_typing_impl; [exact h|]. intros t T ht. exact (ht, ambient_typing _ _ _ ht).
  - eapply All_impl; [exact (All_def_body_of_c bodies)|]. intros x h.
    eapply lift_typing_impl; [exact h|]. intros t T ht. exact (ht, ambient_typing _ _ _ ht).
Qed.
End Guard.
End ModelRoseGuard.
