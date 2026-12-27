(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import
  utils MROption.
From MetaRocq.PCUIC Require Import
  PCUICAst PCUICCases PCUICInduction PCUICRecursionSyntax PCUICTyping PCUICAstUtils PCUICCumulSize PCUICEquality PCUICClosedTyp PCUICWeakeningTyp PCUICCumulativitySpec PCUICNatLiteralShape PCUICNatRegistration PCUICEraseAnnotations PCUICSigmaCalculus PCUICGuardSpecification PCUICWfUniverses PCUICConversionBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound.
From MetaRocq.Common Require Import Universes.
From MetaRocq.PCUIC.GuardCompilation Require Import
  PCUICGuardCompilationLemmas PCUICGuardCompilationSpecification PCUICGuardCompilation.
From MetaRocq.Common Require Import
  config.
From Equations.Prop Require Import
  DepElim.
Import PCUICEnvironment OptionMonadNotation.
Local Open Scope type_scope.

(** * Typing compiled definitions and unfolding recursive calls *)

Module Export FixpointCompilation.

(** Reuse the per-member guarantee when proving typing and unfolding. *)
Definition typed_compiled_members {cf : checker_flags} {gc_target : GuardChecker}
    (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
    (Σ' : global_env_ext) (Γ' : context) (translated_defs : mfixpoint) : Type :=
  Alli (fun member_index selected_def =>
    ∑ compiled_term,
        (compile_tFix Σ' translated_defs member_index = Some compiled_term)
      × @typing cf gc_target Σ' Γ' compiled_term selected_def.(dtype)) 0 translated_defs.

Section FixpointTyping.
Context {cf : checker_flags} {gc_target : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').
Local Abbreviation target_typing := (@typing cf gc_target Σ').
Local Abbreviation compiled := (@typed_compiled_members cf gc_target compile_tFix Σ').

Lemma compiled_fixpoint_typing Γ' defs defs' i d :
  translate_mfixpoint f defs = Some defs' ->
  compiled Γ' defs' ->
  nth_error defs i = Some d ->
  ∑ out ty, (f (tFix defs i) = Some out) × (f d.(dtype) = Some ty)
    × target_typing Γ' out ty.
Proof.
  intros hdefs compiled hi.
  destruct (translate_mfixpoint_nth _ _ _ _ _ hdefs hi) as [d' [hi' hd']].
  destruct (Alli_nth_error _ _ _ _ _ _ compiled hi') as [out [hout hty]].
  exists out, d'.(dtype).
  rewrite (translate_fixpoints_tFix _ _ _ _ _ hdefs).
  exact (hout, ((translate_def_inv _ _ _ hd').1, hty)).
Qed.

End FixpointTyping.


Section Unfolding.
Context {cf : checker_flags} {gc_source gc_target : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term).
Context (Σ Σ' : global_env_ext).
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').
Local Abbreviation source_typing := (@typing cf gc_source Σ).
Local Abbreviation target_typing := (@typing cf gc_target Σ').
Local Abbreviation target_conv := (@convSpec0 cf gc_target (@typing cf gc_target) Σ').

Context {pc : PositivityCriterion} {stable : @PositivityStable pc}
  {gcc_target : @GuardCheckerCorrect cf gc_target}
  (wfΣ' : @wf pc cf gc_target Σ'.1).

(** Once the structural argument has been supplied, each further application
    preserves the comparison at the type assigned to that application. *)
Local Lemma extend_unfolding Γ Γ' source compiled unfolded position structural :
  (forall args args' T T',
    translate_spine f args = Some args' ->
    source_typing Γ (mkApps source args) T ->
    target_typing Γ' (mkApps compiled args') T' ->
    nth_error args position = Some structural ->
    #|args| = S position ->
    target_conv Γ' (mkApps compiled args') (mkApps unfolded args') T') ->
  forall args args' T T',
    translate_spine f args = Some args' ->
    source_typing Γ (mkApps source args) T ->
    target_typing Γ' (mkApps compiled args') T' ->
    nth_error args position = Some structural ->
    target_conv Γ' (mkApps compiled args') (mkApps unfolded args') T'.
Proof.
  intros prefix args. induction args as [|a args ih] using list_rect_rev;
    intros args' T T' translated src tgt selected.
  - destruct position; discriminate.
  - destruct (lt_dec position #|args|) as [before|last].
    + unfold translate_spine in translated. apply translate_list_as_All2 in translated.
      destruct (All2_app_inv_l _ _ _ _ _ _ translated)
        as [spine [tail [-> [hspine htail]]]].
      inversion htail as [|? arg' ? rest _ remaining]; subst.
      inversion remaining; subst.
      rewrite mkApps_app in src, tgt. rewrite !mkApps_app. cbn [mkApps mkApp] in src, tgt |- *.
      destruct (inversion_App_parts src) as [_ [_ [src_head _]]].
      destruct (inversion_App_parts tgt) as [dom [cod [tgt_head argument]]].
      rewrite nth_error_app_lt in selected by exact before.
      eapply (conversion_retype wfΣ'); [|exact tgt].
      eapply conv_App.
      * apply eq_binder_annot_refl.
      * apply eq_sort_refl.
      * exact (typing_wf_sort wfΣ' (conv_boundary_vass_typ dom)).
      * apply eq_sort_refl.
      * exact (typing_wf_sort wfΣ' cod).
      * exact dom.
      * apply conv_Refl. exact (conv_boundary_vass_typ dom).
      * now apply conv_Refl.
      * eapply ih; [apply translate_list_as_All2; exact hspine|exact src_head|exact tgt_head|exact selected].
      * now apply conv_Refl.
    + eapply prefix; [exact translated|exact src|exact tgt|exact selected|].
      pose proof (nth_error_Some_length selected) as bound.
      rewrite List.length_app, Nat.add_1_r in bound |- *.
      f_equal. apply Nat.le_antisymm; [now apply Nat.nlt_ge|now apply Nat.lt_succ_r].
Qed.

Lemma compiled_fixpoint_unfolding
    (spec : FixpointCompilationSpecification cf gc_source gc_target compile_tFix Σ Σ')
    (lift_ok : compile_tFix_lift compile_tFix Σ')
    (subst_ok : compile_tFix_subst compile_tFix Σ')
    Γ Γ' defs defs' i args args' narg fn arg Targ T T' out :
  translate_context f Γ = Some Γ' ->
  translate_mfixpoint f defs = Some defs' ->
  translate_spine f args = Some args' ->
  typed_compiled_members compile_tFix Σ' Γ' defs' ->
  compile_tFix Σ' defs' i = Some out ->
  source_typing Γ (mkApps (tFix defs i) args) T ->
  unfold_fix defs i = Some (narg, fn) ->
  is_constructor narg (map aa_arg args) = true ->
  nth_error args narg = Some arg ->
  source_typing Γ arg.(aa_arg) Targ ->
  is_relevant (fun _ => source_typing) Σ Γ Targ ->
  f T = Some T' ->
  target_typing Γ' (mkApps out args') T' ->
  ∑ reduct, (f (mkApps fn args) = Some reduct)
    × target_conv Γ' (mkApps out args') reduct T'.
Proof.
  intros hΓ hdefs hargs compiled hout hsrc hunfold hcon harg htarg hrel hT ht.
  pose proof hunfold as hstep.
  unfold unfold_fix in hunfold.
  destruct (nth_error defs i) as [d|] eqn:hi; try discriminate.
  injection hunfold as <- <-.
  destruct (translate_mfixpoint_nth _ _ _ _ _ hdefs hi) as [d' [hi' hd']].
  assert (hresult : forall j, j < #|defs| -> ∑ t, compile_tFix Σ' defs' j = Some t).
  { intros j hj.
    destruct (nth_error defs j) as [dj|] eqn:hj'.
    - destruct (translate_mfixpoint_nth _ _ _ _ _ hdefs hj') as [dj' [hj'' _]].
      destruct (Alli_nth_error _ _ _ _ _ _ compiled hj'') as [t [ht' _]].
      exists t. exact ht'.
    - exfalso. apply nth_error_None in hj'. exact ((proj1 (Nat.lt_nge _ _) hj) hj'). }
  destruct (translate_fixpoints_fix_subst _ _ _ _ hdefs hresult) as [values hvalues].
  exists (mkApps (subst0 values d'.(dbody)) args'). split.
  - apply translate_fixpoints_mkApps; auto.
    eapply translate_fixpoints_subst.
    + exact subst_ok.
    + exact lift_ok.
    + exact hvalues.
    + exact (translate_def_inv _ _ _ hd').2.1.
  - eapply extend_unfolding; [|exact hargs|exact hsrc|exact ht|exact harg].
    intros spine spine' U U' translated src tgt selected length.
    assert (constructor_at : is_constructor (rarg d) (map aa_arg spine) = true).
    { unfold is_constructor in hcon |- *. rewrite nth_error_map, harg in hcon.
      now rewrite nth_error_map, selected. }
    exact (compilation_fixpoint_unfolding _ _ _ spec Γ Γ' defs defs' i spine spine'
      _ _ arg Targ U U' out d' values hΓ hdefs translated hi' hout hvalues
      src hstep constructor_at selected htarg hrel length tgt).
Qed.
End Unfolding.

Section TypingTheFixpoint.
Context {cf : checker_flags} {gc_source gc_target : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term).
Context (Σ Σ' : global_env_ext).
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').
Local Abbreviation target_typing := (@typing cf gc_target Σ').

Definition translated_typing Γ t T : Type :=
  forall Γ', translate_context f Γ = Some Γ' ->
    ∑ t' T', (f t = Some t') × (f T = Some T') × target_typing Γ' t' T'.

Lemma translated_typing_at Γ Γ' t T t' T' :
  translate_context f Γ = Some Γ' -> f t = Some t' -> f T = Some T' ->
  translated_typing Γ t T -> target_typing Γ' t' T'.
Proof.
  intros hΓ ht hT ih.
  destruct (ih _ hΓ) as [u [U [hu [hU hty]]]].
  rewrite ht in hu. rewrite hT in hU.
  injection hu as <-. injection hU as <-. exact hty.
Defined.

Lemma translate_fixpoint_types Γ Γ' defs defs' :
  translate_context f Γ = Some Γ' ->
  translate_mfixpoint f defs = Some defs' ->
  All (on_def_type (lift_typing1 translated_typing) Γ) defs ->
  All_def_type_c target_typing Γ' defs'.
Proof.
  intros hΓ hdefs hs.
  unfold translate_mfixpoint in hdefs. apply translate_list_as_All2 in hdefs.
  induction hdefs; [constructor|].
  inversion hs as [|? ? hhead htail]; subst.
  destruct hhead as [_ [s [ih [hmeta]]]].
  destruct (translate_def_inv _ _ _ r) as [hty [_ [hna [hds _]]]].
  eapply (@All_def_type_c_cons _ _ _ s _).
  - constructor. split.
    + exact (eq_trans (eq_sym hds) (proj1 hmeta)).
    + exact (eq_rect _ (fun na => isSortRel s (binder_relevance na)) (proj2 hmeta) _ hna).
  - exact (translated_typing_at _ _ _ (tSort s) _ _ hΓ hty eq_refl ih).
  - exact (IHhdefs htail).
Qed.


Local Lemma translate_fixpoint_bodies_in Γ Γ' Δ Δ' defs defs' :
  compile_tFix_lift compile_tFix Σ' ->
  translate_context f (Γ ,,, Δ) = Some (Γ' ,,, Δ') ->
  #|Δ| = #|Δ'| ->
  translate_mfixpoint f defs = Some defs' ->
  All (on_def_body (lift_typing1 translated_typing) Δ Γ) defs ->
  All_def_body_c target_typing Δ' Γ' defs'.
Proof.
  intros lift_ok hΓ hlen hdefs hs.
  unfold translate_mfixpoint in hdefs. apply translate_list_as_All2 in hdefs.
  induction hdefs; [constructor|].
  inversion hs as [|? ? hhead htail]; subst.
  destruct hhead as [ih [s [ihsort [hmeta]]]].
  destruct (translate_def_inv _ _ _ r) as [hty [hbody [hna _]]].
  pose proof (translate_fixpoints_lift _ _ lift_ok _ #|Δ| 0 _ hty) as hlift.
  rewrite hlen in hlift.
  eapply (@All_def_body_c_cons _ _ _ _ s _).
  - constructor. split; [exact I|].
    exact (eq_rect _ (fun na => isSortRel s (binder_relevance na)) (proj2 hmeta) _ hna).
  - eapply translated_typing_at; [exact hΓ|exact hbody|exact hlift|].
    now rewrite <- hlen.
  - eapply (translated_typing_at _ _ _ (tSort s)); [exact hΓ|exact hlift|reflexivity|].
    now rewrite <- hlen.
  - exact (IHhdefs htail).
Qed.

Lemma translate_fixpoint_bodies Γ Γ' defs defs' :
  compile_tFix_lift compile_tFix Σ' ->
  translate_context f Γ = Some Γ' ->
  translate_mfixpoint f defs = Some defs' ->
  All (on_def_body (lift_typing1 translated_typing) (fix_context defs) Γ) defs ->
  All_def_body_c target_typing (fix_context defs') Γ' defs'.
Proof.
  intros lift_ok hΓ hdefs hs.
  eapply translate_fixpoint_bodies_in; [exact lift_ok| | |exact hdefs|exact hs].
  - apply translate_context_app; [exact hΓ|].
    now apply translate_fix_context.
  - rewrite !fix_context_length. exact (translate_list_length _ _ _ hdefs).
Qed.

Lemma translate_fixpoint_rule
    (spec : FixpointCompilationSpecification cf gc_source gc_target compile_tFix Σ Σ')
    (lift_ok : compile_tFix_lift compile_tFix Σ')
    Γ Γ' defs defs' :
  translate_context f Γ = Some Γ' ->
  translate_mfixpoint f defs = Some defs' ->
  @typed_fixpoint_block cf gc_source Σ Γ defs ->
  All_local_env (lift_typing1 target_typing) Γ' ->
  All (on_def_type (lift_typing1 translated_typing) Γ) defs ->
  All (on_def_body (lift_typing1 translated_typing) (fix_context defs) Γ) defs ->
  typed_compiled_members compile_tFix Σ' Γ' defs'.
Proof.
  intros hΓ hdefs hsrc hwf hty hbody.
  assert (htypes' : All_def_type_c target_typing Γ' defs').
  { eapply translate_fixpoint_types; eassumption. }
  assert (hbodies' : All_def_body_c target_typing (fix_context defs') Γ' defs').
  { eapply translate_fixpoint_bodies; eassumption. }
  exact (compilation_fixpoint_typing _ _ _ spec Γ Γ' defs defs'
    hΓ hdefs hsrc hwf htypes' hbodies').
Qed.

Lemma translate_mfixpoint_defined Γ Γ' Δ Δ' defs :
  translate_context f Γ = Some Γ' ->
  translate_context f (Γ ,,, Δ) = Some Δ' ->
  All (on_def_type (lift_typing1 translated_typing) Γ) defs ->
  All (on_def_body (lift_typing1 translated_typing) Δ Γ) defs ->
  ∑ defs', translate_mfixpoint f defs = Some defs'.
Proof.
  intros hΓ hΔ htypes hbodies.
  pose proof (All_mix htypes hbodies) as both. clear htypes hbodies.
  induction both as [|d defs [hd hb] hds ih].
  - exists []. reflexivity.
  - destruct hd as [_ [s [ity _]]], hb as [ibody _].
    destruct (ity _ hΓ) as [ty' [u [hty _]]].
    destruct (ibody _ hΔ) as [body' [U [hbody _]]].
    destruct ih as [defs' hdefs'].
    exists (map_def (fun _ => ty') (fun _ => body') d :: defs').
    unfold translate_mfixpoint, translate_list in *. cbn [map map_option_out].
    unfold translate_def at 1.
    change (f d.(dtype) = Some ty') in hty.
    change (f d.(dbody) = Some body') in hbody.
    now rewrite hty, hbody, hdefs'.
Qed.

Lemma translate_type_Fix
    (spec : FixpointCompilationSpecification cf gc_source gc_target compile_tFix Σ Σ')
    (lift_ok : compile_tFix_lift compile_tFix Σ')
    Γ Γ' Δ' defs i d :
  translate_context f Γ = Some Γ' ->
  translate_context f (Γ ,,, fix_context defs) = Some Δ' ->
  All_local_env (lift_typing1 target_typing) Γ' ->
  @typed_fixpoint_block cf gc_source Σ Γ defs ->
  All (on_def_type (lift_typing1 translated_typing) Γ) defs ->
  All (on_def_body (lift_typing1 translated_typing) (fix_context defs) Γ) defs ->
  nth_error defs i = Some d ->
  (∑ out ty, (f (tFix defs i) = Some out) × (f d.(dtype) = Some ty)
    × target_typing Γ' out ty)
  × (∑ defs', (translate_mfixpoint f defs = Some defs')
    × typed_compiled_members compile_tFix Σ' Γ' defs').
Proof.
  intros hΓ hΔ hwf hs htypes hbodies hi.
  destruct (translate_mfixpoint_defined _ _ _ _ _ hΓ hΔ htypes hbodies) as [defs' hdefs].
  pose proof (translate_fixpoint_rule spec lift_ok _ _ _ _ hΓ hdefs hs hwf htypes hbodies) as compiled.
  split.
  - eapply compiled_fixpoint_typing; eassumption.
  - exists defs'. exact (hdefs, compiled).
Qed.
End TypingTheFixpoint.

End FixpointCompilation.

(** * Contexts and ordinary typing rules *)

Module Export TypingRules.

Section Contexts.
Context {cf : checker_flags} {gc_target : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target compile_tFix Σ').
Local Abbreviation Ty := (@typing cf gc_target Σ').
Local Abbreviation wfl := (All_local_env (lift_typing1 Ty)).

Lemma translate_vass Γ Γ' na s A A' :
  translate_context f Γ = Some Γ' -> f A = Some A' ->
  translate_context f (Γ ,, vass na s A) = Some (Γ' ,, vass na s A').
Proof.
  intros hΓ hA.
  apply translate_list_as_All2 in hΓ. apply translate_list_as_All2.
  constructor; [|exact hΓ].
  unfold translate_decl, translate_optional. cbn. now rewrite hA.
Qed.

Lemma translate_vdef Γ Γ' na s b b' A A' :
  translate_context f Γ = Some Γ' -> f A = Some A' -> f b = Some b' ->
  translate_context f (Γ ,, vdef na s b A) = Some (Γ' ,, vdef na s b' A').
Proof.
  intros hΓ hA hb.
  apply translate_list_as_All2 in hΓ. apply translate_list_as_All2.
  constructor; [|exact hΓ].
  unfold translate_decl, translate_optional. cbn. now rewrite hA, hb.
Qed.

Lemma translate_assumption Γ Γ' (na : aname) s A :
  translate_context f Γ = Some Γ' ->
  lift_typing1 Pt Γ (j_vass_s na A s) ->
  ∑ A', (f A = Some A') × lift_typing1 Ty Γ' (j_vass_s na A' s).
Proof.
  intros hΓ [_ [u [ih meta]]].
  destruct (ih _ hΓ) as [A' [T' [hA [hT hty]]]].
  change (Some (tSort u) = Some T') in hT. injection hT as <-.
  exists A'. exact (hA, (tt, (u; (hty, meta)))).
Defined.

Lemma translate_definition Γ Γ' (na : aname) s b A :
  translate_context f Γ = Some Γ' ->
  lift_typing1 Pt Γ (Judge (Some b) A (Some s) (Some na.(binder_relevance))) ->
  ∑ A' b', (f A = Some A') × (f b = Some b')
    × lift_typing1 Ty Γ' (Judge (Some b') A' (Some s) (Some na.(binder_relevance))).
Proof.
  intros hΓ [ihb [u [ihA meta]]].
  destruct (ihA _ hΓ) as [A' [T' [hA [hT hty]]]].
  change (Some (tSort u) = Some T') in hT. injection hT as <-.
  destruct (ihb _ hΓ) as [b' [B' [hb [hB hbty]]]].
  change (f A = Some B') in hB. change (f A = Some A') in hA.
  rewrite hA in hB. injection hB as <-.
  exists A', b'. exact (hA, (hb, (hbty, (u; (hty, meta))))).
Defined.

Lemma translate_local_env Γ :
  All_local_env (lift_typing1 Pt) Γ ->
  ∑ Γ', (translate_context f Γ = Some Γ') × wfl Γ'.
Proof.
  induction 1 as [|Γ na s A _ [Γ' [hΓ hwf]] hA|Γ na s b A _ [Γ' [hΓ hwf]] hA].
  - exists []. exact (eq_refl, localenv_nil).
  - destruct (translate_assumption _ _ _ _ _ hΓ hA) as [A' [hA' hty]].
    exists (Γ' ,, vass na s A').
    exact (translate_vass _ _ _ _ _ _ hΓ hA', localenv_cons_abs hwf hty).
  - destruct (translate_definition _ _ _ _ _ _ hΓ hA) as [A' [b' [hA' [hb' hty]]]].
    exists (Γ' ,, vdef na s b' A').
    exact (translate_vdef _ _ _ _ _ _ _ _ hΓ hA' hb', localenv_cons_def hwf hty).
Defined.

Lemma translate_local_env_at Γ Γ' :
  All_local_env (lift_typing1 Pt) Γ ->
  translate_context f Γ = Some Γ' -> wfl Γ'.
Proof.
  intros h hΓ. destruct (translate_local_env _ h) as [Δ [hΔ hwf]].
  rewrite hΓ in hΔ. now injection hΔ as ->.
Defined.

Lemma translate_type_Rel
    (lift_ok : compile_tFix_lift compile_tFix Σ') Γ n decl :
  All_local_env (lift_typing1 Pt) Γ ->
  nth_error Γ n = Some decl ->
  Pt Γ (tRel n) (lift0 (S n) decl.(decl_type)).
Proof.
  intros hΓ hn Γ' hΓ'.
  pose proof (translate_local_env_at _ _ hΓ hΓ') as hwf.
  destruct (translate_list_nth_error _ _ _ _ _ hΓ' hn) as [decl' [hn' hdecl]].
  assert (hA : f decl.(decl_type) = Some decl'.(decl_type)).
  { unfold translate_decl in hdecl.
    destruct (f (decl_type decl)), (translate_optional f (decl_body decl));
      try discriminate. now injection hdecl as <-. }
  exists (tRel n), (lift0 (S n) decl'.(decl_type)).
  split; [reflexivity|]. split.
  - now apply translate_fixpoints_lift.
  - apply type_Rel; [now apply wf_local_c_of_wf_local|exact hn'].
Qed.

Lemma translate_type_Sort Γ s :
  All_local_env (lift_typing1 Pt) Γ ->
  wf_sort Σ' s ->
  Pt Γ (tSort s) (tSort (Sort.super s)).
Proof.
  intros hΓ hs Γ' hΓ'.
  exists (tSort s), (tSort (Sort.super s)). split; [reflexivity|].
  split; [reflexivity|]. apply type_Sort; auto.
  apply wf_local_c_of_wf_local. now eapply translate_local_env_at.
Qed.

End Contexts.

Section OrdinaryRules.
Context {cf : checker_flags} {gc_target : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target compile_tFix Σ').
Local Abbreviation Ty := (@typing cf gc_target Σ').
Local Abbreviation Conv := (@convSpec0 cf gc_target (@typing cf gc_target) Σ').
Context (lift_ok : compile_tFix_lift compile_tFix Σ')
  (subst_ok : compile_tFix_subst compile_tFix Σ').

Definition translated_conversion Γ t u A : Type :=
  forall Γ', translate_context f Γ = Some Γ' ->
    ∑ t' u' A', (f t = Some t') × (f u = Some u') × (f A = Some A') ×
      Conv Γ' t' u' A'.

Local Lemma translate_subst_one A A' b b' :
  f A = Some A' -> f b = Some b' ->
  f (A {0 := b}) = Some (A' {0 := b'}).
Proof.
  intros hA hb. eapply translate_fixpoints_subst; try eassumption.
  unfold translate_list. cbn [map map_option_out]. now rewrite hb.
Qed.

Lemma translate_type_Prod Γ na A B sA sB :
  lift_typing1 Pt Γ (j_vass_s na A sA) ->
  Pt (Γ ,, vass na sA A) B (tSort sB) ->
  Pt Γ (tProd na sA sB A B) (tSort (Sort.sort_of_product sA sB)).
Proof.
  intros hA hB Γ' hΓ.
  destruct (translate_assumption _ _ _ _ _ _ _ hΓ hA) as [A' [eA tA]].
  pose proof (translate_vass _ _ Γ Γ' na sA A A' hΓ eA) as eΓA.
  destruct (hB _ eΓA) as [B' [U [eB [eU tB]]]].
  change (Some (tSort sB) = Some U) in eU. injection eU as <-.
  exists (tProd na sA sB A' B'), (tSort (Sort.sort_of_product sA sB)).
  split; [cbn [translate_fixpoints]; now rewrite eA, eB|].
  split; [reflexivity|]. now apply type_Prod.
Qed.

Lemma translate_type_Lambda Γ na A t B sA sB :
  lift_typing1 Pt Γ (j_vass_s na A sA) ->
  Pt (Γ ,, vass na sA A) B (tSort sB) ->
  Pt (Γ ,, vass na sA A) t B ->
  Pt Γ (tLambda na sA sB A B t) (tProd na sA sB A B).
Proof.
  intros hA hB ht Γ' hΓ.
  destruct (translate_assumption _ _ _ _ _ _ _ hΓ hA) as [A' [eA tA]].
  pose proof (translate_vass _ _ Γ Γ' na sA A A' hΓ eA) as eΓA.
  destruct (hB _ eΓA) as [B' [U [eB [eU tB]]]].
  change (Some (tSort sB) = Some U) in eU. injection eU as <-.
  destruct (ht _ eΓA) as [t' [V [et [eV tt']]]].
  rewrite eB in eV. injection eV as <-.
  exists (tLambda na sA sB A' B' t'), (tProd na sA sB A' B').
  split; [cbn [translate_fixpoints]; now rewrite eA, eB, et|].
  split; [cbn [translate_fixpoints]; now rewrite eA, eB|].
  now apply type_Lambda.
Qed.

Lemma translate_type_LetIn Γ (na : aname) b B t A s sA :
  lift_typing1 Pt Γ (Judge (Some b) B (Some s) (Some na.(binder_relevance))) ->
  Pt (Γ ,, vdef na s b B) A (tSort sA) ->
  Pt (Γ ,, vdef na s b B) t A ->
  Pt Γ (tLetIn na s b B t A) (A {0 := b}).
Proof.
  intros hB hA ht Γ' hΓ.
  destruct (translate_definition _ _ _ _ _ _ _ _ hΓ hB) as [B' [b' [eB [eb tB]]]].
  pose proof (translate_vdef _ _ Γ Γ' na s b b' B B' hΓ eB eb) as eΓb.
  destruct (hA _ eΓb) as [A' [U [eA [eU tA]]]].
  change (Some (tSort sA) = Some U) in eU. injection eU as <-.
  destruct (ht _ eΓb) as [t' [V [et [eV tt']]]].
  rewrite eA in eV. injection eV as <-.
  exists (tLetIn na s b' B' t' A'), (A' {0 := b'}).
  split; [cbn [translate_fixpoints]; now rewrite eb, eB, et, eA|].
  split; [now apply translate_subst_one|]. now eapply type_LetIn.
Qed.

Lemma translate_type_App Γ t na A B sA sB u :
  lift_typing1 Pt Γ (j_vass_s na A sA) ->
  Pt (Γ ,, vass na sA A) B (tSort sB) ->
  Pt Γ t (tProd na sA sB A B) -> Pt Γ u A ->
  Pt Γ (tApp na sA sB A B t u) (B {0 := u}).
Proof.
  intros hA hB ht hu Γ' hΓ.
  destruct (translate_assumption _ _ _ _ _ _ _ hΓ hA) as [A' [eA tA]].
  pose proof (translate_vass _ _ Γ Γ' na sA A A' hΓ eA) as eΓA.
  destruct (hB _ eΓA) as [B' [U [eB [eU tB]]]].
  change (Some (tSort sB) = Some U) in eU. injection eU as <-.
  destruct (ht _ hΓ) as [t' [V [et [eV tt']]]].
  cbn [translate_fixpoints] in eV. rewrite eA, eB in eV. injection eV as <-.
  destruct (hu _ hΓ) as [u' [W [eu [eW tu']]]].
  rewrite eA in eW. injection eW as <-.
  exists (tApp na sA sB A' B' t' u'), (B' {0 := u'}).
  split; [cbn [translate_fixpoints]; now rewrite eA, eB, et, eu|].
  split; [now apply translate_subst_one|]. now apply type_App.
Qed.

Lemma translate_type_Conv Γ t A B s :
  Pt Γ t A -> Pt Γ B (tSort s) ->
  translated_conversion Γ A B (tSort s) ->
  Pt Γ t B.
Proof.
  intros ht hB hconv Γ' hΓ.
  destruct (ht _ hΓ) as [t' [A' [et [eA tt']]]].
  destruct (hB _ hΓ) as [B' [U [eB [eU tB]]]].
  change (Some (tSort s) = Some U) in eU. injection eU as <-.
  destruct (hconv _ hΓ) as [a [b [V [ea [eb [eV h]]]]]].
  rewrite eA in ea. rewrite eB in eb.
  change (Some (tSort s) = Some V) in eV.
  injection ea as <-. injection eb as <-. injection eV as <-.
  exists t', B'. exact (et, (eB, type_Conv _ _ _ _ _ _ tt' tB h)).
Qed.


Lemma translate_conv_Refl Γ t A :
  Pt Γ t A -> translated_conversion Γ t t A.
Proof.
  intros ih Γ' hΓ.
  destruct (ih _ hΓ) as [t' [A' [et [eA ht]]]].
  exists t', t', A'. repeat split; auto using conv_Refl.
Qed.

Lemma translate_conv_Sym Γ t u A :
  translated_conversion Γ t u A -> translated_conversion Γ u t A.
Proof.
  intros ih Γ' hΓ.
  destruct (ih _ hΓ) as [t' [u' [A' [et [eu [eA h]]]]]].
  exists u', t', A'. repeat split; auto using conv_Sym.
Qed.

Lemma translate_conv_Trans {pc : PositivityCriterion} (wfΣ' : @wf pc cf gc_target Σ'.1) Γ t u v A :
  translated_conversion Γ t u A ->
  translated_conversion Γ u v A ->
  translated_conversion Γ t v A.
Proof.
  intros ih1 ih2 Γ' hΓ.
  destruct (ih1 _ hΓ) as [t' [u' [A' [et [eu [eA h1]]]]]].
  destruct (ih2 _ hΓ) as [u'' [v' [A'' [eu' [ev [eA' h2]]]]]].
  rewrite eu in eu'. rewrite eA in eA'. injection eu' as <-. injection eA' as <-.
  exists t', v', A'. repeat split; auto.
  eapply conv_Trans; [|exact h1|exact h2].
  eapply (wf_local_closed_context (wfΣ := wfΣ')), convSpec0_wf_local. exact h1.
Qed.

Lemma translate_conv_Conv Γ t u A B s :
  translated_conversion Γ t u A -> Pt Γ B (tSort s) ->
  translated_conversion Γ A B (tSort s) ->
  translated_conversion Γ t u B.
Proof.
  intros ih hB hconv Γ' hΓ.
  destruct (ih _ hΓ) as [t' [u' [A' [et [eu [eA htu]]]]]].
  destruct (hB _ hΓ) as [B' [U [eB [eU tB]]]].
  change (Some (tSort s) = Some U) in eU. injection eU as <-.
  destruct (hconv _ hΓ) as [a [b [V [ea [eb [eV h]]]]]].
  rewrite eA in ea. rewrite eB in eb.
  change (Some (tSort s) = Some V) in eV.
  injection ea as <-. injection eb as <-. injection eV as <-.
  exists t', u', B'. repeat split; auto. eapply conv_Conv; eassumption.
Qed.

Lemma translate_conv_Sort Γ s s' :
  All_local_env (lift_typing1 Pt) Γ ->
  wf_sort Σ' s -> wf_sort Σ' s' -> eq_sort Σ' s s' ->
  translated_conversion Γ (tSort s) (tSort s') (tSort (Sort.super s')).
Proof.
  intros hΓ hs hs' e Γ' hΓ'.
  exists (tSort s), (tSort s'), (tSort (Sort.super s')). repeat split; try reflexivity.
  apply conv_Sort; auto. exact (translate_local_env_at _ _ _ _ hΓ hΓ').
Qed.

End OrdinaryRules.

Section Constants.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
  (env : translated_declarations (translate_fixpoints compile_tFix) Σ Σ').
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target compile_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target compile_tFix Σ').
Local Abbreviation Ty := (@typing cf gc_target Σ').
Context (inst_ok : compile_tFix_instance compile_tFix Σ').

Lemma compile_global_ext_constraints : global_ext_constraints Σ' = global_ext_constraints Σ.
Proof.
  unfold global_ext_constraints, global_constraints.
  now rewrite (compilation_local_universes _ _ _ env), (compilation_global_universes _ _ _ env).
Qed.

Lemma compile_global_ext_levels : global_ext_levels Σ' = global_ext_levels Σ.
Proof.
  unfold global_ext_levels.
  now rewrite (compilation_local_universes _ _ _ env), (compilation_global_universes _ _ _ env).
Qed.

Lemma compile_wf_sort s : wf_sort Σ s -> wf_sort Σ' s.
Proof. unfold wf_sort, wf_universe. now rewrite compile_global_ext_levels. Qed.

Lemma compile_consistent_instance univs u :
  consistent_instance_ext Σ univs u -> consistent_instance_ext Σ' univs u.
Proof.
  unfold consistent_instance_ext.
  now rewrite compile_global_ext_levels, compile_global_ext_constraints.
Qed.

Lemma compile_declared_constant kn cd :
  declared_constant Σ.1 kn cd ->
  ∑ cd', (declared_constant Σ'.1 kn cd') ×
    (f cd.(cst_type) = Some cd'.(cst_type)) ×
    (translate_optional f cd.(cst_body) = Some cd'.(cst_body)) ×
    (cd.(cst_universes) = cd'.(cst_universes)).
Proof.
  intros hd.
  pose proof (@declared_constant_to_gen _ _ _ _ _ wfΣ hd) as e.
  destruct (compilation_lookup _ _ _ env _ _ e) as [d' [hdecl ht]].
  cbn [translate_global_decl] in ht.
  destruct (translate_constant_body f cd) as [cd'|] eqn:hc; cbn in ht; try discriminate.
  injection ht as <-.
  exists cd'. split.
  - now apply declared_constant_from_gen.
  - unfold translate_constant_body in hc.
    destruct (f (cst_type cd)), (translate_optional f (cst_body cd));
      try discriminate. injection hc as <-. repeat split.
Qed.

Lemma translate_type_Const Γ kn u cd :
  All_local_env (lift_typing1 Pt) Γ ->
  declared_constant Σ.1 kn cd ->
  consistent_instance_ext Σ cd.(cst_universes) u ->
  Pt Γ (tConst kn u) (subst_instance_constr u cd.(cst_type)).
Proof.
  intros hΓ hd hu Γ' hΓ'.
  destruct (compile_declared_constant kn cd hd) as [cd' [hd' [hty [_ hu']]]].
  exists (tConst kn u), (subst_instance_constr u cd'.(cst_type)).
  split; [reflexivity|]. split.
  - now apply translate_fixpoints_subst_instance.
  - eapply type_Const; [|exact hd'|].
    + apply wf_local_c_of_wf_local. exact (translate_local_env_at _ _ _ _ hΓ hΓ').
    + rewrite <- hu'. now apply compile_consistent_instance.
Qed.

Lemma translate_conv_delta Γ kn cd body u :
  declared_constant Σ.1 kn cd ->
  Pt Γ (tConst kn u) (subst_instance_constr u cd.(cst_type)) ->
  cd.(cst_body) = Some body ->
  Pc Γ (tConst kn u) (subst_instance_constr u body) (subst_instance_constr u cd.(cst_type)).
Proof.
  intros hd ih hb Γ' hΓ.
  destruct (compile_declared_constant kn cd hd) as [cd' [hd' [hty [hbody hu']]]].
  rewrite hb in hbody. cbn [translate_optional] in hbody.
  destruct (f body) as [b'|] eqn:eb; cbn [option_map] in hbody; try discriminate.
  injection hbody as hbody'.
  pose proof (translate_fixpoints_subst_instance _ _ inst_ok _ u _ hty) as et.
  pose proof (translate_fixpoints_subst_instance _ _ inst_ok _ u _ eb) as eb'.
  exists (tConst kn u), (subst_instance_constr u b'), (subst_instance_constr u cd'.(cst_type)).
  repeat split; try reflexivity; try assumption.
  eapply conv_delta; [exact hd'| |symmetry; exact hbody'].
  exact (translated_typing_at _ _ _ _ (tConst kn u) _ _ _ hΓ eq_refl et ih).
Qed.

End Constants.

Section Telescope.
Context {cf : checker_flags} {gc_target : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target compile_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target compile_tFix Σ').
Local Abbreviation Ty := (@typing cf gc_target Σ').
Local Abbreviation Conv := (@convSpec0 cf gc_target (@typing cf gc_target) Σ').
Context (lift_ok : compile_tFix_lift compile_tFix Σ')
  (subst_ok : compile_tFix_subst compile_tFix Σ').

Local Lemma translate_telescope_cons d Δ Δ' :
  translate_context f (d :: Δ) = Some Δ' ->
  ∑ d' tail, (Δ' = d' :: tail) × (translate_decl f d = Some d') ×
    (translate_context f Δ = Some tail).
Proof.
  unfold translate_context, translate_list. cbn [map map_option_out].
  destruct (translate_decl f d), (map_option_out (map (translate_decl f) Δ));
    try discriminate. intros [= <-]. do 2 eexists. repeat split.
Defined.

Lemma translate_ctx_inst Γ Γ' args Δ Δ' :
  translate_context f Γ = Some Γ' ->
  translate_context f Δ = Some Δ' ->
  ctx_inst Pt Γ args Δ ->
  ∑ args', (translate_list f args = Some args') × ctx_inst Ty Γ' args' Δ'.
Proof.
  intros hΓ hΔ h. induction h as [|na s t i args Δ ih h IHh|na s b t args Δ h IHh] in Δ', hΔ |- *.
  - change (Some [] = Some Δ') in hΔ. injection hΔ as <-.
    exists []. exact (eq_refl, ctx_inst_nil _ _).
  - destruct (translate_telescope_cons _ _ _ hΔ) as [d' [tail [-> [hd htail]]]].
    unfold translate_decl, translate_optional in hd. cbn in hd.
    destruct (f t) as [t'|] eqn:et; try discriminate. injection hd as <-.
    destruct (ih _ hΓ) as [i' [T' [ei [eT ti']]]].
    rewrite et in eT. injection eT as <-.
    assert (eis : translate_list f [i] = Some [i']).
    { unfold translate_list. cbn [map map_option_out]. now rewrite ei. }
    destruct (IHh _ (translate_subst_telescope _ _ _ _ _ _ _ lift_ok subst_ok eis htail))
      as [args' [eargs hargs]].
    exists (i' :: args'). split.
    + unfold translate_list in *. cbn [map map_option_out]. now rewrite ei, eargs.
    + now apply ctx_inst_ass.
  - destruct (translate_telescope_cons _ _ _ hΔ) as [d' [tail [-> [hd htail]]]].
    unfold translate_decl, translate_optional in hd. cbn in hd.
    destruct (f t) as [t'|] eqn:et, (f b) as [b'|] eqn:eb; try discriminate.
    injection hd as <-.
    assert (ebs : translate_list f [b] = Some [b']).
    { unfold translate_list. cbn [map map_option_out]. now rewrite eb. }
    destruct (IHh _ (translate_subst_telescope _ _ _ _ _ _ _ lift_ok subst_ok ebs htail))
      as [args' [eargs hargs]].
    exists args'. split; [exact eargs|now apply ctx_inst_def].
Qed.

Lemma translate_conv_ctx_inst Γ Γ' args args' Δ Δ' :
  translate_context f Γ = Some Γ' ->
  translate_context f Δ = Some Δ' ->
  conv_ctx_inst Pc Γ args args' Δ ->
  ∑ xs ys, (translate_list f args = Some xs) × (translate_list f args' = Some ys) ×
    conv_ctx_inst Conv Γ' xs ys Δ'.
Proof.
  intros hΓ hΔ h. induction h as [|na s t i i' args args' Δ ih h IHh|na s b t args args' Δ h IHh] in Δ', hΔ |- *.
  - change (Some [] = Some Δ') in hΔ. injection hΔ as <-.
    exists [], []. exact (eq_refl, (eq_refl, conv_ctx_inst_nil _ _)).
  - destruct (translate_telescope_cons _ _ _ hΔ) as [d' [tail [-> [hd htail]]]].
    unfold translate_decl, translate_optional in hd. cbn in hd.
    destruct (f t) as [t'|] eqn:et; try discriminate. injection hd as <-.
    destruct (ih _ hΓ) as [x [y [T' [ex [ey [eT hxy]]]]]].
    rewrite et in eT. injection eT as <-.
    assert (exs : translate_list f [i] = Some [x]).
    { unfold translate_list. cbn [map map_option_out]. now rewrite ex. }
    destruct (IHh _ (translate_subst_telescope _ _ _ _ _ _ _ lift_ok subst_ok exs htail))
      as [xs [ys [exs' [eys' hargs]]]].
    exists (x :: xs), (y :: ys). split.
    + unfold translate_list in *. cbn [map map_option_out]. now rewrite ex, exs'.
    + split.
      * unfold translate_list in *. cbn [map map_option_out]. now rewrite ey, eys'.
      * now apply conv_ctx_inst_ass.
  - destruct (translate_telescope_cons _ _ _ hΔ) as [d' [tail [-> [hd htail]]]].
    unfold translate_decl, translate_optional in hd. cbn in hd.
    destruct (f t) as [t'|] eqn:et, (f b) as [b'|] eqn:eb; try discriminate.
    injection hd as <-.
    assert (ebs : translate_list f [b] = Some [b']).
    { unfold translate_list. cbn [map map_option_out]. now rewrite eb. }
    destruct (IHh _ (translate_subst_telescope _ _ _ _ _ _ _ lift_ok subst_ok ebs htail))
      as [xs [ys [exs [eys hargs]]]].
    exists xs, ys. split; [exact exs|]. split; [exact eys|].
    now apply conv_ctx_inst_def.
Qed.
End Telescope.

Section Inductives.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
  (env : translated_declarations (translate_fixpoints compile_tFix) Σ Σ').
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target compile_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target compile_tFix Σ').
Context (lift_ok : compile_tFix_lift compile_tFix Σ')
  (subst_ok : compile_tFix_subst compile_tFix Σ')
  (inst_ok : compile_tFix_instance compile_tFix Σ').

Lemma compile_declared_inductive ind md id :
  declared_inductive Σ.1 ind md id ->
  ∑ md' id', (declared_inductive Σ'.1 ind md' id') ×
    (translate_mutual_inductive_body f md = Some md') ×
    (translate_one_inductive_body f id = Some id').
Proof.
  intros [hm hi].
  pose proof (@declared_minductive_to_gen _ _ _ _ _ wfΣ hm) as e.
  destruct (compilation_lookup _ _ _ env _ _ e) as [d' [hdecl ht]].
  cbn [translate_global_decl] in ht.
  destruct (translate_mutual_inductive_body f md) as [md'|] eqn:hc;
    cbn [option_map] in ht; try discriminate. injection ht as <-.
  assert (hbs : translate_list (translate_one_inductive_body f) md.(ind_bodies) =
      Some md'.(ind_bodies)).
  { unfold translate_mutual_inductive_body in hc.
    destruct (translate_context f (ind_params md));
      destruct (translate_list (translate_one_inductive_body f) (ind_bodies md));
      try discriminate. now injection hc as <-. }
  destruct (translate_list_nth_error _ _ _ _ _ hbs hi) as [id' [hi' et]].
  exists md', id'. split; [split|]; auto.
  now apply declared_minductive_from_gen.
Qed.

Lemma compile_inductive_parameters md md' :
  translate_mutual_inductive_body f md = Some md' ->
  (translate_context f md.(ind_params) = Some md'.(ind_params)) ×
  (md.(ind_universes) = md'.(ind_universes)) × (md.(ind_npars) = md'.(ind_npars)).
Proof.
  unfold translate_mutual_inductive_body.
  destruct (translate_context f (ind_params md));
    destruct (translate_list (translate_one_inductive_body f) (ind_bodies md));
    try discriminate. intros [= <-]. repeat split.
Qed.

Lemma compile_inductive_component id id' :
  translate_one_inductive_body f id = Some id' ->
  (translate_context f id.(ind_indices) = Some id'.(ind_indices)) ×
  (translate_list (translate_constructor_body f) id.(ind_ctors) = Some id'.(ind_ctors)) ×
  (translate_list (translate_projection_body f) id.(ind_projs) = Some id'.(ind_projs)) ×
  (id.(ind_sort) = id'.(ind_sort)) ×
  (id.(ind_kelim) = id'.(ind_kelim)) × (id.(ind_relevance) = id'.(ind_relevance)).
Proof.
  unfold translate_one_inductive_body.
  destruct (translate_context f (ind_indices id)), (f (ind_type id)),
    (translate_list (translate_constructor_body f) (ind_ctors id)),
    (translate_list (translate_projection_body f) (ind_projs id)); try discriminate.
  intros [= <-]. repeat split.
Qed.

Lemma compile_declared_constructor ind k md id cd :
  declared_constructor Σ.1 (ind, k) md id cd ->
  ∑ md' id' cd', (declared_constructor Σ'.1 (ind, k) md' id' cd') ×
    (translate_mutual_inductive_body f md = Some md') ×
    (translate_one_inductive_body f id = Some id') ×
    (translate_constructor_body f cd = Some cd').
Proof.
  intros [hi hc].
  destruct (compile_declared_inductive _ _ _ hi) as [md' [id' [hi' [em ei]]]].
  destruct (compile_inductive_component _ _ ei) as [_ [hctors _]].
  destruct (translate_list_nth_error _ _ _ _ _ hctors hc) as [cd' [hc' ec]].
  exists md', id', cd'. exact ((conj hi' hc'), (em, (ei, ec))).
Qed.

Lemma compile_constructor_fields cd cd' :
  translate_constructor_body f cd = Some cd' ->
  (translate_context f cd.(cstr_args) = Some cd'.(cstr_args)) ×
  (translate_list f cd.(cstr_indices) = Some cd'.(cstr_indices)) ×
  (cd.(cstr_arity) = cd'.(cstr_arity)).
Proof.
  unfold translate_constructor_body.
  destruct (translate_context f (cstr_args cd)), (translate_list f (cstr_indices cd)),
    (f (cstr_type cd)); try discriminate. intros [= <-]. repeat split.
Qed.

Lemma compile_ind_telescope md md' id id' u :
  translate_mutual_inductive_body f md = Some md' ->
  translate_one_inductive_body f id = Some id' ->
  translate_context f (ind_telescope md id u) = Some (ind_telescope md' id' u).
Proof.
  intros hm hi.
  destruct (compile_inductive_parameters _ _ hm) as [ep _].
  destruct (compile_inductive_component _ _ hi) as [ei _].
  unfold ind_telescope. apply translate_subst_instance_context; [exact inst_ok|].
  now apply translate_context_app.
Qed.

Lemma compile_cstr_telescope ind md md' cd cd' u :
  translate_mutual_inductive_body f md = Some md' ->
  translate_constructor_body f cd = Some cd' ->
  translate_context f (cstr_telescope ind md cd u) = Some (cstr_telescope ind md' cd' u).
Proof.
  intros hm hc.
  destruct (compile_inductive_parameters _ _ hm) as [ep _].
  destruct (compile_constructor_fields _ _ hc) as [ec _].
  unfold cstr_telescope. apply translate_context_app;
    now apply translate_subst_instance_context.
Qed.

Lemma translate_type_Ind Γ ind u args md id :
  All_local_env (lift_typing1 Pt) Γ ->
  declared_inductive Σ.1 ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  ctx_inst Pt Γ args (List.rev (ind_telescope md id u)) ->
  Pt Γ (tInd ind u args) (tSort (subst_instance_sort u id.(ind_sort))).
Proof.
  intros hΓ hd hu hargs Γ' eΓ.
  destruct (compile_declared_inductive _ _ _ hd) as [md' [id' [hd' [hm hi]]]].
  destruct (compile_inductive_parameters _ _ hm) as [_ [eu _]].
  destruct (compile_inductive_component _ _ hi) as [_ [_ [_ [es _]]]].
  pose proof (translate_context_rev _ _ _ (compile_ind_telescope _ _ _ _ u hm hi)) as et.
  destruct (translate_ctx_inst _ _ lift_ok subst_ok _ _ _ _ _ eΓ et hargs) as [args' [eargs targs]].
  exists (tInd ind u args'), (tSort (subst_instance_sort u id.(ind_sort))).
  split; [cbn [translate_fixpoints]; now rewrite eargs|]. split; [reflexivity|].
  rewrite es. eapply type_Ind; [|exact hd'| |exact targs].
  - apply wf_local_c_of_wf_local. exact (translate_local_env_at _ _ _ _ hΓ eΓ).
  - rewrite <- eu. eapply compile_consistent_instance; eassumption.
Qed.


Lemma compile_cstr_node_type ind md md' cd cd' u args args' :
  translate_mutual_inductive_body f md = Some md' ->
  translate_constructor_body f cd = Some cd' ->
  translate_list f args = Some args' ->
  f (cstr_node_type ind md cd u args) = Some (cstr_node_type ind md' cd' u args').
Proof.
  intros hm hc ha.
  destruct (compile_inductive_parameters _ _ hm) as [ep _].
  destruct (compile_constructor_fields _ _ hc) as [_ [ei _]].
  pose proof (compile_cstr_telescope ind _ _ _ _ u hm hc) as et.
  unfold cstr_node_type. cbn [translate_fixpoints].
  rewrite (translate_context_assumptions _ _ _ ep).
  erewrite translate_list_app; [reflexivity|now apply translate_list_firstn|].
  unfold cstr_node_indices.
  eapply translate_list_map.
  - apply translate_list_as_All2 in ei.
    induction ei; constructor; auto.
    intros z ez.
    eapply translate_fixpoints_subst; try eassumption.
    + now apply translate_list_rev.
    + exact (translate_expand_lets_k _ _ lift_ok subst_ok _ _ _ _ 0 et ez).
  - change (translate_list f (map (subst_instance_constr u) cd.(cstr_indices)) =
      Some (map (subst_instance_constr u) cd'.(cstr_indices))).
    eapply translate_list_map; [|exact ei].
    apply translate_list_as_All2 in ei.
    induction ei; constructor; auto.
    intros z hz. exact (translate_fixpoints_subst_instance _ _ inst_ok _ u _ hz).
Qed.

Lemma translate_type_Construct Γ ind k u args md id cd :
  All_local_env (lift_typing1 Pt) Γ ->
  declared_constructor Σ.1 (ind, k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  ctx_inst Pt Γ args (List.rev (cstr_telescope ind md cd u)) ->
  Pt Γ (tConstruct ind k u args) (cstr_node_type ind md cd u args).
Proof.
  intros hΓ hd hu hargs Γ' eΓ.
  destruct (compile_declared_constructor _ _ _ _ _ hd)
    as [md' [id' [cd' [hd' [hm [hi hc]]]]]].
  destruct (compile_inductive_parameters _ _ hm) as [_ [eu _]].
  pose proof (translate_context_rev _ _ _ (compile_cstr_telescope ind _ _ _ _ u hm hc)) as et.
  destruct (translate_ctx_inst _ _ lift_ok subst_ok _ _ _ _ _ eΓ et hargs) as [args' [eargs targs]].
  exists (tConstruct ind k u args'), (cstr_node_type ind md' cd' u args').
  split; [cbn [translate_fixpoints]; now rewrite eargs|]. split.
  - now apply compile_cstr_node_type.
  - eapply type_Construct; [|exact hd'| |exact targs].
    + apply wf_local_c_of_wf_local. exact (translate_local_env_at _ _ _ _ hΓ eΓ).
    + rewrite <- eu. eapply compile_consistent_instance; eassumption.
Qed.


Lemma translate_conv_Ind Γ ind u u' args args' md id :
  All_local_env (lift_typing1 Pt) Γ ->
  declared_inductive Σ.1 ind md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  consistent_instance_ext Σ md.(ind_universes) u' ->
  cmp_universe_instance (eq_universe Σ) u u' ->
  conv_ctx_inst Pc Γ args args' (List.rev (ind_telescope md id u)) ->
  Pc Γ (tInd ind u args) (tInd ind u' args') (tSort (subst_instance_sort u id.(ind_sort))).
Proof.
  intros hΓ hd hu hu' he hargs Γ' eΓ.
  destruct (compile_declared_inductive _ _ _ hd)
    as [md' [id' [hd' [hm hi]]]].
  destruct (compile_inductive_parameters _ _ hm) as [_ [eu _]].
  destruct (compile_inductive_component _ _ hi) as [_ [_ [_ [es _]]]].
  pose proof (translate_context_rev _ _ _ (compile_ind_telescope _ _ _ _ u hm hi)) as et.
  destruct (translate_conv_ctx_inst _ _ lift_ok subst_ok _ _ _ _ _ _ eΓ et hargs)
    as [xs [ys [ex [ey xy]]]].
  exists (tInd ind u xs), (tInd ind u' ys), (tSort (subst_instance_sort u id.(ind_sort))).
  split; [cbn [translate_fixpoints]; now rewrite ex|].
  split; [cbn [translate_fixpoints]; now rewrite ey|]. split; [reflexivity|].
  rewrite es. eapply conv_Ind; [|exact hd'| | | |exact xy].
  - exact (translate_local_env_at _ _ _ _ hΓ eΓ).
  - rewrite <- eu. eapply compile_consistent_instance; eassumption.
  - rewrite <- eu. eapply compile_consistent_instance; eassumption.
  - rewrite (compile_global_ext_constraints _ _ _ env). exact he.
Qed.

Lemma translate_conv_Construct Γ ind k u u' args args' md id cd :
  All_local_env (lift_typing1 Pt) Γ ->
  declared_constructor Σ.1 (ind, k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  consistent_instance_ext Σ md.(ind_universes) u' ->
  cmp_universe_instance (eq_universe Σ) u u' ->
  conv_ctx_inst Pc Γ args args' (List.rev (cstr_telescope ind md cd u)) ->
  Pc Γ (tConstruct ind k u args) (tConstruct ind k u' args')
    (cstr_node_type ind md cd u args).
Proof.
  intros hΓ hd hu hu' he hargs Γ' eΓ.
  destruct (compile_declared_constructor _ _ _ _ _ hd)
    as [md' [id' [cd' [hd' [hm [hi hc]]]]]].
  destruct (compile_inductive_parameters _ _ hm) as [_ [eu _]].
  pose proof (translate_context_rev _ _ _ (compile_cstr_telescope ind _ _ _ _ u hm hc)) as et.
  destruct (translate_conv_ctx_inst _ _ lift_ok subst_ok _ _ _ _ _ _ eΓ et hargs)
    as [xs [ys [ex [ey xy]]]].
  exists (tConstruct ind k u xs), (tConstruct ind k u' ys), (cstr_node_type ind md' cd' u xs).
  split; [cbn [translate_fixpoints]; now rewrite ex|].
  split; [cbn [translate_fixpoints]; now rewrite ey|]. split; [now apply compile_cstr_node_type|].
  eapply conv_Construct; [|exact hd'| | | |exact xy].
  - exact (translate_local_env_at _ _ _ _ hΓ eΓ).
  - rewrite <- eu. eapply compile_consistent_instance; eassumption.
  - rewrite <- eu. eapply compile_consistent_instance; eassumption.
  - rewrite (compile_global_ext_constraints _ _ _ env). exact he.
Qed.
End Inductives.

Section RecursiveRules.
Context {cf : checker_flags} {gc_source gc_target : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext).
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target compile_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target compile_tFix Σ').

Definition compiled_fixpoint_head Γ t : Type :=
  forall defs i, head t = tFix defs i ->
    forall Γ', translate_context f Γ = Some Γ' ->
    ∑ defs', (translate_mfixpoint f defs = Some defs') ×
      @typed_fixpoint_block cf gc_source Σ Γ defs ×
      (∑ d, nth_error defs' i = Some d) ×
      All_local_env (lift_typing1 (@typing cf gc_target Σ')) Γ' ×
      All_def_type_c (@typing cf gc_target Σ') Γ' defs' ×
      All_def_body_c (@typing cf gc_target Σ') (fix_context defs') Γ' defs' ×
      @typed_compiled_members cf gc_target compile_tFix Σ' Γ' defs'.

Definition typing_compilation_motive Γ t T : Type :=
  Pt Γ t T × compiled_fixpoint_head Γ t.

Lemma compiled_fixpoint_head_App Γ na sA sB A B t u :
  compiled_fixpoint_head Γ t -> compiled_fixpoint_head Γ (tApp na sA sB A B t u).
Proof.
  intros h defs i e Γ' hΓ.
  change (head (mkApps t [mk_app_annot na sA sB A B u]) = tFix defs i) in e.
  rewrite head_mkApps in e. exact (h defs i e Γ' hΓ).
Qed.

Context (spec : FixpointCompilationSpecification cf gc_source gc_target compile_tFix Σ Σ').

Lemma compile_type_Fix (lift_ok : compile_tFix_lift compile_tFix Σ') Γ defs i d :
  All_local_env (lift_typing1 Pt) Γ ->
  All_local_env (lift_typing1 Pt) (Γ ,,, fix_context defs) ->
  @typed_fixpoint_block cf gc_source Σ Γ defs ->
  All (on_def_type (lift_typing1 Pt) Γ) defs ->
  All (on_def_body (lift_typing1 Pt) (fix_context defs) Γ) defs ->
  nth_error defs i = Some d ->
  typing_compilation_motive Γ (tFix defs i) d.(dtype).
Proof.
  intros hΓ hΓfix hsrc htypes hbodies hi.
  destruct (translate_local_env _ _ _ hΓfix) as [Δ' [hΔ _]].
  assert (compiled : forall Γ', translate_context f Γ = Some Γ' ->
    (∑ out ty, (f (tFix defs i) = Some out) × (f d.(dtype) = Some ty)
      × @typing cf gc_target Σ' Γ' out ty)
    × (∑ defs', (translate_mfixpoint f defs = Some defs')
      × @typed_compiled_members cf gc_target compile_tFix Σ' Γ' defs')).
  { intros Γ' eΓ.
    eapply (translate_type_Fix _ _ _ spec lift_ok); try eassumption.
    exact (translate_local_env_at _ _ _ _ hΓ eΓ). }
  split.
  - intros Γ' eΓ. exact (compiled _ eΓ).1.
  - intros ds j e Γ' eΓ. change (tFix defs i = tFix ds j) in e.
    injection e as <- <-.
    destruct (compiled _ eΓ).2 as [ds [translated members]].
    destruct (translate_mfixpoint_nth _ _ _ _ _ translated hi) as [selected [at_index _]].
    exists ds. split; [exact translated|]. split; [exact hsrc|].
    split; [now exists selected|]. split; [exact (translate_local_env_at _ _ _ _ hΓ eΓ)|].
    split; [eapply translate_fixpoint_types; eassumption|].
    split; [|exact members]. eapply translate_fixpoint_bodies; eassumption.
Qed.

Context {pc : PositivityCriterion} {stable : @PositivityStable pc}
  {gcc_target : @GuardCheckerCorrect cf gc_target}
  (wfΣ' : @wf pc cf gc_target Σ'.1).
Lemma compile_conv_fix
    (lift_ok : compile_tFix_lift compile_tFix Σ')
    (subst_ok : compile_tFix_subst compile_tFix Σ') Γ defs i args narg fn arg Targ T :
  @typing cf gc_source Σ Γ (mkApps (tFix defs i) args) T ->
  typing_compilation_motive Γ (mkApps (tFix defs i) args) T ->
  unfold_fix defs i = Some (narg, fn) ->
  is_constructor narg (map aa_arg args) = true ->
  nth_error args narg = Some arg ->
  @typing cf gc_source Σ Γ arg.(aa_arg) Targ ->
  is_relevant (@typing cf gc_source) Σ Γ Targ ->
  Pc Γ (mkApps (tFix defs i) args) (mkApps fn args) T.
Proof.
  intros hsrc [ih hhead] hunfold hcon harg htarg hrel Γ' eΓ.
  destruct (ih _ eΓ) as [lhs [T' [elhs [eT ht]]]].
  assert (head (mkApps (tFix defs i) args) = tFix defs i) as hh.
  { rewrite head_mkApps. reflexivity. }
  destruct (hhead _ _ hh _ eΓ) as (defs' & hdefs & _ & _ & _ & _ & _ & hcompiled).
  destruct (translate_fixpoints_mkApps_inv _ _ _ _ _ elhs)
    as [out [args' [ehead [eargs ->]]]].
  rewrite (translate_fixpoints_tFix _ _ _ _ _ hdefs) in ehead.
  destruct (compiled_fixpoint_unfolding _ _ _ wfΣ' spec lift_ok subst_ok Γ Γ' defs defs' i args args' narg fn arg Targ T T' out
    eΓ hdefs eargs hcompiled ehead hsrc hunfold hcon harg htarg hrel eT ht)
    as [rhs [erhs hconv]].
  exists (mkApps out args'), rhs, T'. exact (elhs, (erhs, (eT, hconv))).
Qed.

End RecursiveRules.

Section OrdinaryReductions.
Context {cf : checker_flags} {gc_target : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target compile_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target compile_tFix Σ').
Context (lift_ok : compile_tFix_lift compile_tFix Σ')
  (subst_ok : compile_tFix_subst compile_tFix Σ').

Lemma translate_conv_rel Γ i body d :
  All_local_env (lift_typing1 Pt) Γ ->
  nth_error Γ i = Some d -> d.(decl_body) = Some body ->
  Pc Γ (tRel i) (lift0 (S i) body) (lift0 (S i) d.(decl_type)).
Proof.
  intros hΓ hi hb Γ' eΓ.
  destruct (translate_list_nth_error _ _ _ _ _ eΓ hi) as [d' [hi' ed]].
  unfold translate_decl in ed. rewrite hb in ed.
  unfold translate_optional in ed.
  destruct (f (decl_type d)) as [A'|] eqn:eA, (f body) as [b'|] eqn:eb;
    try discriminate. injection ed as <-.
  exists (tRel i), (lift0 (S i) b'), (lift0 (S i) A').
  split; [reflexivity|]. split; [now apply translate_fixpoints_lift|].
  split; [now apply translate_fixpoints_lift|].
  lazymatch type of hi' with _ = Some ?d' =>
    eapply conv_rel with (decl := d'); [|exact hi'|reflexivity]
  end.
  exact (translate_local_env_at _ _ _ _ hΓ eΓ).
Qed.

Lemma translate_conv_zeta Γ (na : aname) A t b B sA sB :
  lift_typing1 Pt Γ (Judge (Some b) A (Some sA) (Some na.(binder_relevance))) ->
  Pt (Γ ,, vdef na sA b A) t B ->
  Pt (Γ ,, vdef na sA b A) B (tSort sB) ->
  Pc Γ (tLetIn na sA b A t B) (t {0 := b}) (B {0 := b}).
Proof.
  intros hb ht hB Γ' hΓ.
  destruct (translate_definition _ _ _ _ _ _ _ _ hΓ hb) as [A' [b' [eA [eb tA]]]].
  pose proof (translate_vdef _ _ Γ Γ' na sA b b' A A' hΓ eA eb) as eΓb.
  destruct (hB _ eΓb) as [B' [U [eB [eU tB]]]].
  change (Some (tSort sB) = Some U) in eU. injection eU as <-.
  destruct (ht _ eΓb) as [t' [V [et [eV tt']]]].
  rewrite eB in eV. injection eV as <-.
  exists (tLetIn na sA b' A' t' B'), (t' {0 := b'}), (B' {0 := b'}).
  split; [cbn [translate_fixpoints]; now rewrite eb, eA, et, eB|].
  split; [now apply translate_subst_one|].
  split; [now apply translate_subst_one|].
  now eapply conv_zeta.
Qed.

Lemma translate_conv_beta Γ na A t a B sA sB nb A0 B0 sA0 sB0 :
  lift_typing1 Pt Γ (j_vass_s na A sA) ->
  Pt (Γ ,, vass na sA A) B (tSort sB) ->
  Pt (Γ ,, vass na sA A) t B ->
  Pt Γ a A ->
  Pt Γ (tLambda nb sA0 sB0 A0 B0 t) (tProd na sA sB A B) ->
  Pc Γ (tApp na sA sB A B (tLambda nb sA0 sB0 A0 B0 t) a)
    (t {0 := a}) (B {0 := a}).
Proof.
  intros hA hB ht ha hlam Γ' hΓ.
  destruct (translate_assumption _ _ _ _ _ _ _ hΓ hA) as [A' [eA tA]].
  pose proof (translate_vass _ _ Γ Γ' na sA A A' hΓ eA) as eΓA.
  destruct (hB _ eΓA) as [B' [U [eB [eU tB]]]].
  change (Some (tSort sB) = Some U) in eU. injection eU as <-.
  destruct (ht _ eΓA) as [t' [V [et [eV tt']]]].
  rewrite eB in eV. injection eV as <-.
  destruct (ha _ hΓ) as [a' [W [ea [eW ta']]]].
  rewrite eA in eW. injection eW as <-.
  destruct (hlam _ hΓ) as [lam' [T' [elam [eT tlam']]]].
  cbn [translate_fixpoints] in elam, eT. rewrite eA, eB in eT.
  injection eT as <-. rewrite et in elam.
  destruct (f A0) as [A0'|] eqn:eA0, (f B0) as [B0'|] eqn:eB0;
    try discriminate. injection elam as <-.
  exists (tApp na sA sB A' B' (tLambda nb sA0 sB0 A0' B0' t') a'),
    (t' {0 := a'}), (B' {0 := a'}).
  split; [cbn [translate_fixpoints]; now rewrite eA, eB, eA0, eB0, et, ea|].
  split; [now apply translate_subst_one|].
  split; [now apply translate_subst_one|].
  now apply conv_beta.
Qed.

End OrdinaryReductions.

Section Projections.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
  (env : translated_declarations (translate_fixpoints compile_tFix) Σ Σ').
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target compile_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target compile_tFix Σ').
Context (lift_ok : compile_tFix_lift compile_tFix Σ')
  (subst_ok : compile_tFix_subst compile_tFix Σ')
  (inst_ok : compile_tFix_instance compile_tFix Σ').

Lemma compile_declared_projection p md id cd pd :
  declared_projection Σ.1 p md id cd pd ->
  ∑ md' id' cd' pd', (declared_projection Σ'.1 p md' id' cd' pd') ×
    (translate_mutual_inductive_body f md = Some md') ×
    (f pd.(proj_type) = Some pd'.(proj_type)) × (pd.(proj_sort) = pd'.(proj_sort)).
Proof.
  intros [hc [hp hn]].
  destruct (compile_declared_constructor _ _ _ wfΣ env _ _ _ _ _ hc)
    as [md' [id' [cd' [hc' [hm [hi ec]]]]]].
  destruct (compile_inductive_component _ _ _ _ hi) as [_ [_ [hps _]]].
  destruct (compile_inductive_parameters _ _ _ _ hm) as [_ [_ em]].
  destruct (translate_list_nth_error _ _ _ _ _ hps hp) as [pd' [hp' ep]].
  exists md', id', cd', pd'. split.
  - split; [exact hc'|split; [exact hp'|now rewrite <- em]].
  - split; [exact hm|].
    unfold translate_projection_body in ep.
    destruct (f (proj_type pd)); try discriminate. injection ep as <-. split; reflexivity.
Qed.

Lemma compile_projection_type pd pd' u c c' args args' :
  f pd.(proj_type) = Some pd'.(proj_type) ->
  f c = Some c' -> translate_list f args = Some args' ->
  f (subst0 (c :: List.rev args) (subst_instance_constr u pd.(proj_type))) =
    Some (subst0 (c' :: List.rev args') (subst_instance_constr u pd'.(proj_type))).
Proof.
  intros ht hc hargs. eapply translate_fixpoints_subst; try eassumption.
  - apply translate_list_as_All2. constructor; [exact hc|].
    apply translate_list_as_All2, translate_list_rev. exact hargs.
  - now apply translate_fixpoints_subst_instance.
Qed.

Lemma translate_type_Proj Γ p c u md id cd pd args s :
  declared_projection Σ.1 p md id cd pd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  Pt Γ c (tInd p.(proj_ind) u args) ->
  #|args| = md.(ind_npars) ->
  ctx_inst Pt Γ args (List.rev (subst_instance u md.(ind_params))) ->
  Pt Γ (subst0 (c :: List.rev args) (subst_instance_constr u pd.(proj_type))) (tSort s) ->
  eq_sort Σ (subst_instance_sort u pd.(proj_sort)) s ->
  Pt Γ (tProj p u args s c) (subst0 (c :: List.rev args) (subst_instance_constr u pd.(proj_type))).
Proof.
  intros hd hu ihc hn hargs ihT he Γ' eΓ.
  destruct (compile_declared_projection _ _ _ _ _ hd)
    as [md' [id' [cd' [pd' [hd' [hm [hp hs]]]]]]].
  destruct (compile_inductive_parameters _ _ _ _ hm) as [epars [eu en]].
  pose proof (translate_context_rev _ _ _
    (translate_subst_instance_context _ _ u _ _ inst_ok epars)) as et.
  destruct (translate_ctx_inst _ _ lift_ok subst_ok _ _ _ _ _ eΓ et hargs) as [args' [eargs targs]].
  destruct (ihc _ eΓ) as [c' [T' [ec [eT tc]]]].
  cbn [translate_fixpoints] in eT. rewrite eargs in eT. injection eT as <-.
  pose proof (compile_projection_type _ _ u _ _ _ _ hp ec eargs) as eout.
  exists (tProj p u args' s c'), (subst0 (c' :: List.rev args') (subst_instance_constr u pd'.(proj_type))).
  split; [cbn [translate_fixpoints]; now rewrite eargs, ec|]. split; [exact eout|].
  eapply type_Proj; [exact hd'| |exact tc| |exact targs| |].
  - rewrite <- eu. eapply compile_consistent_instance; eassumption.
  - now rewrite <- en, <- (translate_list_length _ _ _ eargs).
  - exact (translated_typing_at _ _ _ _ _ (tSort s) _ _ eΓ eout eq_refl ihT).
  - rewrite <- hs, (compile_global_ext_constraints _ _ _ env). exact he.
Qed.
End Projections.

Section UniverseRules.
Context {cf : checker_flags} {gc_target : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target compile_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target compile_tFix Σ').

Lemma translate_type_Up Γ A s s' :
  use_cumulativity = true ->
  Pt Γ A (tSort s) -> wf_sort Σ' s' ->
  leq_sort (global_ext_constraints Σ') s s' ->
  Pt Γ (tUp s s' A) (tSort s').
Proof.
  intros cumulative ih hs e Γ' hΓ.
  destruct (ih _ hΓ) as [A' [U [hA [hU hty]]]].
  change (Some (tSort s) = Some U) in hU. injection hU as <-.
  exists (tUp s s' A'), (tSort s').
  split; [cbn [translate_fixpoints]; now rewrite hA|]. split; [reflexivity|].
  now apply type_Up.
Qed.

Lemma translate_type_Raise Γ t A s s' :
  use_cumulativity = true ->
  Pt Γ t A -> Pt Γ A (tSort s) -> wf_sort Σ' s' ->
  leq_sort (global_ext_constraints Σ') s s' ->
  Pt Γ t (tUp s s' A).
Proof.
  intros cumulative iht ihA hs e Γ' hΓ.
  destruct (iht _ hΓ) as [t' [A' [ht [hA hty]]]].
  destruct (ihA _ hΓ) as [A'' [U [eA [hU hsort]]]].
  rewrite hA in eA. injection eA as <-.
  change (Some (tSort s) = Some U) in hU. injection hU as <-.
  exists t', (tUp s s' A').
  split; [exact ht|]. split; [cbn [translate_fixpoints]; now rewrite hA|].
  now apply type_Raise.
Qed.

Lemma translate_type_Lower Γ t A s s' :
  use_cumulativity = true ->
  Pt Γ t (tUp s s' A) -> Pt Γ A (tSort s) -> wf_sort Σ' s' ->
  leq_sort (global_ext_constraints Σ') s s' ->
  Pt Γ t A.
Proof.
  intros cumulative iht ihA hs e Γ' hΓ.
  destruct (iht _ hΓ) as [t' [T' [ht [hT hty]]]].
  destruct (ihA _ hΓ) as [A' [U [hA [hU hsort]]]].
  cbn [translate_fixpoints] in hT. rewrite hA in hT. injection hT as <-.
  change (Some (tSort s) = Some U) in hU. injection hU as <-.
  exists t', A'. split; [exact ht|]. split; [exact hA|].
  eapply type_Lower; eassumption.
Qed.

Lemma translate_arity_concl T T' s :
  arity_concl T = Some s -> f T = Some T' ->
  arity_concl T' = Some s.
Proof.
  induction T in T', s |- *; cbn [arity_concl] in *; try discriminate.
  - intros e h. injection h as <-. exact e.
  - intros e h. cbn [translate_fixpoints] in h.
    destruct (f T1), (f T2) eqn:eb; try discriminate.
    injection h as <-. cbn [arity_concl]. eapply IHT2; [exact e|reflexivity].
Qed.

Lemma translate_arity_relevant T T' :
  arity_relevant T = true -> f T = Some T' ->
  arity_relevant T' = true.
Proof.
  induction T in T' |- *; cbn [arity_relevant] in *; try discriminate.
  - intros _ h. now injection h as <-.
  - intros e h. cbn [translate_fixpoints] in h.
    destruct (f T1), (f T2) eqn:eb; try discriminate.
    injection h as <-. cbn [arity_relevant].
    apply andb_true_iff in e as [es hB]. apply andb_true_iff. split; [exact es|now apply IHT2].
Qed.

Lemma translate_arity_up_sort T T' s s' :
  arity_concl T = Some s -> f T = Some T' ->
  arity_up_sort T s' = arity_up_sort T' s'.
Proof.
  induction T in T', s |- *; cbn [arity_concl] in *; try discriminate.
  - intros e h. now injection h as <-.
  - intros e h. cbn [translate_fixpoints] in h.
    destruct (f T1), (f T2) eqn:eb; try discriminate.
    injection h as <-. cbn [arity_up_sort]. f_equal. eapply IHT2; [exact e|reflexivity].
Qed.

Lemma translate_arity_up T T' s s' :
  arity_concl T = Some s -> f T = Some T' ->
  f (arity_up T s') = Some (arity_up T' s').
Proof.
  induction T in T', s |- *; cbn [arity_concl] in *; try discriminate.
  - intros e h. now injection h as <-.
  - intros e h. cbn [translate_fixpoints] in h.
    destruct (f T1) as [A'|] eqn:ea, (f T2) as [B'|] eqn:eb; try discriminate.
    injection h as <-. cbn [arity_up translate_fixpoints].
    rewrite ea, (translate_arity_up_sort _ _ s s' e eb).
    rewrite (IHT2 B' s e eq_refl). reflexivity.
Qed.

Lemma translate_type_UpA Γ na sa sb A B s s' sT sU t :
  use_cumulativity = true ->
  Pt Γ t (tProd na sa sb A B) ->
  Pt Γ (tProd na sa sb A B) (tSort sT) ->
  arity_concl B = Some s -> arity_relevant (tProd na sa sb A B) = true ->
  wf_sort Σ' s' -> leq_sort (global_ext_constraints Σ') s s' ->
  Pt Γ (arity_up (tProd na sa sb A B) s') (tSort sU) ->
  Pt Γ (tUpA (tProd na sa sb A B) s' t) (arity_up (tProd na sa sb A B) s').
Proof.
  intros cumulative iht ihT hcon hrel hs hle ihU Γ' hΓ.
  destruct (ihT _ hΓ) as [T' [S' [eT [eS hT]]]].
  change (Some (tSort sT) = Some S') in eS. injection eS as <-.
  pose proof eT as etype. cbn [translate_fixpoints] in eT.
  destruct (f A) as [A'|] eqn:eA, (f B) as [B'|] eqn:eB; try discriminate.
  injection eT as <-.
  pose proof (translate_arity_up (tProd na sa sb A B) _ s s' hcon etype) as earity.
  pose proof (translate_arity_concl _ _ _ hcon eB) as hcon'.
  pose proof (translate_arity_relevant _ _ hrel etype) as hrel'.
  destruct (iht _ hΓ) as [t' [T' [et [eT ht]]]]. rewrite etype in eT. injection eT as <-.
  destruct (ihU _ hΓ) as [U' [V' [eU [eV hU]]]]. rewrite earity in eU. injection eU as <-.
  change (Some (tSort sU) = Some V') in eV. injection eV as <-.
  exists (tUpA (tProd na sa sb A' B') s' t'), (arity_up (tProd na sa sb A' B') s').
  split.
  - cbn [translate_fixpoints]. now rewrite eA, eB, et.
  - split; [exact earity|]. eapply type_UpA; eassumption.
Qed.
End UniverseRules.

End TypingRules.

(** * Congruence and computation rules *)

Module Export ConversionRules.

(** * Congruence, fixpoints and universe raising *)

Section BinderCongruence.
Context {cf : checker_flags} {gc_target : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target compile_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target compile_tFix Σ').
Local Abbreviation Ty := (@typing cf gc_target Σ').
Local Abbreviation Cv := (@convSpec0 cf gc_target (@typing cf gc_target) Σ').
Context (lift_ok : compile_tFix_lift compile_tFix Σ')
  (subst_ok : compile_tFix_subst compile_tFix Σ').

Local Lemma translate_sort_conversion Γ Γ' A B s :
  translate_context f Γ = Some Γ' ->
  Pc Γ A B (tSort s) ->
  ∑ A' B', (f A = Some A') × (f B = Some B') × Cv Γ' A' B' (tSort s).
Proof.
  intros hΓ ih. destruct (ih _ hΓ) as [A' [B' [U [hA [hB [hU h]]]]]].
  change (Some (tSort s) = Some U) in hU. injection hU as <-.
  exists A', B'. exact (hA, (hB, h)).
Defined.

Local Lemma translate_binder_conversion Γ Γ' na A A2 B B2 sA sB :
  translate_context f Γ = Some Γ' ->
  lift_typing1 Pt Γ (j_vass_s na A sA) ->
  Pc Γ A A2 (tSort sA) ->
  Pc (Γ ,, vass na sA A) B B2 (tSort sB) ->
  ∑ A' A2' B' B2',
      (f A = Some A') × (f A2 = Some A2')
    × (f B = Some B') × (f B2 = Some B2')
    × (translate_context f (Γ ,, vass na sA A) = Some (Γ' ,, vass na sA A'))
    × lift_typing1 Ty Γ' (j_vass_s na A' sA)
    × Cv Γ' A' A2' (tSort sA)
    × Cv (Γ' ,, vass na sA A') B' B2' (tSort sB).
Proof.
  intros hΓ iht ihA ihB.
  destruct (translate_assumption _ _ _ _ _ _ _ hΓ iht) as [A' [eA ht]].
  destruct (translate_sort_conversion _ _ _ _ _ hΓ ihA) as [a [A2' [ea [eA2 hA]]]].
  rewrite eA in ea. injection ea as <-.
  pose proof (translate_vass _ _ Γ Γ' na sA A A' hΓ eA) as hΓA.
  destruct (translate_sort_conversion _ _ _ _ _ hΓA ihB) as [B' [B2' [eB [eB2 hB]]]].
  exists A', A2', B', B2'. exact (eA, (eA2, (eB, (eB2, (hΓA, (ht, (hA, hB))))))).
Defined.

Lemma translate_conv_Prod Γ na na' A A2 B B2 sA sA' sB sB' :
  eq_binder_annot na na' ->
  eq_sort Σ' sA sA' -> wf_sort Σ' sA' ->
  eq_sort Σ' sB sB' -> wf_sort Σ' sB' ->
  lift_typing1 Pt Γ (j_vass_s na A sA) ->
  Pc Γ A A2 (tSort sA) ->
  Pc (Γ ,, vass na sA A) B B2 (tSort sB) ->
  Pc Γ (tProd na sA sB A B) (tProd na' sA' sB' A2 B2) (tSort (Sort.sort_of_product sA sB)).
Proof.
  intros hn hsa hwsa hsb hwsb ht ihA ihB Γ' hΓ.
  destruct (translate_binder_conversion _ _ _ _ _ _ _ _ _ hΓ ht ihA ihB)
    as [A' [A2' [B' [B2' [eA [eA2 [eB [eB2 [_ [hA [cmpA cmpB]]]]]]]]]]].
  exists (tProd na sA sB A' B'), (tProd na' sA' sB' A2' B2'),
    (tSort (Sort.sort_of_product sA sB)).
  split; [cbn [translate_fixpoints]; now rewrite eA, eB|].
  split; [cbn [translate_fixpoints]; now rewrite eA2, eB2|].
  split; [reflexivity|]. now apply conv_Prod.
Qed.

Lemma translate_conv_Lambda Γ na na' A A2 B B2 sA sA' sB sB' t u :
  eq_binder_annot na na' ->
  eq_sort Σ' sA sA' -> wf_sort Σ' sA' ->
  eq_sort Σ' sB sB' -> wf_sort Σ' sB' ->
  lift_typing1 Pt Γ (j_vass_s na A sA) ->
  Pc Γ A A2 (tSort sA) ->
  Pc (Γ ,, vass na sA A) B B2 (tSort sB) ->
  Pc (Γ ,, vass na sA A) t u B ->
  Pc Γ (tLambda na sA sB A B t) (tLambda na' sA' sB' A2 B2 u) (tProd na sA sB A B).
Proof.
  intros hn hsa hwsa hsb hwsb ht ihA ihB ih Γ' hΓ.
  destruct (translate_binder_conversion _ _ _ _ _ _ _ _ _ hΓ ht ihA ihB)
    as [A' [A2' [B' [B2' [eA [eA2 [eB [eB2 [hΓA [hA [cmpA cmpB]]]]]]]]]]].
  destruct (ih _ hΓA) as [t' [u' [type' [et [eu [etype h]]]]]].
  rewrite eB in etype. injection etype as <-.
  exists (tLambda na sA sB A' B' t'), (tLambda na' sA' sB' A2' B2' u'), (tProd na sA sB A' B').
  split; [cbn [translate_fixpoints]; now rewrite eA, eB, et|].
  split; [cbn [translate_fixpoints]; now rewrite eA2, eB2, eu|].
  split; [cbn [translate_fixpoints]; now rewrite eA, eB|]. now apply conv_Lambda.
Qed.

Lemma translate_conv_App Γ na na' A A2 B B2 sA sA' sB sB' t t2 u u2 :
  eq_binder_annot na na' ->
  eq_sort Σ' sA sA' -> wf_sort Σ' sA' ->
  eq_sort Σ' sB sB' -> wf_sort Σ' sB' ->
  lift_typing1 Pt Γ (j_vass_s na A sA) ->
  Pc Γ A A2 (tSort sA) ->
  Pc (Γ ,, vass na sA A) B B2 (tSort sB) ->
  Pc Γ t t2 (tProd na sA sB A B) -> Pc Γ u u2 A ->
  Pc Γ (tApp na sA sB A B t u) (tApp na' sA' sB' A2 B2 t2 u2) (B {0 := u}).
Proof.
  intros hn hsa hwsa hsb hwsb ht ihA ihB iht ihu Γ' hΓ.
  destruct (translate_binder_conversion _ _ _ _ _ _ _ _ _ hΓ ht ihA ihB)
    as [A' [A2' [B' [B2' [eA [eA2 [eB [eB2 [_ [hA [cmpA cmpB]]]]]]]]]]].
  destruct (iht _ hΓ) as [t' [t2' [type' [et [et2 [etype ct]]]]]].
  cbn [translate_fixpoints] in etype. rewrite eA, eB in etype. injection etype as <-.
  destruct (ihu _ hΓ) as [u' [u2' [domain' [eu [eu2 [edomain cu]]]]]].
  rewrite eA in edomain. injection edomain as <-.
  exists (tApp na sA sB A' B' t' u'), (tApp na' sA' sB' A2' B2' t2' u2'), (B' {0 := u'}).
  split; [cbn [translate_fixpoints]; now rewrite eA, eB, et, eu|].
  split; [cbn [translate_fixpoints]; now rewrite eA2, eB2, et2, eu2|].
  split.
  - eapply translate_fixpoints_subst; try eassumption.
    unfold translate_list. cbn [map map_option_out]. now rewrite eu.
  - now apply conv_App.
Qed.

Lemma translate_conv_LetIn Γ (na na' : aname) a a2 A A2 B B2 sA sA' sB t t2 :
  eq_binder_annot na na' -> eq_sort Σ' sA sA' -> wf_sort Σ' sA' ->
  lift_typing1 Pt Γ (Judge (Some a) A (Some sA) (Some na.(binder_relevance))) ->
  Pc Γ a a2 A -> Pc Γ A A2 (tSort sA) ->
  Pc (Γ ,, vdef na sA a A) B B2 (tSort sB) ->
  Pc (Γ ,, vdef na sA a A) t t2 B ->
  Pc Γ (tLetIn na sA a A t B) (tLetIn na' sA' a2 A2 t2 B2) (B {0 := a}).
Proof.
  intros hn hsa hwsa iht iha ihA ihB ih Γ' hΓ.
  destruct (translate_definition _ _ _ _ _ _ _ _ hΓ iht) as [A' [a' [eA [ea ht]]]].
  destruct (translate_sort_conversion _ _ _ _ _ hΓ ihA) as [A0 [A2' [eA0 [eA2 cA]]]].
  rewrite eA in eA0. injection eA0 as <-.
  pose proof (translate_vdef _ _ Γ Γ' na sA a a' A A' hΓ eA ea) as hΓA.
  destruct (translate_sort_conversion _ _ _ _ _ hΓA ihB) as [B' [B2' [eB [eB2 cB]]]].
  destruct (iha _ hΓ) as [a0 [a2' [A0 [ea0 [ea2 [eA0 ca]]]]]].
  rewrite ea in ea0. rewrite eA in eA0. injection ea0 as <-. injection eA0 as <-.
  destruct (ih _ hΓA) as [t' [t2' [B0 [et [et2 [eB0 ct]]]]]].
  rewrite eB in eB0. injection eB0 as <-.
  exists (tLetIn na sA a' A' t' B'), (tLetIn na' sA' a2' A2' t2' B2'), (B' {0 := a'}).
  split; [cbn [translate_fixpoints]; now rewrite ea, eA, et, eB|].
  split; [cbn [translate_fixpoints]; now rewrite ea2, eA2, et2, eB2|].
  split.
  - eapply translate_fixpoints_subst; try eassumption.
    unfold translate_list. cbn [map map_option_out]. now rewrite ea.
  - now eapply conv_LetIn.
Qed.

Lemma translate_conv_PI Γ t u A :
  Pt Γ t A -> Pt Γ u A ->
  is_irrelevant (fun _ => Pt) Σ' Γ A ->
  Pc Γ t u A.
Proof.
  intros iht ihu [s [ihA hs]] Γ' hΓ.
  destruct (iht _ hΓ) as [t' [A' [et [eA ht]]]].
  destruct (ihu _ hΓ) as [u' [A0 [eu [eA0 hu]]]].
  rewrite eA in eA0. injection eA0 as <-.
  exists t', u', A'. split; [exact et|]. split; [exact eu|]. split; [exact eA|].
  apply conv_PI; auto. exists s. split; [|exact hs].
  exact (translated_typing_at _ _ _ _ A (tSort s) _ _ hΓ eA eq_refl ihA).
Qed.

Lemma translate_conv_eta_fun Γ na t u A B sA sB :
  lift_typing1 Pt Γ (j_vass_s na A sA) ->
  Pt (Γ ,, vass na sA A) B (tSort sB) ->
  Pt Γ t (tProd na sA sB A B) ->
  Pt Γ u (tProd na sA sB A B) ->
  Pc (Γ ,, vass na sA A)
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0))
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 u) (tRel 0)) B ->
  Pc Γ t u (tProd na sA sB A B).
Proof.
  intros iha ihB iht ihu ih Γ' hΓ.
  destruct (translate_assumption _ _ _ _ _ _ _ hΓ iha) as [A' [eA hA]].
  pose proof (translate_vass _ _ Γ Γ' na sA A A' hΓ eA) as hΓA.
  destruct (ihB _ hΓA) as [B' [U [eB [eU hB]]]].
  change (Some (tSort sB) = Some U) in eU. injection eU as <-.
  assert (eprod : f (tProd na sA sB A B) = Some (tProd na sA sB A' B')).
  { cbn [translate_fixpoints]. now rewrite eA, eB. }
  destruct (iht _ hΓ) as [t' [T' [et [eT ht]]]].
  destruct (ihu _ hΓ) as [u' [U' [eu [eU hu]]]].
  rewrite eprod in eT, eU. injection eT as <-. injection eU as <-.
  exists t', u', (tProd na sA sB A' B').
  split; [exact et|]. split; [exact eu|]. split; [exact eprod|].
  apply conv_η_fun; auto.
  destruct (ih _ hΓA) as [x [y [D [ex [ey [ed cv]]]]]].
  rewrite eB in ed. injection ed as <-.
  cbn [translate_fixpoints] in ex, ey.
  rewrite (translate_fixpoints_lift _ _ lift_ok _ 1 0 _ eA),
          (translate_fixpoints_lift _ _ lift_ok _ 1 1 _ eB) in ex, ey.
  rewrite (translate_fixpoints_lift _ _ lift_ok _ 1 0 _ et) in ex.
  rewrite (translate_fixpoints_lift _ _ lift_ok _ 1 0 _ eu) in ey.
  cbn [option_map] in ex, ey. injection ex as <-. injection ey as <-.
  exact cv.
Qed.
End BinderCongruence.

Lemma translated_conversion_at {cf : checker_flags} {gc_target : GuardChecker}
    compile_tFix Σ' Γ Γ' t u A t' u' A' :
  let f := translate_fixpoints compile_tFix Σ' in
  translate_context f Γ = Some Γ' ->
  f t = Some t' -> f u = Some u' -> f A = Some A' ->
  @translated_conversion cf gc_target compile_tFix Σ' Γ t u A ->
  @convSpec0 cf gc_target (@typing cf gc_target) Σ' Γ' t' u' A'.
Proof.
  cbv zeta. intros hΓ et eu eA ih.
  destruct (ih _ hΓ) as [x [y [U [ex [ey [eU h]]]]]].
  rewrite et in ex. rewrite eu in ey. rewrite eA in eU.
  injection ex as <-. injection ey as <-. injection eU as <-. exact h.
Defined.

Section FixpointCongruence.
Context {cf : checker_flags} {gc_source gc_target : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext)
  (env : translated_declarations (translate_fixpoints compile_tFix) Σ Σ')
  (spec : FixpointCompilationSpecification cf gc_source gc_target compile_tFix Σ Σ').
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target compile_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target compile_tFix Σ').
Local Abbreviation Cv := (@convSpec0 cf gc_target (@typing cf gc_target) Σ').
Context (lift_ok : compile_tFix_lift compile_tFix Σ').

Local Lemma translate_conv_defs_in Γ Γ' Δ Δ' defs defs2 defs' defs2' :
  translate_context f Γ = Some Γ' ->
  translate_context f (Γ ,,, Δ) = Some (Γ' ,,, Δ') ->
  #|Δ| = #|Δ'| ->
  translate_mfixpoint f defs = Some defs' ->
  translate_mfixpoint f defs2 = Some defs2' ->
  All2 (fun d e =>
      Pc Γ d.(dtype) e.(dtype) (tSort d.(dsort)) ×
      Pc (Γ ,,, Δ) d.(dbody) e.(dbody) (lift0 #|Δ| d.(dtype)) ×
      Box (d.(rarg) = e.(rarg)) × Box (eq_binder_annot d.(dname) e.(dname)) ×
      Box (eq_sort Σ d.(dsort) e.(dsort))) defs defs2 ->
  All2 (fun d e =>
      Cv Γ' d.(dtype) e.(dtype) (tSort d.(dsort)) ×
      Cv (Γ' ,,, Δ') d.(dbody) e.(dbody) (lift0 #|Δ'| d.(dtype)) ×
      Box (d.(rarg) = e.(rarg)) × Box (eq_binder_annot d.(dname) e.(dname)) ×
      Box (eq_sort Σ' d.(dsort) e.(dsort))) defs' defs2'.
Proof.
  intros hΓ hΔ hlen hdefs hdefs2 h.
  apply translate_list_as_All2 in hdefs, hdefs2.
  induction h in defs', defs2', hdefs, hdefs2 |- *.
  - inversion hdefs; inversion hdefs2; constructor.
  - inversion hdefs as [|? d' ? tail' ed etail]; subst.
    inversion hdefs2 as [|? e' ? tail2' ee etail2]; subst.
    destruct r as [hTy [hBody [[hr] [[hna] [hSort]]]]].
    destruct (translate_def_inv _ _ _ ed) as [eT1 [eb1 [en1 [es1 er1]]]].
    destruct (translate_def_inv _ _ _ ee) as [eT2 [eb2 [en2 [es2 er2]]]].
    constructor; [|now apply IHh].
    split.
    + rewrite <- es1. exact (translated_conversion_at _ _ _ _ _ _ (tSort (dsort x)) _ _ _ hΓ eT1 eT2 eq_refl hTy).
    + split.
      * pose proof (translate_fixpoints_lift _ _ lift_ok _ #|Δ| 0 _ eT1) as elt.
        rewrite <- hlen.
        exact (translated_conversion_at _ _ _ _ _ _ _ _ _ _ hΔ eb1 eb2 elt hBody).
      * split.
        -- exact (box (eq_trans (eq_sym er1) (eq_trans hr er2))).
        -- split.
           ++ refine (box (eq_rect _ (fun b : aname => eq_binder_annot (dname d') b) _ _ en2)).
              exact (eq_rect _ (fun a : aname => eq_binder_annot a (dname y)) hna _ en1).
           ++ constructor. change (eq_sort Σ' (dsort d') (dsort e')).
              rewrite (compile_global_ext_constraints _ _ _ env).
              refine (eq_rect _ (fun b => eq_sort Σ (dsort d') b) _ _ es2).
              exact (eq_rect _ (fun a => eq_sort Σ a (dsort y)) hSort _ es1).
Qed.

Lemma translate_conv_mfixpoint Γ Γ' defs defs2 defs' defs2' :
  translate_context f Γ = Some Γ' ->
  translate_mfixpoint f defs = Some defs' ->
  translate_mfixpoint f defs2 = Some defs2' ->
  conv_mfixpoint Pc (eq_sort Σ) Γ defs defs2 ->
  conv_mfixpoint Cv (eq_sort Σ') Γ' defs' defs2'.
Proof.
  intros hΓ hd hd2 h.
  eapply translate_conv_defs_in; [exact hΓ| | |exact hd|exact hd2|exact h].
  - apply translate_context_app; [exact hΓ|]. exact (translate_fix_context _ _ _ _ lift_ok hd).
  - rewrite !fix_context_length. exact (translate_list_length _ _ _ hd).
Qed.

Lemma translate_conv_mfixpoint_up Γ Γ' defs defs2 defs' defs2' :
  translate_context f Γ = Some Γ' ->
  translate_mfixpoint f defs = Some defs' ->
  translate_mfixpoint f defs2 = Some defs2' ->
  conv_mfixpoint_up Pc (leq_sort (global_ext_constraints Σ)) Γ defs defs2 ->
  conv_mfixpoint_up Cv (leq_sort (global_ext_constraints Σ')) Γ' defs' defs2'.
Proof.
  intros hΓ hdefs hdefs2 h.
  apply translate_list_as_All2 in hdefs, hdefs2. unfold conv_mfixpoint_up in *.
  induction h in defs', defs2', hdefs, hdefs2 |- *.
  - inversion hdefs; inversion hdefs2; constructor.
  - inversion hdefs as [|? d' ? tail' ed etail]; subst.
    inversion hdefs2 as [|? e' ? tail2' ee etail2]; subst.
    destruct r as [hTy [[hb] [[hr] [[hna] [hSort]]]]].
    destruct (translate_def_inv _ _ _ ed) as [eT1 [eb1 [en1 [es1 er1]]]].
    destruct (translate_def_inv _ _ _ ee) as [eT2 [eb2 [en2 [es2 er2]]]].
    constructor; [|now apply IHh].
    split.
    + rewrite <- es1, <- es2.
      eapply (translated_conversion_at _ _ _ _ _ _ (tSort (dsort y)));
        [exact hΓ|exact eT2| |reflexivity|exact hTy].
      cbn [translate_fixpoints]. now rewrite eT1.
    + split.
      * constructor. rewrite hb in eb1. rewrite eb1 in eb2. now injection eb2.
      * split.
        -- exact (box (eq_trans (eq_sym er1) (eq_trans hr er2))).
        -- split.
           ++ constructor. try rewrite <- en1; try rewrite <- en2; exact hna.
           ++ constructor.
              rewrite (compile_global_ext_constraints _ _ _ env).
              refine (eq_rect _ (fun b => leq_sort (global_ext_constraints Σ) (dsort d') b) _ _ es2).
              exact (eq_rect _ (fun a => leq_sort (global_ext_constraints Σ) a (dsort y)) hSort _ es1).
Qed.

Context {pc : PositivityCriterion} {stable : @PositivityStable pc}
  {gcc_target : @GuardCheckerCorrect cf gc_target}
  (wfΣ' : @wf pc cf gc_target Σ'.1).
Context {gcc_source : @GuardCheckerCorrect cf gc_source}
  (wfΣ : @wf pc cf gc_source Σ.1).

(** Lift the original types to the declared sorts of the comparison block.
    The bodies coincide, so the remaining comparison is ordinary congruence. *)
Local Lemma split_raising Γ defs other :
  conv_mfixpoint_up Cv (leq_sort (global_ext_constraints Σ')) Γ defs other ->
  All_def_body_c (@typing cf gc_target Σ') (fix_context other) Γ other ->
  ∑ raised, mfix_raises Σ' defs raised ×
    conv_mfixpoint Cv (eq_sort Σ') Γ other raised.
Proof.
  intros comparison bodies.
  pose proof (All_def_body_of_c bodies) as typed. clear bodies.
  unfold conv_mfixpoint. revert typed. generalize (fix_context other).
  induction comparison as [|d e ds es [types [[body] [[arg] [[name] [le]]]]] rest ih];
    intros ctx typed.
  - exists []. split; constructor.
  - inversion typed as [|? ? hbody tail]; subst.
    destruct (ih ctx tail) as [raised [lifts congr]].
    exists (up_def e.(dsort) d :: raised). split.
    + constructor; [|exact lifts]. exists e.(dsort). split; [reflexivity|].
      split; [|exact le]. exact (typing_wf_sort wfΣ' (conv_typing wfΣ' _ _ _ _ types).1).
    + constructor; [|exact congr]. split; [exact types|].
      cbn [up_def dbody dname rarg dsort]. rewrite body, arg, name.
      split; [exact (conv_Refl _ _ _ _ _ hbody.1)|].
      split; [constructor; reflexivity|]. split; constructor; [reflexivity|apply eq_sort_refl].
Qed.

(** The same explicit lifts can be made before translating the block. *)
Local Lemma pullback_raising defs translated raised :
  translate_mfixpoint f defs = Some translated ->
  mfix_raises Σ' translated raised ->
  ∑ source, mfix_raises Σ defs source × translate_mfixpoint f source = Some raised.
Proof.
  intros translated_at lifts. apply translate_list_as_All2 in translated_at.
  induction translated_at as [|d e ds es translated_d rest ih] in raised, lifts |- *.
  - inversion lifts; subst. exists []. split; constructor.
  - inversion lifts as [|? lifted ? tail hhead htail]; subst.
    destruct hhead as [s [-> [valid le]]].
    destruct (ih tail htail) as [source [raised_source tr]].
    destruct (translate_def_inv _ _ _ translated_d) as [ty [body [name [sort arg]]]].
    exists (up_def s d :: source). split.
    + constructor; [|exact raised_source]. exists s. split; [reflexivity|]. split.
      * unfold wf_sort, wf_universe in *. now rewrite (compile_global_ext_levels _ _ _ env) in valid.
      * rewrite sort. now rewrite (compile_global_ext_constraints _ _ _ env) in le.
    + apply translate_list_as_All2. constructor; [|now apply translate_list_as_All2].
      unfold translate_def. cbn [up_def dtype dbody dsort rarg dname translate_fixpoints].
      now rewrite ty, body, name, sort, arg.
Qed.

Lemma translate_conv_fix_up Γ defs raised_defs i T :
  use_cumulativity = true ->
  @typing_compilation_motive cf gc_source gc_target compile_tFix Σ Σ' Γ (tFix defs i) T ->
  @typing_compilation_motive cf gc_source gc_target compile_tFix Σ Σ' Γ (tFix raised_defs i) T ->
  conv_mfixpoint_up Pc (leq_sort (global_ext_constraints Σ)) Γ defs raised_defs ->
  Pc Γ (tFix raised_defs i) (tFix defs i) T.
Proof.
  intros cumulative [iht hhead] [iht_raised hhead_raised] hm Γ' hΓ.
  destruct (hhead defs i eq_refl _ hΓ) as (translated_defs & hdefs & hs & [d hi] & local & types & bodies & _).
  destruct (hhead_raised raised_defs i eq_refl _ hΓ) as (translated_raised_defs & hraised & hs2 & [d2 hi2] & _ & types2 & bodies2 & compiled_raised).
  destruct (iht _ hΓ) as [compiled_term [T' [et [eT ht]]]].
  destruct (iht_raised _ hΓ) as [compiled_raised_term [U [eraise [eU htr]]]].
  rewrite eT in eU. injection eU as <-.
  exists compiled_raised_term, compiled_term, T'. split; [exact eraise|].
  split; [exact et|]. split; [exact eT|].
  rewrite (translate_fixpoints_tFix _ _ _ _ _ hdefs) in et.
  rewrite (translate_fixpoints_tFix _ _ _ _ _ hraised) in eraise.
  destruct (split_raising _ _ _ (translate_conv_mfixpoint_up _ _ _ _ _ _ hΓ hdefs hraised hm)
    bodies2) as [middle [lifts congr]].
  destruct (pullback_raising _ _ _ hdefs lifts) as [source [raises tr]].
  destruct hs as [ctx guarded src_types src_bodies shape].
  destruct (raised_block Σ wfΣ cumulative Γ defs source ctx (All_def_type_of_c src_types)
    (All_def_body_of_c src_bodies) raises) as [_ [_ [src_types' src_bodies']]].
  pose proof (raises_raised_mfix _ raises) as explicit_lifts.
  assert (hs : @typed_fixpoint_block cf gc_source Σ Γ source).
  { constructor.
    - exact ctx.
    - exact (guard_raise Fix Σ Γ _ _ explicit_lifts guarded).
    - exact (All_def_type_c_of src_types').
    - exact (All_def_body_c_of src_bodies').
    - exact (wf_fixpoint_raised Σ defs source shape explicit_lifts). }
  destruct (raised_block Σ' wfΣ' cumulative Γ' translated_defs middle local (All_def_type_of_c types)
    (All_def_body_of_c bodies) lifts) as [_ [_ [mt mb]]].
  pose proof (All_def_type_c_of mt) as mt'.
  pose proof (All_def_body_c_of mb) as mb'.
  pose proof (compilation_fixpoint_typing _ _ _ spec Γ Γ' source middle hΓ tr hs local mt' mb') as members.
  destruct (All2_nth_error_Some _ _ congr hi2) as [member [index [types_eq _]]].
  destruct (Alli_nth_error _ _ _ _ _ _ members index) as [term [encoded typed]].
  assert (hmiddle : @typing cf gc_target Σ' Γ' term d2.(dtype)).
  { eapply type_Conv; [exact typed|exact (conv_typing wfΣ' _ _ _ _ types_eq).1|now apply conv_Sym]. }
  destruct (Alli_nth_error _ _ _ _ _ _ compiled_raised hi2) as [out [hout tout]].
  change (compile_tFix Σ' translated_raised_defs i = Some out) in hout.
  rewrite eraise in hout. injection hout as <-.
  pose proof (compilation_fixpoint_congruence _ _ _ spec Γ Γ' raised_defs source
    translated_raised_defs middle i d2 compiled_raised_term term hΓ hraised tr hs2 hs
    types2 bodies2 mt' mb' congr hi2 eraise encoded tout hmiddle) as compared.
  pose proof (conversion_retype wfΣ' compared htr) as at_type.
  eapply conv_Trans; [exact (typing_closed_context htr)|exact at_type|].
  exact (compilation_fixpoint_raising _ _ _ spec Γ Γ' defs source translated_defs middle
    i T' compiled_term term cumulative hΓ hdefs tr lifts et encoded ht (conv_typing wfΣ' _ _ _ _ at_type).2).
Qed.

Lemma translate_conv_Fix Γ defs defs2 i d :
  nth_error defs i = Some d ->
  @typed_fixpoint_block cf gc_source Σ Γ defs -> @typed_fixpoint_block cf gc_source Σ Γ defs2 ->
  @compiled_fixpoint_head cf gc_source gc_target compile_tFix Σ Σ' Γ (tFix defs i) ->
  @compiled_fixpoint_head cf gc_source gc_target compile_tFix Σ Σ' Γ (tFix defs2 i) ->
  conv_mfixpoint Pc (eq_sort Σ) Γ defs defs2 ->
  Pc Γ (tFix defs i) (tFix defs2 i) d.(dtype).
Proof.
  intros hi hs hs2 hh hh2 hcv Γ' hΓ.
  destruct (hh defs i eq_refl _ hΓ) as (defs' & hdefs & _ & _ & _ & types1 & bodies1 & hc).
  destruct (hh2 defs2 i eq_refl _ hΓ) as (defs2' & hdefs2 & _ & _ & _ & types2 & bodies2 & hc2).
  destruct (translate_mfixpoint_nth _ _ _ _ _ hdefs hi) as [d' [hi' ed]].
  pose proof (translate_conv_mfixpoint _ _ _ _ _ _ hΓ hdefs hdefs2 hcv) as hcv'.
  assert (hsel : ∑ d2', nth_error defs2' i = Some d2').
  { unfold conv_mfixpoint in hcv'.
    destruct (All2_nth_error_Some _ _ hcv' hi') as [d2' [hlookup _]].
    exists d2'. exact hlookup. }
  destruct hsel as [d2' hi2'].
  destruct (Alli_nth_error _ _ _ _ _ _ hc hi') as [compiled_term [et hty]].
  destruct (Alli_nth_error _ _ _ _ _ _ hc2 hi2') as [other_compiled_term [et2 hty2]].
  exists compiled_term, other_compiled_term, d'.(dtype).
  split; [now rewrite (translate_fixpoints_tFix _ _ _ _ _ hdefs)|].
  split; [now rewrite (translate_fixpoints_tFix _ _ _ _ _ hdefs2)|].
  split; [exact (translate_def_inv _ _ _ ed).1|].
  destruct (All2_nth_error_Some _ _ hcv' hi') as [other [at_other [eqty _]]].
  rewrite hi2' in at_other. injection at_other as <-.
  refine (compilation_fixpoint_congruence _ _ _ spec Γ Γ' defs defs2 defs' defs2'
    i d' compiled_term other_compiled_term hΓ hdefs hdefs2 hs hs2
    types1 bodies1 types2 bodies2 hcv' hi' et et2 hty _).
  eapply type_Conv; [exact hty2|exact (conv_typing wfΣ' _ _ _ _ eqty).1|now apply conv_Sym].
Qed.
End FixpointCongruence.

Section UniverseConversion.
Context {cf : checker_flags} {gc_target : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target compile_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target compile_tFix Σ').
Local Abbreviation Ty := (@typing cf gc_target Σ').

Local Lemma translate_sorted_term Γ Γ' A s :
  translate_context f Γ = Some Γ' -> Pt Γ A (tSort s) ->
  ∑ A', (f A = Some A') × Ty Γ' A' (tSort s).
Proof.
  intros hΓ ih.
  destruct (ih _ hΓ) as [A' [U [eA [eU hA]]]].
  change (Some (tSort s) = Some U) in eU. injection eU as <-.
  exists A'. exact (eA, hA).
Defined.

Lemma translate_conv_Raise Γ t u A s s' :
  use_cumulativity = true ->
  Pc Γ t u A -> Pt Γ A (tSort s) ->
  wf_sort Σ' s' -> leq_sort (global_ext_constraints Σ') s s' ->
  Pc Γ t u (tUp s s' A).
Proof.
  intros cumulative ih ihA hs hle Γ' hΓ.
  destruct (translate_sorted_term _ _ _ _ hΓ ihA) as [A' [eA hA]].
  destruct (ih _ hΓ) as [t' [u' [A0 [et [eu [eA0 h]]]]]].
  rewrite eA in eA0. injection eA0 as <-.
  exists t', u', (tUp s s' A'). split; [exact et|]. split; [exact eu|].
  split; [cbn [translate_fixpoints]; now rewrite eA|].
  now apply conv_Raise.
Qed.

Lemma translate_conv_Lower Γ t u A s s' :
  use_cumulativity = true ->
  Pc Γ t u (tUp s s' A) -> Pt Γ A (tSort s) ->
  wf_sort Σ' s' -> leq_sort (global_ext_constraints Σ') s s' ->
  Pc Γ t u A.
Proof.
  intros cumulative ih ihA hs hle Γ' hΓ.
  destruct (translate_sorted_term _ _ _ _ hΓ ihA) as [A' [eA hA]].
  destruct (ih _ hΓ) as [t' [u' [A0 [et [eu [eA0 h]]]]]].
  cbn [translate_fixpoints] in eA0. rewrite eA in eA0. injection eA0 as <-.
  exists t', u', A'. split; [exact et|]. split; [exact eu|]. split; [exact eA|].
  eapply conv_Lower; eassumption.
Qed.

Lemma translate_conv_Up Γ A B s s' t t' :
  use_cumulativity = true ->
  wf_sort Σ' s -> wf_sort Σ' s' -> wf_sort Σ' t -> wf_sort Σ' t' ->
  eq_sort Σ' s t -> eq_sort Σ' s' t' ->
  leq_sort (global_ext_constraints Σ') s s' ->
  leq_sort (global_ext_constraints Σ') t t' ->
  Pc Γ A B (tSort s) ->
  Pc Γ (tUp s s' A) (tUp t t' B) (tSort s').
Proof.
  intros cumulative hs hs' ht ht' e e' le le' ih Γ' hΓ.
  destruct (translate_sort_conversion _ _ _ _ _ _ _ hΓ ih) as [A' [B' [eA [eB h]]]].
  exists (tUp s s' A'), (tUp t t' B'), (tSort s').
  split; [cbn [translate_fixpoints]; now rewrite eA|].
  split; [cbn [translate_fixpoints]; now rewrite eB|]. split; [reflexivity|].
  now apply conv_Up.
Qed.

Lemma translate_conv_up_refl Γ A s s' :
  use_cumulativity = true ->
  Pt Γ A (tSort s) -> wf_sort Σ' s' -> eq_sort Σ' s s' ->
  Pc Γ (tUp s s' A) A (tSort s').
Proof.
  intros cumulative ih hs e Γ' hΓ.
  destruct (translate_sorted_term _ _ _ _ hΓ ih) as [A' [eA hA]].
  exists (tUp s s' A'), A', (tSort s').
  split; [cbn [translate_fixpoints]; now rewrite eA|].
  split; [exact eA|]. split; [reflexivity|]. now apply conv_up_refl.
Qed.

Lemma translate_conv_up_up Γ A s s' s'' :
  use_cumulativity = true ->
  Pt Γ A (tSort s) -> wf_sort Σ' s' -> wf_sort Σ' s'' ->
  leq_sort (global_ext_constraints Σ') s s' ->
  leq_sort (global_ext_constraints Σ') s' s'' ->
  Pc Γ (tUp s' s'' (tUp s s' A)) (tUp s s'' A) (tSort s'').
Proof.
  intros cumulative ih hs' hs'' hle hle' Γ' hΓ.
  destruct (translate_sorted_term _ _ _ _ hΓ ih) as [A' [eA hA]].
  exists (tUp s' s'' (tUp s s' A')), (tUp s s'' A'), (tSort s'').
  split; [cbn [translate_fixpoints]; now rewrite eA|].
  split; [cbn [translate_fixpoints]; now rewrite eA|]. split; [reflexivity|].
  now apply conv_up_up.
Qed.

Lemma translate_conv_up_Prod Γ na A B sA sB s' :
  use_cumulativity = true ->
  lift_typing1 Pt Γ (j_vass_s na A sA) ->
  Pt (Γ ,, vass na sA A) B (tSort sB) ->
  wf_sort Σ' s' -> leq_sort (global_ext_constraints Σ') (Sort.sort_of_product sA sB) s' ->
  Pc Γ (tUp (Sort.sort_of_product sA sB) s' (tProd na sA sB A B))
    (tProd na sA s' A (tUp sB s' B)) (tSort s').
Proof.
  intros cumulative ihA ihB hs' le Γ' hΓ.
  destruct (translate_assumption _ _ _ _ _ _ _ hΓ ihA) as [A' [eA hA]].
  pose proof (translate_vass _ _ Γ Γ' na sA A A' hΓ eA) as hΓA.
  destruct (translate_sorted_term _ _ _ _ hΓA ihB) as [B' [eB hB]].
  exists (tUp (Sort.sort_of_product sA sB) s' (tProd na sA sB A' B')),
    (tProd na sA s' A' (tUp sB s' B')), (tSort s').
  split; [cbn [translate_fixpoints]; now rewrite eA, eB|].
  split; [cbn [translate_fixpoints]; now rewrite eA, eB|]. split; [reflexivity|].
  now apply conv_up_Prod.
Qed.

Lemma translate_conv_up_dom Γ na A B s1 s1' s2 :
  use_cumulativity = true ->
  lift_typing1 Pt Γ (j_vass_s na A s1) ->
  Pt (Γ ,, vass na s1 A) B (tSort s2) ->
  Pt (Γ ,, vass na s1' (tUp s1 s1' A)) B (tSort s2) ->
  wf_sort Σ' s1' -> wf_sort Σ' (Sort.sort_of_product s1' s2) ->
  leq_sort (global_ext_constraints Σ') s1 s1' ->
  Pc Γ (tProd na s1' s2 (tUp s1 s1' A) B)
    (tUp (Sort.sort_of_product s1 s2) (Sort.sort_of_product s1' s2) (tProd na s1 s2 A B))
    (tSort (Sort.sort_of_product s1' s2)).
Proof.
  intros cumulative ihA ihB ihB2 hw1 hw2 le Γ' hΓ.
  destruct (translate_assumption _ _ _ _ _ _ _ hΓ ihA) as [A' [eA hA]].
  pose proof (translate_vass _ _ Γ Γ' na s1 A A' hΓ eA) as hΓA.
  destruct (translate_sorted_term _ _ _ _ hΓA ihB) as [B' [eB hB]].
  assert (eUp : f (tUp s1 s1' A) = Some (tUp s1 s1' A')).
  { cbn [translate_fixpoints]. now rewrite eA. }
  pose proof (translate_vass _ _ Γ Γ' na s1' _ _ hΓ eUp) as hΓUp.
  pose proof (translated_typing_at _ _ _ _ B (tSort s2) _ _ hΓUp eB eq_refl ihB2) as hB2.
  exists (tProd na s1' s2 (tUp s1 s1' A') B'),
    (tUp (Sort.sort_of_product s1 s2) (Sort.sort_of_product s1' s2) (tProd na s1 s2 A' B')),
    (tSort (Sort.sort_of_product s1' s2)).
  split; [cbn [translate_fixpoints]; now rewrite eA, eB|].
  split; [cbn [translate_fixpoints]; now rewrite eA, eB|]. split; [reflexivity|].
  now apply conv_up_dom.
Qed.

End UniverseConversion.

(** * Primitive values and literals *)

Section Literals.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext)
  (env : translated_declarations (translate_fixpoints compile_tFix) Σ Σ').
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target compile_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target compile_tFix Σ').
Local Abbreviation Ty := (@typing cf gc_target Σ').
Local Abbreviation Cv := (fun Γ t u T => @convSpec0 cf gc_target (@typing cf gc_target) Σ' Γ t u T).

Lemma translate_conv_nat_view Γ ind value T :
  Pt Γ (tNat ind value) T -> Pt Γ (nat_literal_view ind value) T ->
  Pc Γ (tNat ind value) (nat_literal_view ind value) T.
Proof.
  intros hn hv Γ' hΓ.
  destruct (hn _ hΓ) as [n' [T' [en [eT tn]]]].
  injection en as <-.
  destruct (hv _ hΓ) as [v' [U' [ev [eU tv]]]].
  rewrite eT in eU. injection eU as <-.
  assert (he : f (nat_literal_view ind value) = Some (nat_literal_view ind value)).
  { unfold nat_literal_view. destruct (NatLit.pred_view value); reflexivity. }
  rewrite he in ev. injection ev as <-.
  exists (tNat ind value), (nat_literal_view ind value), T'.
  repeat split; try reflexivity; try assumption. now apply conv_nat_view.
Qed.

Lemma translate_conv_str_view Γ names payload expansion T :
  Pt Γ (tStr names payload expansion) T -> Pt Γ expansion T ->
  Pc Γ (tStr names payload expansion) expansion T.
Proof.
  intros hs he Γ' hΓ.
  destruct (he _ hΓ) as [e' [T' [ee [eT te]]]].
  destruct (hs _ hΓ) as [s' [U' [es [eU ts]]]].
  rewrite eT in eU. injection eU as <-.
  cbn [translate_fixpoints] in es. rewrite ee in es. injection es as <-.
  exists (tStr names payload e'), e', T'.
  repeat split; try assumption.
  - cbn [translate_fixpoints]. now rewrite ee.
  - now apply conv_str_view.
Qed.

Local Lemma compile_array_values Γ Γ' A A' values :
  translate_context f Γ = Some Γ' -> f A = Some A' ->
  All (fun v => Pt Γ v A) values ->
  ∑ values', (translate_list f values = Some values') × All (fun v => Ty Γ' v A') values'.
Proof.
  intros hΓ hA h. induction h as [|v vs hv hvs ih].
  - exists []. split; constructor.
  - destruct ih as [vs' [evs tvs]].
    destruct (hv _ hΓ) as [v' [T' [ev [eT tv]]]].
    rewrite hA in eT. injection eT as <-.
    exists (v' :: vs'). split.
    + unfold translate_list in *; cbn [map map_option_out]; now rewrite ev, evs.
    + now constructor.
Qed.

Lemma translate_primitive_hyps Γ Γ' p :
  translate_context f Γ = Some Γ' ->
  primitive_typing_hyps (fun _ => Pt) Σ Γ p ->
  ∑ p', (RecursionSyntax.prim_mapo f p = Some p') ×
    primitive_typing_hyps (@typing cf gc_target) Σ' Γ' p'.
Proof.
  intros hΓ h. destruct h as [| | |a hw ha hd hv]; try (eexists; split; [reflexivity|constructor]).
  destruct (ha _ hΓ) as [A' [T' [eA [eT tA]]]].
  injection eT as <-.
  destruct (hd _ hΓ) as [d' [U' [ed [eU td]]]].
  rewrite eA in eU. injection eU as <-.
  destruct (compile_array_values _ _ _ _ _ hΓ eA hv) as [vs' [ev tv]].
  eexists (primArray; primArrayModel {| array_universe := array_universe a;
     array_type := A'; array_default := d'; array_value := vs' |}).
  split.
  - cbn [RecursionSyntax.prim_mapo RecursionSyntax.obind]. unfold translate_list in ev.
    now rewrite eA, ed, ev.
  - constructor; cbn; try assumption.
    unfold wf_universe in *. rewrite (compile_global_ext_levels _ _ _ env). exact hw.
Qed.

Lemma translate_prim_type p p' key :
  RecursionSyntax.prim_mapo f p = Some p' ->
  (prim_val_tag p = prim_val_tag p') × (f (prim_type p key) = Some (prim_type p' key)).
Proof.
  intros h. destruct p as [tag []]; cbn [RecursionSyntax.prim_mapo RecursionSyntax.obind] in h.
  1-3: injection h as <-; split; reflexivity.
  match type of h with context [f (array_type ?a)] => rename a into a0 end.
  destruct (f (array_type a0)) eqn:eA, (f (array_default a0)),
    (map_option_out (map f (array_value a0))); try discriminate.
  injection h as <-. split; [reflexivity|].
  repeat rewrite prim_type_equation_4. cbn [translate_fixpoints]. now rewrite eA.
Qed.


Lemma translate_primitive_constant tag key :
  primitive_constant Σ tag = Some key -> primitive_constant Σ' tag = Some key.
Proof.
  unfold primitive_constant. destruct tag; intros h. all: etransitivity; [|exact h]; f_equal; apply (compilation_retroknowledge _ _ _ env).
Qed.

Context (wfΣ : @wf pc cf gc_source Σ.1).

Lemma translate_primitive_declared tag key cd :
  declared_constant Σ key cd -> primitive_invariants tag cd ->
  ∑ cd', declared_constant Σ' key cd' × primitive_invariants tag cd'.
Proof.
  intros hdecl hinv.
  destruct (compile_declared_constant _ _ _ wfΣ env _ _ hdecl)
    as [cd' [hdecl' [ety [eb eu]]]].
  exists cd'. split; [exact hdecl'|].
  destruct tag; destruct hinv as [hty hb hu];
    rewrite hty in ety; injection ety as ety;
    rewrite hb in eb; injection eb as eb.
  all: constructor; [symmetry; exact ety|symmetry; exact eb|now rewrite <- eu].
Qed.

Lemma translate_type_Prim Γ p key cd :
  All_local_env (lift_typing1 Pt) Γ ->
  primitive_constant Σ (prim_val_tag p) = Some key ->
  declared_constant Σ key cd -> primitive_invariants (prim_val_tag p) cd ->
  primitive_typing_hyps (fun _ => Pt) Σ Γ p ->
  Pt Γ (tPrim p) (prim_type p key).
Proof.
  intros hw hk hc hi hp Γ' hΓ.
  destruct (translate_primitive_hyps _ _ _ hΓ hp) as [p' [ep tp]].
  destruct (translate_prim_type _ _ key ep) as [etag et].
  destruct (translate_primitive_declared _ _ _ hc hi) as [cd' [hc' hi']].
  exists (tPrim p'), (prim_type p' key). split.
  - cbn [translate_fixpoints]. now rewrite ep.
  - split; [exact et|].
    eapply type_Prim.
    + apply wf_local_c_of_wf_local. exact (translate_local_env_at _ _ _ _ hw hΓ).
    + rewrite <- etag. now apply translate_primitive_constant.
    + exact hc'.
    + now rewrite <- etag.
    + exact tp.
Qed.

Lemma translate_array_conversion Γ Γ' A A' values values' tvs tvs' :
  translate_context f Γ = Some Γ' ->
  f A = Some A' ->
  translate_list f values = Some tvs ->
  translate_list f values' = Some tvs' ->
  All2 (fun x y => Pc Γ x y A) values values' ->
  All2 (fun x y => Cv Γ' x y A') tvs tvs'.
Proof.
  intros hΓ hA hvs hvs' hconv.
  apply translate_list_as_All2 in hvs, hvs'.
  induction hconv in tvs, tvs', hvs, hvs' |- *.
  - inversion hvs; inversion hvs'; constructor.
  - inversion hvs as [|? tx ? xs ex0 exs]; subst.
    inversion hvs' as [|? ty ? ys ey0 eys]; subst. constructor.
    + destruct (r _ hΓ) as [x' [y' [A'' [ex [ey [et h]]]]]].
      rewrite hA in et. injection et as <-.
      rewrite ex0 in ex. rewrite ey0 in ey.
      injection ex as <-. injection ey as <-. exact h.
    + eapply IHhconv; eassumption.
Qed.

Lemma translate_conv_prims Γ Γ' p q p' q' :
  translate_context f Γ = Some Γ' ->
  RecursionSyntax.prim_mapo f p = Some p' ->
  RecursionSyntax.prim_mapo f q = Some q' ->
  conv_prims Pc (eq_universe Σ) Γ p q ->
  conv_prims Cv (eq_universe Σ') Γ' p' q'.
Proof.
  intros hΓ ep eq h. destruct h as [| | |a b heu ha hd hv].
  1-3: injection ep as <-; injection eq as <-; constructor.
  cbn [RecursionSyntax.prim_mapo RecursionSyntax.obind] in ep, eq.
  destruct (ha _ hΓ) as [A' [B' [U' [eA [eB [eU tA]]]]]].
  injection eU as <-.
  destruct (hd _ hΓ) as [d' [e' [T' [ed [ee [eT td]]]]]].
  rewrite eA in eT. injection eT as <-.
  rewrite eA, ed in ep. rewrite eB, ee in eq.
  destruct (translate_list f (array_value a)) as [vs'|] eqn:ev,
    (translate_list f (array_value b)) as [ws'|] eqn:ew;
    unfold translate_list in ev, ew; rewrite ev in ep; rewrite ew in eq;
    try discriminate.
  injection ep as <-. injection eq as <-.
  constructor; cbn; try assumption.
  - unfold eq_universe in *. rewrite (compile_global_ext_constraints _ _ _ env). exact heu.
  - eapply translate_array_conversion; eassumption.
Qed.

Lemma translate_conv_Prim Γ p q key cd :
  All_local_env (lift_typing1 Pt) Γ ->
  primitive_constant Σ (prim_val_tag p) = Some key ->
  declared_constant Σ key cd -> primitive_invariants (prim_val_tag p) cd ->
  primitive_typing_hyps (fun _ => Pt) Σ Γ p ->
  primitive_typing_hyps (fun _ => Pt) Σ Γ q ->
  conv_prims Pc (eq_universe Σ) Γ p q ->
  Pc Γ (tPrim p) (tPrim q) (prim_type p key).
Proof.
  intros hw hk hc hi hp hq hconv Γ' hΓ.
  destruct (translate_primitive_hyps _ _ _ hΓ hp) as [p' [ep tp]].
  destruct (translate_primitive_hyps _ _ _ hΓ hq) as [q' [eq tq]].
  destruct (translate_prim_type _ _ key ep) as [etag et].
  destruct (translate_primitive_declared _ _ _ hc hi) as [cd' [hc' hi']].
  exists (tPrim p'), (tPrim q'), (prim_type p' key).
  split; [cbn [translate_fixpoints]; now rewrite ep|].
  split; [cbn [translate_fixpoints]; now rewrite eq|].
  split; [exact et|].
  eapply conv_Prim.
  - exact (translate_local_env_at _ _ _ _ hw hΓ).
  - rewrite <- etag. now apply translate_primitive_constant.
  - exact hc'.
  - now rewrite <- etag.
  - exact tp.
  - exact tq.
  - eapply translate_conv_prims; eassumption.
Qed.


Lemma translate_literal_spine term head args :
  spine_of term head args ->
  forall term', f term = Some term' ->
    ∑ args', (translate_list f args = Some args') × spine_of term' head args'.
Proof.
  induction 1 as [s s' t h args hs ih|A s' t h args hs ih|na sA sB A B f0 a h args hs ih|c u|i u args|i k u args|i v]; intros term' e; cbn [translate_fixpoints] in e.
  - destruct (f t) eqn:et; try discriminate. injection e as <-.
    destruct (ih _ eq_refl) as [args' [eargs hsp]].
    exists args'. split; [exact eargs|now constructor].
  - destruct (f A), (f t) eqn:et; try discriminate. injection e as <-.
    destruct (ih _ eq_refl) as [args' [eargs hsp]].
    exists args'. split; [exact eargs|now constructor].
  - destruct (f A), (f B), (f f0), (f a) eqn:ea; try discriminate.
    injection e as <-.
    destruct (ih _ eq_refl) as [args' [eargs hsp]].
    eexists (_ ++ [_]). split.
    + eapply translate_list_app; [exact eargs|].
      unfold translate_list. cbn. now rewrite ea.
    + now constructor.
  - injection e as <-. exists []. split; constructor.
  - destruct (translate_list f args) eqn:ea; try discriminate. injection e as <-.
    eexists. split; [reflexivity|constructor].
  - destruct (translate_list f args) eqn:ea; try discriminate. injection e as <-.
    eexists. split; [reflexivity|constructor].
  - injection e as <-. exists []. split; constructor.
Qed.

Local Ltac translate_spine_arguments h :=
  apply translate_list_as_All2 in h;
  repeat match type of h with
  | All2 _ (_ :: _) _ =>
    let e := fresh "e_arg" in inversion h as [|? ? ? ? e ?]; clear h; subst;
    match goal with H : All2 _ _ _ |- _ => rename H into h end
  end;
  inversion h; clear h; subst.

Lemma translate_string_list_shape names payload expansion :
  string_list_shape names payload expansion ->
  forall expansion', f expansion = Some expansion' ->
    string_list_shape names payload expansion'.
Proof.
  induction payload in expansion |- *; cbn [string_list_shape].
  - intros [ch [hlist hchar]] expansion' he.
    destruct (translate_literal_spine _ _ _ hlist _ he) as [args' [ea hs]].
    translate_spine_arguments ea.
    destruct (translate_literal_spine _ _ _ hchar _ e_arg) as [char_args [ec hch]].
    translate_spine_arguments ec.
    eexists. exact (hs, hch).
  - intros [ch [x [v [rest [hlist [hchar [hof [hn hr]]]]]]]] expansion' he.
    destruct (translate_literal_spine _ _ _ hlist _ he) as [args' [ea hs]].
    translate_spine_arguments ea.
    destruct (translate_literal_spine _ _ _ hchar _ e_arg) as [char_args [ec hch]].
    translate_spine_arguments ec.
    destruct (translate_literal_spine _ _ _ hof _ e_arg0) as [of_args [eof hof']].
    translate_spine_arguments eof.
    destruct (translate_literal_spine _ _ _ hn _ e_arg2) as [nat_args [en hn']].
    translate_spine_arguments en.
    eexists _, _, _, _. repeat split; try eassumption.
    eapply IHpayload; eassumption.
Qed.

Lemma translate_string_shape names payload expansion expansion' :
  string_shape names payload expansion ->
  f expansion = Some expansion' ->
  string_shape names payload expansion'.
Proof.
  intros [l [hsp hl]] he.
  destruct (translate_literal_spine _ _ _ hsp _ he) as [args' [ea hs]].
  translate_spine_arguments ea.
  eexists. split; [exact hs|]. eapply translate_string_list_shape; eassumption.
Qed.


Lemma translate_literal_inductive_lookup key md :
  lookup_env Σ.1 key = Some (InductiveDecl md) ->
  ∑ md', (lookup_env Σ'.1 key = Some (InductiveDecl md')) ×
    (translate_mutual_inductive_body f md = Some md') ×
    (translate_list (translate_one_inductive_body f) md.(ind_bodies) = Some md'.(ind_bodies)).
Proof.
  intros found.
  destruct (compilation_lookup _ _ _ env _ _ found) as [target [found' et]].
  cbn [translate_global_decl] in et.
  destruct (translate_mutual_inductive_body f md) as [md'|] eqn:em; try discriminate.
  injection et as <-.
  exists md'. split; [exact found'|]. split; [reflexivity|].
  unfold translate_mutual_inductive_body in em.
  destruct (translate_context f (ind_params md)),
    (translate_list (translate_one_inductive_body f) (ind_bodies md));
    try discriminate. injection em as <-. reflexivity.
Qed.

Lemma translate_string_registered names :
  string_registered Σ names = true -> string_registered Σ' names = true.
Proof.
  unfold string_registered.
  intros h. apply Bool.andb_true_iff in h as [hu hn].
  apply Bool.andb_true_iff. split; [exact hu|].
  rewrite forallb_forall in *. intros ind hi. specialize (hn _ hi).
  unfold registered_inductive in *.
  destruct (lookup_env Σ (inductive_mind ind)) as [[cd|md]|] eqn:ef; try discriminate.
  destruct (nth_error (ind_bodies md) (inductive_ind ind)) as [id|] eqn:nth; try discriminate.
  destruct (translate_literal_inductive_lookup _ _ ef) as [md' [ef' [_ em]]].
  destruct (translate_list_nth_error _ _ _ _ _ em nth) as [id' [nth' _]].
  change (lookup_env Σ (inductive_mind ind) = Some (InductiveDecl md)) in ef.
  fold (fst_ctx Σ') in ef'. now rewrite ef', nth'.
Qed.

Lemma translate_type_Str Γ names payload expansion :
  Pt Γ expansion (string_type names) ->
  string_registered Σ names = true ->
  string_shape names payload expansion ->
  Pt Γ (tStr names payload expansion) (string_type names).
Proof.
  intros he hr hshape Γ' hΓ.
  destruct (he _ hΓ) as [e' [T' [ee [et te]]]].
  injection et as <-.
  exists (tStr names payload e'), (string_type names).
  split; [cbn [translate_fixpoints]; now rewrite ee|]. split; [reflexivity|].
  apply type_Str; [exact te| now apply translate_string_registered|].
  eapply translate_string_shape; eassumption.
Qed.

Lemma translate_literal_self_view key t :
  literal_self_view key t -> f t = Some t.
Proof.
  induction 1 as [|s s' t h ih]; cbn [translate_fixpoints]; auto.
  now rewrite ih.
Qed.

Lemma translate_literal_successor key cd cd' :
  translate_constructor_body f cd = Some cd' ->
  literal_constructor_view key cd ->
  literal_constructor_view key cd'.
Proof.
  intros ec [field args no_body indices self].
  destruct (compile_constructor_fields _ _ _ _ ec) as [ea [ei _]].
  rewrite args in ea. rewrite indices in ei. cbn in ei.
  assert (efield : translate_decl f field = Some field).
  { unfold translate_decl, translate_optional. rewrite no_body, (translate_literal_self_view _ _ self).
    destruct field as [? [?|] ? ?]; try discriminate; reflexivity. }
  change (translate_list (translate_decl f) [field] = Some (cstr_args cd')) in ea.
  unfold translate_list in ea. cbn [map map_option_out] in ea.
  rewrite efield in ea. cbn in ea.
  injection ea as ea. injection ei as ei.
  exact {| literal_field := field; literal_field_arguments := eq_sym ea;
           literal_field_body := no_body; literal_field_indices := eq_sym ei;
           literal_field_self := self |}.
Qed.

Lemma translate_literal_nullary cd cd' :
  translate_constructor_body f cd = Some cd' ->
  PCUICLiteralRegistration.nullary cd -> PCUICLiteralRegistration.nullary cd'.
Proof.
  intros ec [h1 h2].
  destruct (compile_constructor_fields _ _ _ _ ec) as [ea [ei _]].
  rewrite h1 in ea. rewrite h2 in ei. cbn in ea, ei. split; congruence.
Qed.

Lemma translate_literal_header md md' id id' :
  translate_mutual_inductive_body f md = Some md' ->
  translate_one_inductive_body f id = Some id' ->
  PCUICLiteralRegistration.header md id ->
  PCUICLiteralRegistration.header md' id'.
Proof.
  unfold PCUICLiteralRegistration.header.
  intros em ei (hfin & hnpars & hpars & hu & hv & hind & hs & hr & he & hp).
  unfold translate_mutual_inductive_body in em. rewrite hpars in em. cbn in em.
  destruct (translate_list (translate_one_inductive_body f) (ind_bodies md)); try discriminate.
  injection em as <-.
  unfold translate_one_inductive_body in ei. rewrite hind, hp in ei. cbn in ei.
  destruct (f (ind_type id)),
    (translate_list (translate_constructor_body f) (ind_ctors id)); try discriminate.
  injection ei as <-. repeat split; assumption.
Qed.

Lemma translate_type_Nat Γ key value md (view : literal_nat_rule_view key md) :
  All_local_env (lift_typing1 Pt) Γ ->
  lookup_env Σ.1 key = Some (InductiveDecl md) ->
  Pt Γ (tNat (mkInd key 0) value) (tInd (mkInd key 0) [] []).
Proof.
  intros hw ef Γ' hΓ.
  destruct (translate_literal_inductive_lookup _ _ ef) as [md' [ef' [em eb]]].
  destruct view as [id cd0 cd1 nid hh ec hzero hsucc].
  destruct (translate_list_nth_error _ _ _ _ _ eb nid) as [id' [nid' ei]].
  destruct (compile_inductive_component _ _ _ _ ei) as [_ [ecs _]].
  rewrite ec in ecs. apply translate_list_as_All2 in ecs.
  inversion ecs as [|? cd0' ? tail ec0 e1]; subst.
  inversion e1 as [|? cd1' ? tail' ec1 e2]; subst. inversion e2; subst.
  assert (view' : literal_nat_rule_view key md').
  { refine {| literal_rule_body := id'; literal_rule_zero := cd0'; literal_rule_next := cd1' |}.
    - exact nid'.
    - eapply translate_literal_header; eassumption.
    - congruence.
    - eapply translate_literal_nullary; eassumption.
    - eapply translate_literal_successor; eassumption. }
  exists (tNat (mkInd key 0) value), (tInd (mkInd key 0) [] []).
  split; [reflexivity|]. split; [reflexivity|].
  eapply type_Nat with (view := view'); [|exact ef'].
  apply wf_local_c_of_wf_local. exact (translate_local_env_at _ _ _ _ hw hΓ).
Qed.

End Literals.

(** * Case analysis *)

Lemma translate_context_upto_names f Γ Δ Δ' :
  eq_context_upto_names Γ Δ ->
  translate_context f Δ = Some Δ' ->
  ∑ Γ', (translate_context f Γ = Some Γ') × eq_context_upto_names Γ' Δ'.
Proof.
  intros h e. induction h in Δ', e |- *.
  - change (Some [] = Some Δ') in e. injection e as <-.
    exists []. split; constructor.
  - apply translate_list_as_All2 in e.
    inversion e as [|? y' ? tail ey etail]; subst.
    apply translate_list_as_All2 in etail.
    destruct (IHh _ etail) as [Γ' [hΓ' hnames]].
    destruct r as [na na' s A hna |na na' s b A hna];
      unfold translate_decl, translate_optional in ey; cbn in ey;
      destruct (f A) as [A'|] eqn:eA; try discriminate.
    + injection ey as <-. exists (vass na s A' :: Γ'). split.
      * apply translate_list_as_All2. constructor; [|now apply translate_list_as_All2].
        unfold translate_decl, translate_optional. cbn. now rewrite eA.
      * constructor; [now constructor|exact hnames].
    + destruct (f b) as [b'|] eqn:eb; try discriminate.
      injection ey as <-. exists (vdef na s b' A' :: Γ'). split.
      * apply translate_list_as_All2. constructor; [|now apply translate_list_as_All2].
        unfold translate_decl, translate_optional. cbn. now rewrite eA, eb.
      * constructor; [now constructor|exact hnames].
Qed.

Lemma translate_reln_identity compile_tFix Σ Δ acc n :
  translate_list (translate_fixpoints compile_tFix Σ) acc = Some acc ->
  translate_list (translate_fixpoints compile_tFix Σ) (reln acc n Δ) =
    Some (reln acc n Δ).
Proof.
  induction Δ as [|[na [b|] A s] Δ ih] in acc, n |- *; cbn [reln]; auto.
  intros e. apply ih.
  unfold translate_list in *. cbn [map map_option_out translate_fixpoints]. now rewrite e.
Qed.

Lemma translate_to_extended_list compile_tFix Σ Δ :
  translate_list (translate_fixpoints compile_tFix Σ) (to_extended_list Δ) =
    Some (to_extended_list Δ).
Proof. apply translate_reln_identity. reflexivity. Qed.

Section MatchSyntax.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').
Context (lift_ok : compile_tFix_lift compile_tFix Σ')
  (subst_ok : compile_tFix_subst compile_tFix Σ')
  (inst_ok : compile_tFix_instance compile_tFix Σ').

Lemma compile_ind_predicate_context ind md md' idecl idecl' :
  translate_mutual_inductive_body f md = Some md' ->
  translate_one_inductive_body f idecl = Some idecl' ->
  translate_context f (ind_predicate_context ind md idecl) =
    Some (ind_predicate_context ind md' idecl').
Proof.
  intros hm hi.
  destruct (compile_inductive_parameters _ _ _ _ hm) as [ep [eu _]].
  destruct (compile_inductive_component _ _ _ _ hi)
    as [ei [_ [_ [es [_ er]]]]].
  assert (en : ind_name idecl = ind_name idecl').
  { unfold translate_one_inductive_body in hi.
    repeat match type of hi with
    | (let* x := ?a in _) = Some _ => destruct a; try discriminate
    end.
    now injection hi as <-. }
  assert (ectx : translate_context f (expand_lets_ctx (ind_params md) (ind_indices idecl)) =
    Some (expand_lets_ctx (ind_params md') (ind_indices idecl'))).
  { now apply translate_expand_lets_ctx. }
  assert (eargs : to_extended_list (smash_context [] md.(ind_params)
      ,,, expand_lets_ctx md.(ind_params) idecl.(ind_indices)) =
    to_extended_list (smash_context [] md'.(ind_params)
      ,,, expand_lets_ctx md'.(ind_params) idecl'.(ind_indices))).
  { apply (translate_reln f).
    apply translate_context_app; [|exact ectx]. now apply translate_smash_context. }
  unfold ind_predicate_context.
  apply translate_list_as_All2. constructor; [|now apply translate_list_as_All2].
  unfold translate_decl, translate_optional.
  cbn [decl_type decl_body decl_name decl_sort translate_fixpoints].
  rewrite translate_to_extended_list, eargs, eu, es, er, en. reflexivity.
Qed.

Lemma compile_case_predicate_context ci md md' idecl idecl' p p' :
  translate_mutual_inductive_body f md = Some md' ->
  translate_one_inductive_body f idecl = Some idecl' ->
  translate_predicate f p = Some p' ->
  translate_context f (case_predicate_context ci md idecl p) =
    Some (case_predicate_context ci md' idecl' p').
Proof.
  intros hm hi hp.
  unfold translate_predicate in hp.
  destruct (translate_list f (pparams p)) eqn:eps,
    (translate_list f (pindices p)) eqn:eis,
    (translate_context f (pcontext p)) eqn:epc,
    (f (preturn p)) eqn:epr; try discriminate. injection hp as <-.
  unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
  cbn [pcontext puinst pparams].
  rewrite (translate_forget_types _ _ _ epc).
  apply translate_set_binder_names.
  apply translate_inst_case_context; auto.
  now apply compile_ind_predicate_context.
Qed.

Lemma compile_cstr_branch_context ind md md' cd cd' :
  translate_mutual_inductive_body f md = Some md' ->
  translate_constructor_body f cd = Some cd' ->
  translate_context f (cstr_branch_context ind md cd) =
    Some (cstr_branch_context ind md' cd').
Proof.
  intros hm hc.
  destruct (compile_inductive_parameters _ _ _ _ hm) as [ep _].
  destruct (compile_constructor_fields _ _ _ _ hc) as [ec _].
  unfold cstr_branch_context, expand_lets_ctx. now apply translate_expand_lets_ctx.
Qed.

Lemma compile_case_branch_context ind md md' cd cd' p p' b b' :
  translate_mutual_inductive_body f md = Some md' ->
  translate_constructor_body f cd = Some cd' ->
  translate_predicate f p = Some p' ->
  translate_branch f b = Some b' ->
  translate_context f (case_branch_context ind md p (forget_types b.(bcontext)) cd) =
    Some (case_branch_context ind md' p' (forget_types b'.(bcontext)) cd').
Proof.
  intros hm hc hp hb.
  unfold translate_predicate in hp. unfold translate_branch in hb.
  destruct (translate_list f (pparams p)) eqn:eps,
    (translate_list f (pindices p)) eqn:eis,
    (translate_context f (pcontext p)) eqn:epc,
    (f (preturn p)) eqn:epr; try discriminate. injection hp as <-.
  destruct (translate_context f (bcontext b)) eqn:ebc,
    (f (bbody b)); try discriminate. injection hb as <-.
  unfold case_branch_context, case_branch_context_gen, pre_case_branch_context_gen.
  cbn [bcontext puinst pparams].
  rewrite (translate_forget_types _ _ _ ebc).
  apply translate_set_binder_names.
  apply translate_inst_case_context; auto. now apply compile_cstr_branch_context.
Qed.

Lemma compile_case_motive predctx predctx' p p' :
  translate_context f predctx = Some predctx' ->
  translate_predicate f p = Some p' ->
  f (case_motive predctx p) = Some (case_motive predctx' p').
Proof.
  intros ectx hp. unfold translate_predicate in hp.
  destruct (translate_list f (pparams p)),
    (translate_list f (pindices p)),
    (translate_context f (pcontext p)),
    (f (preturn p)) eqn:epr; try discriminate. injection hp as <-.
  unfold case_motive. cbn [psort preturn].
  eapply translate_it_mkLambda_or_LetIn; try eassumption. reflexivity.
Qed.

Lemma compile_case_type predctx predctx' p p' indices indices' c c' :
  translate_context f predctx = Some predctx' ->
  translate_predicate f p = Some p' ->
  translate_list f indices = Some indices' -> f c = Some c' ->
  f (case_type predctx p indices c) = Some (case_type predctx' p' indices' c').
Proof.
  intros ectx hp hind hc.
  unfold case_type. apply translate_fixpoints_mkApps.
  - now apply compile_case_motive.
  - assert (es : psort p = psort p').
    { unfold translate_predicate in hp.
      destruct (translate_list f (pparams p)), (translate_list f (pindices p)),
        (translate_context f (pcontext p)), (f (preturn p)); try discriminate.
      now injection hp as <-. }
    rewrite <- es. eapply translate_app_spine; try eassumption; [reflexivity|].
    apply translate_list_app; [exact hind|].
    unfold translate_list. cbn [map map_option_out]. now rewrite hc.
Qed.


Local Lemma compile_list_map g h xs xs' :
  (forall t t', f t = Some t' -> f (g t) = Some (h t')) ->
  translate_list f xs = Some xs' -> translate_list f (map g xs) = Some (map h xs').
Proof.
  intros comm e. apply translate_list_as_All2 in e.
  apply translate_list_as_All2. induction e; cbn; constructor; auto.
Qed.

Lemma compile_case_branch_type ci md md' idecl idecl' p p' b b' motive motive' i cd cd' :
  translate_mutual_inductive_body f md = Some md' ->
  translate_one_inductive_body f idecl = Some idecl' ->
  translate_constructor_body f cd = Some cd' ->
  translate_predicate f p = Some p' ->
  translate_branch f b = Some b' ->
  f motive = Some motive' ->
  let source_branch := case_branch_type ci md idecl p b motive i cd in
  let translated_branch := case_branch_type ci md' idecl' p' b' motive' i cd' in
  (translate_context f source_branch.1 = Some translated_branch.1) ×
  (f source_branch.2 = Some translated_branch.2).
Proof.
  intros em ei ec ep eb emotive. cbv zeta.
  split.
  - rewrite !case_branch_type_fst. now eapply compile_case_branch_context.
  - pose proof (compile_case_predicate_context ci _ _ _ _ _ _ em ei ep) as ectx.
    destruct (compile_inductive_parameters _ _ _ _ em) as [epars _].
    destruct (compile_constructor_fields _ _ _ _ ec) as [eargs [eindices _]].
    pose proof (translate_list_length _ _ _ eargs) as nargs_eq.
    unfold translate_predicate in ep.
    destruct (translate_list f (pparams p)) as [params'|] eqn:eparams,
      (translate_list f (pindices p)) eqn:eis,
      (translate_context f (pcontext p)) eqn:epc,
      (f (preturn p)) eqn:epr; try discriminate. injection ep as <-.
    unfold case_branch_type, case_branch_type_gen. cbn [snd pparams puinst psort pcontext].
    rewrite <- nargs_eq.
    apply translate_fixpoints_mkApps.
    + now apply translate_fixpoints_lift.
    + apply (translate_app_spine _ _ lift_ok subst_ok); [|reflexivity|].
      * apply translate_lift_context; [exact lift_ok|].
        change (translate_context f (case_predicate_context ci md idecl p) =
          Some (case_predicate_context ci md' idecl'
            (mk_predicate params' l (psort p) (puinst p) l0 t))).
        exact ectx.
      * apply translate_list_app.
        -- apply compile_list_map.
           ++ intros z z' ez.
              eapply translate_fixpoints_subst; try eassumption. now apply translate_list_rev.
           ++ apply compile_list_map.
              ** intros z z' ez.
                 apply translate_expand_lets_k; [exact lift_ok|exact subst_ok| |exact ez].
                 now apply translate_subst_instance_context.
              ** apply compile_list_map; [|exact eindices].
                 intros z z' ez. exact (translate_fixpoints_subst_instance _ _ inst_ok z (puinst p) z' ez).
        -- apply translate_list_as_All2. constructor; [|constructor].
           cbn [translate_fixpoints]. erewrite translate_list_app; [reflexivity| |].
           ++ apply compile_list_map; [|exact eparams].
              intros z z' ez. exact (translate_fixpoints_lift _ _ lift_ok z _ _ z' ez).
           ++ unfold to_extended_list, to_extended_list_k.
              rewrite <- (translate_reln f _ _ [] 0 eargs). apply translate_to_extended_list.
Qed.

End MatchSyntax.

Lemma translate_list_app_inv {A B} (f : A -> option B) xs ys zs :
  translate_list f (xs ++ ys) = Some zs ->
  ∑ xs' ys', (zs = xs' ++ ys') ×
    (translate_list f xs = Some xs') × (translate_list f ys = Some ys').
Proof.
  intros h. apply translate_list_as_All2 in h.
  destruct (All2_app_inv_l _ _ _ _ _ _ h) as [xs' [ys' [e [hx hy]]]].
  exists xs', ys'. split; [exact e|]. split; now apply translate_list_as_All2.
Qed.

Lemma translate_case_metadata compile_tFix Σ idecl idecl' :
  translate_one_inductive_body (translate_fixpoints compile_tFix Σ) idecl = Some idecl' ->
  (ind_name idecl = ind_name idecl') × (eta_record idecl = eta_record idecl').
Proof.
  set (f := translate_fixpoints compile_tFix Σ).
  intros et.
  assert (hn : ind_name idecl = ind_name idecl').
  { unfold translate_one_inductive_body in et.
    repeat match type of et with
    | (let* x := ?a in _) = Some _ => destruct a; try discriminate
    end.
    now injection et as <-. }
  split; [exact hn|].
  destruct (compile_inductive_component _ _ _ _ et) as [ei [ec [ep _]]].
  pose proof (translate_list_length _ _ _ ep) as hprojs.
  unfold eta_record.
  apply translate_list_as_All2 in ec, ei.
  destruct ec as [|cd cd' ctors ctors' hc hctors]; [reflexivity|].
  destruct hctors; [|reflexivity]. destruct ei; [|reflexivity].
  cbn [ind_ctors ind_indices].
  destruct (compile_constructor_fields _ _ _ _ hc) as [eargs _].
  now rewrite hprojs, (translate_context_assumptions f _ _ eargs).
Qed.

Section MatchTyping.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext)
  (env : translated_declarations (translate_fixpoints compile_tFix) Σ Σ').
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target compile_tFix Σ').
Local Abbreviation Ty := (@typing cf gc_target Σ').
Local Abbreviation WfPt := (fun (_ : global_env_ext) Δ => All_local_env (lift_typing1 Pt) Δ).
Local Abbreviation WfTy := (fun Σ0 Δ => All_local_env (lift_typing1 (@typing cf gc_target Σ0)) Δ).
Context (lift_ok : compile_tFix_lift compile_tFix Σ')
  (subst_ok : compile_tFix_subst compile_tFix Σ')
  (inst_ok : compile_tFix_instance compile_tFix Σ').

Local Lemma compile_case_predicate_fields ci md md' idecl idecl' p p' :
  translate_mutual_inductive_body f md = Some md' ->
  translate_one_inductive_body f idecl = Some idecl' ->
  translate_list f p.(pparams) = Some p'.(pparams) ->
  p.(puinst) = p'.(puinst) ->
  translate_context f p.(pcontext) = Some p'.(pcontext) ->
  translate_context f (case_predicate_context ci md idecl p) =
    Some (case_predicate_context ci md' idecl' p').
Proof.
  intros em ei ep eu ec.
  unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
  rewrite (translate_forget_types _ _ _ ec), <- eu.
  apply translate_set_binder_names.
  apply translate_inst_case_context; auto. now apply compile_ind_predicate_context.
Qed.

Lemma translate_case_side_conditions Γ Γ' (ci : case_info) p ps md md' idecl idecl' indices :
  translate_context f Γ = Some Γ' ->
  translate_mutual_inductive_body f md = Some md' ->
  translate_one_inductive_body f idecl = Some idecl' ->
  let source_predctx := case_predicate_context ci md idecl p in
  case_side_conditions WfPt (fun _ => Pt)
    Σ Γ ci p ps md idecl indices source_predctx ->
  Pt (Γ ,,, source_predctx) p.(preturn) (tSort ps) ->
  ∑ p' indices',
    let target_predctx := case_predicate_context ci md' idecl' p' in
      (translate_predicate f p = Some p')
    × (translate_list f indices = Some indices')
    × (translate_context f source_predctx = Some target_predctx)
    × Ty (Γ' ,,, target_predctx) p'.(preturn) (tSort ps)
    × case_side_conditions WfTy (@typing cf gc_target)
        Σ' Γ' ci p' ps md' idecl' indices' target_predctx.
Proof.
  intros eΓ hm hi. cbv zeta.
  intros [hn hpred hu hctx heq helim hrel hargs hfin heta hindices hsort] hret.
  destruct (compile_inductive_parameters _ _ _ _ hm) as [_ [eu en]].
  destruct (compile_inductive_component _ _ _ _ hi) as [ei [_ [_ [es [ek er]]]]].
  destruct (translate_case_metadata _ _ _ _ hi) as [ename eeta].
  assert (efin : ind_finite md = ind_finite md').
  { unfold translate_mutual_inductive_body in hm.
    destruct (translate_context f (ind_params md)),
      (translate_list (translate_one_inductive_body f) (ind_bodies md));
      try discriminate. now injection hm as <-. }
  pose proof (translate_context_rev _ _ _
    (compile_ind_telescope _ _ inst_ok _ _ _ _ p.(puinst) hm hi)) as etel.
  destruct (translate_ctx_inst _ _ lift_ok subst_ok _ _ _ _ _ eΓ etel hargs)
    as [args' [eargs targs]].
  destruct (translate_list_app_inv _ _ _ _ eargs) as [params' [indices' [-> [ep eis]]]].
  pose proof (compile_ind_predicate_context _ _ lift_ok subst_ok ci _ _ _ _ hm hi) as ecan.
  destruct (translate_context_upto_names _ _ _ _ heq ecan) as [cache' [ec hcache]].
  set (pseed := mk_predicate params' indices' p.(psort) p.(puinst) cache' p.(preturn)).
  assert (epctx : translate_context f (case_predicate_context ci md idecl p) =
    Some (case_predicate_context ci md' idecl' pseed)).
  { eapply compile_case_predicate_fields; try eassumption; reflexivity. }
  destruct (hret _ (translate_context_app _ _ _ _ _ eΓ epctx))
    as [ret' [T' [ereturn [et tret]]]].
  change (Some (tSort ps) = Some T') in et. injection et as <-.
  exists (mk_predicate params' indices' p.(psort) p.(puinst) cache' ret'), indices'.
  cbn [pparams pindices puinst psort preturn pcontext].
  split.
  - unfold translate_predicate. rewrite hindices. now rewrite ep, eis, ec, ereturn.
  - split; [exact eis|]. split; [exact epctx|]. split; [exact tret|].
    constructor; try assumption; try reflexivity.
    + now rewrite <- en.
    + unfold wf_predicate, wf_predicate_gen in hpred |- *.
      cbn [pparams pcontext] in *.
      destruct hpred as [hcount hnames]. split.
      * now rewrite <- (translate_list_length _ _ _ ep), <- en.
      * rewrite <- (translate_forget_types _ _ _ ec).
        unfold wf_predicate_gen in hnames. cbn in hnames |- *.
        inversion hnames; subst. constructor.
        -- cbn [idecl_binder decl_name]. now rewrite <- ename, <- er.
        -- apply (proj1 (Forall2_map_right _ decl_name _ _)).
           fold (forget_types (ind_indices idecl')).
           rewrite <- (translate_forget_types _ _ _ ei).
           now apply (proj2 (Forall2_map_right _ decl_name _ _)).
    + rewrite <- eu. eapply compile_consistent_instance; eassumption.
    + eapply translate_local_env_at; [exact hctx|].
      now apply translate_context_app.
    + now rewrite <- ek.
    + now rewrite <- efin.
    + now rewrite <- eeta.
Qed.

Local Lemma compile_case_branch_context_fields ind md md' cd cd' p p' cache cache' :
  translate_mutual_inductive_body f md = Some md' ->
  translate_constructor_body f cd = Some cd' ->
  translate_predicate f p = Some p' ->
  translate_context f cache = Some cache' ->
  translate_context f (case_branch_context ind md p (forget_types cache) cd) =
    Some (case_branch_context ind md' p' (forget_types cache') cd').
Proof.
  intros em ec ep ectx.
  unfold translate_predicate in ep.
  destruct (translate_list f (pparams p)) eqn:eparams,
    (translate_list f (pindices p)), (translate_context f (pcontext p)),
    (f (preturn p)); try discriminate. injection ep as <-.
  unfold case_branch_context, case_branch_context_gen, pre_case_branch_context_gen.
  cbn [puinst pparams].
  rewrite (translate_forget_types _ _ _ ectx).
  apply translate_set_binder_names.
  apply translate_inst_case_context; auto. now apply compile_cstr_branch_context.
Qed.

Local Definition case_branch_judgment
    (Wf : context -> Type) (typing_judgment : context -> term -> term -> Type)
    Γ (ci : case_info) md idecl p ps motive i cd br :=
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci md cd) ×
  let branch_type := case_branch_type ci md idecl p br motive i cd in
  Wf (Γ ,,, branch_type.1) ×
    (typing_judgment (Γ ,,, branch_type.1) br.(bbody) branch_type.2 ×
     typing_judgment (Γ ,,, branch_type.1) branch_type.2 (tSort ps)).

Local Lemma translate_case_branch Γ Γ' (ci : case_info) p p' ps md md' idecl idecl'
    motive motive' i cd cd' br :
  translate_context f Γ = Some Γ' ->
  translate_mutual_inductive_body f md = Some md' ->
  translate_one_inductive_body f idecl = Some idecl' ->
  translate_constructor_body f cd = Some cd' ->
  translate_predicate f p = Some p' ->
  f motive = Some motive' ->
  wf_branch cd br ->
  case_branch_judgment (WfPt Σ) Pt Γ ci md idecl p ps motive i cd br ->
  ∑ br', (translate_branch f br = Some br') ×
    wf_branch cd' br' ×
    case_branch_judgment (WfTy Σ') Ty Γ' ci md' idecl' p' ps motive' i cd' br'.
Proof.
  intros eΓ em ei ec ep emotive hwfb [hcache [hwf [hbody hsort]]].
  pose proof (compile_cstr_branch_context _ _ lift_ok subst_ok ci _ _ _ _ em ec) as ecan.
  destruct (translate_context_upto_names _ _ _ _ hcache ecan)
    as [cache' [ecache hcache']].
  pose proof (compile_case_branch_context_fields ci _ _ _ _ _ _ _ _ em ec ep ecache) as ectx.
  pose proof hbody as hbody_at_case_context.
  rewrite case_branch_type_fst in hbody_at_case_context.
  destruct (hbody_at_case_context _ (translate_context_app _ _ _ _ _ eΓ ectx))
    as [body' [body_type' [ebody [ebody_type tbody]]]].
  set (br' := {| bcontext := cache'; bbody := body' |}).
  assert (ebr : translate_branch f br = Some br').
  { unfold translate_branch, br'. now rewrite ecache, ebody. }
  exists br'. split; [exact ebr|].
  split.
  - unfold wf_branch, wf_branch_gen in *.
    unfold br'. cbn [bcontext]. rewrite <- (translate_forget_types _ _ _ ecache).
    destruct (compile_constructor_fields _ _ _ _ ec) as [eargs _].
    apply (proj1 (Forall2_map_right _ decl_name _ _)).
    fold (forget_types (cstr_args cd')).
    rewrite <- (translate_forget_types _ _ _ eargs).
    now apply (proj2 (Forall2_map_right _ decl_name _ _)).
  - unfold case_branch_judgment. split; [exact hcache'|].
    destruct (compile_case_branch_type _ _ lift_ok subst_ok inst_ok ci md md' idecl idecl' p p' br br' motive motive' i cd cd'
      em ei ec ep ebr emotive) as [ebr_ctx ebr_type].
    pose proof (translate_context_app _ _ _ _ _ eΓ ebr_ctx) as ebody_ctx.
    split.
    + eapply translate_local_env_at; eassumption.
    + split.
      * eapply translated_typing_at; [exact ebody_ctx|exact ebody|exact ebr_type|exact hbody].
      * eapply (translated_typing_at _ _ _ _ _ (tSort ps));
          [exact ebody_ctx|exact ebr_type|reflexivity|exact hsort].
Qed.

Local Lemma translate_case_branch_list Γ Γ' (ci : case_info) p p' ps md md' idecl idecl'
    motive motive' start constructors constructors' branches :
  translate_context f Γ = Some Γ' ->
  translate_mutual_inductive_body f md = Some md' ->
  translate_one_inductive_body f idecl = Some idecl' ->
  All2 (fun cd cd' => translate_constructor_body f cd = Some cd') constructors constructors' ->
  translate_predicate f p = Some p' ->
  f motive = Some motive' ->
  Forall2 wf_branch constructors branches ->
  All2i (case_branch_judgment (WfPt Σ) Pt Γ ci md idecl p ps motive) start constructors branches ->
  ∑ branches', (translate_branches f branches = Some branches') ×
    Forall2 wf_branch constructors' branches' ×
    All2i (case_branch_judgment (WfTy Σ') Ty Γ' ci md' idecl' p' ps motive')
      start constructors' branches'.
Proof.
  intros eΓ em ei ectors ep emotive.
  induction ectors in start, branches |- *.
  - intros _ hbranches. inversion hbranches; subst.
    exists []. repeat split; constructor.
  - intros hshape hbranches. destruct branches as [|br branches_tail]; [inversion hbranches|].
    inversion hbranches; subst.
    assert (hwfb : wf_branch x br) by now inversion hshape.
    assert (hwft : Forall2 wf_branch l branches_tail) by now inversion hshape.
    edestruct translate_case_branch as [br' [ebr [hshape' hbranch']]]; try eassumption.
    edestruct IHectors as [tail' [etail [hshape_tail' htail']]]; try eassumption.
    exists (br' :: tail'). split.
    + unfold translate_branches, translate_list in *. cbn [map map_option_out].
      now rewrite ebr, etail.
    + split; constructor; assumption.
Qed.

Lemma translate_case_branch_typing Γ Γ' (ci : case_info) p p' ps md md' idecl idecl'
    motive motive' branches :
  translate_context f Γ = Some Γ' ->
  translate_mutual_inductive_body f md = Some md' ->
  translate_one_inductive_body f idecl = Some idecl' ->
  translate_predicate f p = Some p' ->
  f motive = Some motive' ->
  case_branch_typing WfPt (fun _ => Pt)
    Σ Γ ci p ps md idecl motive branches ->
  ∑ branches', (translate_branches f branches = Some branches') ×
    case_branch_typing WfTy (@typing cf gc_target)
      Σ' Γ' ci p' ps md' idecl' motive' branches'.
Proof.
  intros eΓ em ei ep emotive [hshape hbranches].
  destruct (compile_inductive_component _ _ _ _ ei) as [_ [ectors _]].
  apply translate_list_as_All2 in ectors.
  edestruct translate_case_branch_list as [branches' [ebranches [hshape' hbranches']]];
    try eassumption.
  exists branches'. split; [exact ebranches|]. constructor; assumption.
Qed.

Lemma translate_predicate_parameters p p' :
  translate_predicate f p = Some p' ->
  (translate_list f p.(pparams) = Some p'.(pparams)) × (p.(puinst) = p'.(puinst)).
Proof.
  unfold translate_predicate.
  destruct (translate_list f (pparams p)), (translate_list f (pindices p)),
    (translate_context f (pcontext p)), (f (preturn p)); try discriminate.
  intros [= <-]. split; reflexivity.
Qed.

Lemma translate_type_Case (wfΣ : @wf pc cf gc_source Σ.1) Γ (ci : case_info)
    p c branches indices ps md idecl :
  let predctx := case_predicate_context ci md idecl p in
  let motive := case_motive predctx p in
  declared_inductive Σ.1 ci md idecl ->
  Pt (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  Pt Γ c (tInd ci p.(puinst) (p.(pparams) ++ indices)) ->
  case_side_conditions WfPt (fun _ => Pt) Σ Γ ci p ps md idecl indices predctx ->
  case_branch_typing WfPt (fun _ => Pt) Σ Γ ci p ps md idecl motive branches ->
  Pt Γ (case_type predctx p indices c) (tSort ps) ->
  Pt Γ (tCase ci p c branches) (case_type predctx p indices c).
Proof.
  cbv zeta.
  intros hd hret hscrutinee hside hbranches hsort Γ' eΓ.
  destruct (compile_declared_inductive _ _ _ wfΣ env _ _ _ hd)
    as [md' [idecl' [hd' [em ei]]]].
  destruct (translate_case_side_conditions Γ Γ' ci p ps md md' idecl idecl' indices
    eΓ em ei hside hret) as [p' [indices' [ep [eindices [ectx [tret hside']]]]]].
  destruct (translate_predicate_parameters _ _ ep) as [eparams eu].
  pose proof (compile_case_motive _ _ lift_ok subst_ok _ _ _ _ ectx ep) as emotive.
  destruct (translate_case_branch_typing Γ Γ' ci p p' ps md md' idecl idecl' _ _ branches
    eΓ em ei ep emotive hbranches) as [branches' [ebranches hbranches']].
  destruct (hscrutinee Γ' eΓ) as [c' [T' [ec [eT tc]]]].
  cbn [translate_fixpoints] in eT.
  rewrite (translate_list_app _ _ _ _ _ eparams eindices) in eT.
  injection eT as <-. rewrite eu in tc.
  pose proof (compile_case_type _ _ lift_ok subst_ok _ _ _ _ _ _ _ _ ectx ep eindices ec)
    as ecase_type.
  exists (tCase ci p' c' branches'), (case_type (case_predicate_context ci md' idecl' p') p' indices' c').
  split.
  - cbn [translate_fixpoints]. now rewrite ep, ec, ebranches.
  - split; [exact ecase_type|].
    eapply type_Case; [exact hd'|exact tret|exact tc| | |].
    + apply (case_side_conditions_c_of (gc := gc_target)).
      destruct hside'. constructor; assumption.
    + apply (case_branch_typing_c_of (gc := gc_target)).
      destruct hbranches'. constructor; assumption.
    + eapply (translated_typing_at _ _ _ _ _ (tSort ps));
        [exact eΓ|exact ecase_type|reflexivity|exact hsort].
Qed.

Lemma translate_predicate_context_field p p' :
  translate_predicate f p = Some p' ->
  translate_context f p.(pcontext) = Some p'.(pcontext).
Proof.
  unfold translate_predicate.
  destruct (translate_list f (pparams p)), (translate_list f (pindices p)),
    (translate_context f (pcontext p)), (f (preturn p)); try discriminate.
  intros [= <-]. reflexivity.
Qed.

Lemma translate_branch_fields b b' :
  translate_branch f b = Some b' ->
  (translate_context f b.(bcontext) = Some b'.(bcontext)) ×
  (f b.(bbody) = Some b'.(bbody)).
Proof.
  unfold translate_branch.
  destruct (translate_context f (bcontext b)), (f (bbody b)); try discriminate.
  intros [= <-]. split; reflexivity.
Qed.

Lemma compile_inst_case_branch_context p p' b b' :
  translate_predicate f p = Some p' ->
  translate_branch f b = Some b' ->
  translate_context f (inst_case_branch_context p b) =
    Some (inst_case_branch_context p' b').
Proof.
  intros ep eb.
  destruct (translate_predicate_parameters _ _ ep) as [eparams eu].
  unfold inst_case_branch_context. rewrite <- eu.
  apply translate_inst_case_context; auto.
  exact (translate_branch_fields _ _ eb).1.
Qed.

Lemma compile_iota_red npars p p' args args' b b' :
  translate_predicate f p = Some p' ->
  translate_list f args = Some args' ->
  translate_branch f b = Some b' ->
  f (iota_red npars p args b) = Some (iota_red npars p' args' b').
Proof.
  intros ep ea eb. unfold iota_red, expand_lets.
  apply translate_fixpoints_subst; auto.
  - apply translate_list_rev, translate_list_skipn. exact ea.
  - apply translate_expand_lets_k; auto.
    + now apply compile_inst_case_branch_context.
    + exact (translate_branch_fields _ _ eb).2.
Qed.

Lemma compile_lift_predicate p p' s :
  translate_predicate f p = Some p' ->
  translate_predicate f (lift_predicate p s) = Some (lift_predicate p' s).
Proof.
  unfold translate_predicate.
  destruct (translate_list f (pparams p)) eqn:eparams,
    (translate_list f (pindices p)) eqn:eindices,
    (translate_context f (pcontext p)) eqn:ectx, (f (preturn p)) eqn:eret;
    try discriminate.
  intros [= <-]. cbn [lift_predicate pparams pindices puinst psort pcontext preturn translate_fixpoints].
  now rewrite eparams, eindices, ectx, eret.
Qed.

Local Abbreviation Cv := (@translated_conversion cf gc_target compile_tFix Σ').

Lemma translate_conv_case_up Γ (ci : case_info) p c branches s T :
  use_cumulativity = true ->
  wf_sort Σ s ->
  leq_sort (global_ext_constraints Σ) p.(psort) s ->
  Pt Γ (tCase ci (lift_predicate p s) c branches) T ->
  Pt Γ (tCase ci p c branches) T ->
  Cv Γ (tCase ci (lift_predicate p s) c branches) (tCase ci p c branches) T.
Proof.
  intros cumulative hw hl hup hcase Γ' eΓ.
  destruct (hcase _ eΓ) as [case' [T' [ecase [eT tcase]]]].
  destruct (hup _ eΓ) as [case_up' [U' [ecase_up [eU tcase_up]]]].
  cbn [translate_fixpoints] in ecase.
  destruct (translate_predicate f p) as [p'|] eqn:ep,
    (f c) as [c'|] eqn:ec, (translate_branches f branches) as [branches'|] eqn:eb;
    try discriminate.
  injection ecase as <-.
  cbn [translate_fixpoints] in ecase_up.
  rewrite (compile_lift_predicate _ _ s ep), ec, eb in ecase_up.
  injection ecase_up as <-. rewrite eT in eU. injection eU as <-.
  exists (tCase ci (lift_predicate p' s) c' branches'), (tCase ci p' c' branches'), T'.
  split.
  - cbn [translate_fixpoints]. now rewrite (compile_lift_predicate _ _ s ep), ec, eb.
  - split.
    + cbn [translate_fixpoints]. now rewrite ep, ec, eb.
    + split; [exact eT|].
      eapply conv_case_up; [exact cumulative|eapply compile_wf_sort; eassumption| |exact tcase_up|exact tcase].
      assert (es : psort p = psort p').
      { unfold translate_predicate in ep.
        destruct (translate_list f (pparams p)), (translate_list f (pindices p)),
          (translate_context f (pcontext p)), (f (preturn p)); try discriminate.
        now injection ep as <-. }
      rewrite <- es, (compile_global_ext_constraints _ _ _ env). exact hl.
Qed.

Lemma translate_conv_iota_rel (wfΣ : @wf pc cf gc_source Σ.1) Γ (ci : case_info)
    md idecl cd constructor_index u args p ps branches br indices :
  let predctx := case_predicate_context ci md idecl p in
  let motive := case_motive predctx p in
  let scrutinee := tConstruct ci constructor_index u args in
  let scrutinee_type := tInd ci p.(puinst) (p.(pparams) ++ indices) in
  declared_inductive Σ.1 ci md idecl ->
  cmp_universe_instance (eq_universe Σ) u p.(puinst) ->
  idecl.(ind_relevance) = Relevant ->
  Pt Γ scrutinee scrutinee_type ->
  is_relevant (fun _ => Pt) Σ Γ scrutinee_type ->
  nth_error idecl.(ind_ctors) constructor_index = Some cd ->
  ctx_inst Pt Γ args (List.rev (cstr_telescope ci md cd p.(puinst))) ->
  cstr_node_type ci md cd p.(puinst) args = scrutinee_type ->
  Pt (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  case_side_conditions WfPt (fun _ => Pt) Σ Γ ci p ps md idecl indices predctx ->
  case_branch_typing WfPt (fun _ => Pt) Σ Γ ci p ps md idecl motive branches ->
  Pt Γ (case_type predctx p indices scrutinee) (tSort ps) ->
  nth_error branches constructor_index = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  Cv Γ (tCase ci p scrutinee branches)
    (iota_red ci.(ci_npar) p args br) (case_type predctx p indices scrutinee).
Proof.
  cbv zeta.
  intros hd hcmp hir hscrutinee [rel_sort [hrel hsr]] hcd hargs hcty
    hret hside hbranches hsort hbr hlength Γ' eΓ.
  destruct (compile_declared_inductive _ _ _ wfΣ env _ _ _ hd)
    as [md' [idecl' [hd' [em ei]]]].
  destruct (compile_inductive_component _ _ _ _ ei) as [_ [ectors [_ [_ [_ er]]]]].
  destruct (translate_list_nth_error _ _ _ _ _ ectors hcd) as [cd' [hcd' ecd]].
  destruct (translate_case_side_conditions Γ Γ' ci p ps md md' idecl idecl' indices
    eΓ em ei hside hret) as [p' [indices' [ep [eindices [ectx [tret hside']]]]]].
  destruct (translate_predicate_parameters _ _ ep) as [eparams eu].
  pose proof (compile_case_motive _ _ lift_ok subst_ok _ _ _ _ ectx ep) as emotive.
  destruct (translate_case_branch_typing Γ Γ' ci p p' ps md md' idecl idecl' _ _ branches
    eΓ em ei ep emotive hbranches) as [branches' [ebranches hbranches']].
  destruct (translate_list_nth_error _ _ _ _ _ ebranches hbr) as [br' [hbr' ebr]].
  pose proof (compile_cstr_telescope _ _ inst_ok ci _ _ _ _ p.(puinst) em ecd) as ectx_args.
  destruct (translate_ctx_inst _ _ lift_ok subst_ok _ _ _ _ _ eΓ
    (translate_context_rev _ _ _ ectx_args) hargs) as [args' [eargs targs]].
  set (scrutinee' := tConstruct ci constructor_index u args').
  assert (escrutinee : f (tConstruct ci constructor_index u args) = Some scrutinee').
  { cbn [translate_fixpoints]. now rewrite eargs. }
  assert (escrutinee_type : f (tInd ci p.(puinst) (p.(pparams) ++ indices)) =
      Some (tInd ci p'.(puinst) (p'.(pparams) ++ indices'))).
  { cbn [translate_fixpoints]. rewrite <- eu.
    now rewrite (translate_list_app _ _ _ _ _ eparams eindices). }
  pose proof (compile_case_type _ _ lift_ok subst_ok _ _ _ _ _ _ _ _
    ectx ep eindices escrutinee) as ecase_type.
  exists (tCase ci p' scrutinee' branches'), (iota_red ci.(ci_npar) p' args' br'),
    (case_type (case_predicate_context ci md' idecl' p') p' indices' scrutinee').
  split.
  - cbn [translate_fixpoints]. now rewrite ep, eargs, ebranches.
  - split; [now apply compile_iota_red|]. split; [exact ecase_type|].
    unfold scrutinee'.
    eapply conv_iota_rel;
      [exact hd'| | | | |exact hcd'| | |exact tret|exact hside'|exact hbranches'| |exact hbr'|].
    + rewrite <- eu, (compile_global_ext_constraints _ _ _ env). exact hcmp.
    + now rewrite <- er.
    + eapply translated_typing_at; [exact eΓ|exact escrutinee|exact escrutinee_type|exact hscrutinee].
    + exists rel_sort. split; [|exact hsr].
      eapply (translated_typing_at _ _ _ _ _ (tSort rel_sort));
        [exact eΓ|exact escrutinee_type|reflexivity|exact hrel].
    + now rewrite <- eu.
    + pose proof (compile_cstr_node_type _ _ lift_ok subst_ok inst_ok ci _ _ _ _ p.(puinst)
        _ _ em ecd eargs) as ety.
      rewrite hcty, escrutinee_type, eu in ety.
      congruence.
    + eapply (translated_typing_at _ _ _ _ _ (tSort ps));
        [exact eΓ|exact ecase_type|reflexivity|exact hsort].
    + destruct (translate_branch_fields _ _ ebr) as [ebctx _].
      rewrite <- (translate_list_length _ _ _ eargs), <- (translate_context_assumptions _ _ _ ebctx).
      exact hlength.
Qed.

Local Abbreviation Conv := (@convSpec0 cf gc_target (@typing cf gc_target) Σ').

Local Lemma case_conversion_at Γ Γ' t u A t' u' A' :
  translate_context f Γ = Some Γ' ->
  f t = Some t' -> f u = Some u' -> f A = Some A' ->
  Cv Γ t u A -> Conv Γ' t' u' A'.
Proof.
  intros eΓ et eu eA ih.
  destruct (ih _ eΓ) as [v [w [V [ev [ew [eV hconv]]]]]].
  rewrite et in ev. rewrite eu in ew. rewrite eA in eV.
  injection ev as <-. injection ew as <-. now injection eV as <-.
Qed.

Local Lemma compile_eq_context_upto_names Γ Γ' Δ Δ' :
  translate_context f Γ = Some Γ' -> translate_context f Δ = Some Δ' ->
  eq_context_upto_names Γ Δ -> eq_context_upto_names Γ' Δ'.
Proof.
  intros eΓ eΔ hnames.
  destruct (translate_context_upto_names _ _ _ _ hnames eΔ) as [Γ'' [eΓ' hnames']].
  rewrite eΓ in eΓ'. now injection eΓ' as <-.
Qed.

Lemma translate_conv_predicate Γ Γ' p q p' q' tel tel' ps :
  translate_context f Γ = Some Γ' ->
  translate_predicate f p = Some p' ->
  translate_predicate f q = Some q' ->
  translate_context f tel = Some tel' ->
  conv_predicate Cv (eq_universe Σ) Γ p q tel ps ->
  conv_predicate Conv (eq_universe Σ') Γ' p' q' tel' ps.
Proof.
  intros hΓ ep eq etel [hargs [hcmp [hcache hret]]].
  unfold translate_predicate in ep, eq.
  destruct (translate_list f (pparams p)) eqn:eparams,
    (translate_list f (pindices p)) eqn:eindices,
    (translate_context f (pcontext p)) eqn:epctx, (f (preturn p)) eqn:epret;
    try discriminate. injection ep as <-.
  destruct (translate_list f (pparams q)) eqn:eparams_q,
    (translate_list f (pindices q)) eqn:eindices_q,
    (translate_context f (pcontext q)) eqn:eqctx, (f (preturn q)) eqn:eqret;
    try discriminate. injection eq as <-.
  unfold conv_predicate. cbn [pparams pindices puinst pcontext preturn].
  split.
  - destruct (translate_conv_ctx_inst _ _ lift_ok subst_ok _ _ _ _ _ _ hΓ etel hargs)
      as [args' [other_args' [eargs [eother hargs']]]].
    rewrite (translate_list_app _ _ _ _ _ eparams eindices) in eargs.
    rewrite (translate_list_app _ _ _ _ _ eparams_q eindices_q) in eother.
    injection eargs as <-. now injection eother as <-.
  - split.
    + rewrite (compile_global_ext_constraints _ _ _ env). exact hcmp.
    + split.
      * eapply compile_eq_context_upto_names; eassumption.
      * eapply (case_conversion_at _ _ _ _ (tSort ps)); [|exact epret|exact eqret|reflexivity|exact hret].
        apply translate_context_app; [exact hΓ|].
        unfold inst_case_predicate_context. cbn [pparams puinst pcontext].
        now apply translate_inst_case_context.
Qed.

Lemma translate_conv_branches Γ Γ' p p' branches other_branches branches' other_branches' types :
  translate_context f Γ = Some Γ' ->
  translate_predicate f p = Some p' ->
  translate_branches f branches = Some branches' ->
  translate_branches f other_branches = Some other_branches' ->
  conv_branches Cv Γ p branches other_branches types ->
  ∑ types', conv_branches Conv Γ' p' branches' other_branches' types'.
Proof.
  intros eΓ ep ebranches eother hbranches.
  unfold translate_branches in ebranches, eother.
  apply translate_list_as_All2 in ebranches, eother.
  unfold conv_branches in *.
  induction hbranches in branches', other_branches', ebranches, eother |- *.
  - inversion ebranches; inversion eother; subst. exists []; constructor.
  - inversion ebranches as [|? br' ? branches_tail ebranch etail]; subst.
    inversion eother as [|? other_br' ? other_tail eother_branch eother_tail]; subst.
    destruct r as [hcache hconv].
    pose proof (compile_inst_case_branch_context _ _ _ _ ep ebranch) as ectx.
    destruct (hconv _ (translate_context_app _ _ _ _ _ eΓ ectx))
      as [body' [other_body' [type' [ebody [eother_body [_ hconv']]]]]].
    destruct (translate_branch_fields _ _ ebranch) as [ebctx ebbody].
    destruct (translate_branch_fields _ _ eother_branch) as [eoctx eobody].
    rewrite ebbody in ebody. rewrite eobody in eother_body.
    injection ebody as <-. injection eother_body as <-.
    destruct (IHhbranches _ _ etail eother_tail) as [types' htail].
    exists (type' :: types'). constructor; [|exact htail].
    split; [eapply compile_eq_context_upto_names; eassumption|exact hconv'].
Qed.
Lemma translate_conv_Case (wfΣ : @wf pc cf gc_source Σ.1) Γ (ci : case_info)
    p q ps qs c d branches other_branches types indices other_indices md idecl :
  let predctx := case_predicate_context ci md idecl p in
  let motive := case_motive predctx p in
  let other_predctx := case_predicate_context ci md idecl q in
  let other_motive := case_motive other_predctx q in
  let result := case_type predctx p indices c in
  declared_inductive Σ.1 ci md idecl ->
  eq_sort Σ ps qs ->
  Pt (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  case_side_conditions WfPt (fun _ => Pt) Σ Γ ci p ps md idecl indices predctx ->
  case_branch_typing WfPt (fun _ => Pt) Σ Γ ci p ps md idecl motive branches ->
  Pt Γ result (tSort ps) ->
  Pt (Γ ,,, other_predctx) q.(preturn) (tSort qs) ->
  case_side_conditions WfPt (fun _ => Pt) Σ Γ ci q qs md idecl other_indices other_predctx ->
  case_branch_typing WfPt (fun _ => Pt) Σ Γ ci q qs md idecl other_motive other_branches ->
  conv_predicate Cv (eq_universe Σ) Γ p q (List.rev (ind_telescope md idecl p.(puinst))) ps ->
  Cv Γ c d (tInd ci p.(puinst) (p.(pparams) ++ indices)) ->
  conv_branches Cv Γ p branches other_branches types ->
  Pt Γ (tCase ci q d other_branches) result ->
  Cv Γ (tCase ci p c branches) (tCase ci q d other_branches) result.
Proof.
  cbv zeta.
  intros hd hcmp hret hside hbranches hsort hother_ret hother_side hother_branches
    hpred hscrutinee hbranch_conv hother_case Γ' eΓ.
  destruct (compile_declared_inductive _ _ _ wfΣ env _ _ _ hd)
    as [md' [idecl' [hd' [em ei]]]].
  destruct (translate_case_side_conditions Γ Γ' ci p ps md md' idecl idecl' indices
    eΓ em ei hside hret) as [p' [indices' [ep [eindices [ectx [tret hside']]]]]].
  destruct (translate_case_side_conditions Γ Γ' ci q qs md md' idecl idecl' other_indices
    eΓ em ei hother_side hother_ret)
    as [q' [other_indices' [eq [eother_indices [eother_ctx [tother_ret hother_side']]]]]].
  destruct (translate_predicate_parameters _ _ ep) as [eparams eu].
  pose proof (compile_case_motive _ _ lift_ok subst_ok _ _ _ _ ectx ep) as emotive.
  pose proof (compile_case_motive _ _ lift_ok subst_ok _ _ _ _ eother_ctx eq) as eother_motive.
  destruct (translate_case_branch_typing Γ Γ' ci p p' ps md md' idecl idecl' _ _ branches
    eΓ em ei ep emotive hbranches) as [branches' [ebranches hbranches']].
  destruct (translate_case_branch_typing Γ Γ' ci q q' qs md md' idecl idecl' _ _ other_branches
    eΓ em ei eq eother_motive hother_branches) as [other_branches' [eother_branches hother_branches']].
  destruct (hscrutinee Γ' eΓ) as [c' [d' [A' [ec [ed [eA tcd]]]]]].
  cbn [translate_fixpoints] in eA.
  rewrite (translate_list_app _ _ _ _ _ eparams eindices) in eA.
  injection eA as <-. rewrite eu in tcd.
  pose proof (compile_case_type _ _ lift_ok subst_ok _ _ _ _ _ _ _ _ ectx ep eindices ec)
    as eresult.
  assert (et : f (tCase ci p c branches) = Some (tCase ci p' c' branches')).
  { cbn [translate_fixpoints]. now rewrite ep, ec, ebranches. }
  assert (eu_case : f (tCase ci q d other_branches) = Some (tCase ci q' d' other_branches')).
  { cbn [translate_fixpoints]. now rewrite eq, ed, eother_branches. }
  destruct (translate_conv_branches _ _ _ _ _ _ _ _ _ eΓ ep ebranches eother_branches hbranch_conv)
    as [types' hbranch_conv'].
  exists (tCase ci p' c' branches'), (tCase ci q' d' other_branches'),
    (case_type (case_predicate_context ci md' idecl' p') p' indices' c').
  split; [exact et|]. split; [exact eu_case|]. split; [exact eresult|].
  eapply conv_Case;
    [exact hd'| |exact tret|exact hside'|exact hbranches'| |exact tother_ret|
     exact hother_side'|exact hother_branches'| |exact tcd|exact hbranch_conv'|].
  - rewrite (compile_global_ext_constraints _ _ _ env). exact hcmp.
  - eapply (translated_typing_at _ _ _ _ _ (tSort ps));
      [exact eΓ|exact eresult|reflexivity|exact hsort].
  - eapply translate_conv_predicate; [exact eΓ|exact ep|exact eq| |exact hpred].
    rewrite <- eu. apply translate_context_rev. now apply compile_ind_telescope.
  - eapply translated_typing_at; [exact eΓ|exact eu_case|exact eresult|exact hother_case].
Qed.
Lemma compile_make_projections ci c c' params params' indices indices' u
    pctx pctx' bctx bctx' ctx ctx' fields fields' :
  f c = Some c' ->
  translate_list f params = Some params' ->
  translate_list f indices = Some indices' ->
  translate_context f pctx = Some pctx' ->
  translate_context f bctx = Some bctx' ->
  translate_context f ctx = Some ctx' ->
  translate_context f fields = Some fields' ->
  translate_list f (make_projections ci c params indices u pctx bctx ctx fields) =
    Some (make_projections ci c' params' indices' u pctx' bctx' ctx' fields').
Proof.
  intros ec ep ei eP eB eC efields.
  pose proof (translate_list_length _ _ _ eP) as eP_length.
  pose proof (translate_list_length _ _ _ eC) as eC_length.
  apply translate_list_as_All2 in efields.
  induction efields as [|[na [body|] A ds] d' fields fields' edecl efields ih];
    [reflexivity| |].
  all: unfold translate_decl, translate_optional in edecl; cbn in edecl;
    destruct (f A) as [A'|] eqn:eA; try discriminate.
  - destruct (f body); try discriminate. injection edecl as <-. exact ih.
  - injection edecl as <-. cbn [make_projections decl_body decl_type decl_sort].
    apply translate_list_as_All2. constructor; [|now apply translate_list_as_All2].
    cbn [translate_fixpoints translate_predicate translate_branches translate_branch
      translate_list pparams pindices pcontext puinst psort preturn bcontext bbody].
    assert (eA_lift :
      f (lift0 #|pctx| (subst0 (make_projections ci c params indices u pctx bctx ctx fields)
        (expand_lets fields A))) =
      Some (lift0 #|pctx'| (subst0
        (make_projections ci c' params' indices' u pctx' bctx' ctx' fields')
        (expand_lets fields' A')))).
    { rewrite eP_length. apply translate_fixpoints_lift; [exact lift_ok|].
      apply translate_fixpoints_subst; [exact subst_ok|exact lift_ok|exact ih|].
      unfold expand_lets. apply translate_expand_lets_k;
        [exact lift_ok|exact subst_ok|now apply translate_list_as_All2|exact eA]. }
    assert (efields_length : #|fields| = #|fields'|) by exact (All2_length efields).
    unfold translate_predicate, translate_branches, translate_branch.
    cbn [translate_list pparams pindices pcontext puinst psort preturn bcontext bbody].
    rewrite ep, ei, eP, eA_lift, ec, eC_length, efields_length.
    cbn [translate_list map map_option_out bcontext bbody translate_fixpoints].
    rewrite eB.
    reflexivity.
Qed.

Lemma compile_constructor_fields_are_proofs cd cd' :
  translate_constructor_body f cd = Some cd' ->
  constructor_fields_are_proofs cd = constructor_fields_are_proofs cd'.
Proof.
  intros ecd. destruct (compile_constructor_fields _ _ _ _ ecd) as [eargs _].
  unfold constructor_fields_are_proofs.
  apply translate_list_as_All2 in eargs.
  induction eargs as [|[na [body|] A ds] d' args args' edecl eargs ih];
    [reflexivity| |].
  all: unfold translate_decl, translate_optional in edecl; cbn in edecl;
    destruct (f A); try discriminate.
  - destruct (f body); try discriminate. injection edecl as <-. exact ih.
  - injection edecl as <-. cbn [forallb decl_body decl_name]. now rewrite ih.
Qed.
Lemma translate_conv_iota_irrel (wfΣ : @wf pc cf gc_source Σ.1) Γ (ci : case_info)
    md idecl cd indices c p ps branches br s :
  let predctx := case_predicate_context ci md idecl p in
  let motive := case_motive predctx p in
  let result := case_type predctx p indices c in
  let cbty := case_branch_type ci md idecl p br motive 0 cd in
  let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
  let projections := List.rev (make_projections ci_br c p.(pparams) p.(pindices)
    p.(puinst) p.(pcontext) (cstr_branch_context ci md cd) cbty.1 cbty.1) in
  let scrutinee_type := tInd ci p.(puinst) (p.(pparams) ++ indices) in
  declared_inductive Σ.1 ci md idecl ->
  idecl.(ind_relevance) = Irrelevant ->
  (forall target_sort, is_allowed_ind_elimination idecl.(ind_kelim) target_sort) ->
  constructor_fields_are_proofs cd = true ->
  Pt Γ c scrutinee_type ->
  is_irrelevant (fun _ => Pt) Σ Γ scrutinee_type ->
  Pt (Γ ,,, predctx) p.(preturn) (tSort ps) ->
  case_side_conditions WfPt (fun _ => Pt) Σ Γ ci p ps md idecl indices predctx ->
  case_branch_typing WfPt (fun _ => Pt) Σ Γ ci p ps md idecl motive branches ->
  Pt Γ result (tSort ps) ->
  nth_error idecl.(ind_ctors) 0 = Some cd ->
  nth_error branches 0 = Some br ->
  Cv (Γ ,,, cbty.1) (lift0 #|cbty.1| result) cbty.2 (tSort s) ->
  Cv Γ (tCase ci p c branches) (iota_red 0 p projections br) result.
Proof.
  cbv zeta.
  intros hd hir helim hfields hscrutinee [irrel_sort [htir hsir]]
    hret hside hbranches hsort hcd hbr hconv Γ' eΓ.
  destruct (compile_declared_inductive _ _ _ wfΣ env _ _ _ hd)
    as [md' [idecl' [hd' [em ei]]]].
  destruct (compile_inductive_component _ _ _ _ ei) as [_ [ectors [_ [_ [ek er]]]]].
  destruct (translate_list_nth_error _ _ _ _ _ ectors hcd) as [cd' [hcd' ecd]].
  destruct (translate_case_side_conditions Γ Γ' ci p ps md md' idecl idecl' indices
    eΓ em ei hside hret) as [p' [indices' [ep [eindices [ectx [tret hside']]]]]].
  destruct (translate_predicate_parameters _ _ ep) as [eparams eu].
  pose proof (compile_case_motive _ _ lift_ok subst_ok _ _ _ _ ectx ep) as emotive.
  destruct (translate_case_branch_typing Γ Γ' ci p p' ps md md' idecl idecl' _ _ branches
    eΓ em ei ep emotive hbranches) as [branches' [ebranches hbranches']].
  destruct (translate_list_nth_error _ _ _ _ _ ebranches hbr) as [br' [hbr' ebr]].
  destruct (hscrutinee Γ' eΓ) as [c' [A' [ec [eA tc]]]].
  assert (escrutinee_type : f (tInd ci p.(puinst) (p.(pparams) ++ indices)) =
      Some (tInd ci p'.(puinst) (p'.(pparams) ++ indices'))).
  { cbn [translate_fixpoints]. rewrite <- eu.
    now rewrite (translate_list_app _ _ _ _ _ eparams eindices). }
  rewrite escrutinee_type in eA. injection eA as <-.
  pose proof (compile_case_type _ _ lift_ok subst_ok _ _ _ _ _ _ _ _ ectx ep eindices ec)
    as eresult.
  destruct (compile_case_branch_type _ _ lift_ok subst_ok inst_ok ci _ _ _ _ _ _ _ _ _ _ 0 _ _
    em ei ecd ep ebr emotive) as [ebr_ctx ebr_ty].
  pose proof (compile_cstr_branch_context _ _ lift_ok subst_ok ci _ _ _ _ em ecd) as ecstr_ctx.
  assert (epindices : translate_list f p.(pindices) = Some p'.(pindices)).
  { unfold translate_predicate in ep.
    destruct (translate_list f (pparams p)), (translate_list f (pindices p)),
      (translate_context f (pcontext p)), (f (preturn p)); try discriminate.
    now injection ep as <-. }
  pose proof (translate_predicate_context_field _ _ ep) as epctx.
  set (cbty' := case_branch_type ci md' idecl' p' br'
    (case_motive (case_predicate_context ci md' idecl' p') p') 0 cd').
  set (projs' := List.rev (make_projections
    (mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant)
    c' p'.(pparams) p'.(pindices) p'.(puinst) p'.(pcontext)
    (cstr_branch_context ci md' cd') cbty'.1 cbty'.1)).
  exists (tCase ci p' c' branches'), (iota_red 0 p' projs' br'),
    (case_type (case_predicate_context ci md' idecl' p') p' indices' c').
  split.
  - cbn [translate_fixpoints]. now rewrite ep, ec, ebranches.
  - split.
    + apply compile_iota_red; [exact ep| |exact ebr].
      unfold projs'. apply translate_list_rev. rewrite <- eu.
      now apply compile_make_projections.
    + split; [exact eresult|].
      unfold projs', cbty'.
      eapply conv_iota_irrel;
        [exact hd'| | | |exact tc| |exact tret|exact hside'|exact hbranches'| |
         exact hcd'|exact hbr'|].
      * now rewrite <- er.
      * now rewrite <- ek.
      * now rewrite <- (compile_constructor_fields_are_proofs _ _ ecd).
      * exists irrel_sort. split; [|exact hsir].
        eapply (translated_typing_at _ _ _ _ _ (tSort irrel_sort));
          [exact eΓ|exact escrutinee_type|reflexivity|exact htir].
      * eapply (translated_typing_at _ _ _ _ _ (tSort ps));
          [exact eΓ|exact eresult|reflexivity|exact hsort].
      * eapply (case_conversion_at _ _ _ _ (tSort s));
          [now apply translate_context_app| |exact ebr_ty|reflexivity|exact hconv].
        rewrite <- (translate_list_length _ _ _ ebr_ctx).
        now apply translate_fixpoints_lift.
Qed.
End MatchTyping.

(** * Projections and record η *)

Section Projections.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
  (env : translated_declarations (translate_fixpoints compile_tFix) Σ Σ').
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target compile_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target compile_tFix Σ').
Context (lift_ok : compile_tFix_lift compile_tFix Σ')
  (subst_ok : compile_tFix_subst compile_tFix Σ')
  (inst_ok : compile_tFix_instance compile_tFix Σ').

Lemma translate_conv_Proj Γ p c c' u u' md id cd pd args args' s s' :
  declared_projection Σ.1 p md id cd pd ->
  eq_sort Σ s s' -> wf_sort Σ s' ->
  cmp_universe_instance (eq_universe Σ) u u' ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  consistent_instance_ext Σ md.(ind_universes) u' ->
  #|args| = md.(ind_npars) ->
  Pt Γ (subst0 (c :: List.rev args) (subst_instance_constr u pd.(proj_type))) (tSort s) ->
  conv_ctx_inst Pc Γ args args' (List.rev (subst_instance u md.(ind_params))) ->
  Pc Γ c c' (tInd p.(proj_ind) u args) ->
  eq_sort Σ (subst_instance_sort u pd.(proj_sort)) s ->
  Pc Γ (tProj p u args s c) (tProj p u' args' s' c')
    (subst0 (c :: List.rev args) (subst_instance_constr u pd.(proj_type))).
Proof.
  intros hd hsort hwf hcmp hu hu' hn ihT hargs ihc he Γ' eΓ.
  destruct (compile_declared_projection _ _ _ wfΣ env _ _ _ _ _ hd)
    as [md' [id' [cd' [pd' [hd' [hm [hp hs]]]]]]].
  destruct (compile_inductive_parameters _ _ _ _ hm) as [epars [eu en]].
  pose proof (translate_context_rev _ _ _
    (translate_subst_instance_context _ _ u _ _ inst_ok epars)) as et.
  destruct (translate_conv_ctx_inst _ _ lift_ok subst_ok _ _ _ _ _ _ eΓ et hargs)
    as [target_args [target_args' [eargs [eargs' targs]]]].
  destruct (ihc _ eΓ) as [target_c [target_c' [T' [ec [ec' [eT tc]]]]]].
  cbn [translate_fixpoints] in eT. rewrite eargs in eT. injection eT as <-.
  pose proof (compile_projection_type _ _ lift_ok subst_ok inst_ok _ _ u _ _ _ _ hp ec eargs) as eout.
  exists (tProj p u target_args s target_c), (tProj p u' target_args' s' target_c'),
    (subst0 (target_c :: List.rev target_args) (subst_instance_constr u pd'.(proj_type))).
  split; [cbn [translate_fixpoints]; now rewrite eargs, ec|].
  split; [cbn [translate_fixpoints]; now rewrite eargs', ec'|]. split; [exact eout|].
  eapply conv_Proj; [exact hd'| | | | | | | |exact targs|exact tc|].
  - rewrite (compile_global_ext_constraints _ _ _ env). exact hsort.
  - unfold wf_sort, wf_universe in *. rewrite (compile_global_ext_levels _ _ _ env). exact hwf.
  - rewrite (compile_global_ext_constraints _ _ _ env). exact hcmp.
  - rewrite <- eu. eapply compile_consistent_instance; eassumption.
  - rewrite <- eu. eapply compile_consistent_instance; eassumption.
  - now rewrite <- en, <- (translate_list_length _ _ _ eargs).
  - exact (translated_typing_at _ _ _ _ _ (tSort s) _ _ eΓ eout eq_refl ihT).
  - rewrite <- hs, (compile_global_ext_constraints _ _ _ env). exact he.
Qed.

Lemma translate_conv_proj Γ p u pars s md id cd pd args u' arg T :
  Pt Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) T ->
  Pt Γ arg T ->
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  declared_projection Σ.1 p md id cd pd ->
  ctx_inst Pt Γ args (List.rev (cstr_telescope p.(proj_ind) md cd u)) ->
  cstr_node_type p.(proj_ind) md cd u args = tInd p.(proj_ind) u pars ->
  Pc Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg T.
Proof.
  intros ihp iha harg hd hargs htype Γ' eΓ.
  destruct (compile_declared_constructor _ _ _ wfΣ env _ _ _ _ _ (proj1 hd))
    as [md' [id' [cd' [hc' [hm [hi ec]]]]]].
  destruct (compile_inductive_parameters _ _ _ _ hm) as [_ [_ em]].
  destruct (compile_inductive_component _ _ _ _ hi) as [_ [_ [hps _]]].
  destruct (translate_list_nth_error _ _ _ _ _ hps (proj1 (proj2 hd))) as [pd' [hp' _]].
  assert (hd' : declared_projection Σ'.1 p md' id' cd' pd').
  { split; [exact hc'|split; [exact hp'|now rewrite <- em; apply (proj2 (proj2 hd))]]. }
  pose proof (translate_context_rev _ _ _
    (compile_cstr_telescope _ _ inst_ok p.(proj_ind) _ _ _ _ u hm ec)) as et.
  destruct (translate_ctx_inst _ _ lift_ok subst_ok _ _ _ _ _ eΓ et hargs)
    as [args' [eargs targs]].
  destruct (translate_list_nth_error _ _ _ _ _ eargs harg) as [arg' [ha' ea]].
  destruct (ihp _ eΓ) as [p' [T' [ep [eT tp]]]].
  cbn [translate_fixpoints] in ep. rewrite eargs in ep.
  destruct (translate_list f pars) as [pars'|] eqn:epars; try discriminate.
  injection ep as <-.
  exists (tProj p u pars' s (tConstruct p.(proj_ind) 0 u' args')), arg', T'.
  split; [cbn [translate_fixpoints]; now rewrite epars, eargs|]. split; [exact ea|].
  split; [exact eT|].
  eapply conv_proj; [exact tp| |exact ha'|exact hd'|exact targs|].
  - exact (translated_typing_at _ _ _ _ _ _ _ _ eΓ ea eT iha).
  - pose proof (compile_cstr_node_type _ _ lift_ok subst_ok inst_ok p.(proj_ind)
      _ _ _ _ u _ _ hm ec eargs) as eout.
    rewrite htype in eout. cbn [translate_fixpoints] in eout.
    rewrite epars in eout. injection eout as eout. now unfold cstr_node_type; rewrite eout.
Qed.

Local Lemma translate_record_projections ind npars u args args' t t' projs projs' :
  translate_list f args = Some args' ->
  f t = Some t' ->
  translate_list (translate_projection_body f) projs = Some projs' ->
  forall index,
    translate_list f
      (mapi_rec (fun i pd => tProj (mkProjection ind npars i) u args
        (subst_instance u pd.(proj_sort)) t) projs index) =
    Some (mapi_rec (fun i pd => tProj (mkProjection ind npars i) u args'
        (subst_instance u pd.(proj_sort)) t') projs' index).
Proof.
  intros ea et ep. apply translate_list_as_All2 in ep.
  induction ep as [|pd pd' projs projs' ep eprojs ih]; intros index.
  - reflexivity.
  - assert (es : pd.(proj_sort) = pd'.(proj_sort)).
    { unfold translate_projection_body in ep.
      destruct (f pd.(proj_type)); try discriminate. now injection ep as <-. }
    specialize (ih (S index)).
    apply translate_list_as_All2 in ih. apply translate_list_as_All2.
    constructor; [|exact ih]. cbn [translate_fixpoints]. now rewrite ea, et, es.
Qed.

Local Lemma translate_record_eta ind md md' id id' cd cd' u args args' t t' :
  translate_mutual_inductive_body f md = Some md' ->
  translate_one_inductive_body f id = Some id' ->
  translate_list f args = Some args' ->
  f t = Some t' ->
  f (record_eta ind md id cd u args t) = Some (record_eta ind md' id' cd' u args' t').
Proof.
  intros hm hi ea et.
  destruct (compile_inductive_parameters _ _ _ _ hm) as [_ [_ en]].
  destruct (compile_inductive_component _ _ _ _ hi) as [_ [_ [ep _]]].
  unfold record_eta, record_projections, mapi. cbn [translate_fixpoints].
  rewrite <- en. erewrite translate_list_app; [reflexivity|exact ea|].
  eapply translate_record_projections; eassumption.
Qed.

Lemma translate_conv_η_record Γ t u ind md id cd univ args :
  declared_constructor Σ.1 (ind, 0) md id cd ->
  eta_record id = true ->
  Pt Γ t (tInd ind univ args) ->
  Pt Γ u (tInd ind univ args) ->
  Pc Γ (record_eta ind md id cd univ args t) (record_eta ind md id cd univ args u)
    (tInd ind univ args) ->
  Pc Γ t u (tInd ind univ args).
Proof.
  intros hd heta ht hu ih Γ' eΓ.
  destruct (compile_declared_constructor _ _ _ wfΣ env _ _ _ _ _ hd)
    as [md' [id' [cd' [hd' [hm [hi ec]]]]]].
  destruct (translate_case_metadata _ _ _ _ hi) as [_ eeta].
  destruct (ht _ eΓ) as [t' [T' [et [eT tt]]]].
  destruct (hu _ eΓ) as [u' [U' [eu [eU tu]]]].
  rewrite eT in eU. injection eU as <-.
  assert (eargs : ∑ args', translate_list f args = Some args').
  { cbn [translate_fixpoints] in eT.
    destruct (translate_list f args); [now eexists|discriminate]. }
  destruct eargs as [args' eargs].
  cbn [translate_fixpoints] in eT. rewrite eargs in eT. injection eT as <-.
  assert (eT : f (tInd ind univ args) = Some (tInd ind univ args')).
  { cbn [translate_fixpoints]. now rewrite eargs. }
  destruct (ih _ eΓ) as [et' [eu' [T' [eet [eeu [eT' tconv]]]]]].
  rewrite eT in eT'. injection eT' as <-.
  rewrite (translate_record_eta ind _ _ _ _ cd cd' univ _ _ _ _ hm hi eargs et) in eet.
  rewrite (translate_record_eta ind _ _ _ _ cd cd' univ _ _ _ _ hm hi eargs eu) in eeu.
  injection eet as <-. injection eeu as <-.
  exists t', u', (tInd ind univ args'). repeat split; try assumption.
  eapply conv_η_record; [exact hd'|now rewrite <- eeta|exact tt|exact tu|exact tconv].
Qed.
End Projections.

(** * Quotient computation *)

Section Quotients.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
  (env : translated_declarations (translate_fixpoints compile_tFix) Σ Σ').
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target compile_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target compile_tFix Σ').
Local Abbreviation Ty := (@typing cf gc_target Σ').

Local Lemma compile_quotient_constant kn decl tag :
  declared_constant Σ.1 kn decl ->
  decl.(cst_quot) = Some tag ->
  ∑ decl', (declared_constant Σ'.1 kn decl') × (decl'.(cst_quot) = Some tag).
Proof.
  intros hdecl htag.
  pose proof (@declared_constant_to_gen _ _ _ _ _ wfΣ hdecl) as hlookup.
  destruct (compilation_lookup _ _ _ env _ _ hlookup) as [translated [hdecl' htrans]].
  cbn [translate_global_decl] in htrans.
  destruct (translate_constant_body f decl) as [decl'|] eqn:etrans; cbn in htrans; try discriminate.
  injection htrans as <-.
  exists decl'. split; [now apply declared_constant_from_gen|].
  unfold translate_constant_body in etrans.
  destruct (f (cst_type decl)), (translate_optional f (cst_body decl));
    try discriminate. now injection etrans as <-.
Qed.

Local Lemma compile_quotient_annot a a' :
  translate_annot f a = Some a' ->
  (f a.(aa_arg) = Some a'.(aa_arg)) × (a.(aa_scod) = a'.(aa_scod)).
Proof.
  unfold translate_annot.
  destruct (f (aa_dom a)), (f (aa_cod a)), (f (aa_arg a)); try discriminate.
  intros [= <-]. split; reflexivity.
Qed.

Local Lemma compile_quotient_spine_cons a args compiled_args :
  translate_spine f (a :: args) = Some compiled_args ->
  ∑ a' args', (compiled_args = a' :: args') ×
    (translate_annot f a = Some a') × (translate_spine f args = Some args').
Proof.
  unfold translate_spine, translate_list. cbn.
  destruct (translate_annot f a) as [a'|]; try discriminate.
  destruct (map_option_out (map (translate_annot f) args)) as [args'|]; try discriminate.
  intros [= <-]. exists a', args'. repeat split.
Qed.

(** Extract the translated arguments of the quotient constructor from the
    translated scrutinee, whose head is the same named constant. *)
Local Lemma compile_quotient_mk mk u m1 m2 m3 constructor' :
  f (mkApps (tConst mk u) [m1; m2; m3]) = Some constructor' ->
  ∑ m1' m2' m3',
    (constructor' = mkApps (tConst mk u) [m1'; m2'; m3']) ×
    (f m3.(aa_arg) = Some m3'.(aa_arg)) × (m3.(aa_scod) = m3'.(aa_scod)).
Proof.
  intros h.
  destruct (translate_fixpoints_mkApps_inv _ _ _ _ _ h)
    as [head' [args' [ehead [eargs ->]]]].
  change (Some (tConst mk u) = Some head') in ehead. injection ehead as <-.
  destruct (compile_quotient_spine_cons _ _ _ eargs) as [m1' [args1 [-> [_ eargs1]]]].
  destruct (compile_quotient_spine_cons _ _ _ eargs1) as [m2' [args2 [-> [_ eargs2]]]].
  destruct (compile_quotient_spine_cons _ _ _ eargs2) as [m3' [args3 [-> [em3 eargs3]]]].
  change (Some [] = Some args3) in eargs3. injection eargs3 as <-.
  exists m1', m2', m3'. split; [reflexivity|now apply compile_quotient_annot].
Qed.

Local Lemma compile_quotient_relevance Γ Γ' T T' :
  translate_context f Γ = Some Γ' ->
  f T = Some T' ->
  is_relevant (fun _ => Pt) Σ Γ T ->
  is_relevant (@typing cf gc_target) Σ' Γ' T'.
Proof.
  intros hΓ hT [s [ht hs]].
  exists s. split; [|exact hs].
  exact (translated_typing_at _ _ _ _ T (tSort s) _ _ hΓ hT eq_refl ht).
Qed.

Lemma translate_conv_quot_lift Γ lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T :
  declared_constant Σ.1 lift decl ->
  decl.(cst_quot) = Some QuotLift ->
  declared_constant Σ.1 mk decl' ->
  decl'.(cst_quot) = Some QuotMk ->
  n6.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3] ->
  fa.(aa_arg) = m3.(aa_arg) ->
  Sort.is_propositional m3.(aa_scod) = false ->
  Pt Γ n6.(aa_arg) Tq ->
  is_relevant (fun _ => Pt) Σ Γ Tq ->
  Pt Γ (mkApps (tConst lift u) (n1 :: n2 :: n3 :: n4 :: n5 :: n6 :: args)) T ->
  Pt Γ (mkApps n4.(aa_arg) (fa :: args)) T ->
  Pc Γ (mkApps (tConst lift u) (n1 :: n2 :: n3 :: n4 :: n5 :: n6 :: args))
    (mkApps n4.(aa_arg) (fa :: args)) T.
Proof.
  intros hdecl htag hdecl' htag' hmk hfa hsort hq hrelevant hredex hreduct Γ' hΓ.
  destruct (compile_quotient_constant _ _ _ hdecl htag) as [lift_decl [hlift hlift_tag]].
  destruct (compile_quotient_constant _ _ _ hdecl' htag') as [mk_decl [hmk_decl hmk_tag]].
  destruct (hq _ hΓ) as [constructor' [Tq' [etranslated_constructor [eTq hq']]]].
  pose proof (compile_quotient_relevance _ _ _ _ hΓ eTq hrelevant) as hrel'.
  pose proof etranslated_constructor as emk. rewrite hmk in emk.
  destruct (compile_quotient_mk _ _ _ _ _ _ emk)
    as [m1' [m2' [m3' [econstructor [em3 esort]]]]].
  destruct (hredex _ hΓ) as [redex' [T' [eredex [eT hredex']]]].
  destruct (hreduct _ hΓ) as [reduct' [T'' [ereduct [eT' hreduct']]]].
  rewrite eT in eT'. injection eT' as <-.
  destruct (translate_fixpoints_mkApps_inv _ _ _ _ _ eredex)
    as [lift' [spine' [elift [espine ->]]]].
  change (Some (tConst lift u) = Some lift') in elift. injection elift as <-.
  destruct (compile_quotient_spine_cons _ _ _ espine) as [n1' [spine1 [-> [_ e1]]]].
  destruct (compile_quotient_spine_cons _ _ _ e1) as [n2' [spine2 [-> [_ e2]]]].
  destruct (compile_quotient_spine_cons _ _ _ e2) as [n3' [spine3 [-> [_ e3]]]].
  destruct (compile_quotient_spine_cons _ _ _ e3) as [n4' [spine4 [-> [en4 e4]]]].
  destruct (compile_quotient_spine_cons _ _ _ e4) as [n5' [spine5 [-> [_ e5]]]].
  destruct (compile_quotient_spine_cons _ _ _ e5) as [n6' [args' [-> [en6 eargs]]]].
  destruct (compile_quotient_annot _ _ en4) as [en4arg _].
  destruct (compile_quotient_annot _ _ en6) as [en6arg _].
  rewrite etranslated_constructor in en6arg. injection en6arg as earg.
  destruct (translate_fixpoints_mkApps_inv _ _ _ _ _ ereduct)
    as [method' [reduct_args' [emethod [ereduct_args ->]]]].
  rewrite en4arg in emethod. injection emethod as <-.
  destruct (compile_quotient_spine_cons _ _ _ ereduct_args) as [fa' [args'' [-> [efa eargs']]]].
  rewrite eargs in eargs'. injection eargs' as <-.
  destruct (compile_quotient_annot _ _ efa) as [efaarg _].
  rewrite hfa, em3 in efaarg. injection efaarg as efaarg.
  eexists _, _, T'. repeat split; try eassumption.
  eapply conv_quot_lift with (decl := lift_decl) (decl' := mk_decl)
    (mk := mk) (u' := u') (m1 := m1') (m2 := m2') (m3 := m3') (Tq := Tq'); try eassumption.
  - now rewrite <- earg, econstructor.
  - symmetry. exact efaarg.
  - now rewrite <- esort.
  - now rewrite <- earg.
Qed.

Lemma translate_conv_quot_ind Γ ind u decl mk u' decl' n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T :
  declared_constant Σ.1 ind decl ->
  decl.(cst_quot) = Some QuotInd ->
  declared_constant Σ.1 mk decl' ->
  decl'.(cst_quot) = Some QuotMk ->
  n5.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3] ->
  fa.(aa_arg) = m3.(aa_arg) ->
  Pt Γ n5.(aa_arg) Tq ->
  is_relevant (fun _ => Pt) Σ Γ Tq ->
  Pt Γ (mkApps (tConst ind u) (n1 :: n2 :: n3 :: n4 :: n5 :: args)) T ->
  Pt Γ (mkApps n4.(aa_arg) (fa :: args)) T ->
  Pc Γ (mkApps (tConst ind u) (n1 :: n2 :: n3 :: n4 :: n5 :: args))
    (mkApps n4.(aa_arg) (fa :: args)) T.
Proof.
  intros hdecl htag hdecl' htag' hmk hfa hq hrelevant hredex hreduct Γ' hΓ.
  destruct (compile_quotient_constant _ _ _ hdecl htag) as [ind_decl [hind hind_tag]].
  destruct (compile_quotient_constant _ _ _ hdecl' htag') as [mk_decl [hmk_decl hmk_tag]].
  destruct (hq _ hΓ) as [constructor' [Tq' [etranslated_constructor [eTq hq']]]].
  pose proof (compile_quotient_relevance _ _ _ _ hΓ eTq hrelevant) as hrel'.
  pose proof etranslated_constructor as emk. rewrite hmk in emk.
  destruct (compile_quotient_mk _ _ _ _ _ _ emk)
    as [m1' [m2' [m3' [econstructor [em3 _]]]]].
  destruct (hredex _ hΓ) as [redex' [T' [eredex [eT hredex']]]].
  destruct (hreduct _ hΓ) as [reduct' [T'' [ereduct [eT' hreduct']]]].
  rewrite eT in eT'. injection eT' as <-.
  destruct (translate_fixpoints_mkApps_inv _ _ _ _ _ eredex)
    as [ind' [spine' [eind [espine ->]]]].
  change (Some (tConst ind u) = Some ind') in eind. injection eind as <-.
  destruct (compile_quotient_spine_cons _ _ _ espine) as [n1' [spine1 [-> [_ e1]]]].
  destruct (compile_quotient_spine_cons _ _ _ e1) as [n2' [spine2 [-> [_ e2]]]].
  destruct (compile_quotient_spine_cons _ _ _ e2) as [n3' [spine3 [-> [_ e3]]]].
  destruct (compile_quotient_spine_cons _ _ _ e3) as [n4' [spine4 [-> [en4 e4]]]].
  destruct (compile_quotient_spine_cons _ _ _ e4) as [n5' [args' [-> [en5 eargs]]]].
  destruct (compile_quotient_annot _ _ en4) as [en4arg _].
  destruct (compile_quotient_annot _ _ en5) as [en5arg _].
  rewrite etranslated_constructor in en5arg. injection en5arg as earg.
  destruct (translate_fixpoints_mkApps_inv _ _ _ _ _ ereduct)
    as [method' [reduct_args' [emethod [ereduct_args ->]]]].
  rewrite en4arg in emethod. injection emethod as <-.
  destruct (compile_quotient_spine_cons _ _ _ ereduct_args) as [fa' [args'' [-> [efa eargs']]]].
  rewrite eargs in eargs'. injection eargs' as <-.
  destruct (compile_quotient_annot _ _ efa) as [efaarg _].
  rewrite hfa, em3 in efaarg. injection efaarg as efaarg.
  eexists _, _, T'. repeat split; try eassumption.
  eapply conv_quot_ind with (decl := ind_decl) (decl' := mk_decl)
    (mk := mk) (u' := u') (m1 := m1') (m2 := m2') (m3 := m3') (Tq := Tq'); try eassumption.
  - now rewrite <- earg, econstructor.
  - symmetry. exact efaarg.
  - now rewrite <- earg.
Qed.
End Quotients.

(** * Constructor irrelevance *)

Section ConstructorIrrelevance.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
  (env : translated_declarations (translate_fixpoints compile_tFix) Σ Σ').
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target compile_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target compile_tFix Σ').
Context (lift_ok : compile_tFix_lift compile_tFix Σ')
  (subst_ok : compile_tFix_subst compile_tFix Σ')
  (inst_ok : compile_tFix_instance compile_tFix Σ').

Local Lemma compile_inductive_variance md md' :
  translate_mutual_inductive_body f md = Some md' ->
  md.(ind_variance) = md'.(ind_variance).
Proof.
  unfold translate_mutual_inductive_body.
  destruct (translate_context f md.(ind_params)),
    (translate_list (translate_one_inductive_body f) md.(ind_bodies)); try discriminate.
  now intros [= <-].
Qed.

Lemma translate_conv_Construct_irr Γ ind k u u' pars pars' fields fields' md id cd v T :
  All_local_env (lift_typing1 Pt) Γ ->
  declared_constructor Σ.1 (ind, k) md id cd ->
  md.(ind_variance) = Some v ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  consistent_instance_ext Σ md.(ind_universes) u' ->
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  #|pars| = md.(ind_npars) -> #|pars'| = md.(ind_npars) ->
  Pt Γ (tConstruct ind k u (pars ++ fields)) T ->
  Pt Γ (tConstruct ind k u' (pars' ++ fields')) T ->
  conv_ctx_inst Pc Γ (pars ++ fields) (pars ++ fields')
    (List.rev (cstr_telescope ind md cd u)) ->
  Pc Γ (tConstruct ind k u (pars ++ fields)) (tConstruct ind k u' (pars' ++ fields')) T.
Proof.
  intros hΓ hd hv hu hu' hcmp hn hn' ih_first ih_second hwalk Γ' eΓ.
  destruct (compile_declared_constructor _ _ _ wfΣ env _ _ _ _ _ hd)
    as [md' [id' [cd' [hd' [hm [hi hc]]]]]].
  destruct (compile_inductive_parameters _ _ _ _ hm) as [_ [eu en]].
  pose proof (translate_context_rev _ _ _
    (compile_cstr_telescope _ _ inst_ok ind _ _ _ _ u hm hc)) as et.
  destruct (translate_conv_ctx_inst _ _ lift_ok subst_ok _ _ _ _ _ _ eΓ et hwalk)
    as [first_args [compared_args [e_first_args [e_compared_args target_walk]]]].
  destruct (translate_list_app_inv _ _ _ _ e_first_args)
    as [first_pars [first_fields [-> [e_first_pars e_first_fields]]]].
  destruct (translate_list_app_inv _ _ _ _ e_compared_args)
    as [compared_pars [second_fields [-> [e_compared_pars e_second_fields]]]].
  rewrite e_first_pars in e_compared_pars. injection e_compared_pars as <-.
  destruct (ih_first _ eΓ) as [first_constructor [target_type [e_first [eT t_first]]]].
  cbn [translate_fixpoints] in e_first. rewrite e_first_args in e_first. injection e_first as <-.
  destruct (ih_second _ eΓ) as [second_constructor [target_type' [e_second [eT' t_second]]]].
  rewrite eT in eT'. injection eT' as <-.
  cbn [translate_fixpoints] in e_second.
  destruct (translate_list f (pars' ++ fields')) as [second_args|] eqn:e_second_args; try discriminate.
  injection e_second as <-.
  destruct (translate_list_app_inv _ _ _ _ e_second_args)
    as [second_pars [translated_fields [-> [e_second_pars e_translated_fields]]]].
  rewrite e_second_fields in e_translated_fields. injection e_translated_fields as <-.
  exists (tConstruct ind k u (first_pars ++ first_fields)),
    (tConstruct ind k u' (second_pars ++ second_fields)), target_type.
  split; [cbn [translate_fixpoints]; now rewrite e_first_args|].
  split; [cbn [translate_fixpoints]; now rewrite e_second_args|]. split; [exact eT|].
  eapply conv_Construct_irr; [|exact hd'| | | | | | |exact t_first|exact t_second|exact target_walk].
  - exact (translate_local_env_at _ _ _ _ hΓ eΓ).
  - rewrite <- (compile_inductive_variance _ _ hm). exact hv.
  - rewrite <- eu. eapply compile_consistent_instance; eassumption.
  - rewrite <- eu. eapply compile_consistent_instance; eassumption.
  - rewrite (compile_global_ext_constraints _ _ _ env). exact hcmp.
  - now rewrite <- en, <- (translate_list_length _ _ _ e_first_pars).
  - now rewrite <- en, <- (translate_list_length _ _ _ e_second_pars).
Qed.
End ConstructorIrrelevance.

(** * Rejection of source cofixpoints *)

Section CofixRejection.
Context {cf : checker_flags} {gc_source : GuardChecker} {Σ : global_env_ext}.
Context (reject_cofix : forall Γ defs, @cofix_guard gc_source Σ Γ defs -> False).
Local Abbreviation Src := (@typing cf gc_source Σ).

Lemma reject_typed_cofix Γ defs idx T : Src Γ (tCoFix defs idx) T -> False.
Proof.
  intro ht. depind ht; eauto.
Qed.

Local Lemma typing_app_head Γ na dom_sort cod_sort dom cod head arg T :
  Src Γ (tApp na dom_sort cod_sort dom cod head arg) T ->
  ∑ A, Src Γ head A.
Proof.
  intro ht. depind ht; eauto.
Qed.

Local Lemma reject_typed_cofix_spine Γ defs idx args T :
  Src Γ (mkApps (tCoFix defs idx) args) T -> False.
Proof.
  revert T. induction args as [|arg args ih] using rev_ind; intros T ht.
  - exact (reject_typed_cofix _ _ _ _ ht).
  - rewrite mkApps_app in ht. cbn in ht.
    destruct (typing_app_head _ _ _ _ _ _ _ _ _ ht) as [A hA].
    exact (ih _ hA).
Qed.

Lemma reject_typed_cofix_projection Γ p u pars s defs idx args T :
  Src Γ (tProj p u pars s (mkApps (tCoFix defs idx) args)) T -> False.
Proof.
  intro ht. pose proof reject_typed_cofix_spine as reject_spine.
  depind ht; eauto.
Qed.

Lemma reject_typed_cofix_case Γ ci predicate defs idx args branches T :
  Src Γ (tCase ci predicate (mkApps (tCoFix defs idx) args) branches) T -> False.
Proof.
  intro ht. pose proof reject_typed_cofix_spine as reject_spine.
  depind ht; eauto.
Qed.
End CofixRejection.

(** * Arity raising *)

Section ArityConversion.
Context {cf : checker_flags} {gc_source gc_target : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext).
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target compile_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target compile_tFix Σ').

Lemma translate_conv_UpA Γ T U s t g h sU :
  use_cumulativity = true ->
  @typing cf gc_source Σ Γ (tUpA T s g) (arity_up T s) ->
  Pt Γ (tUpA T s g) (arity_up T s) ->
  Pt Γ (tUpA U t h) (arity_up T s) ->
  Pc Γ T U (tSort sU) ->
  eq_sort Σ' s t ->
  Pc Γ g h T ->
  Pc Γ (tUpA T s g) (tUpA U t h) (arity_up T s).
Proof.
  intros cumulative hsource ihg ihh ihTU hsort ihgh Γ' eΓ.
  destruct (typing_tUpA_arity hsource) as [sT hconcl].
  destruct (ihTU _ eΓ) as [T' [U' [S' [eT [eU [eS hTU]]]]]].
  change (Some (tSort sU) = Some S') in eS. injection eS as <-.
  destruct (ihgh _ eΓ) as [g' [h' [V' [eg [eh [eV hgh]]]]]].
  rewrite eT in eV. injection eV as <-.
  pose proof (translate_arity_up _ _ _ _ _ s hconcl eT) as earity.
  assert (eUpg : f (tUpA T s g) = Some (tUpA T' s g')).
  { cbn [translate_fixpoints]. now rewrite eT, eg. }
  assert (eUph : f (tUpA U t h) = Some (tUpA U' t h')).
  { cbn [translate_fixpoints]. now rewrite eU, eh. }
  exists (tUpA T' s g'), (tUpA U' t h'), (arity_up T' s).
  split; [exact eUpg|]. split; [exact eUph|]. split; [exact earity|].
  eapply conv_UpA; [exact cumulative| | |exact hTU|exact hsort|exact hgh].
  - eapply translated_typing_at; eassumption.
  - eapply translated_typing_at; eassumption.
Qed.

Context (lift_ok : compile_tFix_lift compile_tFix Σ')
  (subst_ok : compile_tFix_subst compile_tFix Σ').

Local Lemma translate_up_at T T' s s' g g' :
  arity_concl T = Some s ->
  f T = Some T' ->
  f g = Some g' ->
  f (up_at T s' g) = Some (up_at T' s' g').
Proof.
  destruct T; cbn [arity_concl]; try discriminate.
  - intros _ eT eg. injection eT as <-. cbn [up_at translate_fixpoints]. now rewrite eg.
  - intros _ eT eg.
    cbn [translate_fixpoints] in eT.
    destruct (f T1) eqn:eA, (f T2) eqn:eB; try discriminate.
    injection eT as <-. cbn [up_at translate_fixpoints]. now rewrite eA, eB, eg.
Qed.

Lemma translate_conv_upA_beta Γ na sA sB A B na_arity sA_arity sB_arity A_arity B_arity s s' g a :
  use_cumulativity = true ->
  let arity := tProd na_arity sA_arity sB_arity A_arity B_arity in
  let head := tUpA arity s' g in
  let redex := tApp na sA sB A B head a in
  let reduct := up_at (B_arity {0 := a}) s' (tApp na_arity sA_arity sB_arity A_arity B_arity g a) in
  lift_typing1 Pt Γ (j_vass_s na A sA) ->
  Pt (Γ ,, vass na sA A) B (tSort sB) ->
  Pt Γ a A ->
  arity_concl B_arity = Some s ->
  Pt Γ head (tProd na sA sB A B) ->
  Pt Γ reduct (B {0 := a}) ->
  Pc Γ redex reduct (B {0 := a}).
Proof.
  cbv zeta.
  intros cumulative ihA ihB iha hconcl ihhead ihreduct Γ' eΓ.
  destruct (translate_assumption _ _ _ _ _ _ _ eΓ ihA) as [A' [eA hA]].
  pose proof (translate_vass _ _ Γ Γ' na sA A A' eΓ eA) as eΓA.
  destruct (ihB _ eΓA) as [B' [S' [eB [eS hB]]]].
  change (Some (tSort sB) = Some S') in eS. injection eS as <-.
  destruct (iha _ eΓ) as [a' [T' [ea [eT ha]]]].
  rewrite eA in eT. injection eT as <-.
  destruct (ihhead _ eΓ) as [head' [U' [ehead [eU hhead]]]].
  cbn [translate_fixpoints] in eU. rewrite eA, eB in eU. injection eU as <-.
  cbn [translate_fixpoints] in ehead.
  destruct (f A_arity) as [A_arity'|] eqn:eA_arity,
    (f B_arity) as [B_arity'|] eqn:eB_arity,
    (f g) as [g'|] eqn:eg; try discriminate.
  injection ehead as <-.
  assert (ea_list : translate_list f [a] = Some [a']).
  { unfold translate_list. cbn [map map_option_out]. now rewrite ea. }
  pose proof (translate_fixpoints_subst _ _ subst_ok lift_ok _ _ ea_list B 0 B' eB) as eresult.
  pose proof (translate_fixpoints_subst _ _ subst_ok lift_ok _ _ ea_list B_arity 0 B_arity' eB_arity) as esub.
  pose proof (translate_arity_concl _ _ _ _ _ hconcl eB_arity) as hconcl'.
  assert (ereduct : f (up_at (B_arity {0 := a}) s'
      (tApp na_arity sA_arity sB_arity A_arity B_arity g a)) =
    Some (up_at (B_arity' {0 := a'}) s'
      (tApp na_arity sA_arity sB_arity A_arity' B_arity' g' a'))).
  { eapply translate_up_at; [now apply subst_arity_concl|exact esub|].
    cbn [translate_fixpoints]. now rewrite eA_arity, eB_arity, eg, ea. }
  exists (tApp na sA sB A' B' (tUpA (tProd na_arity sA_arity sB_arity A_arity' B_arity') s' g') a'),
    (up_at (B_arity' {0 := a'}) s' (tApp na_arity sA_arity sB_arity A_arity' B_arity' g' a')),
    (B' {0 := a'}).
  split.
  - cbn [translate_fixpoints]. now rewrite eA, eB, eA_arity, eB_arity, eg, ea.
  - split; [exact ereduct|]. split; [exact eresult|].
    eapply conv_upA_beta; [exact cumulative|exact hA|exact hB|exact ha|exact hconcl'|exact hhead|].
    eapply translated_typing_at; [exact eΓ|exact ereduct|exact eresult|exact ihreduct].
Qed.
End ArityConversion.

(** * Congruence of compiled fixpoints *)

Section FixpointCongruenceRule.
Context {cf : checker_flags} {gc_source gc_target : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext)
  (env : translated_declarations (translate_fixpoints compile_tFix) Σ Σ')
  (spec : FixpointCompilationSpecification cf gc_source gc_target compile_tFix Σ Σ').
Context (lift_ok : compile_tFix_lift compile_tFix Σ').
Local Abbreviation Src := (@typing cf gc_source Σ).
Local Abbreviation Pt := (@translated_typing cf gc_target compile_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target compile_tFix Σ').
Local Abbreviation Head := (@compiled_fixpoint_head cf gc_source gc_target compile_tFix Σ Σ').
Local Abbreviation TPack := (fun Γ t T =>
  (Src Γ t T × @typing_compilation_motive cf gc_source gc_target compile_tFix Σ Σ' Γ t T)%type).
Local Abbreviation CPack := (fun Γ t u T =>
  (@convSpec0 cf gc_source (@typing cf gc_source) Σ Γ t u T × Pc Γ t u T)%type).
Local Lemma compile_fixpoint_head_from_pack Γ defs i d :
  nth_error defs i = Some d ->
  All_local_env (lift_typing1 TPack) Γ ->
  @fix_guard gc_source Σ Γ defs ->
  All (on_def_type (lift_typing1 TPack) Γ) defs ->
  All (on_def_body (lift_typing1 TPack) (fix_context defs) Γ) defs ->
  All_local_env (lift_typing1 TPack) (Γ ,,, fix_context defs) ->
  wf_fixpoint Σ defs ->
  (@typed_fixpoint_block cf gc_source Σ Γ defs × Head Γ (tFix defs i)).
Proof.
  intros hindex hΓ hguard htypes hbodies hfixctx hshape.
  assert (hsrc : @typed_fixpoint_block cf gc_source Σ Γ defs).
  { constructor; try assumption.
    - exact (wfl_conj_fst hΓ).
    - apply All_def_type_c_of. eapply All_impl; [exact htypes|].
      intros def. apply lt_conj_fst.
    - apply All_def_body_c_of. eapply All_impl; [exact hbodies|].
      intros def. apply lt_conj_fst. }
  assert (target_binder : forall Δ j, lift_typing1 TPack Δ j -> lift_typing1 Pt Δ j).
  { intros Δ j h. eapply lift_typing_impl; [exact h|].
    intros term ty [_ ih]. exact ih.1. }
  split; [exact hsrc|].
  enough (@typing_compilation_motive cf gc_source gc_target compile_tFix Σ Σ' Γ (tFix defs i) d.(dtype))
    as compiled by exact compiled.2.
  eapply (compile_type_Fix _ _ _ spec lift_ok); try eassumption.
  - eapply All_local_env_impl; [exact hΓ|exact target_binder].
  - eapply All_local_env_impl; [exact hfixctx|exact target_binder].
  - eapply All_impl; [exact htypes|]. intros def. apply target_binder.
  - eapply All_impl; [exact hbodies|]. intros def. apply target_binder.
Qed.

Context {pc : PositivityCriterion} {stable : @PositivityStable pc}
  {gcc_target : @GuardCheckerCorrect cf gc_target}
  (wfΣ' : @wf pc cf gc_target Σ'.1).
Lemma compile_conv_Fix_rule Γ defs other_defs i d :
  nth_error defs i = Some d ->
  All_local_env (lift_typing1 TPack) Γ ->
  @fix_guard gc_source Σ Γ defs ->
  @fix_guard gc_source Σ Γ other_defs ->
  All (on_def_type (lift_typing1 TPack) Γ) defs ->
  All (on_def_body (lift_typing1 TPack) (fix_context defs) Γ) defs ->
  All (on_def_type (lift_typing1 TPack) Γ) other_defs ->
  All (on_def_body (lift_typing1 TPack) (fix_context other_defs) Γ) other_defs ->
  All_local_env (lift_typing1 TPack) (Γ ,,, fix_context defs) ->
  All_local_env (lift_typing1 TPack) (Γ ,,, fix_context other_defs) ->
  wf_fixpoint Σ defs ->
  wf_fixpoint Σ other_defs ->
  conv_mfixpoint CPack (eq_sort Σ) Γ defs other_defs ->
  Pc Γ (tFix defs i) (tFix other_defs i) d.(dtype).
Proof.
  intros hindex hΓ hguard other_guard htypes hbodies other_types other_bodies
    hfixctx other_fixctx hshape other_shape hconv.
  destruct (All2_nth_error_Some _ _ hconv hindex) as [other_def [other_index _]].
  destruct (compile_fixpoint_head_from_pack _ _ _ _ hindex hΓ hguard htypes hbodies
    hfixctx hshape) as [hsrc hhead].
  destruct (compile_fixpoint_head_from_pack _ _ _ _ other_index hΓ other_guard
    other_types other_bodies other_fixctx other_shape)
    as [other_src other_head].
  eapply (translate_conv_Fix _ _ _ env spec lift_ok wfΣ'); try eassumption.
  eapply conv_mfixpoint_impl; [exact hconv|]. intros Δ t u T [_ ih]. exact ih.
Qed.
End FixpointCongruenceRule.

(** * Inductive universe lifting *)

(** The syntactic fragment read by the movability tests, after erasing
    annotations. In particular a fixpoint can occur in an ignored
    annotation but cannot contribute to one of these shapes. *)
Inductive movable_erasure : term -> Prop :=
| movable_rel n : movable_erasure (tRel n)
| movable_sort s : movable_erasure (tSort s)
| movable_const c u : movable_erasure (tConst c u)
| movable_prod na sA sB A B :
    movable_erasure A -> movable_erasure B -> movable_erasure (tProd na sA sB A B)
| movable_app na sA sB A B h a :
    movable_erasure h -> movable_erasure a -> movable_erasure (tApp na sA sB A B h a)
| movable_ind i u args :
    Forall movable_erasure args -> movable_erasure (tInd i u args)
| movable_construct i k u :
    movable_erasure (tConstruct i k u []).

#[local] Hint Constructors movable_erasure Forall : core.

Section Erasure.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ' : global_env_ext).
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').

Local Lemma compile_movable_erasure_list xs ys :
  All (fun t => forall t', f t = Some t' -> movable_erasure (ea t) -> ea t = ea t') xs ->
  translate_list f xs = Some ys ->
  Forall movable_erasure (map ea xs) ->
  map ea xs = map ea ys.
Proof.
  intros hall ht. apply translate_list_as_All2 in ht.
  induction ht; [reflexivity|]. cbn in *.
  inversion hall as [|? ? hhead htail]; subst.
  intros hx. inversion hx as [|? ? hx' hxs']; subst.
  f_equal; [exact (hhead _ r hx')|now apply IHht].
Qed.

Local Ltac decompose_translation :=
  repeat match goal with
  | [ h : (let* x := ?a in _) = Some _ |- _ ] =>
    let e := fresh "e" in destruct a eqn:e; cbv beta iota in h; try discriminate h
  | [ h : option_map _ ?a = Some _ |- _ ] =>
    let e := fresh "e" in destruct a eqn:e; cbn [option_map] in h; try discriminate h
  end;
  match goal with h : Some _ = Some _ |- _ => injection h as <- end.

Local Lemma compile_movable_erasure t t' :
  f t = Some t' -> movable_erasure (ea t) -> ea t = ea t'.
Proof.
  revert t'.
  apply (term_forall_list_ind
    (fun t => forall t', f t = Some t' -> movable_erasure (ea t) -> ea t = ea t')).
  all: intros; cbn [erase_annotations] in *; cbn [translate_fixpoints] in *.
  all: try solve [match goal with h : movable_erasure _ |- _ => inversion h end].
  all: try solve [decompose_translation; reflexivity].
  all: try solve [decompose_translation; cbn [erase_annotations];
      match goal with h : movable_erasure _ |- _ => inversion h; subst end;
      f_equal; eauto using compile_movable_erasure_list].
  all: try solve [decompose_translation; cbn [erase_annotations]; eauto].
  match goal with h : movable_erasure _ |- _ => inversion h end.
  destruct args; [|discriminate].
  decompose_translation.
  match goal with h : translate_list _ [] = Some _ |- _ => inversion h end.
  reflexivity.
Qed.

Local Lemma first_order_erasure k t :
  first_order k t = true -> movable_erasure t.
Proof.
  destruct t; cbn [first_order]; try discriminate; auto.
  all: match goal with |- _ -> movable_erasure (tInd _ _ ?args) => destruct args; auto; discriminate
    | |- _ -> movable_erasure (tConstruct _ _ _ ?args) => destruct args; auto; discriminate end.
Qed.

Local Lemma entry_movable_erasure pre t :
  entry_movable pre t = true -> movable_erasure (ea t).
Proof.
  intros h. apply entry_movable_inv in h as [[[ [s ->] | [j [s [-> _]]]]
    | [na [sa [sb [j [s [s' [-> _]]]]]]]] | h]; auto.
  destruct h as [[h _]]. exact (first_order_erasure _ _ h).
Qed.

Local Lemma is_rels_erasure k n args :
  is_rels k n args = true -> Forall movable_erasure args.
Proof.
  revert n. induction args as [|a args ih]; [destruct n; cbn; auto|].
  intros [|n]; cbn; [destruct a; discriminate|].
  destruct a; try discriminate. intros h.
  apply andb_true_iff in h as [_ h]. constructor; [constructor|exact (ih n h)].
Qed.

Local Lemma field_ok_erasure own i md k ty :
  field_ok own i md k ty = true -> movable_erasure (ea ty).
Proof.
  unfold field_ok, field_atom, arity_field_ok, own_occurrence.
  intros h. apply orb_true_iff in h as [h|h].
  - apply orb_true_iff in h as [h|h].
    + apply orb_true_iff in h as [h|h].
      * exact (first_order_erasure _ _ h).
      * destruct (ea ty); try discriminate; auto.
    + destruct (ea ty); cbn in h; try discriminate.
      destruct t3; try discriminate.
      apply andb_true_iff in h as [h _].
      apply andb_true_iff in h as [h _].
      constructor; [constructor|exact (first_order_erasure _ _ h)].
  - destruct (ea ty); try solve [auto]; cbn in h; try discriminate.
    all: destruct own; cbn in h; try discriminate.
    repeat apply andb_true_iff in h as [_ h].
    constructor. exact (is_rels_erasure _ _ _ h).
Qed.

Local Lemma index_ok_erasure md k t :
  index_ok md k t = true -> movable_erasure (ea t).
Proof.
  unfold index_ok. intros h. apply orb_true_iff in h as [h|h].
  - exact (first_order_erasure _ _ h).
  - destruct (ea t); try discriminate; auto.
Qed.

Local Definition has_body (d : context_decl) := match d.(decl_body) with Some _ => true | None => false end.

Local Lemma translate_decl_shape d d' :
  translate_decl f d = Some d' ->
  (f d.(decl_type) = Some d'.(decl_type)) ×
  (has_body d = has_body d').
Proof.
  destruct d as [na [body|] ty sort]; unfold translate_decl;
    cbn [translate_optional decl_type decl_body decl_name].
  - destruct (f ty) eqn:hty, (f body); try discriminate.
    intros h. injection h as <-. now split.
  - destruct (f ty) eqn:hty; try discriminate.
    intros h. injection h as <-. now split.
Qed.

Local Definition decl_shape d := (has_body d, ea d.(decl_type)).

Local Lemma compile_movable_tel pre Γ Γ' :
  translate_context f Γ = Some Γ' ->
  movable_tel pre Γ = true ->
  map decl_shape Γ = map decl_shape Γ' /\ movable_tel pre Γ' = true.
Proof.
  unfold translate_context. intros ht. apply translate_list_as_All2 in ht.
  revert pre. induction ht as [|d d' Γ Γ' hd hΓ ih]; intros pre h; cbn in *; auto.
  apply andb_true_iff in h as [hhead htail].
  destruct (translate_decl_shape _ _ hd) as [hty hbody].
  pose proof hbody as hbody_eq. unfold has_body in hbody_eq.
  destruct (decl_body d), (decl_body d'); try discriminate.
  pose proof (compile_movable_erasure _ _ hty (entry_movable_erasure _ _ hhead)) as he.
  specialize (ih _ htail) as [htel hm].
  unfold decl_shape in *. cbn [map]. rewrite hbody, he, htel.
  split; [reflexivity|]. apply andb_true_iff; split.
  - rewrite <- (entry_movable_ea _ _ _ he). exact hhead.
  - now rewrite <- he.
Qed.
Local Lemma field_ok_ea own i md md' k ty ty' :
  #|md.(ind_params)| = #|md'.(ind_params)| ->
  map (fun d => ea d.(decl_type)) md.(ind_params) =
    map (fun d => ea d.(decl_type)) md'.(ind_params) ->
  md.(ind_universes) = md'.(ind_universes) ->
  ea ty = ea ty' ->
  field_ok own i md k ty = field_ok own i md' k ty'.
Proof.
  intros hlen hparams hu he.
  unfold field_ok, arity_field_ok, own_occurrence.
  rewrite !he. destruct (ea ty'); try reflexivity.
  all: try (destruct t3; try reflexivity).
  all: rewrite ?hu, ?hlen, <- ?nth_error_map, ?hparams; reflexivity.
Qed.

Local Lemma index_ok_ea md md' k ty ty' :
  map (fun d => ea d.(decl_type)) md.(ind_params) =
    map (fun d => ea d.(decl_type)) md'.(ind_params) ->
  ea ty = ea ty' ->
  index_ok md k ty = index_ok md' k ty'.
Proof.
  intros hparams he. unfold index_ok, other_entry; rewrite he.
  destruct (ea ty'); try reflexivity.
  pose proof (f_equal (fun xs => nth_error xs (n-k)) hparams) as h.
  cbn beta in h. rewrite !nth_error_map in h.
  destruct (nth_error (ind_params md) (n-k)), (nth_error (ind_params md') (n-k));
    cbn in h |- *; try discriminate; auto.
  now injection h as ->.
Qed.

Local Lemma compile_fields_ok own i md md' k Γ Γ' :
  #|md.(ind_params)| = #|md'.(ind_params)| ->
  map (fun d => ea d.(decl_type)) md.(ind_params) =
    map (fun d => ea d.(decl_type)) md'.(ind_params) ->
  md.(ind_universes) = md'.(ind_universes) ->
  translate_context f Γ = Some Γ' ->
  fields_ok own i md k Γ = true ->
  fields_ok own i md' k Γ' = true.
Proof.
  intros hlen hparams hu hΓ. unfold translate_context in hΓ.
  apply translate_list_as_All2 in hΓ.
  revert k. induction hΓ as [|d d' Γ Γ' hd hΓ ih]; intros k h; [reflexivity|].
  cbn in h |- *. apply andb_true_iff in h as [hhead htail].
  destruct (translate_decl_shape _ _ hd) as [hty hbody].
  unfold has_body in hbody.
  destruct (decl_body d), (decl_body d'); try discriminate.
  pose proof (compile_movable_erasure _ _ hty (field_ok_erasure _ _ _ _ _ hhead)) as he.
  rewrite <- (field_ok_ea _ _ _ _ _ _ _ hlen hparams hu he), hhead.
  apply ih; exact htail.
Qed.

Local Lemma compile_ctor_movable own i md md' cd cd' :
  #|md.(ind_params)| = #|md'.(ind_params)| ->
  map (fun d => ea d.(decl_type)) md.(ind_params) =
    map (fun d => ea d.(decl_type)) md'.(ind_params) ->
  md.(ind_universes) = md'.(ind_universes) ->
  translate_constructor_body f cd = Some cd' ->
  ctor_movable own i md cd = true ->
  ctor_movable own i md' cd' = true.
Proof.
  intros hlen hparams hu hc hm.
  destruct (compile_constructor_fields _ _ _ _ hc) as [hargs [hidx _]].
  unfold ctor_movable in *. apply andb_true_iff in hm as [hfields hindices].
  apply andb_true_iff; split.
  - eapply compile_fields_ok; eauto using translate_context_rev.
  - pose proof (translate_list_length _ _ _ hargs) as hl.
    rewrite <- hl.
    set (k := #|cstr_args cd|) in *.
    apply translate_list_as_All2 in hidx.
    induction hidx as [|t t' xs xs' ht hxs ih]; cbn in *; auto.
    apply andb_true_iff in hindices as [hhead htail].
    pose proof (compile_movable_erasure _ _ ht (index_ok_erasure _ _ _ hhead)) as he.
    rewrite <- (index_ok_ea _ _ _ _ _ hparams he), hhead. now apply ih.
Qed.

Local Lemma map_decl_shape_split Γ Δ Γ' Δ' :
  #|Γ| = #|Γ'| ->
  map decl_shape (Γ ++ Δ) = map decl_shape (Γ' ++ Δ') ->
  map decl_shape Γ = map decl_shape Γ' /\ map decl_shape Δ = map decl_shape Δ'.
Proof.
  revert Γ'. induction Γ as [|d Γ ih]; intros [|d' Γ'] hlen h; try discriminate.
  - split; auto.
  - injection h as hb hty ht.
    destruct (ih _ (Nat.succ_inj _ _ hlen) ht) as [hΓ hΔ].
    split; [cbn [map]; f_equal; [unfold decl_shape; now rewrite hb, hty|exact hΓ]|exact hΔ].
Qed.

Local Lemma translate_ind_movable_flags md md' id id' :
  translate_mutual_inductive_body f md = Some md' ->
  translate_one_inductive_body f id = Some id' ->
  md.(ind_finite) = md'.(ind_finite) /\ eta_record id = eta_record id'.
Proof.
  intros hm hi. split.
  - unfold translate_mutual_inductive_body in hm. decompose_translation; reflexivity.
  - destruct (translate_case_metadata _ _ _ _ hi) as [_ h]. exact h.
Qed.
Local Definition own_shape (shape : bool * term) : bool :=
  if fst shape then false else
  match snd shape with
  | tSort _ => true
  | tInd _ uj [] => closedu_instance 0 uj
  | _ => false
  end.

Local Definition other_shape (shape : bool * term) : bool :=
  match snd shape with
  | tSort _ => false
  | tProd _ _ _ (tRel _) (tSort _) => false
  | _ => true
  end.

Local Lemma own_shape_params Γ :
  forallb own_shape (map decl_shape Γ) =
  forallb (fun d => match d.(decl_body) with
                    | Some _ => false | None => own_entry d.(decl_type) end) Γ.
Proof.
  rewrite forallb_map. apply forallb_ext. intros d.
  unfold own_shape, decl_shape, has_body, own_entry. cbn.
  now destruct (decl_body d).
Qed.

Lemma translate_ind_movable i md md' id id' :
  translate_mutual_inductive_body f md = Some md' ->
  translate_one_inductive_body f id = Some id' ->
  ind_movable i md id = true ->
  ind_movable i md' id' = true.
Proof.
  intros hmd hid hm.
  destruct (compile_inductive_parameters _ _ _ _ hmd) as [hp [hu hnpars]].
  destruct (compile_inductive_component _ _ _ _ hid) as [hi [hc [hprojs _]]].
  destruct (translate_ind_movable_flags _ _ _ _ hmd hid) as [hf he].
  unfold ind_movable in *.
  rewrite <- hf, <- he.
  destruct (eta_record id), (isCoFinite (ind_finite md)), (ind_projs id);
    try discriminate.
  apply translate_list_as_All2 in hprojs. inversion hprojs; subst.
  repeat rewrite andb_true_iff in hm |- *.
  destruct hm as [[htel hother] hctors].
  pose proof (translate_context_app _ _ _ _ _ hp hi) as hpi.
  pose proof (translate_context_rev _ _ _ hpi) as hr.
  destruct (compile_movable_tel _ _ _ hr htel) as [hshape htelt].
  pose proof (translate_list_length _ _ _ hp) as hplen.
  pose proof (translate_list_length _ _ _ hi) as hilen.
  unfold app_context in hshape.
  rewrite !map_rev in hshape. apply (f_equal (@List.rev _)) in hshape.
  rewrite !List.rev_involutive in hshape.
  destruct (map_decl_shape_split _ _ _ _ hilen hshape) as [hishape hpshape].
  pose proof (f_equal (map (@snd bool term)) hpshape) as hparams.
  rewrite !map_map in hparams.
  change (map (fun d => ea d.(decl_type)) (ind_params md) =
          map (fun d => ea d.(decl_type)) (ind_params md')) in hparams.
  split.
  - split; [exact htelt|].
    change (forallb (fun d => other_shape (decl_shape d)) (ind_indices id')).
    rewrite <- forallb_map, <- hishape, forallb_map. exact hother.
  - assert (hown : own_params md id = own_params md' id').
    { unfold own_params.
      destruct (ind_indices id), (ind_indices id'); try discriminate; auto.
      rewrite <- !own_shape_params.
      now rewrite hpshape. }
    rewrite <- hown.
    apply translate_list_as_All2 in hc.
    induction hc as [|cd cd' xs xs' ht hxs ih]; cbn in *; auto.
    apply andb_true_iff in hctors as [hhead htail].
    rewrite (compile_ctor_movable _ _ _ _ _ _ hplen hparams hu ht hhead).
    now apply ih.
Qed.
End Erasure.

Section InductiveConversion.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext) (wfΣ : @wf pc cf gc_source Σ.1)
  (env : translated_declarations (translate_fixpoints compile_tFix) Σ Σ').
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target compile_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target compile_tFix Σ').
Context (lift_ok : compile_tFix_lift compile_tFix Σ')
  (subst_ok : compile_tFix_subst compile_tFix Σ')
  (inst_ok : compile_tFix_instance compile_tFix Σ').

Local Lemma translate_up_shape t u t' u' :
  f t = Some t' -> f u = Some u' -> up_shape t u -> up_shape t' u'.
Proof.
  intros ht hu h. destruct h; cbn [translate_fixpoints] in hu.
  - rewrite ht in hu. injection hu as <-. constructor.
  - rewrite ht in hu. injection hu as <-. constructor.
  - rewrite ht in hu.
    match type of hu with context [f ?T] => destruct (f T) end; try discriminate.
    injection hu as <-. constructor.
Qed.

Local Lemma translate_up_shapes ts us ts' us' :
  translate_list f ts = Some ts' ->
  translate_list f us = Some us' ->
  All2 up_shape ts us -> All2 up_shape ts' us'.
Proof.
  intros ht hu h. apply translate_list_as_All2 in ht, hu.
  revert ts' us' ht hu.
  induction h; intros ts' us' ht hu; inversion ht; inversion hu; subst; constructor.
  - eapply translate_up_shape; eassumption.
  - eapply IHh; eassumption.
Qed.

Lemma translate_conv_up_Ind Γ i u u' args args' md id v s' :
  use_cumulativity = true ->
  All_local_env (lift_typing1 Pt) Γ ->
  declared_inductive Σ.1 i md id ->
  md.(ind_variance) = Some v ->
  ind_movable i md id = true ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  consistent_instance_ext Σ md.(ind_universes) u' ->
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  ctx_inst Pt Γ args (List.rev (ind_telescope md id u)) ->
  ctx_inst Pt Γ args' (List.rev (ind_telescope md id u')) ->
  All2 up_shape args args' ->
  wf_sort Σ s' ->
  leq_sort (global_ext_constraints Σ) (id.(ind_sort)@[u]) s' ->
  eq_sort Σ (id.(ind_sort)@[u']) s' ->
  Pc Γ (tUp (id.(ind_sort)@[u]) s' (tInd i u args)) (tInd i u' args') (tSort s').
Proof.
  intros cumulative hΓ hd hv hm hu hu' hcmp hargs hargs' hshape hw hs hs' Γ' eΓ.
  destruct (compile_declared_inductive _ _ _ wfΣ env _ _ _ hd)
    as [md' [id' [hd' [emd eid]]]].
  destruct (compile_inductive_parameters _ _ _ _ emd) as [_ [eu _]].
  destruct (compile_inductive_component _ _ _ _ eid) as [_ [_ [_ [es _]]]].
  assert (ev : md.(ind_variance) = md'.(ind_variance)).
  { unfold translate_mutual_inductive_body in emd.
    destruct (translate_context f md.(ind_params)),
      (translate_list (translate_one_inductive_body f) md.(ind_bodies)); try discriminate.
    now injection emd as <-. }
  assert (et : forall inst, translate_context f (List.rev (ind_telescope md id inst)) =
                  Some (List.rev (ind_telescope md' id' inst))).
  { intros inst. apply translate_context_rev. now apply compile_ind_telescope. }
  destruct (translate_ctx_inst _ _ lift_ok subst_ok _ _ _ _ _ eΓ (et u) hargs)
    as [ts [ets ht]].
  destruct (translate_ctx_inst _ _ lift_ok subst_ok _ _ _ _ _ eΓ (et u') hargs')
    as [us [eus htu]].
  exists (tUp (id.(ind_sort)@[u]) s' (tInd i u ts)), (tInd i u' us), (tSort s').
  split; [cbn [translate_fixpoints]; now rewrite ets|].
  split; [cbn [translate_fixpoints]; now rewrite eus|]. split; [reflexivity|].
  rewrite es.
  eapply conv_up_Ind; [exact cumulative| |exact hd'| | | | | |exact ht|exact htu| | | |].
  - exact (translate_local_env_at _ _ _ _ hΓ eΓ).
  - now rewrite <- ev.
  - eapply translate_ind_movable; eassumption.
  - rewrite <- eu. eapply compile_consistent_instance; eassumption.
  - rewrite <- eu. eapply compile_consistent_instance; eassumption.
  - rewrite (compile_global_ext_constraints _ _ _ env). exact hcmp.
  - eapply translate_up_shapes; eassumption.
  - eapply compile_wf_sort; eassumption.
  - now rewrite <- es, (compile_global_ext_constraints _ _ _ env).
  - now rewrite <- es, (compile_global_ext_constraints _ _ _ env).
Qed.
End InductiveConversion.

End ConversionRules.
