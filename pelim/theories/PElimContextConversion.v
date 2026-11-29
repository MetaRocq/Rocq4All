(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Lia ssreflect.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PElim Require Import PElimTyping PElimTypingProperties
  PElimAnnotatedSpine PElimWeakening PElimSubstitution PElimInduction PElimLiftSubst.
From MetaRocq.PElim.Syntax Require Import PElimTelescopeSubstitution.
Import PElimEnvTyping PElimLookup.

Section ContextTransport.
Context {cf : checker_flags} (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (typing scheme Σ).
Local Abbreviation compared := (convSpec0 scheme
  (typing scheme) Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Local Abbreviation ty_size := (@typing_size cf scheme Σ).
Local Abbreviation cm_size := (cumulSpec0_size scheme
  (@typing_size cf scheme)).

Context (relation : context -> context -> Type).
Context (extend : forall Γ Γ' decl, relation Γ Γ' -> relation (Γ ,, decl) (Γ' ,, decl)).
Context (type_rel : forall Γ Γ' n decl, relation Γ Γ' -> local Γ' ->
  nth_error Γ n = Some decl -> typed Γ' (tRel n) (lift0 (S n) decl.(decl_type))).
Context (compare_rel : forall Γ Γ' n decl body, relation Γ Γ' -> local Γ' ->
  nth_error Γ n = Some decl -> decl.(decl_body) = Some body ->
  compared Γ' (tRel n) (lift0 (S n) body) (lift0 (S n) decl.(decl_type))).
Context (no_constructor : forall pair mib idecl cdecl,
  declared_constructor Σ pair mib idecl cdecl -> False).

Local Definition context_typing Γ t T :=
  forall Γ', relation Γ Γ' -> local Γ' -> typed Γ' t T.
Local Definition context_comparison Γ t u T :=
  forall Γ', relation Γ Γ' -> local Γ' -> compared Γ' t u T.

Local Ltac solve_size_bound :=
  apply Nat.lt_succ_r;
  let rec max_le :=
    first [assumption | apply Nat.le_refl |
      lazymatch goal with
      | |- _ <= Nat.max ?left ?right =>
        first [eapply Nat.le_trans with (m := left); [max_le|apply Nat.le_max_l]
              |eapply Nat.le_trans with (m := right); [max_le|apply Nat.le_max_r]]
      | |- _ <= S _ => apply le_S; max_le
      end] in
  max_le.

Local Ltac transport_typing smaller Γ' related formed :=
  match goal with
  | proof : typed ?Γ ?t ?T |- typed Γ' ?t ?T =>
    exact (smaller Γ t T proof ltac:(solve_size_bound) Γ' related formed)
  end.

Local Ltac transport_comparison smaller Γ' related formed :=
  match goal with
  | proof : compared ?Γ ?t ?u ?T |- compared Γ' ?t ?u ?T =>
    exact (smaller Γ t u T proof ltac:(solve_size_bound) Γ' related formed)
  end.

Local Ltac transport_binder smaller Γ' related formed :=
  match goal with
  | checked : lift_typing0 _ ?judgment |- lift_typing0 (typed Γ') ?judgment =>
    let bound := lazymatch type of smaller with
      | forall Γ t T (proof : typed Γ t T), _ < ?bound -> _ => bound
      end in
    let combined := fresh "combined" in
    assert (combined : lift_typing0 (fun t T => typed _ t T × context_typing _ t T) judgment)
      by (eapply (lift_typing_conj_bounded _ (fun _ => context_typing) _ _ _ checked bound);
        [intros ? ? proof size; exact (smaller _ _ _ proof size)|solve_size_bound]);
    eapply (lift_typing_impl combined);
    intros ? ? pair; exact (pair.2 Γ' related formed)
  end.

Local Ltac transport_dependent_typing smaller Γ' related formed :=
  lazymatch goal with
  | |- typed ?extended _ _ =>
    let declaration := lazymatch extended with snoc _ ?d => d end in
    let checked := fresh "binder_formed" in
    assert (checked : local (declaration :: Γ')) by
      (apply All_local_env_snoc; [exact formed|transport_binder smaller Γ' related formed]);
    transport_typing smaller extended (extend _ _ declaration related) checked
  end.

Local Ltac transport_dependent_comparison ty cm Γ' related formed :=
  lazymatch goal with
  | |- compared ?extended _ _ _ =>
    let declaration := lazymatch extended with snoc _ ?d => d end in
    let checked := fresh "binder_formed" in
    assert (checked : local (declaration :: Γ')) by
      (apply All_local_env_snoc; [exact formed|transport_binder ty Γ' related formed]);
    transport_comparison cm extended (extend _ _ declaration related) checked
  end.

Local Lemma ctx_inst_at_context P Q Γ Γ' args Δ :
  (forall t T, P Γ t T -> Q Γ' t T) ->
  ctx_inst P Γ args Δ -> ctx_inst Q Γ' args Δ.
Proof. intros map_proof walk; induction walk; constructor; auto. Qed.

Local Lemma cumul_ctx_inst_at_context P Q Γ Γ' args args' Δ :
  (forall t u T, P Γ t u T -> Q Γ' t u T) ->
  conv_ctx_inst P Γ args args' Δ -> conv_ctx_inst Q Γ' args args' Δ.
Proof. intros map_proof walk; induction walk; constructor; auto. Qed.

Local Ltac transport_arguments ty Γ' related formed :=
  match goal with
  | source : ctx_inst _ ?Γ ?args ?Δ |- _ =>
    let bound := lazymatch type of ty with forall Γ t T (proof : typed Γ t T), _ < ?bound -> _ => bound end in
    let checked := fresh "typed_arguments" in
    assert (checked : ctx_inst (fun Γ t T => typed Γ t T × context_typing Γ t T) Γ args Δ)
      by (eapply (ctx_inst_conj_bounded _ (fun _ => context_typing) _ _ _ _ source bound);
        [intros ? ? proof size; exact (ty _ _ _ proof size)|solve_size_bound]);
    exact (ctx_inst_at_context _ _ _ _ _ _
      (fun t T pair => pair.2 Γ' related formed) checked)
  end.

Local Ltac transport_argument_comparisons cm Γ' related formed :=
  lazymatch goal with
  | source : conv_ctx_inst _ ?Γ ?args ?args' ?Δ
    |- _ =>
    let bound := lazymatch type of cm with forall Γ t u T (proof : compared Γ t u T), _ < ?bound -> _ => bound end in
    let checked := fresh "compared_arguments" in
    assert (checked : conv_ctx_inst
      (fun Γ t u T => compared Γ t u T × context_comparison Γ t u T) Γ args args' Δ)
      by (eapply (cumul_ctx_inst_conj_bounded _ context_comparison _ _ _ _ _ source bound);
        [intros ? ? ? ? proof size; exact (cm _ _ _ _ proof size)|solve_size_bound]);
    exact (cumul_ctx_inst_at_context _ _ _ _ _ _ _
      (fun t u T pair => pair.2 Γ' related formed) checked)
  end.

Local Lemma transport_primitive Γ Γ' p :
  relation Γ Γ' -> local Γ' ->
  primitive_typing_hyps (fun env Γ t T => typing scheme env Γ t T
    × context_typing Γ t T) Σ Γ p ->
  primitive_typing_hyps (typing scheme) Σ Γ' p.
Proof.
  intros related formed []; constructor; try assumption.
  - exact (hty.2 _ related formed).
  - exact (hdef.2 _ related formed).
  - eapply All_impl; [exact hvalue|]. intros t pair. exact (pair.2 _ related formed).
Qed.

Local Lemma transport_primitive_comparison Γ Γ' p p' :
  relation Γ Γ' -> local Γ' ->
  conv_prims (fun Γ t u T => compared Γ t u T × context_comparison Γ t u T)
    (compare_universe Σ Conv) Γ p p' ->
  conv_prims (fun Γ => compared Γ) (compare_universe Σ Conv) Γ' p p'.
Proof.
  intros related formed [item|item|item|left right compared_univs compared_type compared_default compared_values];
    constructor; try assumption.
  - exact (compared_type.2 _ related formed).
  - exact (compared_default.2 _ related formed).
  - eapply All2_impl; [exact compared_values|]. intros t u pair. exact (pair.2 _ related formed).
Qed.

Local Lemma typing_transport_step env Γ t T
    (derivation : typing scheme env Γ t T) :
  env = Σ ->
  (forall Γ t T (proof : typed Γ t T), ty_size proof < typing_size _ derivation ->
    context_typing Γ t T) ->
  (forall Γ t u T (proof : compared Γ t u T), cm_size proof < typing_size _ derivation ->
    context_comparison Γ t u T) ->
  context_typing Γ t T.
Proof.
  intros same ty cm. destruct derivation; subst; intros Γ' related formed.
  all: cbn [typing_size] in ty, cm; fold (@typing_size cf scheme) in ty, cm.
  - eapply type_rel; eassumption.
  - eapply type_Sort; assumption.
  - eapply type_Prod; [transport_binder ty Γ' related formed|transport_dependent_typing ty Γ' related formed].
  - eapply type_Lambda; [transport_binder ty Γ' related formed|..];
      transport_dependent_typing ty Γ' related formed.
  - eapply type_LetIn with (sA := sA); [transport_binder ty Γ' related formed|..];
      transport_dependent_typing ty Γ' related formed.
  - eapply type_App; [transport_binder ty Γ' related formed
      |transport_dependent_typing ty Γ' related formed|..]; transport_typing ty Γ' related formed.
  - eapply type_Const; eassumption.
  - eapply type_Ind with (mdecl := mdecl) (idecl := idecl); try eassumption. transport_arguments ty Γ' related formed.
  - exfalso. eapply no_constructor; eassumption.
  - eapply type_Elim with (mib := mib) (idecl := idecl) (q := q); try eassumption. transport_typing ty Γ' related formed.
  - exfalso. eapply no_constructor. eapply (proj1 d).
  - eapply type_Prim; try eassumption.
    eapply transport_primitive; [exact related|exact formed|].
    match goal with
    | premise : primitive_typing_hyps _ _ _ _ |- _ =>
      eapply (primitive_typing_hyps_conj_bounded _ (fun _ => context_typing) _ _ _ premise);
        [intros ? ? proof size; exact (ty _ _ _ proof size)|solve_size_bound]
    end.
  - eapply type_Conv with (A := A) (s := s).
    + transport_typing ty Γ' related formed.
    + transport_typing ty Γ' related formed.
    + transport_comparison cm Γ' related formed.
  - eapply type_Up; try eassumption. transport_typing ty Γ' related formed.
  - eapply type_Raise; try eassumption; transport_typing ty Γ' related formed.
  - eapply type_Lower; try eassumption; transport_typing ty Γ' related formed.
  - eapply type_UpA with (sT := sT) (sU := sU); try eassumption; transport_typing ty Γ' related formed.
  - eapply type_Nat; eassumption.
Qed.


Local Ltac transport_comparison_primitive cm Γ' related formed :=
  match goal with
  | source : conv_prims _ _ ?Γ ?p ?p' |- _ =>
    let bound := lazymatch type of cm with
      | forall Γ t u T (proof : compared Γ t u T), _ < ?bound -> _ => bound
      end in
    let checked := fresh "compared_payload" in
    assert (checked : conv_prims
      (fun Γ t u T => compared Γ t u T × context_comparison Γ t u T)
      (compare_universe Σ Conv) Γ p p')
      by (eapply (cumul_prims_conj_bounded _ context_comparison _ _ _ _ source bound);
        [intros ? ? ? ? proof size; exact (cm _ _ _ _ proof size)|solve_size_bound]);
    exact (transport_primitive_comparison _ _ _ _ related formed checked)
  end.

Local Ltac transport_typed_primitive ty Γ' related formed :=
  eapply transport_primitive; [exact related|exact formed|];
  match goal with
  | premise : primitive_typing_hyps _ _ _ _ |- _ =>
    eapply (primitive_typing_hyps_conj_bounded _ (fun _ => context_typing) _ _ _ premise);
      [intros ? ? proof size; exact (ty _ _ _ proof size)|solve_size_bound]
  end.

Local Lemma comparison_transport_step Γ t u T (derivation : compared Γ t u T) :
  (forall Γ t T (proof : typed Γ t T), ty_size proof < cm_size derivation -> context_typing Γ t T) ->
  (forall Γ t u A (proof : compared Γ t u A), cm_size proof < cm_size derivation ->
    context_comparison Γ t u A) ->
  context_comparison Γ t u T.
Proof.
  intros ty cm. destruct derivation; intros Γ' related formed.
  all: try (match goal with
    | relevance : is_irrelevant _ _ _ _ |- _ =>
      destruct relevance as [relevance_sort [sorted condition]]
    | relevance : is_relevant _ _ _ _ |- _ =>
      destruct relevance as [relevance_sort [sorted condition]]
    end).
  all: cbn [cumulSpec0_size] in ty, cm.
  - eapply conv_Trans with (u := u); [exact formed|..]; transport_comparison cm Γ' related formed.
  - eapply conv_Sym. transport_comparison cm Γ' related formed.
  - eapply conv_Refl. transport_typing ty Γ' related formed.
  - eapply conv_Conv with (A := A) (s := s).
    + transport_comparison cm Γ' related formed.
    + transport_typing ty Γ' related formed.
    + transport_comparison cm Γ' related formed.
  - eapply conv_Ind with (mdecl := mdecl) (idecl := idecl); try eassumption.
    transport_argument_comparisons cm Γ' related formed.
  - exfalso. eapply no_constructor; eassumption.
  - eapply conv_Sort; eassumption.
  - eapply conv_Const; eassumption.
  - eapply conv_App; try eassumption;
      first [transport_binder ty Γ' related formed|transport_dependent_comparison ty cm Γ' related formed
        |transport_comparison cm Γ' related formed].
  - eapply conv_Lambda; try eassumption;
      first [transport_binder ty Γ' related formed|transport_dependent_comparison ty cm Γ' related formed
        |transport_comparison cm Γ' related formed].
  - eapply conv_Prod; try eassumption;
      first [transport_binder ty Γ' related formed|transport_dependent_comparison ty cm Γ' related formed
        |transport_comparison cm Γ' related formed].
  - eapply conv_LetIn with (s2 := s2); try eassumption;
      first [transport_binder ty Γ' related formed|transport_dependent_comparison ty cm Γ' related formed
        |transport_comparison cm Γ' related formed].
  - exfalso. eapply no_constructor. eapply (proj1 d).
  - eapply conv_Prim; try eassumption;
      first [transport_typed_primitive ty Γ' related formed
        |transport_comparison_primitive cm Γ' related formed].
  - eapply conv_beta; try eassumption;
      first [transport_binder ty Γ' related formed|transport_dependent_typing ty Γ' related formed
        |transport_typing ty Γ' related formed].
  - eapply conv_zeta with (sB := sB); try eassumption;
      first [transport_binder ty Γ' related formed|transport_dependent_typing ty Γ' related formed
        |transport_typing ty Γ' related formed].
  - eapply compare_rel; eassumption.
  - eapply conv_delta; try eassumption. transport_typing ty Γ' related formed.
  - exfalso. eapply no_constructor. eapply (proj1 d).
  - eapply conv_quot_lift with (m1 := m1) (m2 := m2) (m3 := m3) (Tq := Tq);
      try eassumption; first [transport_typing ty Γ' related formed
      |exists relevance_sort; split; [transport_typing ty Γ' related formed|exact condition]].
  - eapply conv_quot_ind with (m1 := m1) (m2 := m2) (m3 := m3) (Tq := Tq);
      try eassumption; first [transport_typing ty Γ' related formed
      |exists relevance_sort; split; [transport_typing ty Γ' related formed|exact condition]].
  - eapply conv_PI; try eassumption;
      first [transport_typing ty Γ' related formed
      |exists relevance_sort; split; [transport_typing ty Γ' related formed|exact condition]].
  - eapply conv_η_fun; try eassumption;
      first [transport_binder ty Γ' related formed|transport_dependent_typing ty Γ' related formed
        |transport_dependent_comparison ty cm Γ' related formed|transport_typing ty Γ' related formed].
  - exfalso. eapply no_constructor; eassumption.
  - eapply conv_Elim; try eassumption; transport_typing ty Γ' related formed.
  - exfalso. eapply no_constructor; eassumption.
  - eapply conv_Raise; try eassumption;
      first [transport_typing ty Γ' related formed|transport_comparison cm Γ' related formed].
  - eapply conv_Lower; try eassumption;
      first [transport_typing ty Γ' related formed|transport_comparison cm Γ' related formed].
  - eapply conv_Up; try eassumption; transport_comparison cm Γ' related formed.
  - eapply conv_up_refl; try eassumption; transport_typing ty Γ' related formed.
  - eapply conv_up_up; try eassumption; transport_typing ty Γ' related formed.
  - eapply conv_up_Prod; try eassumption;
      first [transport_binder ty Γ' related formed|transport_dependent_typing ty Γ' related formed].
  - eapply conv_up_dom; try eassumption;
      try transport_binder ty Γ' related formed;
      try transport_dependent_typing ty Γ' related formed.
    match goal with
    | body : typed (?source ,, ?declaration) ?t ?T
      |- typed (Γ' ,, ?declaration) ?t ?T =>
      let bound := lazymatch type of ty with
        | forall Γ t T (proof : typed Γ t T), _ < ?bound -> _ => bound
        end in
      let binder := fresh "binder" in
      pose proof (typing_binder_bounded scheme Σ source declaration t T body context_typing
         bound ty ltac:(solve_size_bound)) as binder;
      let under := fresh "under" in
      assert (under : local (declaration :: Γ')) by
        (apply All_local_env_snoc; [exact formed|];
         eapply lift_typing_impl; [exact binder|];
         intros ? ? transport; exact (transport Γ' related formed));
      exact (ty _ _ _ body ltac:(solve_size_bound) _
        (extend _ _ declaration related) under)
    end.
  - eapply conv_UpA with (sU := sU); try eassumption;
      first [transport_typing ty Γ' related formed|transport_comparison cm Γ' related formed].
  - eapply conv_upA_beta; try eassumption;
      first [transport_binder ty Γ' related formed|transport_dependent_typing ty Γ' related formed
        |transport_typing ty Γ' related formed].
  - eapply conv_up_Ind; try eassumption; transport_arguments ty Γ' related formed.
  - exfalso. eapply no_constructor; eassumption.
  - eapply conv_nat_view; transport_typing ty Γ' related formed.
  - eapply conv_eliminator_motive_up; try eassumption;
      transport_typing ty Γ' related formed.
Qed.

(** Typing and conversion survive a local context change that preserves
    variable typing and supplies a proof for each original local unfolding. *)
Theorem typing_comparison_context_transport :
  (forall Γ t T, typed Γ t T -> context_typing Γ t T) ×
  (forall Γ t u T, compared Γ t u T -> context_comparison Γ t u T).
Proof.
  apply (typing_cumulSpec0_size_ind _ Σ).
  - intros Γ t T derivation. exact (typing_transport_step Σ _ _ _ derivation eq_refl).
  - exact comparison_transport_step.
Qed.
End ContextTransport.

Section DefinitionChange.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (PElimTyping.typing scheme Σ).
Local Abbreviation compared := (convSpec0 scheme
  (PElimTyping.typing scheme) Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).

(** Replace one local definition's body by a convertible term, leaving its
    type and every other declaration intact. *)
Inductive definition_context_change : context -> context -> Type :=
| definition_change_here Γ na sd A body replacement :
    compared Γ body replacement A ->
    definition_context_change (vdef na sd body A :: Γ) (vdef na sd replacement A :: Γ)
| definition_change_behind Γ Γ' d :
    definition_context_change Γ Γ' ->
    definition_context_change (d :: Γ) (d :: Γ').

Lemma definition_context_change_lookup Γ Γ' i d :
  definition_context_change Γ Γ' ->
  nth_error Γ i = Some d ->
  ∑ d', nth_error Γ' i = Some d' × d'.(decl_type) = d.(decl_type).
Proof.
  intro change_ctx.
  induction change_ctx as [Γ na sd A body replacement H|Γ Γ' decl H ih] in i, d |- *;
    destruct i as [|i]; cbn [nth_error].
  - intros found. injection found as <-. now exists (vdef na sd replacement A).
  - intros found. now exists d.
  - intros found. injection found as <-. now exists decl.
  - exact (ih _ _).
Qed.

Context (compare_insert : forall Γ t u T,
  compared Γ t u T ->
  comparison_insert_pred scheme (Σ := Σ) Γ t u T).

Lemma cumul_rel_definition_context_change Γ Γ' i decl body :
  definition_context_change Γ Γ' ->
  local Γ' ->
  nth_error Γ i = Some decl ->
  decl.(decl_body) = Some body ->
  compared Γ' (tRel i) (lift0 (S i) body) (lift0 (S i) decl.(decl_type)).
Proof.
  intro change_ctx.
  induction change_ctx as [Γ na sd A value replacement values|Γ Γ' d change_ctx ih]
    in i, decl, body |- *; destruct i as [|i].
  - intros formed found eq_body. cbn [nth_error] in found. injection found as <-.
    change (Some value = Some body) in eq_body. injection eq_body as <-.
    pose proof (compare_insert _ _ _ _ values Γ [] (vdef na sd replacement A)
      eq_refl formed) as moved.
    eapply conv_Trans with (u := lift0 1 replacement); [exact formed| |].
    + eapply conv_rel with (decl := vdef na sd replacement A); try reflexivity.
      exact formed.
    + now apply conv_Sym.
  - intros formed found eq_body. eapply conv_rel; eassumption.
  - intros formed found eq_body. eapply conv_rel; eassumption.
  - intros formed found eq_body.
    destruct (All_local_env_tip formed) as [tail _].
    pose proof (ih i decl body tail found eq_body) as converted.
    pose proof (compare_insert _ _ _ _ converted Γ' [] d eq_refl formed) as moved.
    cbn [length] in moved.
    rewrite !(simpl_lift _ (S i) 0 1 0 ltac:(lia) ltac:(lia)) in moved.
    cbn [lift] in moved. exact moved.
Qed.
End DefinitionChange.

Section DefinitionSubstitutionCongruence.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed :=
  (PElimTyping.typing scheme Σ).
Local Abbreviation conv := (convSpec scheme
  (PElimTyping.typing scheme) Σ).

(** Substituting convertible local definition bodies into a sorted expression
    gives convertible results, by congruence of lets and zeta on both sides. *)
Lemma cumul_subst0_definition_sorted Γ na sd A B s value replacement :
  wf_sort Σ sd ->
  wf_sort Σ s ->
  conv Γ value replacement A ->
  typed (Γ ,, vdef na sd value A) B (tSort s) ->
  typed (Γ ,, vdef na sd replacement A) B (tSort s) ->
  conv Γ (subst0 [value] B) (subst0 [replacement] B) (tSort s).
Proof.
  intros wf_domain wf_result values sorted sorted'.
  pose proof (typing_wf_local _ _ _ _ _ sorted) as local_let.
  pose proof (typing_wf_local _ _ _ _ _ sorted') as local_let'.
  destruct (All_local_env_tip local_let) as [formed binder].
  destruct (All_local_env_tip local_let') as [_ binder'].
  assert (universe : typed (Γ ,, vdef na sd value A) (tSort s) (tSort (Sort.super s)))
    by now apply type_Sort.
  assert (universe' : typed (Γ ,, vdef na sd replacement A) (tSort s) (tSort (Sort.super s)))
    by now apply type_Sort.
  pose (lhs := tLetIn na sd value A B (tSort s)).
  pose (rhs := tLetIn na sd replacement A B (tSort s)).
  assert (left_zeta : conv Γ lhs (subst0 [value] B) (tSort s)).
  { change (conv Γ lhs (subst0 [value] B) (subst0 [value] (tSort s))).
    unfold lhs. now apply conv_zeta with (sB := Sort.super s). }
  assert (right_zeta : conv Γ rhs (subst0 [replacement] B) (tSort s)).
  { change (conv Γ rhs (subst0 [replacement] B) (subst0 [replacement] (tSort s))).
    unfold rhs. now apply conv_zeta with (sB := Sort.super s). }
  assert (lets : conv Γ lhs rhs (tSort s)).
  { change (conv Γ lhs rhs (subst0 [value] (tSort s))). unfold lhs, rhs.
    eapply conv_LetIn.
    - reflexivity.
    - apply eq_sort_refl.
    - exact wf_domain.
    - exact binder.
    - exact values.
    - apply conv_Refl. exact (unlift_TypUniv binder).
    - now apply conv_Refl.
    - now apply conv_Refl. }
  eapply conv_Trans; [exact formed|apply conv_Sym; exact left_zeta|].
  now eapply conv_Trans.
Qed.
End DefinitionSubstitutionCongruence.

Section DefinitionChangeTransport.
Context {cf : checker_flags} (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (typing scheme Σ).
Local Abbreviation compared := (convSpec0 scheme
  (typing scheme) Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Local Abbreviation changed := (definition_context_change scheme Σ).

Context (compare_insert : forall Γ t u T, compared Γ t u T ->
  comparison_insert_pred scheme (Σ := Σ) Γ t u T).
Context (no_constructor : forall pair mib idecl cdecl,
  declared_constructor Σ pair mib idecl cdecl -> False).

(** Changing one local definition to a convertible value preserves typing and
    conversion in a well-formed replacement context. *)
Theorem definition_context_change_typing_comparison :
  (forall Γ t T, typed Γ t T ->
    forall Γ', changed Γ Γ' -> local Γ' -> typed Γ' t T) ×
  (forall Γ t u T, compared Γ t u T ->
    forall Γ', changed Γ Γ' -> local Γ' -> compared Γ' t u T).
Proof.
  apply (typing_comparison_context_transport scheme
    Σ changed).
  - intros Γ Γ' decl replacement. now constructor.
  - intros Γ Γ' i decl replacement formed found.
    destruct (definition_context_change_lookup _ _ _ _ _ _ replacement found)
      as [decl' [found' eq_type]].
    rw -eq_type. now apply (type_Rel _ _ _ _ decl').
  - exact (cumul_rel_definition_context_change _ _ compare_insert).
  - exact no_constructor.
Qed.

(** The same sorted body can be instantiated with either convertible value of
    a local definition. *)
Lemma definition_context_change_subst0_sorted Γ na sd A B s value replacement :
  wf_sort Σ sd -> wf_sort Σ s ->
  typed Γ replacement A ->
  compared Γ value replacement A ->
  typed (Γ ,, vdef na sd value A) B (tSort s) ->
  compared Γ (subst0 [value] B) (subst0 [replacement] B) (tSort s).
Proof.
  intros wf_domain wf_result replacement_typed values sorted.
  destruct (All_local_env_tip (typing_wf_local _ _ _ _ _ sorted)) as [formed [_ sorting]].
  eapply cumul_subst0_definition_sorted with (na := na) (sd := sd) (A := A); try assumption.
  eapply (definition_context_change_typing_comparison.1 _ _ _ sorted);
    [now constructor|].
  apply localenv_cons_def; [exact formed|].
  exact (replacement_typed, sorting).
Qed.
End DefinitionChangeTransport.

Section SortedSubstitutionCongruence.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme)
  (Σ : global_env_ext).
Local Abbreviation typing := (PElimTyping.typing scheme Σ).
Local Abbreviation conv := (convSpec scheme
  (PElimTyping.typing scheme) Σ).

(** Instantiating a sorted expression with convertible arguments preserves
    conversion. Compare the applications of one annotated lambda, then use
    beta conversion for each side. *)
Lemma cumul_subst0_sorted Γ na sd A B s a a' :
  wf_sort Σ sd ->
  wf_sort Σ s ->
  typing (Γ ,, vass na sd A) B (tSort s) ->
  typing Γ a A ->
  typing Γ a' A ->
  conv Γ a a' A ->
  conv Γ (subst0 [a] B) (subst0 [a'] B) (tSort s).
Proof.
  intros wf_domain wf_result sorted left_typed right_typed arguments.
  pose proof (typing_wf_local _ _ _ _ _ sorted) as formed_under.
  destruct (All_local_env_tip formed_under) as [formed binder].
  pose proof (wf_sort_super s wf_result) as codomain_sort.
  assert (sorted_codomain : typing (Γ ,, vass na sd A) (tSort s) (tSort (Sort.super s))).
  { now apply type_Sort. }
  pose (fn := tLambda na sd (Sort.super s) A (tSort s) B).
  pose (apply_fn := fun value => tApp na sd (Sort.super s) A (tSort s) fn value).
  assert (fn_typed : typing Γ fn (tProd na sd (Sort.super s) A (tSort s))).
  { unfold fn. now apply type_Lambda. }
  assert (beta : forall value, typing Γ value A ->
    conv Γ (apply_fn value) (subst0 [value] B) (tSort s)).
  { intros value typed_value.
    change (conv Γ (apply_fn value) (subst0 [value] B) (subst0 [value] (tSort s))).
    unfold apply_fn, fn. now apply conv_beta. }
  assert (applications : conv Γ (apply_fn a) (apply_fn a') (tSort s)).
  { change (conv Γ (apply_fn a) (apply_fn a') (subst0 [a] (tSort s))).
    unfold apply_fn.
    eapply conv_App.
    - reflexivity.
    - apply eq_sort_refl.
    - exact wf_domain.
    - apply eq_sort_refl.
    - exact codomain_sort.
    - exact binder.
    - apply conv_Refl. exact (unlift_TypUniv binder).
    - now apply conv_Refl.
    - now apply conv_Refl.
    - exact arguments. }
  eapply conv_Trans; [exact formed|apply conv_Sym; exact (beta _ left_typed)|].
  eapply conv_Trans; [exact formed|exact applications|exact (beta _ right_typed)].
Qed.
End SortedSubstitutionCongruence.

Local Lemma self_map_cong {A B} (f g : A -> B) xs :
  All (fun x => f x = g x) xs -> map f xs = map g xs.
Proof. induction 1; cbn; congruence. Qed.

Local Ltac self_mapped :=
  f_equal; try solve [eauto]; apply self_map_cong;
  eapply All_impl; [eassumption|]; intros x ih; apply ih.

(** Removing the oldest copied assumption by its original relative variable
    leaves the copy of the newer part of the telescope. *)
Lemma subst_lift_oldest_assumption t depth cut :
  subst [tRel depth] cut (lift (S depth) (S cut) t) = lift depth cut t.
Proof.
  revert cut.
  induction t using term_nested_ind; intros cut; cbn; rw ?map_map; try reflexivity;
    try solve [f_equal; eauto using self_map_cong | self_mapped].
  - change (subst [tRel depth] cut
      (tRel (if S cut <=? n then S depth + n else n)) =
      (tRel (if cut <=? n then depth + n else n))).
    destruct (Nat.lt_trichotomy n cut) as [below|[same|above]].
    + rw (proj2 (Nat.leb_gt (S cut) n) ltac:(lia)).
      cbn [subst]. now rw (proj2 (Nat.leb_gt cut n) below).
    + subst n. rw (proj2 (Nat.leb_gt (S cut) cut) ltac:(lia)).
      cbn [subst]. rw !Nat.leb_refl Nat.sub_diag.
      cbn [nth_error lift]. now rw (proj2 (Nat.leb_le 0 depth) (Nat.le_0_l depth)) Nat.add_comm.
    + rw (proj2 (Nat.leb_le (S cut) n) ltac:(lia)).
      cbn [subst]. rw (proj2 (Nat.leb_le cut (S depth + n)) ltac:(lia)).
      assert (outside : nth_error [tRel depth] (S depth + n - cut) = None)
        by (apply nth_error_None; change (1 <= S depth + n - cut); lia).
      rw outside (proj2 (Nat.leb_le cut n) ltac:(lia)).
      cbn [length]. f_equal. lia.
  - destruct primitive as [tag primitive]. destruct primitive; try reflexivity.
    destruct a. cbn in *. unfold mapu_array_model. cbn. rw map_map.
    destruct X as [element_type [default values]].
    rw element_type default. f_equal. f_equal. f_equal. f_equal.
    apply self_map_cong. eapply All_impl; [exact values|]. intros t ih. exact (ih cut).
Qed.

Lemma subst_lift_telescope_oldest_assumption depth cut tel :
  subst_telescope [tRel depth] cut (lift_telescope (S depth) (S cut) tel) =
  lift_telescope depth cut tel.
Proof.
  induction tel as [|[na [body|] A sd] tel ih] in cut |- *; [reflexivity|..].
  all: rw !lift_telescope_cons subst_telescope_cons ih.
  all: unfold subst_decl, lift_decl, map_decl; cbn.
  all: now rw !subst_lift_oldest_assumption.
Qed.

Lemma lift_context_oldest n k Δ d :
  lift_context n k (Δ ++ [d]) = lift_context n (S k) Δ ++ [lift_decl n k d].
Proof.
  induction Δ as [|h Δ ih]; [now rw (lift_context_cons _ _ [])|].
  cbn [app]. rw !lift_context_cons ih List.length_app /=.
  replace (#|Δ| + 1 + k) with (#|Δ| + S k) by lia. reflexivity.
Qed.

Lemma reln_oldest args k Δ d :
  reln args k (Δ ++ [d]) =
  match d.(decl_body) with
  | Some _ => reln args k Δ
  | None => tRel (k + #|Δ|) :: reln args k Δ
  end.
Proof.
  induction Δ as [|[na [value|] A sd] Δ ih] in args, k |- *.
  - destruct d as [na [value|] A sd]; cbn; now rw ?Nat.add_0_r.
  - cbn [app reln decl_body length]. rw ih.
    destruct d.(decl_body); [reflexivity|].
    now replace (k + 1 + #|Δ|) with (k + S #|Δ|) by lia.
  - cbn [app reln decl_body length]. rw ih.
    destruct d.(decl_body); [reflexivity|].
    now replace (k + 1 + #|Δ|) with (k + S #|Δ|) by lia.
Qed.

Section SelfAssumption.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (PElimTyping.typing scheme Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).

Lemma ctx_inst_self_oldest_assumption Γ Δ na sd A :
  let d := vass na sd A in
  let scope := (Δ ++ d :: Γ) in
  local scope ->
  ctx_inst typed scope (to_extended_list Δ) (List.rev (lift_context #|Δ| 0 Δ)) ->
  ctx_inst typed scope (to_extended_list (Δ ++ [d]))
    (List.rev (lift_context #|Δ ++ [d]| 0 (Δ ++ [d]))).
Proof.
  intros d scope formed tail.
  unfold to_extended_list, to_extended_list_k.
  rw reln_oldest.
  change (ctx_inst typed scope (tRel #|Δ| :: to_extended_list Δ)
    (List.rev (lift_context #|Δ ++ [d]| 0 (Δ ++ [d])))).
  rw List.length_app /= Nat.add_1_r lift_context_oldest List.rev_app_distr /=.
  change (ctx_inst typed scope (tRel #|Δ| :: to_extended_list Δ)
    (vass na sd (lift0 (S #|Δ|) A) :: List.rev (lift_context (S #|Δ|) 1 Δ))).
  apply ctx_inst_ass.
  - eapply type_Rel with (decl := d); [exact formed|].
    unfold scope. now rw nth_error_app_ge // Nat.sub_diag.
  - assert (reverse_lift : forall n k, List.rev (lift_context n k Δ) = lift_telescope n k (List.rev Δ)).
    { intros n k.
      pose proof (rev_lift_telescope n k (List.rev Δ)) as reversed.
      rw (List.rev_involutive Δ) in reversed.
      exact (eq_trans (f_equal (@List.rev context_decl) (eq_sym reversed)) (List.rev_involutive _)). }
    now rw reverse_lift subst_lift_telescope_oldest_assumption -reverse_lift.
Qed.
End SelfAssumption.

Section NewestDefinition.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (PElimTyping.typing scheme Σ).
Local Abbreviation compared := (convSpec0 scheme
  (PElimTyping.typing scheme) Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).

Context (insert : forall Γ t T, typed Γ t T ->
  typing_insert_pred scheme (Σ := Σ) Γ t T).
Context (compare_insert : forall Γ t u T, compared Γ t u T ->
  comparison_insert_pred scheme (Σ := Σ) Γ t u T).
Context (no_constructor : forall pair mib idecl cdecl,
  declared_constructor Σ pair mib idecl cdecl -> False).

(** A sorted type under the newest let compares to its expansion in the same
    context. Duplicate the binder so that the copied body can be instantiated
    either by the original let variable or by its stored value. *)
Lemma unfold_newest_definition_sorted Γ na sd A value B s :
  wf_sort Σ sd ->
  wf_sort Σ s ->
  typed (vdef na sd value A :: Γ) B (tSort s) ->
  compared (vdef na sd value A :: Γ) B
    (lift0 1 (subst0 [value] B)) (tSort s).
Proof.
  intros wf_domain wf_sort_result sorted.
  pose (d := vdef na sd value A).
  pose (scope := d :: Γ).
  pose proof (typing_wf_local _ _ _ _ _ sorted) as formed.
  pose proof (wf_local_insert_context _ _ insert Γ [d] [d] formed formed) as copied.
  pose proof (insert _ _ _ sorted Γ [d] d eq_refl copied) as copied_type.
  change (typed (vdef na sd (lift0 1 value) (lift0 1 A) :: scope)
    (lift 1 1 B) (tSort s)) in copied_type.
  assert (rel_typed : typed scope (tRel 0) (lift0 1 A)).
  { now eapply type_Rel with (decl := d). }
  assert (unfolded : compared scope (tRel 0) (lift0 1 value) (lift0 1 A)).
  { eapply conv_rel with (decl := d); eassumption || reflexivity. }
  pose proof (definition_context_change_subst0_sorted
    scheme Σ compare_insert no_constructor
    scope na sd (lift0 1 A) (lift 1 1 B) s (lift0 1 value) (tRel 0)
    wf_domain wf_sort_result rel_typed (conv_Sym _ _ _ _ _ _ _ unfolded) copied_type)
    as equal_substitutions.
  replace (subst0 [tRel 0] (lift 1 1 B)) with B in equal_substitutions.
  2:{ symmetry. exact (eq_trans (subst_lift_oldest_assumption B 0 0) (lift_zero 0 B)). }
  replace (subst0 [lift0 1 value] (lift 1 1 B)) with
    (lift0 1 (subst0 [value] B)) in equal_substitutions.
  2:{ exact (distr_lift_subst B [value] 1 0). }
  now apply conv_Sym.
Qed.
End NewestDefinition.

Local Lemma subst_subst_telescope_at_zero outer inner tel :
  subst_telescope outer 0 (subst_telescope inner 0 tel) =
  subst_telescope (map (subst0 outer) inner) 0 (subst_telescope outer #|inner| tel).
Proof.
  apply rev_inj. rw !rev_subst_telescope.
  pose proof (subst_subst_context outer 0 inner (List.rev tel)) as commute.
  now rw Nat.add_0_r in commute.
Qed.

Local Lemma all_subst_telescope_decl_sort P σ k tel :
  All (fun declaration : context_decl => P declaration.(decl_sort)) tel ->
  All (fun declaration : context_decl => P declaration.(decl_sort)) (subst_telescope σ k tel).
Proof.
  induction 1 in k |- *; [constructor|].
  rw subst_telescope_cons. now constructor.
Qed.

Section DefinitionInstantiation.
Context {cf : checker_flags} (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (typing scheme Σ).
Local Abbreviation conv := (convSpec scheme
  (typing scheme) Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Context (weaken : forall Γ t T, typed Γ t T ->
  typing_insert_pred scheme (Σ := Σ) Γ t T).
Context (substitute : forall Γ t T, typed Γ t T ->
  typing_subst_pred scheme Σ Γ t T).

Context (Γ : context) (na : aname) (sd : sort) (body domain : term).
Local Abbreviation d := (vdef na sd body domain).
Context (local_zeta : forall A s, wf_sort Σ s ->
  typed (d :: Γ) A (tSort s) ->
  typed (d :: Γ) (lift0 1 (subst0 [body] A)) (tSort s) ×
  conv (d :: Γ) A (lift0 1 (subst0 [body] A)) (tSort s)).

(** Restore the uninstantiated telescope above a definition, lifting each
    explicitly supplied argument back to the context where it is bound. *)
Lemma ctx_inst_of_substituted_definition tel args :
  local (List.rev tel ++ d :: Γ) ->
  All (fun declaration : context_decl => wf_sort Σ declaration.(decl_sort)) tel ->
  ctx_inst typed Γ args (subst_telescope [body] 0 tel) ->
  ctx_inst typed (d :: Γ) (map (lift0 1) args) tel.
Proof.
  remember #|tel| as size eqn:measured.
  revert tel args measured.
  induction size as [size smaller] using (well_founded_induction_type lt_wf).
  intros [|[name [value|] A s] tel] args measured formed sorts walk.
  - cbn in walk. depelim walk. constructor.
  - rw subst_telescope_cons in walk.
    cbn [subst_decl map_decl decl_body decl_type decl_sort decl_name] in walk.
    depelim walk.
    cbn [List.rev] in formed. rw -app_assoc in formed.
    assert (local_head : local (vdef name s value A :: d :: Γ)).
    { change (local (List.rev tel ++ vdef name s value A :: d :: Γ)) in formed.
      exact (All_local_env_app_inv formed).1. }
    pose proof (unlift_TermTyp (All_local_env_tip local_head).2) as value_typed.
    constructor.
    assert (next_size : #|subst_telescope [value] 0 tel| < size).
    { unfold subst_telescope. rw mapi_length. cbn in measured. lia. }
    apply (smaller _ next_size _ args eq_refl).
    + rw rev_subst_telescope.
      eapply wf_local_subst_singleton with (binder := vdef name s value A);
        [exact substitute|exact value_typed| |].
      * intros ? eq. exact (f_equal (option_get value) eq).
      * exact formed.
    + depelim sorts. now apply all_subst_telescope_decl_sort.
    + rw subst_subst_telescope_at_zero. exact walk.
  - rw subst_telescope_cons in walk.
    cbn [subst_decl map_decl decl_body decl_type decl_sort decl_name] in walk.
    depelim walk.
    cbn [List.rev] in formed. rw -app_assoc in formed.
    assert (local_head : local (vass name s A :: d :: Γ)).
    { change (local (List.rev tel ++ vass name s A :: d :: Γ)) in formed.
      exact (All_local_env_app_inv formed).1. }
    pose proof (unlift_TypUniv (All_local_env_tip local_head).2) as domain_typed.
    pose proof (All_local_env_tip local_head).1 as local_base.
    assert (sort_wellformed : wf_sort Σ s) by now inversion sorts.
    depelim sorts.
    destruct (local_zeta A s sort_wellformed domain_typed) as [expanded_sorted expanded].
    pose proof (weaken _ _ _ t0 Γ [] d eq_refl local_base) as lifted_argument.
    assert (argument_typed : typed (d :: Γ) (lift0 1 i) A).
    { eapply type_Conv; [exact lifted_argument|exact domain_typed|now apply conv_Sym]. }
    constructor; [exact argument_typed|].
    assert (next_size : #|subst_telescope [lift0 1 i] 0 tel| < size).
    { unfold subst_telescope. rw mapi_length. cbn in measured. lia. }
    apply (smaller _ next_size _ inst eq_refl).
    + rw rev_subst_telescope.
      eapply wf_local_subst_singleton with (binder := vass name s A);
        [exact substitute|exact argument_typed|discriminate|exact formed].
    + now apply all_subst_telescope_decl_sort.
    + rw subst_subst_telescope_at_zero. cbn [map length].
      rw subst_lift_cancel. exact walk.
Qed.
End DefinitionInstantiation.

Section SelfDefinition.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (PElimTyping.typing scheme Σ).
Local Abbreviation compared := (convSpec0 scheme
  (PElimTyping.typing scheme) Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).
Local Abbreviation valid_sorts := (All (fun d : context_decl => wf_sort Σ d.(decl_sort))).
Local Abbreviation changed := (definition_context_change scheme Σ).

Context (insert : forall Γ t T, typed Γ t T ->
  typing_insert_pred scheme (Σ := Σ) Γ t T).
Context (compare_insert : forall Γ t u T, compared Γ t u T ->
  comparison_insert_pred scheme (Σ := Σ) Γ t u T).
Context (substitute : forall Γ t T, typed Γ t T ->
  typing_subst_pred scheme Σ Γ t T).
Context (no_constructor : forall pair mib idecl cdecl,
  declared_constructor Σ pair mib idecl cdecl -> False).

Local Lemma definition_change_under_telescope Γ Γ' tel :
  changed Γ Γ' -> changed (tel ++ Γ) (tel ++ Γ').
Proof. intro changed_definition; induction tel; cbn; [exact changed_definition|now constructor]. Qed.

Local Lemma local_context_change_definition Γ tel na sd A value replacement :
  typed Γ replacement A ->
  compared Γ value replacement A ->
  local (tel ++ vdef na sd value A :: Γ) ->
  local (tel ++ vdef na sd replacement A :: Γ).
Proof.
  intros replacement_typed values.
  induction tel as [|decl tel ih]; cbn [app].
  - intro formed. destruct (All_local_env_tip formed) as [base [_ sorting]].
    apply localenv_cons_def; [exact base|exact (replacement_typed, sorting)].
  - intro formed. destruct (All_local_env_tip formed) as [tail head].
    specialize (ih tail). apply All_local_env_snoc; [exact ih|].
    eapply lift_typing_impl; [exact head|].
    intros t T checked.
    apply (definition_context_change_typing_comparison _ _ compare_insert no_constructor).1
      with (Γ := tel ++ vdef na sd value A :: Γ); try eassumption.
    apply definition_change_under_telescope. now constructor.
Qed.

Local Lemma valid_sorts_lift_context n k tel :
  valid_sorts tel -> valid_sorts (lift_context n k tel).
Proof.
  induction 1 as [|decl tel sort_valid tail ih]; [constructor|].
  rw lift_context_cons. now constructor.
Qed.

Local Lemma restore_walk_before_definition_substitution Γ tel na sd A value args :
  wf_sort Σ sd ->
  valid_sorts tel ->
  local (tel ++ vdef na sd value A :: Γ) ->
  ctx_inst typed Γ args (subst_telescope [value] 0 (List.rev tel)) ->
  ctx_inst typed (vdef na sd value A :: Γ) (map (lift0 1) args) (List.rev tel).
Proof.
  intros domain_sort tel_sorts formed walk.
  apply (ctx_inst_of_substituted_definition scheme
    Σ insert substitute Γ na sd value A).
  - intros B s sort_valid sorted.
    split.
    + pose proof (typing_subst0_definition _ _ substitute Γ na sd A value B (tSort s)
        sorted) as reduced.
      exact (insert _ _ _ reduced Γ [] (vdef na sd value A) eq_refl
        (typing_wf_local _ _ _ _ _ sorted)).
    + eapply unfold_newest_definition_sorted; eassumption.
  - now rw List.rev_involutive.
  - now apply All_rev.
  - exact walk.
Qed.

Lemma ctx_inst_self_oldest_definition Γ Δ na sd A value :
  let d := vdef na sd value A in
  let scope := (Δ ++ d :: Γ) in
  wf_sort Σ sd ->
  valid_sorts Δ ->
  local scope ->
  ctx_inst typed scope (to_extended_list Δ) (List.rev (lift_context #|Δ| 0 Δ)) ->
  ctx_inst typed scope (to_extended_list (Δ ++ [d]))
    (List.rev (lift_context #|Δ ++ [d]| 0 (Δ ++ [d]))).
Proof.
  intros d scope sort_valid Δ_valid formed tail.
  pose (copy := lift_context (S #|Δ|) 1 Δ).
  pose (body := lift0 (S #|Δ|) value).
  pose (domain := lift0 (S #|Δ|) A).
  pose (original_var := tRel #|Δ|).
  assert (with_copy : local (copy ++ vdef na sd body domain :: scope)).
  { assert (whole : local ((Δ ++ [d]) ++ Γ)) by (now rw -app_assoc).
    pose proof (wf_local_insert_context _ _ insert Γ (Δ ++ [d])
      (Δ ++ [d]) whole whole) as moved.
    rw List.length_app /= Nat.add_1_r lift_context_oldest -app_assoc in moved.
    now change (local (copy ++ vdef na sd body domain :: ((Δ ++ [d]) ++ Γ))) in moved;
      rw -app_assoc in moved. }
  assert (lookup : nth_error scope #|Δ| = Some d).
  { unfold scope. now rw nth_error_app_ge // Nat.sub_diag. }
  assert (var_typed : typed scope original_var domain).
  { unfold original_var, domain. eapply type_Rel with (decl := d); eassumption. }
  assert (body_var : compared scope body original_var domain).
  { apply conv_Sym. eapply conv_rel with (decl := d); eassumption || reflexivity. }
  pose proof (local_context_change_definition scope copy na sd domain body original_var
    var_typed body_var with_copy) as with_alias.
  assert (reverse_lift : forall n k, List.rev (lift_context n k Δ) = lift_telescope n k (List.rev Δ)).
  { intros n k.
    pose proof (rev_lift_telescope n k (List.rev Δ)) as reversed.
    rw (List.rev_involutive Δ) in reversed.
    exact (eq_trans (f_equal (@List.rev context_decl) (eq_sym reversed)) (List.rev_involutive _)). }
  assert (substituted_alias : ctx_inst typed scope (to_extended_list Δ)
    (subst_telescope [original_var] 0 (List.rev copy))).
  { unfold original_var, copy. now rw reverse_lift subst_lift_telescope_oldest_assumption -reverse_lift. }
  assert (copy_sorts : valid_sorts copy) by now apply valid_sorts_lift_context.
  pose proof (restore_walk_before_definition_substitution scope copy na sd domain original_var
    (to_extended_list Δ) sort_valid copy_sorts with_alias substituted_alias) as alias_walk.
  assert (copied_formed : local (vdef na sd body domain :: scope)).
  { pose proof (All_local_env_app_inv with_copy).1 as base. exact base. }
  assert (copied_walk : ctx_inst typed (vdef na sd body domain :: scope)
    (map (lift0 1) (to_extended_list Δ)) (List.rev copy)).
  { clear tail substituted_alias. induction alias_walk as [|na' sd' A' arg args tel arg_typed rest ih|
      na' sd' body' A' args tel rest ih]; constructor; try assumption.
    eapply (definition_context_change_typing_comparison scheme Σ
      compare_insert no_constructor).1; [exact arg_typed| |exact copied_formed].
    constructor. now apply conv_Sym. }
  assert (removed : ctx_inst typed scope
    (map (subst0 [body]) (map (lift0 1) (to_extended_list Δ)))
    (subst_telescope [body] 0 (List.rev copy))).
  { eapply ctx_inst_subst_transport; [|exact copied_walk].
    intros t T checked.
    apply (substitute _ _ _ checked scope [] (vdef na sd body domain) body eq_refl).
    - exact (All_local_env_tip copied_formed).2.1.
    - intros stored same; change (Some body = Some stored) in same; now injection same.
    - exact formed. }
  assert (cancel : map (subst0 [body]) (map (lift0 1) (to_extended_list Δ)) = to_extended_list Δ).
  { rw map_map. transitivity (map (fun t => t) (to_extended_list Δ)); [|apply map_id].
    apply map_ext. exact (subst_lift_cancel [body] 0). }
  rw cancel in removed.
  unfold to_extended_list at 1; unfold to_extended_list_k at 1.
  rw reln_oldest.
  change (ctx_inst typed scope (to_extended_list Δ)
    (List.rev (lift_context #|Δ ++ [d]| 0 (Δ ++ [d])))).
  rw List.length_app /= Nat.add_1_r lift_context_oldest List.rev_app_distr /=.
  apply ctx_inst_def. exact removed.
Qed.
(** Instantiate a formed telescope by its own assumption variables.
    Its local definition entries are evaluated as the checked walk crosses them. *)
Theorem ctx_inst_self Γ Δ :
  valid_sorts Δ ->
  local (Δ ++ Γ) ->
  ctx_inst typed (Δ ++ Γ) (to_extended_list Δ) (List.rev (lift_context #|Δ| 0 Δ)).
Proof.
  revert Γ. induction Δ as [|decl Δ ih] using rev_ind; intro Γ.
  - intros. constructor.
  - intros sorts formed. rewrite <- app_assoc in formed |- *.
    destruct (All_app sorts) as [tel_sorts decl_sort].
    depelim decl_sort.
    destruct decl as [na [value|] A sd].
    + eapply ctx_inst_self_oldest_definition; try eassumption.
      exact (ih _ tel_sorts formed).
    + eapply ctx_inst_self_oldest_assumption; [exact formed|].
      exact (ih _ tel_sorts formed).
Qed.
End SelfDefinition.

Section AssumptionContextChange.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (typing scheme Σ).
Local Abbreviation compared := (convSpec0 scheme
  (typing scheme) Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).

(** An assumption can be replaced by a declaration with a convertible type.
    Later declarations have the same syntax. The replacement context must
    be well formed when using this relation to transport a judgment. *)
Inductive assumption_context_change : context -> context -> Type :=
| assumption_change_here Γ na sd A replacement :
    typed Γ A (tSort sd) ->
    compared Γ replacement.(decl_type) A (tSort sd) ->
    assumption_context_change (Γ ,, vass na sd A) (Γ ,, replacement)
| assumption_change_behind Γ Γ' d :
    assumption_context_change Γ Γ' ->
    assumption_context_change (Γ ,, d) (Γ' ,, d).

Context (type_insert : forall Γ t T, typed Γ t T ->
  typing_insert_pred scheme (Σ := Σ) Γ t T).
Context (compare_insert : forall Γ t u T, compared Γ t u T ->
  comparison_insert_pred scheme (Σ := Σ) Γ t u T).

Local Lemma type_rel_assumption_context_change Γ Γ' i decl :
  assumption_context_change Γ Γ' ->
  local Γ' ->
  nth_error Γ i = Some decl ->
  typed Γ' (tRel i) (lift0 (S i) decl.(decl_type)).
Proof.
  intro change_context.
  induction change_context as [Γ na sd A replacement sorted domains|Γ Γ' d changed ih]
    in i, decl |- *; destruct i as [|i].
  - intros formed found. change (Some (vass na sd A) = Some decl) in found.
    injection found as <-. cbn [decl_type].
    eapply type_Conv with (A := lift0 1 replacement.(decl_type)) (s := sd).
    + now apply type_Rel with (decl := replacement).
    + exact (type_insert _ _ _ sorted Γ [] replacement eq_refl formed).
    + exact (compare_insert _ _ _ _ domains Γ [] replacement eq_refl formed).
  - intros formed found. now apply type_Rel with (decl := decl).
  - intros formed found. change (Some d = Some decl) in found.
    injection found as <-. now apply type_Rel with (decl := d).
  - intros formed found. pose proof (All_local_env_tip formed).1 as tail.
    pose proof (ih i decl tail found) as typed_rel.
    pose proof (type_insert _ _ _ typed_rel Γ' [] d eq_refl formed) as moved.
    cbn [length] in moved.
    rw (simpl_lift _ (S i) 0 1 0 ltac:(lia) ltac:(lia)) in moved.
    exact moved.
Qed.

Local Lemma assumption_context_change_keeps_definitions Γ Γ' i decl body :
  assumption_context_change Γ Γ' ->
  nth_error Γ i = Some decl ->
  decl.(decl_body) = Some body ->
  nth_error Γ' i = Some decl.
Proof.
  intro change_context.
  induction change_context as [Γ na sd A replacement sorted domains|Γ Γ' d changed ih]
    in i, decl |- *; destruct i as [|i]; cbn [nth_error].
  - intros [= <-]. discriminate.
  - intros found _. exact found.
  - intros found _. exact found.
  - exact (ih _ _).
Qed.

Context (no_constructor : forall pair mib idecl cdecl,
  declared_constructor Σ pair mib idecl cdecl -> False).

(** Transport both judgments across a local assumption change. Local
    definition unfoldings are preserved because the source declaration
    being replaced is an assumption. *)
Theorem assumption_context_change_typing_comparison :
  (forall Γ t T, typed Γ t T ->
    forall Γ', assumption_context_change Γ Γ' -> local Γ' -> typed Γ' t T) ×
  (forall Γ t u T, compared Γ t u T ->
    forall Γ', assumption_context_change Γ Γ' -> local Γ' -> compared Γ' t u T).
Proof.
  apply (typing_comparison_context_transport scheme
    Σ assumption_context_change).
  - intros Γ Γ' decl changed. now constructor.
  - exact type_rel_assumption_context_change.
  - intros Γ Γ' i decl body changed formed found def.
    eapply conv_rel; [exact formed| |exact def].
    eapply assumption_context_change_keeps_definitions; eassumption.
  - exact no_constructor.
Qed.
Lemma assumption_context_change_under_telescope Γ Γ' Δ :
  assumption_context_change Γ Γ' ->
  assumption_context_change (Δ ++ Γ) (Δ ++ Γ').
Proof.
  intro changed. induction Δ; cbn; [exact changed|now constructor].
Qed.

(** Preserve formation of a suffix while replacing an assumption below it. *)
Lemma local_assumption_context_change Γ Γ' Δ :
  assumption_context_change Γ Γ' ->
  local Γ' ->
  local (Δ ++ Γ) ->
  local (Δ ++ Γ').
Proof.
  intros changed formed. induction Δ as [|decl Δ ih]; cbn [app]; [exact (fun _ => formed)|].
  intro source. destruct (All_local_env_tip source) as [tail head].
  specialize (ih tail). apply All_local_env_snoc; [exact ih|].
  eapply lift_typing_impl; [exact head|].
  intros t T checked.
  exact (assumption_context_change_typing_comparison.1 _ _ _ checked _
    (assumption_context_change_under_telescope _ _ _ changed) ih).
Qed.

(** A term typed under a fresh assumption keeps that judgment when a
    checked value is installed as a local definition. *)
Lemma assumption_to_definition_typing Γ Δ na sd A value B T :
  typed Γ value A ->
  typed (Δ ++ vass na sd A :: Γ) B T ->
  typed (Δ ++ vdef na sd value A :: Γ) B T.
Proof.
  intros checked_value checked.
  pose proof (typing_wf_local _ _ _ _ _ checked) as source.
  pose proof (@All_local_env_app_inv _ (vass na sd A :: Γ) Δ source).1 as formed_tip.
  destruct (All_local_env_tip formed_tip) as [formed binder].
  assert (changed : assumption_context_change (Γ ,, vass na sd A) (Γ ,, vdef na sd value A)).
  { constructor; [exact (unlift_TypUniv binder)|].
    apply conv_Refl. exact (unlift_TypUniv binder). }
  assert (formed_def : local (Γ ,, vdef na sd value A)).
  { apply localenv_cons_def; [exact formed|exact (checked_value, binder.2)]. }
  exact (assumption_context_change_typing_comparison.1 _ _ _ checked _
    (assumption_context_change_under_telescope _ _ _ changed)
    (local_assumption_context_change _ _ _ changed formed_def source)).
Qed.
End AssumptionContextChange.

Section DefinitionDeclarationChange.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (typing scheme Σ).
Local Abbreviation compared := (convSpec0 scheme
  (typing scheme) Σ).
Local Abbreviation local := (All_local_env (lift_typing1 typed)).

(** Replace a local definition by one whose type compares to the old type
    and whose body compares to the old body at the replacement type. *)
Inductive definition_declaration_change : context -> context -> Type :=
| definition_declaration_change_here Γ na na' sd sd' A A' value value' s :
    typed Γ A (tSort s) ->
    compared Γ A' A (tSort s) ->
    compared Γ value' value A' ->
    definition_declaration_change (Γ ,, vdef na sd value A) (Γ ,, vdef na' sd' value' A')
| definition_declaration_change_behind Γ Γ' d :
    definition_declaration_change Γ Γ' ->
    definition_declaration_change (Γ ,, d) (Γ' ,, d).

Context (type_insert : forall Γ t T, typed Γ t T ->
  typing_insert_pred scheme (Σ := Σ) Γ t T).
Context (compare_insert : forall Γ t u T, compared Γ t u T ->
  comparison_insert_pred scheme (Σ := Σ) Γ t u T).

Local Lemma type_rel_definition_declaration_change Γ Γ' i decl :
  definition_declaration_change Γ Γ' ->
  local Γ' ->
  nth_error Γ i = Some decl ->
  typed Γ' (tRel i) (lift0 (S i) decl.(decl_type)).
Proof.
  intro change_context.
  induction change_context as
    [Γ na na' sd sd' A A' value value' s sorted domains values|Γ Γ' d changed ih]
    in i, decl |- *; destruct i as [|i].
  - intros formed found. change (Some (vdef na sd value A) = Some decl) in found.
    injection found as <-. cbn [decl_type].
    eapply type_Conv with (A := lift0 1 A') (s := s).
    + now apply type_Rel with (decl := vdef na' sd' value' A').
    + exact (type_insert _ _ _ sorted Γ [] (vdef na' sd' value' A') eq_refl formed).
    + exact (compare_insert _ _ _ _ domains Γ [] (vdef na' sd' value' A') eq_refl formed).
  - intros formed found. now apply type_Rel with (decl := decl).
  - intros formed found. change (Some d = Some decl) in found.
    injection found as <-. now apply type_Rel with (decl := d).
  - intros formed found. pose proof (All_local_env_tip formed).1 as tail.
    pose proof (ih i decl tail found) as typed_rel.
    pose proof (type_insert _ _ _ typed_rel Γ' [] d eq_refl formed) as moved.
    cbn [length] in moved.
    rw (simpl_lift _ (S i) 0 1 0 ltac:(lia) ltac:(lia)) in moved.
    exact moved.
Qed.

Local Lemma cumul_rel_definition_declaration_change Γ Γ' i decl body :
  definition_declaration_change Γ Γ' ->
  local Γ' ->
  nth_error Γ i = Some decl ->
  decl.(decl_body) = Some body ->
  compared Γ' (tRel i) (lift0 (S i) body) (lift0 (S i) decl.(decl_type)).
Proof.
  intro change_context.
  induction change_context as
    [Γ na na' sd sd' A A' value value' s sorted domains values|Γ Γ' d changed ih]
    in i, decl, body |- *; destruct i as [|i].
  - intros formed found at_body. change (Some (vdef na sd value A) = Some decl) in found.
    injection found as <-. change (Some value = Some body) in at_body.
    injection at_body as <-. cbn [decl_type].
    pose (d := vdef na' sd' value' A').
    eapply conv_Conv with (A := lift0 1 A') (s := s).
    + eapply conv_Trans with (u := lift0 1 value'); [exact formed| |].
      * eapply conv_rel with (decl := d); [exact formed|reflexivity|reflexivity].
      * apply conv_Sym, conv_Sym.
        exact (compare_insert _ _ _ _ values Γ [] d eq_refl formed).
    + exact (type_insert _ _ _ sorted Γ [] d eq_refl formed).
    + exact (compare_insert _ _ _ _ domains Γ [] d eq_refl formed).
  - intros formed found at_body. eapply conv_rel; eassumption.
  - intros formed found at_body. eapply conv_rel; eassumption.
  - intros formed found at_body.
    pose proof (All_local_env_tip formed).1 as tail.
    pose proof (ih i decl body tail found at_body) as converted.
    pose proof (compare_insert _ _ _ _ converted Γ' [] d eq_refl formed) as moved.
    cbn [length] in moved.
    rw !(simpl_lift _ (S i) 0 1 0 ltac:(lia) ltac:(lia)) in moved.
    cbn [lift] in moved. exact moved.
Qed.

Context (no_constructor : forall pair mib idecl cdecl,
  declared_constructor Σ pair mib idecl cdecl -> False).

(** Transport both judgments to a well-formed replacement context. *)
Theorem definition_declaration_change_typing_comparison :
  (forall Γ t T, typed Γ t T ->
    forall Γ', definition_declaration_change Γ Γ' -> local Γ' -> typed Γ' t T) ×
  (forall Γ t u T, compared Γ t u T ->
    forall Γ', definition_declaration_change Γ Γ' -> local Γ' -> compared Γ' t u T).
Proof.
  apply (typing_comparison_context_transport scheme
    Σ definition_declaration_change).
  - intros Γ Γ' decl changed. now constructor.
  - exact type_rel_definition_declaration_change.
  - exact cumul_rel_definition_declaration_change.
  - exact no_constructor.
Qed.
End DefinitionDeclarationChange.
