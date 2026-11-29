(* Distributed under the terms of the MIT license. *)
(** Structural facts about annotated telescope products and applications. *)
From Stdlib Require Import ssreflect.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PElim Require Import PElimTyping PElimTypingProperties PElimLiftSubst.
From MetaRocq.PElim Require Import PElimEliminators.
From MetaRocq.PElim.Syntax Require Import PElimTelescopeSubstitution.
Import PElimEnvTyping PElimLookup.

Set Warnings "-signature-auto-inline".

(** Compute the substitution carried by a complete, outermost-first walk. *)
Fixpoint spine_substitution (tel : context) (args acc : list term) : option (list term) :=
  match tel with
  | [] => match args with [] => Some acc | _ :: _ => None end
  | decl :: tail =>
      match decl.(decl_body) with
      | Some body => spine_substitution tail args (subst0 acc body :: acc)
      | None =>
          match args with
          | arg :: args => spine_substitution tail args (arg :: acc)
          | [] => None
          end
      end
  end.

Lemma spine_substitution_succeeds tel args acc :
  #|args| = context_assumptions tel ->
  ∑ values, spine_substitution tel args acc = Some values.
Proof.
  induction tel as [|[na [body|] A sd] tel ih] in args, acc |- *.
  - destruct args; [now exists acc|discriminate].
  - apply ih.
  - destruct args as [|arg args]; [discriminate|].
    intros [= count]. now apply ih.
Qed.

Lemma spine_substitution_lengths tel args acc τ :
  spine_substitution tel args acc = Some τ ->
  #|args| = context_assumptions tel × #|τ| = #|tel| + #|acc|.
Proof.
  induction tel as [|[na [body|] A sd] tel ih] in args, acc, τ |- *.
  - destruct args as [|arg args]; cbn; [|discriminate].
    intros [= <-]. split; reflexivity.
  - intro made. destruct (ih _ _ _ made) as [arguments substitution].
    split; cbn in *; [exact arguments|lia].
  - destruct args as [|arg args]; cbn [spine_substitution decl_body]; [discriminate|].
    intro made. destruct (ih _ _ _ made) as [arguments substitution].
    split; cbn in *; lia.
Qed.

Lemma app_spine_tel_arguments tel s T σ args τ :
  spine_substitution tel args σ = Some τ ->
  map aa_arg (app_spine_tel tel s T σ args) = args.
Proof.
  induction tel as [|[na [body|] A sd] tel ih] in σ, args, τ |- *.
  - destruct args; [reflexivity|discriminate].
  - intro made. cbn. exact (ih _ _ _ made).
  - destruct args; [discriminate|]. intro made.
    cbn. f_equal. exact (ih _ _ _ made).
Qed.

(** A complete prefix annotates the same arguments as the full telescope. *)
Lemma app_spine_tel_split outer inner s T σ args τ rest :
  spine_substitution outer args σ = Some τ ->
  app_spine_tel (outer ++ inner) s T σ (args ++ rest) =
  app_spine_tel outer (it_sort_of_prod (List.rev inner) s)
    (it_mkProd_or_LetIn (List.rev inner) s T) σ args ++
  app_spine_tel inner s T τ rest.
Proof.
  induction outer as [|[na [body|] A sd] outer ih] in σ, args, τ |- *.
  - destruct args; cbn [spine_substitution]; [|discriminate].
    intros [= <-]. reflexivity.
  - cbn [spine_substitution app app_spine_tel decl_body]. exact (ih _ _ _).
  - destruct args; cbn [spine_substitution]; [discriminate|].
    intro made. cbn [app app_spine_tel decl_body decl_name decl_sort decl_type].
    rw List.rev_app_distr it_sort_of_prod_app it_mkProd_or_LetIn_app.
    f_equal. exact (ih _ _ _ made).
Qed.

(** Appending the oldest declaration prepends its assumption variable. *)
Local Lemma reln_snoc_for_spine args k Δ decl :
  reln args k (Δ ++ [decl]) =
  match decl.(decl_body) with
  | Some _ => reln args k Δ
  | None => tRel (k + #|Δ|) :: reln args k Δ
  end.
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in args, k |- *.
  - destruct decl as [na [b|] A sd]; cbn; now rw ?Nat.add_0_r.
  - cbn [app reln decl_body length]. rw ih.
    destruct decl.(decl_body); [reflexivity|].
    now replace (k + 1 + #|Δ|) with (k + S #|Δ|) by lia.
  - cbn [app reln decl_body length]. rw ih.
    destruct decl.(decl_body); [reflexivity|].
    now replace (k + 1 + #|Δ|) with (k + S #|Δ|) by lia.
Qed.

(** A complete walk adds one entry per binder above the existing substitution. *)
Lemma spine_substitution_suffix tel args acc τ :
  spine_substitution tel args acc = Some τ ->
  ∑ entries, τ = entries ++ acc × #|entries| = #|tel|.
Proof.
  induction tel as [|[na [b|] A sd] tel ih] in args, acc, τ |- *.
  - destruct args; [|discriminate]. cbn [spine_substitution].
    intros [= <-]. now exists [].
  - cbn [spine_substitution decl_body]. intro made.
    destruct (ih _ _ _ made) as [entries [-> length_eq]].
    exists (entries ++ [subst0 acc b]). split.
    + now rw -app_assoc.
    + rw length_app length_eq /=; lia.
  - destruct args as [|a args]; [discriminate|].
    cbn [spine_substitution decl_body]. intro made.
    destruct (ih _ _ _ made) as [entries [-> length_eq]].
    exists (entries ++ [a]). split.
    + now rw -app_assoc.
    + rw length_app length_eq /=; lia.
Qed.

(** Applying the completed substitution to the telescope's variables recovers
    the supplied arguments in application order. *)
Lemma spine_substitution_arguments tel args acc τ :
  spine_substitution tel args acc = Some τ ->
  map (subst0 τ) (to_extended_list (List.rev tel)) = args.
Proof.
  induction tel as [|[na [b|] A sd] tel ih] in args, acc, τ |- *.
  - now destruct args.
  - cbn [spine_substitution decl_body List.rev]. unfold to_extended_list, to_extended_list_k.
    now rw reln_snoc_for_spine.
  - destruct args as [|arg args]; [discriminate|].
    cbn [spine_substitution decl_body List.rev]. unfold to_extended_list, to_extended_list_k.
    rw reln_snoc_for_spine. cbn [decl_body Nat.add map].
    intro made. f_equal; [|exact (ih _ _ _ made)].
    destruct (spine_substitution_suffix _ _ _ _ made) as [entries [-> length_eq]].
    cbn [subst]. rw ?Nat.sub_0_r List.length_rev.
    rw (nth_error_app_ge entries (arg :: acc) #|tel| ltac:(lia)).
    rw length_eq Nat.sub_diag. cbn [nth_error]. now rw lift_zero.
Qed.

(** Split a successful walk at the end of a complete argument block. *)
Lemma spine_substitution_split outer inner args rest acc τ :
  #|args| = context_assumptions outer ->
  spine_substitution (outer ++ inner) (args ++ rest) acc = Some τ ->
  ∑ middle, spine_substitution outer args acc = Some middle ×
    spine_substitution inner rest middle = Some τ.
Proof.
  induction outer as [|[na [body|] A sd] outer ih] in args, acc, τ |- *.
  - destruct args; [|discriminate]. intros _ made. now exists acc.
  - cbn [length context_assumptions decl_body spine_substitution app].
    intros count made. exact (ih _ _ _ count made).
  - destruct args as [|arg args]; [discriminate|].
    cbn [length context_assumptions decl_body spine_substitution app].
    intros [= count] made. exact (ih _ _ _ count made).
Qed.

(** Motive binders are all assumptions, so their values are accumulated in
    reverse order without evaluating any let body. *)
Lemma spine_substitution_assumptions tel args acc :
  All (fun decl : context_decl => decl.(decl_body) = None) tel ->
  #|args| = #|tel| ->
  spine_substitution tel args acc = Some (List.rev args ++ acc).
Proof.
  intro assumptions. induction assumptions as [|[na [body|] A sd] tel none rest ih]
    in args, acc |- *.
  - destruct args; [reflexivity|discriminate].
  - discriminate.
  - destruct args as [|arg args]; [discriminate|].
    intros [= count]. cbn [spine_substitution decl_body List.rev].
    rw (ih _ _ count). now rw -app_assoc.
Qed.

(** Type a pair of complete argument blocks, carrying the substitution from
    the earlier one into the types expected by the later one. *)
Lemma ctx_inst_concat (typing : context -> term -> term -> Type) Γ outer inner args rest acc σ :
  ctx_inst typing Γ args (subst_telescope acc 0 outer) ->
  spine_substitution outer args acc = Some σ ->
  ctx_inst typing Γ rest (subst_telescope σ 0 inner) ->
  ctx_inst typing Γ (args ++ rest) (subst_telescope acc 0 (outer ++ inner)).
Proof.
  induction outer as [|[na [body|] A sd] outer ih] in args, acc, σ |- *.
  - cbn [List.app spine_substitution].
    change (subst_telescope acc 0 []) with (@nil context_decl).
    intros supplied.
    depelim supplied. intros [= <-] tail. exact tail.
  - rw (subst_telescope_cons acc 0). cbn [subst_decl map_decl decl_body].
    intros supplied. depelim supplied. cbn [spine_substitution decl_body app].
    intros made tail. rw subst_telescope_cons.
    eapply ctx_inst_def.
    rw -(subst_app_telescope [subst0 acc body] acc 0) in supplied.
    pose proof (ih _ _ _ supplied made tail) as combined.
    rw subst_app_telescope in combined. exact combined.
  - rw (subst_telescope_cons acc 0). cbn [subst_decl map_decl decl_body].
    intros supplied. depelim supplied. cbn [spine_substitution decl_body app].
    intros made tail. rw subst_telescope_cons.
    eapply ctx_inst_ass; [exact t0|].
    match type of made with
    | spine_substitution _ _ (?arg :: _) = _ =>
        rw -(subst_app_telescope [arg] acc 0) in supplied
    end.
    pose proof (ih _ _ _ supplied made tail) as combined.
    rw subst_app_telescope in combined. exact combined.
Qed.

(** Invert a typed application walk at a completed argument block. *)
Lemma ctx_inst_split_at (typing : context -> term -> term -> Type) Γ outer inner args rest acc σ :
  spine_substitution outer args acc = Some σ ->
  ctx_inst typing Γ (args ++ rest) (subst_telescope acc 0 (outer ++ inner)) ->
  ctx_inst typing Γ args (subst_telescope acc 0 outer) ×
    ctx_inst typing Γ rest (subst_telescope σ 0 inner).
Proof.
  induction outer as [|[na [body|] A sd] outer ih] in args, acc, σ |- *.
  - destruct args; [|discriminate]. cbn [spine_substitution app].
    intros [= <-] supplied. split; [constructor|exact supplied].
  - cbn [spine_substitution decl_body app]. rw !subst_telescope_cons.
    intros made supplied. depelim supplied.
    rw -(subst_app_telescope [subst0 acc body] acc 0) in supplied.
    destruct (ih _ _ _ made supplied) as [prefix tail].
    split; [|exact tail]. eapply ctx_inst_def.
    change (ctx_inst typing Γ args (subst_telescope ([subst0 acc body] ++ acc) 0 outer)) in prefix.
    now rw subst_app_telescope in prefix.
  - destruct args as [|arg args]; [discriminate|].
    cbn [spine_substitution decl_body app]. rw !subst_telescope_cons.
    intros made supplied. depelim supplied.
    rw -(subst_app_telescope [arg] acc 0) in supplied.
    destruct (ih _ _ _ made supplied) as [prefix tail].
    split; [|exact tail]. eapply ctx_inst_ass; [exact t0|].
    change (ctx_inst typing Γ args (subst_telescope ([arg] ++ acc) 0 outer)) in prefix.
    now rw subst_app_telescope in prefix.
Qed.

Section Typing.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context {Σ : global_env_ext}.

Lemma wf_sort_type1 : wf_sort Σ Sort.type1.
Proof.
  cbn. intros l found%LevelExprSet.singleton_spec. subst l.
  apply global_ext_levels_InSet.
Qed.

Lemma wf_sort_super s : wf_sort Σ s -> wf_sort Σ (Sort.super s).
Proof.
  destruct s; cbn.
  1,2: intros _; apply wf_sort_type1.
  intros declared l found.
  apply Universes.spec_map_succ in found as [l' [member ->]].
  exact (declared _ member).
Qed.

Lemma wf_sort_product s s' : wf_sort Σ s -> wf_sort Σ s' ->
  wf_sort Σ (Sort.sort_of_product s s').
Proof.
  destruct s, s'; cbn; auto.
  intros left right l [found|found]%LevelExprSet.union_spec.
  - exact (left _ found).
  - exact (right _ found).
Qed.

Local Notation "Γ ⊢ t ∶ T" :=
  (typing scheme Σ Γ t T) (at level 70).

Lemma annotated_prod_decl Γ na sA sB A B U :
  Γ ⊢ tProd na sA sB A B ∶ U ->
  lift_typing (typing scheme) Σ Γ (j_vass_s na A sA).
Proof.
  intro sorted. depind sorted; try discriminate;
    repeat match goal with H : _ = _ |- _ => progress (inversion H; subst; clear H) end; eauto.
Qed.

Lemma annotated_prod_codomain Γ na sA sB A B U :
  Γ ⊢ tProd na sA sB A B ∶ U ->
  (Γ ,, vass na sA A) ⊢ B ∶ tSort sB.
Proof.
  intro sorted. depind sorted; try discriminate;
    repeat match goal with H : _ = _ |- _ => progress (inversion H; subst; clear H) end; eauto.
Qed.

Lemma annotated_let_body Γ na sd b A t T U :
  Γ ⊢ tLetIn na sd b A t T ∶ U ->
  lift_typing (typing scheme) Σ Γ
    (Judge (Some b) A (Some sd) (Some na.(binder_relevance))) ×
  ((Γ ,, vdef na sd b A) ⊢ t ∶ T).
Proof.
  intro typed. depind typed; try discriminate;
    repeat match goal with H : _ = _ |- _ => progress (inversion H; subst; clear H) end; eauto.
Qed.

Lemma annotated_app_head Γ na sA sB A B f a U :
  Γ ⊢ tApp na sA sB A B f a ∶ U ->
  Γ ⊢ f ∶ tProd na sA sB A B.
Proof.
  intro typed. depind typed; try discriminate;
    repeat match goal with H : _ = _ |- _ => progress (inversion H; subst; clear H) end; eauto.
Qed.

Lemma annotated_app_argument Γ na sA sB A B f a U :
  Γ ⊢ tApp na sA sB A B f a ∶ U ->
  Γ ⊢ a ∶ A.
Proof.
  intro typed. depind typed; try discriminate;
    repeat match goal with H : _ = _ |- _ => progress (inversion H; subst; clear H) end; eauto.
Qed.

Lemma annotated_mkApps_head Γ args f T :
  Γ ⊢ mkApps f args ∶ T -> ∑ U, (Γ ⊢ f ∶ U).
Proof.
  induction args as [|arg args ih] in f, T |- *; intro applied.
  - now exists T.
  - cbn in applied. destruct (ih _ _ applied) as [U typed].
    eexists. exact (annotated_app_head _ _ _ _ _ _ _ _ _ typed).
Qed.

(** Abstract a sorted type over an annotated telescope, including local
    definitions. The sorts of assumption binders are supplied by the caller. *)
Lemma type_annotated_prod Γ Δ T s :
  All (fun d : context_decl => wf_sort Σ d.(decl_sort)) Δ ->
  wf_sort Σ s ->
  ((Γ ,,, Δ) ⊢ T ∶ tSort s) ->
  Γ ⊢ it_mkProd_or_LetIn Δ s T ∶ tSort (it_sort_of_prod Δ s).
Proof.
  intros sorts. induction sorts as [|[na [b|] A sd] Δ wf_decl sorts ih] in T, s |- *.
  - cbn. auto.
  - intros wf_result typed. cbn in typed |- *. apply ih; [exact wf_result|].
    pose proof (@typing_wf_local cf scheme _ _ _ _ typed) as local.
    eapply type_LetIn; [exact (All_local_env_tip local).2| |exact typed].
    exact (type_Sort _ _ _ s local wf_result).
  - intros wf_result typed. cbn in typed |- *.
    apply ih; [exact (wf_sort_product _ _ wf_decl wf_result)|].
    pose proof (@typing_wf_local cf scheme _ _ _ _ typed) as local.
    eapply type_Prod; [exact (All_local_env_tip local).2|exact typed].
Qed.

Local Notation "Γ ⊢ t ≡ u ∶ T" :=
  (convSpec0 scheme
    (typing scheme) Σ Γ t u T) (at level 70).

(** Abstract a conversion between sorted types along a common telescope. *)
Lemma cumul_annotated_prod Γ Δ T T' s :
  All (fun d : context_decl => wf_sort Σ d.(decl_sort)) Δ ->
  wf_sort Σ s ->
  ((Γ ,,, Δ) ⊢ T ∶ tSort s) ->
  ((Γ ,,, Δ) ⊢ T' ∶ tSort s) ->
  ((Γ ,,, Δ) ⊢ T ≡ T' ∶ tSort s) ->
  (Γ ⊢ it_mkProd_or_LetIn Δ s T ≡
    it_mkProd_or_LetIn Δ s T' ∶ tSort (it_sort_of_prod Δ s)).
Proof.
  intros sorts. induction sorts as [|[na [b|] A sd] Δ wf_decl sorts ih] in T, T', s |- *.
  - cbn. auto.
  - intros wf_result left right compared. cbn in left, right, compared |- *.
    pose proof (@typing_wf_local cf scheme _ _ _ _ left) as local.
    pose proof (All_local_env_tip local).2 as binder.
    pose proof (type_Sort scheme Σ _ s local wf_result) as sorted.
    apply ih; [exact wf_result| | |].
    + eapply type_LetIn; eassumption.
    + eapply type_LetIn; eassumption.
    + eapply conv_LetIn; [reflexivity|apply eq_sort_refl|exact wf_decl|exact binder| | | |exact compared].
      * apply conv_Refl. exact (unlift_TermTyp binder).
      * apply conv_Refl. exact (unlift_TypUniv binder).
      * now apply conv_Refl.
  - intros wf_result left right compared. cbn in left, right, compared |- *.
    pose proof (@typing_wf_local cf scheme _ _ _ _ left) as local.
    pose proof (All_local_env_tip local).2 as binder.
    apply ih; [exact (wf_sort_product _ _ wf_decl wf_result)| | |].
    + eapply type_Prod; eassumption.
    + eapply type_Prod; eassumption.
    + eapply conv_Prod;
        [reflexivity|apply eq_sort_refl|exact wf_decl|apply eq_sort_refl
        |exact wf_result|exact binder| |exact compared].
      apply conv_Refl. exact (unlift_TypUniv binder).
Qed.

Section LetSubstitution.
(** The only term substitution needed to abstract over let binders is
    substitution into the sorted residual type. *)
Context (sort_let_subst : forall Γ na sd b A T s,
  ((Γ ,, vdef na sd b A) ⊢ T ∶ tSort s) ->
  (Γ ⊢ subst0 [b] T ∶ tSort s)).

Lemma type_annotated_lambda Γ Δ t T s :
  ((Γ ,,, Δ) ⊢ t ∶ T) ->
  ((Γ ,,, Δ) ⊢ T ∶ tSort s) ->
  (Γ ⊢ it_mkLambda_or_LetIn Δ T s t ∶ (it_type_of_lambda_or_LetIn Δ (T, s)).1) ×
  (Γ ⊢ (it_type_of_lambda_or_LetIn Δ (T, s)).1 ∶
    tSort (it_type_of_lambda_or_LetIn Δ (T, s)).2).
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in t, T, s |- *; cbn.
  - auto.
  - intros typed sorted. apply ih.
    + pose proof (@typing_wf_local cf scheme _ _ _ _ typed) as local.
      eapply type_LetIn; [exact (All_local_env_tip local).2|exact sorted|exact typed].
    + now eapply sort_let_subst.
  - intros typed sorted.
    pose proof (@typing_wf_local cf scheme _ _ _ _ typed) as local.
    pose proof (All_local_env_tip local).2 as binder.
    apply ih.
    + now apply type_Lambda.
    + now apply type_Prod.
Qed.

Lemma annotated_lambda_type_prod Γ Δ T s :
  All (fun d : context_decl => wf_sort Σ d.(decl_sort)) Δ ->
  wf_sort Σ s ->
  ((Γ ,,, Δ) ⊢ T ∶ tSort s) ->
  (Γ ⊢ (it_type_of_lambda_or_LetIn Δ (T, s)).1 ≡
    it_mkProd_or_LetIn Δ s T ∶ tSort (it_sort_of_prod Δ s)).
Proof.
  intros sorts. induction sorts as [|[na [b|] A sd] Δ wf_decl sorts ih] in T, s |- *.
  - cbn. intros _. now apply conv_Refl.
  - cbn. intros wf_result sorted.
    pose proof (@typing_wf_local cf scheme _ _ _ _ sorted) as local.
    pose proof (All_local_env_tip local).2 as binder.
    pose proof (type_Sort scheme Σ _ s local wf_result) as sort_typed.
    pose proof (sort_let_subst _ _ _ _ _ _ _ sorted) as subst_sorted.
    assert (let_sorted : (Γ ,,, Δ) ⊢ tLetIn na sd b A T (tSort s) ∶ tSort s).
    { eapply type_LetIn; eassumption. }
    eapply conv_Trans.
    + eapply (@typing_wf_local cf scheme).
      exact (type_annotated_prod _ _ _ _ sorts wf_result let_sorted).
    + exact (ih _ _ wf_result subst_sorted).
    + apply (cumul_annotated_prod _ _ _ _ _ sorts wf_result subst_sorted let_sorted).
      apply conv_Sym. eapply conv_zeta; eassumption.
  - cbn. intros wf_result sorted.
    pose proof (@typing_wf_local cf scheme _ _ _ _ sorted) as local.
    apply ih; [exact (wf_sort_product _ _ wf_decl wf_result)|].
    eapply type_Prod; [exact (All_local_env_tip local).2|exact sorted].
Qed.

Lemma type_annotated_lambda_prod Γ Δ t T s :
  All (fun d : context_decl => wf_sort Σ d.(decl_sort)) Δ ->
  wf_sort Σ s ->
  ((Γ ,,, Δ) ⊢ t ∶ T) ->
  ((Γ ,,, Δ) ⊢ T ∶ tSort s) ->
  (Γ ⊢ it_mkLambda_or_LetIn Δ T s t ∶ it_mkProd_or_LetIn Δ s T).
Proof.
  intros sorts wf_result typed sorted.
  eapply type_Conv.
  - exact (type_annotated_lambda _ _ _ _ _ typed sorted).1.
  - exact (type_annotated_prod _ _ _ _ sorts wf_result sorted).
  - exact (annotated_lambda_type_prod _ _ _ _ sorts wf_result sorted).
Qed.

Context (sort_assumption_subst : forall Γ na sd A T s a,
  ((Γ ,, vass na sd A) ⊢ T ∶ tSort s) ->
  (Γ ⊢ a ∶ A) ->
  (Γ ⊢ subst0 [a] T ∶ tSort s)).
(** Only the binder sorts determine the sort of the folded telescope. *)
Lemma wf_sort_annotated_prod Δ s :
  All (fun d : context_decl => wf_sort Σ d.(decl_sort)) Δ ->
  wf_sort Σ s ->
  wf_sort Σ (it_sort_of_prod Δ s).
Proof.
  induction 1 as [|[na [b|] A sd] Δ binder rest ih] in s |- *; cbn.
  - exact (fun sorted => sorted).
  - apply ih.
  - intro sorted. apply ih, wf_sort_product; assumption.
Qed.

(** A typed telescope walk supplies each application argument and the
    substitution into the final result. Let-bound entries consume no argument. *)
Lemma type_app_spine_tel Γ tel :
  forall s T σ args f,
  All (fun d : context_decl => wf_sort Σ d.(decl_sort)) tel ->
  wf_sort Σ s ->
  ctx_inst (typing scheme Σ) Γ args
    (subst_telescope σ 0 tel) ->
  (Γ ⊢ f ∶ subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T)) ->
  (Γ ⊢ subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T) ∶ tSort (it_sort_of_prod (List.rev tel) s)) ->
  ∑ τ, spine_substitution tel args σ = Some τ ×
    (Γ ⊢ mkApps f (app_spine_tel tel s T σ args) ∶ subst0 τ T) ×
    (Γ ⊢ subst0 τ T ∶ tSort s).
Proof.
  induction tel as [|[na [b|] A sd] tel ih]; intros s T σ args f sorts wf_result walk head sorted.
  - cbn in walk. depelim walk. exists σ. exact (eq_refl, (head, sorted)).
  - assert (tail_sorts : All (fun d : context_decl => wf_sort Σ d.(decl_sort)) tel)
      by (now depelim sorts).
    rw subst_telescope_cons in walk. cbn in walk. depelim walk.
    cbn [List.rev] in head, sorted.
    rw it_mkProd_or_LetIn_app /= in head, sorted.
    destruct (annotated_let_body _ _ _ _ _ _ _ _ sorted) as [binder codomain].
    pose proof (sort_let_subst _ _ _ _ _ _ _ codomain) as residual.
    assert (retyped : Γ ⊢ f ∶ subst0 [subst0 σ b]
      (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T))).
    { eapply type_Conv; [exact head|exact residual|].
      eapply conv_zeta; [exact binder|exact codomain|].
      apply type_Sort.
      - eapply (@typing_wf_local cf scheme). exact codomain.
      - apply wf_sort_annotated_prod; [|exact wf_result].
        now apply All_rev. }
    rw -(subst_app_simpl [subst0 σ b] σ 0) in retyped, residual.
    rw -(subst_app_telescope [subst0 σ b] σ 0) in walk.
    destruct (ih s T _ _ f tail_sorts wf_result walk retyped residual) as [τ [substituted [typed result_sorted]]].
    exists τ. exact (substituted, (typed, result_sorted)).
  - assert (tail_sorts : All (fun d : context_decl => wf_sort Σ d.(decl_sort)) tel)
      by (now depelim sorts).
    rw subst_telescope_cons in walk. cbn in walk. depelim walk.
    cbn [List.rev] in head, sorted.
    rw it_mkProd_or_LetIn_app /= in head, sorted.
    pose proof (annotated_prod_decl _ _ _ _ _ _ _ sorted) as binder.
    pose proof (annotated_prod_codomain _ _ _ _ _ _ _ sorted) as codomain.
    pose proof (sort_assumption_subst _ _ _ _ _ _ _ codomain t0) as residual.
    assert (applied : Γ ⊢ tApp na sd (it_sort_of_prod (List.rev tel) s) (subst0 σ A)
      (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)) f i ∶
      subst0 [i] (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T))).
    { eapply type_App; eassumption. }
    rw -(subst_app_simpl [i] σ 0) in applied, residual.
    rw -(subst_app_telescope [i] σ 0) in walk.
    destruct (ih s T _ _ _ tail_sorts wf_result walk applied residual) as [τ [substituted [typed result_sorted]]].
    exists τ. exact (substituted, (typed, result_sorted)).
Qed.

Lemma type_app_spine Γ Δ args f s T :
  All (fun d : context_decl => wf_sort Σ d.(decl_sort)) Δ ->
  wf_sort Σ s ->
  ctx_inst (typing scheme Σ) Γ args (List.rev Δ) ->
  (Γ ⊢ f ∶ it_mkProd_or_LetIn Δ s T) ->
  (Γ ⊢ it_mkProd_or_LetIn Δ s T ∶ tSort (it_sort_of_prod Δ s)) ->
  ∑ τ, spine_substitution (List.rev Δ) args [] = Some τ ×
    (Γ ⊢ mkApps f (app_spine Δ s T args) ∶ subst0 τ T) ×
    (Γ ⊢ subst0 τ T ∶ tSort s).
Proof.
  intros sorts wf_result.
  assert (reversed : All (fun d : context_decl => wf_sort Σ d.(decl_sort)) (List.rev Δ))
    by (now apply All_rev).
  pose proof (type_app_spine_tel Γ (List.rev Δ) s T [] args f reversed wf_result) as walk.
  now rw List.rev_involutive subst_telescope_empty !subst_empty in walk.
Qed.

(** Close a comparison over a common sequence of index and scrutinee
    binders, retaining the type of the annotated abstraction. *)
Lemma cumul_annotated_lambda_same_context Γ Δ T s t u :
  All (fun d : context_decl => wf_sort Σ d.(decl_sort)) Δ ->
  wf_sort Σ s ->
  ((Γ ,,, Δ) ⊢ T ∶ tSort s) ->
  ((Γ ,,, Δ) ⊢ t ≡ u ∶ T) ->
  (Γ ⊢ it_mkLambda_or_LetIn Δ T s t ≡ it_mkLambda_or_LetIn Δ T s u ∶
    (it_type_of_lambda_or_LetIn Δ (T, s)).1).
Proof.
  intros sorts. induction sorts as [|[na [b|] A sd] Δ wf_decl sorts ih] in T, s, t, u |- *.
  - cbn. auto.
  - intros wf_result sorted compared. cbn in sorted, compared |- *.
    pose proof (@typing_wf_local cf scheme _ _ _ _ sorted) as local.
    pose proof (All_local_env_tip local).2 as binder.
    apply ih; [exact wf_result|eapply sort_let_subst; exact sorted|].
    eapply conv_LetIn; [reflexivity|apply eq_sort_refl|exact wf_decl|exact binder| | | |exact compared].
    + apply conv_Refl. exact (unlift_TermTyp binder).
    + apply conv_Refl. exact (unlift_TypUniv binder).
    + now apply conv_Refl.
  - intros wf_result sorted compared. cbn in sorted, compared |- *.
    pose proof (@typing_wf_local cf scheme _ _ _ _ sorted) as local.
    pose proof (All_local_env_tip local).2 as binder.
    apply ih; [now apply wf_sort_product|now eapply type_Prod|].
    eapply conv_Lambda;
      [reflexivity|apply eq_sort_refl|exact wf_decl|apply eq_sort_refl
      |exact wf_result|exact binder| | |exact compared].
    + apply conv_Refl. exact (unlift_TypUniv binder).
    + now apply conv_Refl.
Qed.

End LetSubstitution.
End Typing.

(** Compare telescope declarations that differ only in the names of binders. *)
Definition same_decl_up_to_name (d d' : context_decl) : Prop :=
  (d.(decl_body) = d'.(decl_body)) /\ (d.(decl_type) = d'.(decl_type)) /\
  (d.(decl_sort) = d'.(decl_sort)) /\ eq_binder_annot d.(decl_name) d'.(decl_name).
Lemma same_decls_sort_of_prod Δ Δ' s :
  All2 same_decl_up_to_name Δ Δ' -> it_sort_of_prod Δ s = it_sort_of_prod Δ' s.
Proof.
  intro related.
  induction related as [|[na body A sd] [na' body' A' sd'] Δ Δ' same rest ih] in s |- *;
    [reflexivity|].
  destruct same as [bodies [_ [sorts _]]]. cbn in bodies, sorts.
  subst body' sd'. destruct body; cbn; apply ih.
Qed.

Lemma same_decl_subst values k d d' :
  same_decl_up_to_name d d' ->
  same_decl_up_to_name (subst_decl values k d) (subst_decl values k d').
Proof.
  destruct d as [na body A s], d' as [na' body' A' s'].
  intros [bodies [types [sorts names]]]. cbn in bodies, types, sorts, names.
  subst body' A' s'. destruct body; now repeat split.
Qed.

Lemma same_context_subst values k Δ Δ' :
  All2 same_decl_up_to_name Δ Δ' ->
  All2 same_decl_up_to_name (subst_context values k Δ) (subst_context values k Δ').
Proof.
  intro related. pose proof (All2_length related) as lengths.
  rw !subst_context_alt -lengths. apply All2_mapi.
  eapply All2_impl; [exact related|]. intros d d' names i. now apply same_decl_subst.
Qed.

Lemma rename_context_matches names Δ :
  Forall2 (fun name d => eq_binder_annot d.(decl_name) name) names Δ ->
  All2 same_decl_up_to_name Δ (map2 set_binder_name names Δ).
Proof.
  intros binders. apply Forall2_All2 in binders.
  induction binders as [|name [na body A s] names Δ binder rest ih]; cbn [map2]; constructor.
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|exact binder].
  - exact ih.
Qed.

Section NamedSpines.
Context {cf : checker_flags}
  (scheme : PElimEliminators.induction_hypothesis_scheme)
  (Σ : global_env_ext).
Local Abbreviation typed := (typing scheme Σ).
Local Abbreviation conv := (fun Γ => convSpec0 scheme
  (typing scheme) Σ Γ).

Lemma cumul_annotated_prod_names Γ Δ Δ' T T' s :
  All2 same_decl_up_to_name Δ Δ' ->
  All (fun d : context_decl => wf_sort Σ d.(decl_sort)) Δ ->
  wf_sort Σ s ->
  typed (Γ ,,, Δ) T (tSort s) ->
  conv (Γ ,,, Δ) T T' (tSort s) ->
  conv Γ (it_mkProd_or_LetIn Δ s T) (it_mkProd_or_LetIn Δ' s T')
    (tSort (it_sort_of_prod Δ s)).
Proof.
  intro renamed.
  induction renamed as [|[na [b|] A sd] [na' [b'|] A' sd'] Δ Δ' same names ih]
    in T, T', s |- *; [cbn; auto|..];
    destruct same as [bodies [types [sorts_eq names_eq]]];
    cbn in bodies, types, sorts_eq, names_eq;
    try discriminate; subst A' sd'.
  - injection bodies as <-. intros sorts sort_ok term_at cmp.
    depelim sorts. cbn in term_at, cmp |- *.
    pose proof (@typing_wf_local cf scheme _ _ _ _ term_at) as local.
    pose proof (All_local_env_tip local).2 as binder.
    pose proof (type_Sort scheme Σ _ s local sort_ok) as sorted.
    apply ih; [assumption|exact sort_ok| |].
    + eapply type_LetIn; eassumption.
    + eapply conv_LetIn; [exact names_eq|apply eq_sort_refl|assumption|exact binder| | | |exact cmp].
      * apply conv_Refl. exact (unlift_TermTyp binder).
      * apply conv_Refl. exact (unlift_TypUniv binder).
      * now apply conv_Refl.
  - intros sorts sort_ok term_at cmp.
    depelim sorts. cbn in term_at, cmp |- *.
    pose proof (@typing_wf_local cf scheme _ _ _ _ term_at) as local.
    pose proof (All_local_env_tip local).2 as binder.
    assert (product_sort : wf_sort Σ (Sort.sort_of_product sd s)) by now apply wf_sort_product.
    apply ih; [assumption|exact product_sort| |].
    + eapply type_Prod; eassumption.
    + eapply conv_Prod; [exact names_eq|apply eq_sort_refl|assumption|apply eq_sort_refl|exact sort_ok|
        exact binder| |exact cmp].
      apply conv_Refl. exact (unlift_TypUniv binder).
Qed.

Lemma type_annotated_prod_body Γ Δ T s :
  typed Γ (it_mkProd_or_LetIn Δ s T) (tSort (it_sort_of_prod Δ s)) ->
  typed (Γ ,,, Δ) T (tSort s).
Proof.
  revert Γ. induction Δ as [|d Δ ih] using rev_ind; [trivial|].
  intros Γ sorted. rw it_mkProd_or_LetIn_app in sorted.
  destruct d as [na [b|] A sd].
  - cbn in sorted.
    destruct (annotated_let_body scheme _ _ _ _ _ _ _ _ sorted)
      as [_ opened].
    specialize (ih _ opened). unfold app_context, snoc in *. now rw -app_assoc.
  - cbn in sorted.
    pose proof (annotated_prod_codomain scheme
      _ _ _ _ _ _ _ sorted) as opened.
    specialize (ih _ opened). unfold app_context, snoc in *. now rw -app_assoc.
Qed.

Local Lemma wf_decl_sorts_subst σ k Δ :
  All (fun d : context_decl => wf_sort Σ d.(decl_sort)) Δ ->
  All (fun d : context_decl => wf_sort Σ d.(decl_sort)) (subst_context σ k Δ).
Proof.
  induction 1 as [|d Δ head rest ih]; [constructor|].
  rw subst_context_snoc /snoc. now constructor.
Qed.

Lemma cumul_annotated_spine_tel_names
    (sort_assumption_subst : forall Γ na sd A B s a,
      typed (Γ ,, vass na sd A) B (tSort s) ->
      typed Γ a A -> typed Γ (subst0 [a] B) (tSort s))
    (sort_let_subst : forall Γ na sd A B s b,
      typed (Γ ,, vdef na sd b A) B (tSort s) ->
      typed Γ (subst0 [b] B) (tSort s))
    Γ tel tel' s T σ args f f' :
  All2 same_decl_up_to_name tel tel' ->
  All (fun d : context_decl => wf_sort Σ d.(decl_sort)) tel ->
  wf_sort Σ s ->
  ctx_inst typed Γ args (subst_telescope σ 0 tel) ->
  typed Γ f (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T)) ->
  typed Γ (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T))
    (tSort (it_sort_of_prod (List.rev tel) s)) ->
  conv Γ f f' (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T)) ->
  ∑ τ, spine_substitution tel args σ = Some τ ×
    conv Γ (mkApps f (app_spine_tel tel s T σ args))
      (mkApps f' (app_spine_tel tel' s T σ args)) (subst0 τ T).
Proof.
  intro names.
  induction names as [|[na [b|] A sd] [na' [b'|] A' sd'] tel tel' same names ih]
    in σ, args, f, f' |- *.
  1: intros _ _ walk head sorted compared; cbn in walk; depelim walk;
    exists σ; exact (eq_refl, compared).
  all: destruct same as [bodies [types [sorts_eq names_eq]]];
    cbn in bodies, types, sorts_eq, names_eq;
    try discriminate; subst A' sd'.
  - injection bodies as <-. intros sorts wf_result walk head sorted compared.
    assert (tail_sorts : All (fun d : context_decl => wf_sort Σ d.(decl_sort)) tel)
      by (now depelim sorts).
    rw subst_telescope_cons in walk. cbn in walk. depelim walk.
    cbn [List.rev] in head, sorted, compared.
    rw it_mkProd_or_LetIn_app /= in head, sorted, compared.
    destruct (annotated_let_body scheme _ _ _ _ _ _ _ _ sorted)
      as [binder codomain].
    pose proof (sort_let_subst _ _ _ _ _ _ _ codomain) as residual.
    assert (retyped : typed Γ f (subst0 [subst0 σ b]
      (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)))).
    { eapply type_Conv; [exact head|exact residual|].
      eapply conv_zeta; [exact binder|exact codomain|].
      apply type_Sort.
      - eapply (@typing_wf_local cf scheme). exact codomain.
      - apply wf_sort_annotated_prod; [now apply All_rev|exact wf_result]. }
    assert (compared_residual : conv Γ f f' (subst0 [subst0 σ b]
      (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)))).
    { eapply conv_Conv; [exact compared|exact residual|].
      eapply conv_zeta; [exact binder|exact codomain|].
      apply type_Sort.
      - eapply (@typing_wf_local cf scheme). exact codomain.
      - apply wf_sort_annotated_prod; [now apply All_rev|exact wf_result]. }
    rw -(subst_app_simpl [subst0 σ b] σ 0) in retyped, residual, compared_residual.
    rw -(subst_app_telescope [subst0 σ b] σ 0) in walk.
    exact (ih _ _ _ _ tail_sorts wf_result walk retyped residual compared_residual).
  - intros sorts wf_result walk head sorted compared.
    assert (tail_sorts : All (fun d : context_decl => wf_sort Σ d.(decl_sort)) tel)
      by (now depelim sorts).
    assert (head_sort : wf_sort Σ sd) by (now depelim sorts).
    rw subst_telescope_cons in walk. cbn in walk. depelim walk.
    cbn [List.rev] in head, sorted, compared.
    rw it_mkProd_or_LetIn_app /= in head, sorted, compared.
    pose proof (annotated_prod_decl scheme _ _ _ _ _ _ _ sorted)
      as binder.
    pose proof (annotated_prod_codomain scheme _ _ _ _ _ _ _ sorted)
      as codomain.
    pose proof (sort_assumption_subst _ _ _ _ _ _ _ codomain t0) as residual.
    assert (applied : typed Γ
      (tApp na sd (it_sort_of_prod (List.rev tel) s) (subst0 σ A)
        (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)) f i)
      (subst0 [i] (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)))).
    { eapply type_App; eassumption. }
    assert (codomain_at : conv (Γ ,, vass na sd (subst0 σ A))
      (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T))
      (subst σ 1 (it_mkProd_or_LetIn (List.rev tel') s T))
      (tSort (it_sort_of_prod (List.rev tel) s))).
    { rw !subst_it_mkProd_or_LetIn.
      replace (#|List.rev tel'| + 1) with (#|List.rev tel| + 1)
        by (rw !List.length_rev (All2_length names); reflexivity).
      pose proof (type_annotated_prod_body (Γ ,, vass na sd (subst0 σ A))
        (subst_context σ 1 (List.rev tel)) (subst σ (#|List.rev tel| + 1) T) s) as unfolded.
      assert (body : typed (Γ ,, vass na sd (subst0 σ A) ,,, subst_context σ 1 (List.rev tel))
        (subst σ (#|List.rev tel| + 1) T) (tSort s)).
      { apply unfolded. rw -subst_it_mkProd_or_LetIn subst_it_sort_of_prod. exact codomain. }
      rw -(subst_it_sort_of_prod σ 1 (List.rev tel) s).
      apply cumul_annotated_prod_names.
      - apply same_context_subst. now apply All2_rev.
      - apply wf_decl_sorts_subst. now apply All_rev.
      - exact wf_result.
      - exact body.
      - now apply conv_Refl. }
    assert (applied_cmp : conv Γ
      (tApp na sd (it_sort_of_prod (List.rev tel) s) (subst0 σ A)
        (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)) f i)
      (tApp na' sd (it_sort_of_prod (List.rev tel') s) (subst0 σ A)
        (subst σ 1 (it_mkProd_or_LetIn (List.rev tel') s T)) f' i)
      (subst0 [i] (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)))).
    { eapply conv_App.
      - exact names_eq.
      - apply eq_sort_refl.
      - exact head_sort.
      - rw (same_decls_sort_of_prod _ _ _ (All2_rev _ _ _ _ _ names)). apply eq_sort_refl.
      - rw -(same_decls_sort_of_prod _ _ _ (All2_rev _ _ _ _ _ names)).
        apply wf_sort_annotated_prod; [now apply All_rev|exact wf_result].
      - exact binder.
      - apply conv_Refl. exact (unlift_TypUniv binder).
      - exact codomain_at.
      - exact compared.
      - now apply conv_Refl. }
    rw -(subst_app_simpl [i] σ 0) in applied, residual, applied_cmp.
    rw -(subst_app_telescope [i] σ 0) in walk.
    exact (ih _ _ _ _ tail_sorts wf_result walk applied residual applied_cmp).
Qed.

(** Renaming the binders in the annotated application's type does not
    change the computation of its result type. *)
Lemma cumul_annotated_spine_names
    (sort_assumption_subst : forall Γ na sd A B s a,
      typed (Γ ,, vass na sd A) B (tSort s) ->
      typed Γ a A -> typed Γ (subst0 [a] B) (tSort s))
    (sort_let_subst : forall Γ na sd A B s b,
      typed (Γ ,, vdef na sd b A) B (tSort s) ->
      typed Γ (subst0 [b] B) (tSort s))
    Γ Δ Δ' s T args f :
  All2 same_decl_up_to_name Δ Δ' ->
  All (fun d : context_decl => wf_sort Σ d.(decl_sort)) Δ ->
  wf_sort Σ s ->
  ctx_inst typed Γ args (List.rev Δ) ->
  typed Γ f (it_mkProd_or_LetIn Δ s T) ->
  typed Γ (it_mkProd_or_LetIn Δ s T) (tSort (it_sort_of_prod Δ s)) ->
  ∑ τ, spine_substitution (List.rev Δ) args [] = Some τ ×
    conv Γ (mkApps f (app_spine Δ s T args))
      (mkApps f (app_spine Δ' s T args)) (subst0 τ T).
Proof.
  intros names sorts wf_result walk head sorted.
  pose proof (All2_rev _ _ _ _ _ names) as related_reversed.
  assert (reversed_sorts : All (fun d : context_decl => wf_sort Σ d.(decl_sort)) (List.rev Δ))
    by (now apply All_rev).
  pose proof (cumul_annotated_spine_tel_names sort_assumption_subst sort_let_subst
    Γ _ _ s T [] args f f related_reversed reversed_sorts wf_result) as compare.
  rw subst_telescope_empty List.rev_involutive !subst_empty in compare.
  apply compare; [exact walk|exact head|exact sorted|now apply conv_Refl].
Qed.
End NamedSpines.

Section AnnotatedSpineInversion.
Import PElimEnvTyping.
Context {cf : checker_flags} (scheme : induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (typing scheme Σ).

Local Lemma annotated_app_telescope_arguments Γ tel s T σ args τ f U :
  spine_substitution tel args σ = Some τ ->
  typed Γ (mkApps f (app_spine_tel tel s T σ args)) U ->
  ctx_inst typed Γ args (subst_telescope σ 0 tel).
Proof.
  induction tel as [|[na [body|] A sd] tel ih] in σ, args, f, τ, U |- *.
  - destruct args; [|discriminate]. intros _ _. constructor.
  - cbn [spine_substitution app_spine_tel decl_body]. intros computed application.
    rw subst_telescope_cons. apply ctx_inst_def.
    rw -(subst_app_telescope [subst0 σ body] σ 0 tel).
    exact (ih _ _ _ _ _ computed application).
  - destruct args as [|arg args]; [discriminate|].
    cbn [spine_substitution app_spine_tel decl_body decl_sort decl_name decl_type mkApps].
    intros computed application.
    rw subst_telescope_cons. apply ctx_inst_ass.
    + destruct (annotated_mkApps_head _ _ _ _ _ application) as [B typed_prefix].
      eapply annotated_app_argument. exact typed_prefix.
    + rw -(subst_app_telescope [arg] σ 0 tel).
      exact (ih _ _ _ _ _ computed application).
Qed.

(** The arguments of a typed generated application follow the telescope,
    with local definitions substituted even though they add no application. *)
Lemma annotated_app_spine_arguments Γ Δ s T args τ f U :
  spine_substitution (List.rev Δ) args [] = Some τ ->
  typed Γ (mkApps f (app_spine Δ s T args)) U ->
  ctx_inst typed Γ args (List.rev Δ).
Proof.
  unfold app_spine. intros computed application.
  pose proof (annotated_app_telescope_arguments _ _ _ _ _ _ _ _ _ computed application) as arguments.
  now rw subst_telescope_empty in arguments.
Qed.
End AnnotatedSpineInversion.
