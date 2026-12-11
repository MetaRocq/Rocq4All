(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICInduction PCUICLiftSubst PCUICTyping
  PCUICAlphaAdmissible.
From MetaRocq.PCUIC Require Import PCUICAstUtils PCUICGlobalEnv PCUICClosedTyp.
From MetaRocq.SafeChecker Require Import PCUICPositivityPreservation PCUICNestedPositivityFreshness.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity Require Import
  PCUICSyntacticPositivity.
From Stdlib Require Import ssreflect Lia.
Import PCUICEnvironment.

(** A block-free field is accepted without inspecting its shape. *)
Lemma positive_argument_absent kn ninds t :
  no_ind_occ kn t = true -> positive_argument kn ninds t = true.
Proof.
  destruct t; cbn [positive_argument]; intro absent; now rw absent.
Qed.

(** Substituting block-free values preserves field positivity. *)
Lemma positive_argument_subst kn ninds t values k
    (free : forallb (no_ind_occ kn) values = true) :
  positive_argument kn ninds t = true ->
  positive_argument kn ninds (subst values k t) = true.
Proof.
  induction t using term_forall_list_ind in k |- *; intro positive.
  all: match type of positive with
    | positive_argument _ _ ?t = true =>
      destruct (no_ind_occ kn t) eqn:absent
    end.
  all: try solve [apply positive_argument_absent;
    exact (no_ind_occ_subst kn _ values k free absent)].
  all: cbn [positive_argument] in positive; rw absent in positive; try discriminate.
  - apply andb_true_iff in positive as [domain codomain].
    cbn [subst positive_argument].
    destruct (no_ind_occ kn (tProd n sA sB (subst values k t1)
      (subst values (S k) t2))); [reflexivity|].
    apply andb_true_iff. split; [|now apply IHt2].
    exact (no_ind_occ_subst kn t1 values k free domain).
  - apply andb_true_iff in positive as [prefix body].
    apply andb_true_iff in prefix as [value domain].
    cbn [subst positive_argument].
    destruct (no_ind_occ kn (tLetIn n sB (subst values k t1)
      (subst values k t2) (subst values (S k) t3) (subst values (S k) t4)));
      [reflexivity|].
    apply andb_true_iff. split; [|now apply IHt3].
    apply andb_true_iff. split;
      eapply no_ind_occ_subst; eassumption.
  - cbn [subst positive_argument].
    destruct (no_ind_occ kn (tInd i u (map (subst values k) args)));
      [reflexivity|].
    apply andb_true_iff in positive as [head arguments].
    rw head. cbn. rw forallb_map.
    apply All_forallb. eapply All_impl; [exact (forallb_All _ _ arguments)|].
    intros arg absent_arg. exact (no_ind_occ_subst kn arg values k free absent_arg).
Qed.


(** Acceptance after substitution implies acceptance before substitution:
    substitution cannot hide a syntactic recursive occurrence. *)
Lemma positive_argument_subst_inv kn ninds t values k :
  positive_argument kn ninds (subst values k t) = true ->
  positive_argument kn ninds t = true.
Proof.
  induction t using term_forall_list_ind in k |- *; intro positive.
  all: match type of positive with
    | positive_argument _ _ ?subject = true =>
      destruct (no_ind_occ kn subject) eqn:absent
    end.
  all: try solve [apply positive_argument_absent;
    exact (no_ind_occ_subst_rev kn values k _ absent)].
  all: match goal with
    | |- positive_argument _ _ ?source = true =>
      destruct (no_ind_occ kn source) eqn:source_absent
    end.
  all: try solve [now apply positive_argument_absent].
  all: cbn [subst] in positive, absent.
  all: cbn [positive_argument] in positive |- *;
    rw ?absent in positive; rw ?source_absent; try discriminate.
  - apply andb_and in positive as [domain body].
    apply andb_and. split.
    + exact (no_ind_occ_subst_rev _ _ _ _ domain).
    + exact (IHt2 _ body).
  - apply andb_and in positive as [prefix body].
    apply andb_and in prefix as [value domain].
    apply andb_and. split.
    + apply andb_and. split; eapply no_ind_occ_subst_rev; eassumption.
    + exact (IHt3 _ body).
  - apply andb_and in positive as [head arguments].
    rw head. cbn. apply All_forallb.
    rw forallb_map in arguments.
    eapply All_impl; [exact (forallb_All _ _ arguments)|].
    intros arg absent_arg. exact (no_ind_occ_subst_rev _ _ _ _ absent_arg).
Qed.

(** The recursive conclusion records only its component and argument count.
    Substitution can alter its arguments, but cannot alter these two data. *)
Fixpoint recursive_signature (t : term) : option (inductive * nat) :=
  match t with
  | tProd _ _ _ _ body | tLetIn _ _ _ _ body _ => recursive_signature body
  | tInd ind _ args => Some (ind, #|args|)
  | _ => None
  end.

(** Typing determines the argument count of a recursive telescope head,
    independently of positivity and of the generated eliminator. *)
Lemma typed_recursive_signature {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ t T ind count :
  typing Σ Γ t T ->
  recursive_signature t = Some (ind, count) ->
  ∑ mib component, declared_inductive Σ ind mib component ×
    (count = (context_assumptions mib.(ind_params) +
      context_assumptions component.(ind_indices))%nat).
Proof.
  induction t using term_forall_list_ind in Γ, T |- *;
    cbn [recursive_signature]; intros typed signature; try discriminate.
  - eapply IHt2; [exact (inversion_tProd typed).2|exact signature].
  - destruct (inversion_tLetIn typed) as [s [_ [_ body]]].
    eapply IHt3; [exact body|exact signature].
  - injection signature as <- <-. exact (typing_inductive_argument_count typed).
Qed.

Lemma recursive_signature_subst t values k signature :
  recursive_signature t = Some signature ->
  recursive_signature (subst values k t) = Some signature.
Proof.
  induction t using term_forall_list_ind in k |- *;
    cbn [recursive_signature]; intro found; try discriminate.
  - cbn [subst recursive_signature]. now apply IHt2.
  - cbn [subst recursive_signature]. now apply IHt3.
  - cbn [subst recursive_signature]. now rw length_map.
Qed.

Lemma recursive_signature_lift t n k :
  recursive_signature (lift n k t) = recursive_signature t.
Proof.
  induction t using term_forall_list_ind in k |- *; cbn; try reflexivity.
  - apply IHt2.
  - apply IHt3.
  - now rw length_map.
Qed.

Lemma recursive_signature_instance t u :
  recursive_signature (subst_instance u t) = recursive_signature t.
Proof.
  induction t using term_forall_list_ind; cbn; try reflexivity.
  - exact IHt2.
  - exact IHt3.
  - now rw length_map.
Qed.

Definition recursive_arity_valid kn (mib : mutual_inductive_body) t :=
  forall ind count, recursive_signature t = Some (ind, count) ->
    ind.(inductive_mind) = kn ->
    exists body, nth_error mib.(ind_bodies) ind.(inductive_ind) = Some body /\
      count = ind_realargs body.


(** Block-free substitutions preserve acceptance of constructor telescopes. *)
Lemma positive_constructor_subst kn ninds component t values k :
  forallb (no_ind_occ kn) values ->
  positive_constructor kn ninds component t = true ->
  positive_constructor kn ninds component (subst values k t) = true.
Proof.
  intros free. induction t using term_forall_list_ind in k |- *;
    cbn [positive_constructor]; intros accepted; try discriminate.
  - apply andb_and in accepted as [field body]. cbn [subst positive_constructor].
    apply andb_and. split.
    + exact (positive_argument_subst _ _ _ _ _ free field).
    + exact (IHt2 _ body).
  - apply andb_and in accepted as [value body]. cbn [subst positive_constructor].
    apply andb_and. split.
    + exact (no_ind_occ_subst _ _ _ _ free value).
    + exact (IHt3 _ body).
  - apply andb_and in accepted as [head arguments]. cbn [subst positive_constructor].
    rw head. cbn. rw forallb_map. apply All_forallb.
    eapply All_impl; [exact (forallb_All _ _ arguments)|].
    intros arg absent. exact (no_ind_occ_subst _ _ _ _ free absent).
Qed.

(** Reflection needs a constructor spine: substituting an arbitrary variable
    could create a constructor conclusion where none existed before. *)
Lemma positive_constructor_subst_inv kn ninds component t values k signature :
  recursive_signature t = Some signature ->
  positive_constructor kn ninds component (subst values k t) = true ->
  positive_constructor kn ninds component t = true.
Proof.
  induction t using term_forall_list_ind in k |- *;
    cbn [recursive_signature]; intros spine accepted; try discriminate.
  - cbn [subst positive_constructor] in accepted. apply andb_and in accepted as [field body].
    cbn [positive_constructor]. apply andb_and. split.
    + exact (positive_argument_subst_inv _ _ _ _ _ field).
    + exact (IHt2 _ spine body).
  - cbn [subst positive_constructor] in accepted. apply andb_and in accepted as [value body].
    cbn [positive_constructor]. apply andb_and. split.
    + exact (no_ind_occ_subst_rev _ _ _ _ value).
    + exact (IHt3 _ spine body).
  - cbn [subst positive_constructor] in accepted. apply andb_and in accepted as [head arguments].
    cbn [positive_constructor]. rw head. cbn. rw forallb_map in arguments.
    apply All_forallb. eapply All_impl; [exact (forallb_All _ _ arguments)|].
    intros arg absent. exact (no_ind_occ_subst_rev _ _ _ _ absent).
Qed.

(** Constructor acceptance separates into its conclusion and telescope checks:
    assumptions check their types, while definitions check only their values. *)
Lemma positive_constructor_telescope kn ninds component Δ s t :
  positive_constructor kn ninds component (it_mkProd_or_LetIn Δ s t) =
  forallb (fun d => match d.(decl_body) with
    | None => positive_argument kn ninds d.(decl_type)
    | Some value => no_ind_occ kn value
    end) Δ && positive_constructor kn ninds component t.
Proof.
  induction Δ as [|[na [value|] A sd] Δ IH] in s, t |- *.
  - reflexivity.
  - change (positive_constructor kn ninds component
      (it_mkProd_or_LetIn Δ s (tLetIn na sd value A t (tSort s))) =
      (no_ind_occ kn value && forallb (fun d => match d.(decl_body) with None => positive_argument kn ninds d.(decl_type) | Some b => no_ind_occ kn b end) Δ) && positive_constructor kn ninds component t).
    rw IH. cbn [positive_constructor forallb decl_body decl_type].
    now destruct (no_ind_occ kn value), (forallb _ Δ), (positive_constructor kn ninds component t).
  - change (positive_constructor kn ninds component
      (it_mkProd_or_LetIn Δ (Sort.sort_of_product sd s) (tProd na sd s A t)) =
      (positive_argument kn ninds A && forallb (fun d => match d.(decl_body) with None => positive_argument kn ninds d.(decl_type) | Some b => no_ind_occ kn b end) Δ) && positive_constructor kn ninds component t).
    rw IH. cbn [positive_constructor forallb decl_body decl_type].
    now destruct (positive_argument kn ninds A), (forallb _ Δ), (positive_constructor kn ninds component t).
Qed.

Lemma recursive_signature_telescope Δ s t :
  recursive_signature (it_mkProd_or_LetIn Δ s t) = recursive_signature t.
Proof.
  induction Δ as [|d Δ IH] in s, t |- *; [reflexivity|].
  change (recursive_signature (it_mkProd_or_LetIn Δ
    (sort_of_prod_or_LetIn d s) (mkProd_or_LetIn d s t)) = recursive_signature t).
  rw IH. destruct d as [na [value|] A sd]; reflexivity.
Qed.

(** A block-free field cannot have a recursive head from that block. *)
Lemma recursive_signature_absent kn t ind count :
  no_ind_occ kn t -> recursive_signature t = Some (ind, count) ->
  ind.(inductive_mind) <> kn.
Proof.
  induction t using term_forall_list_ind; cbn [recursive_signature];
    intros absent found; try discriminate.
  - apply IHt2; [cbn in absent; now rtoProp|exact found].
  - apply IHt3; [cbn in absent; now rtoProp|exact found].
  - injection found as <- <-. intros own. cbn in absent.
    rw own eqb_refl in absent. discriminate.
Qed.

Lemma recursive_arity_valid_absent kn mib t :
  no_ind_occ kn t -> recursive_arity_valid kn mib t.
Proof.
  intros absent ind count found own.
  exfalso. exact (recursive_signature_absent _ _ _ _ absent found own).
Qed.

(** Transport an assumption-field property through a telescope substitution.
    Definitions introduce substitution entries but require no field property. *)
Lemma positive_fields_subst kn ninds (P : term -> Type) values k Δ :
  (forall t offset, positive_argument kn ninds t = true -> P t -> P (subst values offset t)) ->
  forallb (fun d => match d.(decl_body) with
    | None => positive_argument kn ninds d.(decl_type)
    | Some value => no_ind_occ kn value
    end) Δ ->
  All (fun d => d.(decl_body) = None -> P d.(decl_type)) Δ ->
  All (fun d => d.(decl_body) = None -> P d.(decl_type)) (subst_context values k Δ).
Proof.
  intros stable. induction Δ as [|d Δ IH] in k |- *; intros accepted properties.
  - constructor.
  - inversion properties as [|? ? field_property tail_property]; subst.
    cbn in accepted. apply andb_and in accepted as [field rest].
    rw subst_context_snoc. constructor.
    + destruct d as [na [value|] A sd]; cbn in *; intros absent; [discriminate|].
      exact (stable _ _ field (field_property eq_refl)).
    + exact (IH _ rest tail_property).
Qed.

Lemma closed_absent_arguments kn Γ args :
  forallb (closedn #|Γ|) args -> forallb (no_ind_occ kn) args ->
  All (fun arg => MRSquash.Box (no_block_occ kn Γ arg)) args.
Proof.
  induction args as [|arg args IH]; intros closed absent; [constructor|].
  cbn in closed, absent. apply andb_and in closed as [hc restc].
  apply andb_and in absent as [ha resta]. constructor.
  - constructor. unfold no_block_occ. apply andb_and. split; assumption.
  - exact (IH restc resta).
Qed.

(** Facts supplied by inductive typing and formation. *)
Section Formation.
Context {pc : PositivityCriterion}.

Lemma local_inductive_realargs {cf : checker_flags} {gc : GuardChecker}
    Σ kn mib (wellformed : on_inductive (lift_typing typing) Σ kn mib)
    i body (selected : nth_error mib.(ind_bodies) i = Some body) :
  ind_realargs body = mib.(ind_npars) + context_assumptions body.(ind_indices).
Proof.
  pose proof (component := nth_error_alli selected
    (onInductives wellformed)).
  cbn in component. unfold ind_realargs. rw (ind_arity_eq component).
  rw !destArity_it_mkProd_or_LetIn. cbn [destArity].
  rw smash_context_length !context_assumptions_app.
  rw (onNpars wellformed). cbn. lia.
Qed.

(** In a fresh block's constructor environment, a reference to that block
    selects its arity declaration, retaining the source parameter/index types. *)
Lemma fresh_arities_env_source_body {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn mib ind md component
    (wfΣ : wf Σ) (missing : lookup_env Σ kn = None) :
  declared_inductive (arities_env (Σ.1, mib.(ind_universes)) kn mib) ind md component ->
  ind.(inductive_mind) = kn ->
  exists source, nth_error mib.(ind_bodies) ind.(inductive_ind) = Some source /\
    md.(ind_params) = mib.(ind_params) /\ component.(ind_indices) = source.(ind_indices).
Proof.
  intros [found selected] same. rw same in found. cbn in found.
  destruct found as [head|previous].
  - injection head as <-. cbn in selected. rw nth_error_map in selected.
    destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [source|] eqn:source_at;
      cbn in selected; [|discriminate].
    injection selected as <-. exists source. repeat split; assumption.
  - pose proof (found := declared_minductive_to_gen (wfΣ := wfΣ) previous).
    unfold declared_minductive_gen in found. rw missing in found. discriminate.
Qed.

(** Typing supplies recursive arities without requiring positivity acceptance
    of the block under either criterion being compared. *)
Lemma fresh_typed_recursive_arities {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn mib
    (wfΣ : wf Σ) (missing : lookup_env Σ kn = None)
    (formed : on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) kn mib)
    Γ t T :
  typing (arities_env (Σ.1, mib.(ind_universes)) kn mib) Γ t T ->
  recursive_arity_valid kn mib t.
Proof.
  intros typed ind count signature same.
  destruct (typed_recursive_signature _ _ _ _ _ _ typed signature)
    as [md [target [found count_eq]]].
  destruct (fresh_arities_env_source_body _ _ _ _ _ _ wfΣ missing found same)
    as [source [source_at [params indices]]].
  exists source. split; [exact source_at|].
  rw params indices in count_eq.
  rw (local_inductive_realargs _ _ _ formed _ _ source_at).
  rw -(onNpars formed). exact count_eq.
Qed.

(** Parameters are typed before the fresh block is declared, so neither their
    types nor their definition values can mention that block. *)
Lemma fresh_inductive_parameters_no_occ {cf : checker_flags} {gc : GuardChecker}
    {pst : PositivityStable} (Σ : global_env_ext) kn mib
    (wfΣ : wf Σ) (missing : lookup_env Σ kn = None)
    (formed : on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) kn mib) :
  test_context (no_ind_occ kn) mib.(ind_params).
Proof.
  eapply (typing_context_fresh_absent (Σ := (Σ.1, mib.(ind_universes))));
    [exact wfΣ| |exact (onParams formed)].
  apply fresh_global_iff_lookup_global_None. exact missing.
Qed.

Lemma fresh_constructor_recursive_arities {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn mib
    (wfΣ : wf Σ) (missing : lookup_env Σ kn = None)
    (formed : on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) kn mib)
    i body j ctor
    (selected : nth_error mib.(ind_bodies) i = Some body)
    (constructor : nth_error body.(ind_ctors) j = Some ctor) :
  All (fun d => d.(decl_body) = None -> recursive_arity_valid kn mib d.(decl_type)) ctor.(cstr_args).
Proof.
  pose proof (component := nth_error_alli selected (onInductives formed)).
  cbn in component.
  destruct (All2_nth_error_Some j ctor (onConstructors component) constructor)
    as [sorts [_ formed_ctor]].
  generalize (on_cargs formed_ctor).
  generalize sorts. generalize ctor.(cstr_args) as args.
  intros args. induction args as [|[na [value|] A sd] args IH]; intros us checked;
    destruct us as [|su us]; cbn in checked; try contradiction; constructor.
  all: try solve [intros impossible; discriminate].
  all: try solve [apply (IH _ checked.1)].
  destruct checked as [tail [[_ [s [typed _]]] sort_eq]].
  intros _. exact (fresh_typed_recursive_arities _ _ _ wfΣ missing formed _ _ _ typed).
Qed.

(** Constructor types are closed in the well-formed arity environment.
    Its formation uses the supplied criterion, without selecting production positivity. *)
Lemma fresh_constructor_closed_type {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn mib
    (wfΣ : wf Σ) (missing : lookup_env Σ kn = None)
    (universes : on_udecl Σ.1.(universes) mib.(ind_universes))
    (formed : on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) kn mib)
    i body j ctor
    (selected : nth_error mib.(ind_bodies) i = Some body)
    (constructor : nth_error body.(ind_ctors) j = Some ctor) :
  closedn 0 ctor.(cstr_type).
Proof.
  assert (arity_wf : wf (arities_env (Σ.1, mib.(ind_universes)) kn mib).1).
  { destruct Σ as [[univs decls retro] ext]. cbn in *.
    apply wf_arities_env.
    - exact (unbox wfΣ.1).
    - exact wfΣ.2.
    - apply fresh_global_iff_lookup_global_None. exact missing.
    - exact universes.
    - exact formed. }
  pose proof (component := nth_error_alli selected (onInductives formed)).
  cbn in component.
  destruct (All2_nth_error_Some j ctor (onConstructors component) constructor)
    as [sorts [_ formed_ctor]].
  exact (isTypeRel_closed (wfΣ := arity_wf) (on_ctype formed_ctor)).
Qed.

End Formation.
