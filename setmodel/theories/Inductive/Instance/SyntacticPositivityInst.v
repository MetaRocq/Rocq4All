(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICClosed PCUICClosedTyp
  PCUICCtxInst PCUICInduction PCUICLiftSubst PCUICTyping.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivity
  PCUICSyntacticPositivityCorrect PCUICSyntacticPositivityEliminatorsCorrect.
From MetaRocq.SetModel Require Import SetModelPositivitySpecification SupportedSpec SupportedPositivity.
Import PCUICEnvironment.

Module SyntacticPositivityInst.

Local Existing Instance syntactic_positivity_criterion.
Local Existing Instance syntactic_positivity_stable.

Local Lemma positive_constructor_subst kn ninds component t values k :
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
  - exact (IHt _ accepted).
  - exact (IHt2 _ accepted).
Qed.

(** Constructor acceptance separates into its conclusion and telescope checks:
    assumptions check their types, while definitions check only their values. *)
Local Lemma positive_constructor_telescope kn ninds component Δ s t :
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

Local Lemma recursive_signature_absent kn t ind count :
  no_ind_occ kn t -> recursive_signature t = Some (ind, count) ->
  ind.(inductive_mind) <> kn.
Proof.
  induction t using term_forall_list_ind; cbn [recursive_signature];
    intros absent found; try discriminate.
  - apply IHt2; [cbn in absent; now rtoProp|exact found].
  - apply IHt3; [cbn in absent; now rtoProp|exact found].
  - injection found as <- <-. intros own. cbn in absent.
    rw own eqb_refl in absent. discriminate.
  - apply IHt; [exact absent|exact found].
Qed.

Local Lemma recursive_arity_valid_absent kn mib t :
  no_ind_occ kn t -> recursive_arity_valid kn mib t.
Proof.
  intros absent ind count found own.
  exfalso. exact (recursive_signature_absent _ _ _ _ absent found own).
Qed.

(** Transport an assumption-field property through a telescope substitution.
    Definitions introduce substitution entries but require no field property. *)
Local Lemma positive_fields_subst kn ninds (P : term -> Type) values k Δ :
  (forall t offset, positive_argument kn ninds t = true -> is_true (no_ind_occ kn t || prod_ind_shape kn t) -> P t -> P (subst values offset t)) ->
  forallb (fun d => match d.(decl_body) with
    | None => positive_argument kn ninds d.(decl_type)
    | Some value => no_ind_occ kn value
    end) Δ ->
  plain_tel kn Δ ->
  All (fun d => d.(decl_body) = None -> P d.(decl_type)) Δ ->
  All (fun d => d.(decl_body) = None -> P d.(decl_type)) (subst_context values k Δ).
Proof.
  intros stable. induction Δ as [|d Δ IH] in k |- *; intros accepted plain properties.
  - constructor.
  - inversion properties as [|? ? field_property tail_property]; subst.
    destruct (Forall_inv plain) as [_ shape].
    cbn in accepted. apply andb_and in accepted as [field rest].
    rw subst_context_snoc. constructor.
    + destruct d as [na [value|] A sd]; cbn in *; intros absent; [discriminate|].
      exact (stable _ _ field (shape eq_refl) (field_property eq_refl)).
    + exact (IH _ rest (Forall_inv_tail plain) tail_property).
Qed.

Local Lemma closed_absent_arguments kn Γ args :
  forallb (closedn #|Γ|) args -> forallb (no_ind_occ kn) args ->
  All (fun arg => MRSquash.Box (no_block_occ kn Γ arg)) args.
Proof.
  induction args as [|arg args IH]; intros closed absent; [constructor|].
  cbn in closed, absent. apply andb_and in closed as [hc restc].
  apply andb_and in absent as [ha resta]. constructor.
  - constructor. unfold no_block_occ. apply andb_and. split; assumption.
  - exact (IH restc resta).
Qed.

Local Lemma fresh_arities_env_source_body {cf : checker_flags} {gc : GuardChecker}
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
Local Lemma fresh_typed_recursive_arities {cf : checker_flags} {gc : GuardChecker}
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

Local Lemma fresh_constructor_recursive_arities {cf : checker_flags} {gc : GuardChecker}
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
Local Lemma fresh_constructor_closed_type {cf : checker_flags} {gc : GuardChecker}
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

Fixpoint recursive_spine_depth (t : term) : nat :=
  match t with
  | tProd _ _ _ _ B | tLetIn _ _ _ _ B _ => S (recursive_spine_depth B)
  | _ => 0
  end.

Local Lemma recursive_spine_depth_subst kn values k t :
  prod_ind_shape kn t ->
  recursive_spine_depth (subst values k t) = recursive_spine_depth t.
Proof.
  induction t in k |- *; cbn; try discriminate.
  - intros shape. now rw (IHt2 _ shape).
  - intros shape. apply andb_and in shape as [_ body]. now rw (IHt3 _ body).
  - reflexivity.
Qed.

Local Lemma model_shape_signature_subst kn t values k :
  prod_ind_shape kn t ->
  recursive_signature (subst values k t) = recursive_signature t.
Proof.
  induction t in k |- *; cbn; try discriminate.
  - apply IHt2.
  - intros shape. apply andb_and in shape as [_ body]. now apply IHt3.
  - intros _. now rw length_map.
Qed.

Local Lemma model_shape_instance_subst kn u t values k :
  prod_ind_shape kn t -> recursive_head_instance kn u t ->
  recursive_head_instance kn u (subst values k t).
Proof.
  induction t in k |- *; cbn; try discriminate.
  - apply IHt2.
  - intros shape. apply andb_and in shape as [_ body]. now apply IHt3.
  - trivial.
Qed.

Local Lemma recursive_head_instance_absent kn u t :
  no_ind_occ kn t -> recursive_head_instance kn u t.
Proof.
  induction t using term_forall_list_ind; cbn [recursive_head_instance]; intros absent; try exact I.
  - apply IHt2. cbn in absent. now rtoProp.
  - apply IHt3. cbn in absent. now rtoProp.
  - intros own. cbn in absent. rw own in absent. discriminate.
  - exact (IHt absent).
  - exact (IHt2 absent).
Qed.

Local Lemma positive_argument_arity_subst kn mib t values k :
  forallb (no_ind_occ kn) values ->
  positive_argument kn #|mib.(ind_bodies)| t = true ->
  is_true (no_ind_occ kn t || prod_ind_shape kn t) ->
  recursive_arity_valid kn mib t ->
  recursive_arity_valid kn mib (subst values k t).
Proof.
  intros free accepted shape arities. destruct (no_ind_occ kn t) eqn:absent.
  - apply recursive_arity_valid_absent. exact (no_ind_occ_subst _ _ _ _ free absent).
  - cbn in shape.
    intros ind count found own.
    rw (model_shape_signature_subst _ _ _ _ shape) in found. exact (arities ind count found own).
Qed.

Local Lemma positive_argument_instance_subst kn mib u t values k :
  forallb (no_ind_occ kn) values ->
  positive_argument kn #|mib.(ind_bodies)| t = true ->
  is_true (no_ind_occ kn t || prod_ind_shape kn t) ->
  recursive_head_instance kn u t ->
  recursive_head_instance kn u (subst values k t).
Proof.
  intros free accepted shape instances. destruct (no_ind_occ kn t) eqn:absent.
  - apply recursive_head_instance_absent. exact (no_ind_occ_subst _ _ _ _ free absent).
  - cbn in shape. exact (model_shape_instance_subst _ _ _ _ _ shape instances).
Qed.

Local Lemma syntactic_positive_argument_certificate_depth {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn mib : forall depth Γ t,
  recursive_spine_depth t < depth ->
  closedn #|Γ| t -> recursive_arity_valid kn mib t ->
  recursive_head_instance kn (abstract_ind_instance mib) t ->
  positive_argument kn #|mib.(ind_bodies)| t = true ->
  is_true (no_ind_occ kn t || prod_ind_shape kn t) ->
  mpos_arg kn mib Γ t.
Proof.
  induction depth as [|depth IH]; intros Γ t bound closed arities instances accepted shape; [lia|].
  destruct (no_ind_occ kn t) eqn:absent.
  - exact (mpos_closed kn mib Γ t absent).
  - cbn in shape.
    destruct t; cbn [positive_argument] in accepted; rw absent in accepted; try discriminate.
    + apply andb_and in accepted as [domain body].
      apply mpos_ass.
      * exact domain.
      * apply (IH (vass na sA t1 :: Γ) t2).
        -- cbn in bound. lia.
        -- cbn in closed. now rtoProp.
        -- exact arities.
        -- exact instances.
        -- exact body.
        -- apply orb_true_iff. right. exact shape.
    + apply andb_and in accepted as [prefix body].
      apply andb_and in prefix as [value domain].
      assert (body_shape : prod_ind_shape kn t3) by (cbn in shape; now rtoProp).
      apply mpos_let. apply (IH Γ (subst [t1] 0 t3)).
      * rw (recursive_spine_depth_subst kn _ _ _ body_shape). cbn in bound. lia.
      * apply closedn_subst0.
        -- cbn. cbn in closed. rtoProp; auto.
        -- cbn in closed. replace (#|Γ| + #|[t1]|) with (S #|Γ|) by (cbn; lia).
           now rtoProp.
      * unfold recursive_arity_valid in *. intros ind count found own.
        rw (model_shape_signature_subst kn _ _ _ body_shape) in found.
        exact (arities ind count found own).
      * apply model_shape_instance_subst; assumption.
      * apply positive_argument_subst; [cbn; now rw value|exact body].
      * apply orb_true_iff. right. now apply (prod_ind_shape_zeta kn na sB t1 t2 t3 t4).
    + apply andb_and in accepted as [head arguments].
      apply andb_and in head as [same index]. apply eqb_eq in same.
      destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [component|] eqn:selected.
      * assert (count : #|args| = ind_realargs component).
        { destruct (arities ind #|args| eq_refl ltac:(symmetry; exact same))
            as [component' [selected' count]].
          rw selected in selected'. injection selected' as <-. exact count. }
        assert (instance : ui = abstract_ind_instance mib).
        { apply instances. now rw same eqb_refl. }
        subst ui. eapply mpos_concl with (idecl := component).
        -- exact count.
        -- apply forallb_All in arguments. apply forallb_All in closed.
           clear arities instances shape absent bound count.
           induction arguments as [|arg tail free rest IHargs] in closed |- *.
           ++ constructor.
           ++ inversion closed as [|? ? hc htail]; subst. constructor.
              ** exact free.
              ** exact (IHargs htail).
        -- split; [symmetry; exact same|exact selected].
      * apply Nat.ltb_lt in index. apply nth_error_None in selected. lia.
Qed.

Local Lemma syntactic_positive_argument_certificate {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn mib Γ t :
  closedn #|Γ| t -> recursive_arity_valid kn mib t ->
  recursive_head_instance kn (abstract_ind_instance mib) t ->
  positive_argument kn #|mib.(ind_bodies)| t = true ->
  is_true (no_ind_occ kn t || prod_ind_shape kn t) ->
  mpos_arg kn mib Γ t.
Proof.
  apply (syntactic_positive_argument_certificate_depth Σ kn mib
    (S (recursive_spine_depth t)) Γ t). lia.
Qed.

(** Read semantic telescope witnesses directly from accepted constructor syntax. *)
Local Lemma syntactic_constructor_certificate_telescope {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn mib component : forall n (Γ : context) Δ s args,
  #|Δ| = n ->
  plain_tel kn Δ ->
  closedn #|Γ| (it_mkProd_or_LetIn Δ s (tInd (mkInd kn component) (abstract_ind_instance mib) args)) ->
  All (fun d => d.(decl_body) = None -> recursive_arity_valid kn mib d.(decl_type)) Δ ->
  All (fun d => d.(decl_body) = None -> recursive_head_instance kn (abstract_ind_instance mib) d.(decl_type)) Δ ->
  positive_constructor kn #|mib.(ind_bodies)| component
    (it_mkProd_or_LetIn Δ s (tInd (mkInd kn component) (abstract_ind_instance mib) args)) = true ->
  postel kn mib component (List.rev Δ)
    (tInd (mkInd kn component) (abstract_ind_instance mib) args).
Proof.
  induction n as [n IH] using (well_founded_induction_type Wf_nat.lt_wf).
  intros Γ Δ s args size plain closed arities instances accepted.
  destruct Δ as [|d Δ] using rev_ind.
  - apply (pt_nil _ _ _ Σ Γ). intros ind u arguments same. injection same as <- <- <-.
    apply closed_absent_arguments; [exact closed|].
    change (((kn == kn) && (component <? #|mib.(ind_bodies)|) && Nat.eqb component component) &&
      forallb (no_ind_occ kn) args = true) in accepted.
    apply andb_and in accepted as [_ accepted]. exact accepted.
  - rw length_app in size. cbn in size.
    destruct (Forall_app _ _ _ plain) as [plain_tail plain_head].
    destruct (Forall_inv plain_head) as [_ head_shape].
    destruct (All_app arities) as [rest_arities last_arities].
    destruct (All_app instances) as [rest_instances last_instances].
    inversion last_arities as [|? ? arity _]. inversion last_instances as [|? ? instance _].
    rw it_mkProd_or_LetIn_app in closed, accepted.
    cbn in closed, accepted. unfold mkProd_or_LetIn in closed, accepted.
    rw List.rev_app_distr. cbn [List.rev app].
    destruct d as [na [b|] A sd]; cbn in closed, accepted, arity, instance, head_shape |- *.
    + apply andb_and in accepted as [value tail].
      apply (pt_def _ _ _ _ b); [reflexivity|exact value|].
      assert (fields := tail). rw positive_constructor_telescope in fields.
      apply andb_and in fields as [fields conclusion].
      pose proof (substituted := subst_it_mkProd_or_LetIn [b] 0 Δ s
        (tInd (mkInd kn component) (abstract_ind_instance mib) args)).
      cbn [subst] in substituted. rw Nat.add_0_r in substituted.
      rw subst_telescope_subst_context List.length_rev.
      cbn [subst].
      apply (IH #|Δ| ltac:(lia) Γ _ s (map (subst [b] #|Δ|) args)).
      * exact (subst_context_length _ _ _).
      * apply plain_tel_subst_values; [cbn; now rw value|exact plain_tail].
      * rw -substituted. apply closedn_subst0.
        -- cbn. rtoProp; auto.
        -- replace (#|Γ| + #|[b]|) with (S #|Γ|) by (cbn; lia). now rtoProp.
      * eapply positive_fields_subst; [|exact fields|exact plain_tail|exact rest_arities].
        intros t offset positive shape valid. eapply positive_argument_arity_subst; [|exact positive|exact shape|exact valid].
        cbn. now rw value.
      * eapply positive_fields_subst; [|exact fields|exact plain_tail|exact rest_instances].
        intros t offset positive shape valid. eapply positive_argument_instance_subst; [|exact positive|exact shape|exact valid].
        cbn. now rw value.
      * rw -substituted. apply positive_constructor_subst; [cbn; now rw value|exact tail].
    + apply andb_and in accepted as [field tail].
      eapply pt_ass with (Γ := Γ); [reflexivity| |].
      * apply (syntactic_positive_argument_certificate Σ).
        -- now rtoProp.
        -- exact (arity eq_refl).
        -- exact (instance eq_refl).
        -- exact field.
        -- exact (head_shape eq_refl).
      * apply (IH #|Δ| ltac:(lia) (vass na sd A :: Γ) Δ s args eq_refl plain_tail).
        -- now rtoProp.
        -- exact rest_arities.
        -- exact rest_instances.
        -- exact tail.
Qed.

(** Each recursive head of a checked field uses the block's own instance. *)
Local Lemma checked_recursive_head_instance kn u ty :
  check_recursive_instances kn u ty = true -> recursive_head_instance kn u ty.
Proof.
  induction ty using term_forall_list_ind;
    cbn [check_recursive_instances recursive_head_instance]; intro checked;
    try exact I; try solve [auto].
  intro own. move/andP: checked => [checked _].
  rw own in checked. now apply eqb_eq.
Qed.

(** A checked constructor telescope supplies the recursive-instance
    condition for each assumption, including those beneath local lets. *)
Lemma field_instances_of_telescope kn u fields :
  forall s conclusion,
  check_recursive_instances kn u (it_mkProd_or_LetIn fields s conclusion) = true ->
  ((check_recursive_instances kn u conclusion = true) *
   All (fun d => d.(decl_body) = None -> recursive_head_instance kn u d.(decl_type)) fields)%type.
Proof.
  induction fields as [|[na [value|] A sd] fields ih]; intros s conclusion checked.
  - split; [exact checked|constructor].
  - destruct (ih _ _ checked) as [head tail].
    split; [exact (proj2 (andb_prop _ _ head))|].
    constructor; [discriminate|exact tail].
  - destruct (ih _ _ checked) as [head tail].
    move/andP: head => [domain codomain].
    split; [exact codomain|].
    constructor; [intros _; exact (checked_recursive_head_instance _ _ _ domain)|exact tail].
Qed.

Local Lemma constructor_plain_fields kn mib component ctor i j :
  plain_positivity kn mib ->
  nth_error mib.(ind_bodies) i = Some component ->
  nth_error component.(ind_ctors) j = Some ctor ->
  plain_tel kn (ctor.(cstr_args) ++ mib.(ind_params)).
Proof.
  intros [params fields] body ctor_at.
  apply (proj2 (List.Forall_app _ _ _)). split.
  - pose proof (proj1 (Forall_forall _ _) fields component (nth_error_In _ _ body)) as b.
    exact (proj1 (Forall_forall _ _) b ctor (nth_error_In _ _ ctor_at)).
  - eapply Forall_impl; [exact params|].
    intros d [domain value]. split; [exact value|].
    intros _. now rw domain.
Qed.

(** The syntactic criterion supplies the telescope evidence directly. *)
#[export] Instance syntactic_model_positivity_shape {cf : checker_flags}
    {gc : GuardChecker} : @ModelPositivityShape cf gc syntactic_positivity_criterion.
Proof.
  constructor. intros Σ kn mib i body j ctor wellformed fresh universes formed selected chosen plain.
  have missing : lookup_env Σ kn = None by now apply fresh_global_iff_lookup_global_None.
  have closed := fresh_constructor_closed_type (Σ, mib.(ind_universes)) kn mib wellformed missing
    universes formed i body j ctor selected chosen.
  have arities := fresh_constructor_recursive_arities (Σ, mib.(ind_universes)) kn mib
    wellformed missing formed i body j ctor selected chosen.
  have accepted := syntactic_constructor_positivity_of_formation _ _ _ _ _ _ _ _ formed selected chosen.
  have component := nth_error_alli selected (onInductives formed). cbn in component.
  destruct (All2_nth_error_Some j ctor (onConstructors component) chosen) as [sorts [_ checked]].
  have instances := nth_error_all chosen
    (nth_error_all selected (on_inductive_recursive_instances formed)).
  change (check_recursive_instances kn (abstract_ind_instance mib) ctor.(cstr_type) = true) in instances.
  rw (cstr_eq checked) -it_mkProd_or_LetIn_app in closed accepted instances.
  have arities_all :
    All (fun d => d.(decl_body) = None -> recursive_arity_valid kn mib d.(decl_type))
      (ctor.(cstr_args) ++ mib.(ind_params)).
  { apply All_app_inv; [exact arities|].
    destruct plain as [params _].
    eapply All_impl; [exact (Forall_All _ (fun _ x => x) params)|].
    intros d [absent _] _. now apply recursive_arity_valid_absent. }
  destruct (field_instances_of_telescope kn (abstract_ind_instance mib) _ _ _ instances) as [_ fields].
  rw -List.rev_app_distr.
  unfold cstr_concl in closed, accepted |- *.
  eapply (syntactic_constructor_certificate_telescope (Σ, mib.(ind_universes)) kn mib i _ []); try eassumption; try reflexivity.
  exact (constructor_plain_fields kn mib body ctor i j plain selected chosen).
Qed.

End SyntacticPositivityInst.
