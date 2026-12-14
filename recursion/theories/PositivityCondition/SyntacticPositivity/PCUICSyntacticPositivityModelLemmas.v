(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICCtxInst
  PCUICClosed PCUICLiftSubst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SafeChecker Require Import PCUICPositivityPreservation.
From MetaRocq.Recursion.Specification Require Import RecursionHelpers ModelPositivitySpecification.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity Require Import
  PCUICSyntacticPositivity PCUICSyntacticPositivityCorrect PCUICSyntacticPositivityLemmas.
From Stdlib Require Import ssreflect Lia.
Import PCUICEnvironment.

(** Internal witnesses for the direct semantic proof. They do not select or
    invoke a second positivity checker. *)
Module SyntacticModelCertificates.

Fixpoint recursive_spine_shape (kn : kername) (t : term) : bool :=
  match t with
  | tProd _ _ _ _ B => recursive_spine_shape kn B
  | tLetIn _ _ b A B _ => no_ind_occ kn b && no_ind_occ kn A && recursive_spine_shape kn B
  | tInd ind _ _ => ind.(inductive_mind) == kn
  | _ => false
  end.

(** Telescope let values are block-free. Assumptions are block-free or
    products and harmless lets ending in a type of the block. *)
Definition constructor_field_shapes (kn : kername) (Δ : context) : Prop :=
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true /\
    (d.(decl_body) = None -> is_true (no_ind_occ kn d.(decl_type) || recursive_spine_shape kn d.(decl_type)))) Δ.

(** Syntactic field shapes supporting structural semantic positivity. *)
Definition inductive_field_shapes (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  Forall (fun d => no_ind_occ kn d.(decl_type) /\ option_default (no_ind_occ kn) d.(decl_body) true)
    mdecl.(ind_params) /\
  Forall (fun idecl => Forall (fun cdecl => constructor_field_shapes kn cdecl.(cstr_args)) idecl.(ind_ctors))
    mdecl.(ind_bodies).

Inductive positive_field_certificate (kn : kername) (mdecl : mutual_inductive_body) (Γ : context) : term -> Type :=
| field_block_free ty : no_ind_occ kn ty -> positive_field_certificate kn mdecl Γ ty
| field_recursive_head l ind idecl :
    #|l| = ind_realargs idecl -> All (fun t => is_true (no_ind_occ kn t)) l ->
    mdecl_at_i kn mdecl idecl ind ->
    positive_field_certificate kn mdecl Γ (tInd ind (abstract_ind_instance mdecl) l)
| field_let na s b ty ty' T :
    positive_field_certificate kn mdecl Γ (subst [b] 0 ty') ->
    positive_field_certificate kn mdecl Γ (tLetIn na s b ty ty' T)
| field_product na sA sB ty ty' :
    no_ind_occ kn ty ->
    positive_field_certificate kn mdecl (vass na sA ty :: Γ) ty' ->
    positive_field_certificate kn mdecl Γ (tProd na sA sB ty ty').

Inductive constructor_telescope_certificate (kn : kername) (mdecl : mutual_inductive_body) (i : nat) :
    list context_decl -> term -> Type :=
| telescope_result (Σ : global_env_ext) Γ t :
    (forall ind u args, t = tInd ind u args -> All (fun occurrence_term => MRSquash.Box (no_block_occ kn Γ occurrence_term)) args) ->
    constructor_telescope_certificate kn mdecl i [] t
| telescope_assumption Γ d T t : d.(decl_body) = None -> positive_field_certificate kn mdecl Γ d.(decl_type) ->
    constructor_telescope_certificate kn mdecl i T t -> constructor_telescope_certificate kn mdecl i (d :: T) t
| telescope_definition d b T t : d.(decl_body) = Some b -> no_ind_occ kn b ->
    constructor_telescope_certificate kn mdecl i (subst_telescope [b] 0 T) (subst [b] #|T| t) -> constructor_telescope_certificate kn mdecl i (d :: T) t.

(** An accepted supported declaration supplies the certificates used by
    the model's monotonicity, universe-bound, and induction proofs. *)
Section Specification.
  Context {cf : checker_flags} {gc : GuardChecker}.
  Context (pc : PositivityCriterion).
  Context (support : kername -> mutual_inductive_body -> Type).
  #[local] Existing Instance pc.

  Class SyntacticPositivityCertificates := {
    (** The structural laws required by PCUIC's declaration metatheory. *)
    positivity_model_stable :> @PositivityStable pc;

    (** Supported constructor telescopes have the shapes handled by the model. *)
    positivity_model_shapes : forall kn mib,
      support kn mib -> inductive_field_shapes kn mib;

    (** Typed constructors accepted by this criterion yield semantic positivity certificates. *)
    positivity_model_constructor : forall Σ kn mib i body k ctor cunivs,
      support kn mib ->
      on_inductive (lift_typing typing) Σ kn mib ->
      nth_error mib.(ind_bodies) i = Some body ->
      nth_error body.(ind_ctors) k = Some ctor ->
      on_constructor (lift_typing typing) Σ kn mib i body body.(ind_indices) ctor cunivs ->
      constructor_telescope_certificate kn mib i (List.rev mib.(ind_params) ++ List.rev ctor.(cstr_args))
        (cstr_concl kn mib i ctor)
  }.
End Specification.

(** The support predicate supplied by a positivity implementation is separate
    from the model's unchanged block and elimination restrictions. *)
Definition model_supported (support : kername -> mutual_inductive_body -> Type)
    (Σ : global_env) : Type :=
  All (fun d => match d.2 with
    | InductiveDecl mdecl => (support d.1 mdecl ×
        (supported_decl d.1 mdecl /\ sprop_elim_proofs mdecl))%type
    | ConstantDecl _ => unit
    end) Σ.(declarations).

(** Preservation and extraction of recursive field shapes. *)
Lemma recursive_spine_shape_subst kn s k t :
  forallb (no_ind_occ kn) s -> recursive_spine_shape kn t -> recursive_spine_shape kn (subst s k t).
Proof.
  intros hs. induction t in k |- *; cbn; try discriminate.
  - apply IHt2.
  - intros h. apply andb_and in h as [h hB]. apply andb_and in h as [hb hA].
    rw (no_ind_occ_subst kn t1 s k hs hb) (no_ind_occ_subst kn t2 s k hs hA).
    cbn. exact (IHt3 _ hB).
  - trivial.
Qed.

(** Count the binders on a recursive field spine. Lets bind variables but
    introduce no function argument; this measure supports structural proofs. *)
Fixpoint recursive_spine_depth (t : term) : nat :=
  match t with
  | tProd _ _ _ _ B | tLetIn _ _ _ _ B _ => S (recursive_spine_depth B)
  | _ => 0
  end.

Lemma recursive_spine_depth_subst kn values k t :
  recursive_spine_shape kn t ->
  recursive_spine_depth (subst values k t) = recursive_spine_depth t.
Proof.
  induction t in k |- *; cbn; try discriminate.
  - intros shape. now rw (IHt2 _ shape).
  - intros shape. apply andb_and in shape as [_ body]. now rw (IHt3 _ body).
  - reflexivity.
Qed.

(** Retrieve the field shapes of a constructor, including its parameters. *)
Lemma constructor_field_shapes_ctor kn mdecl i idecl k cdecl :
  inductive_field_shapes kn mdecl -> nth_error mdecl.(ind_bodies) i = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  constructor_field_shapes kn (cdecl.(cstr_args) ++ mdecl.(ind_params)).
Proof.
  intros [hpar hb] hn hk. apply (proj2 (List.Forall_app _ _ _)). split.
  - have h := nth_error_all hn (Forall_All _ _ hb).
    exact (nth_error_all hk (Forall_All _ _ h)).
  - eapply Forall_impl; [exact hpar|]. intros d [h1 h2]. split; [exact h2|].
    intros _. now rw h1.
Qed.

Lemma positive_argument_recursive_shape kn ninds t :
  positive_argument kn ninds t = true ->
  no_ind_occ kn t || recursive_spine_shape kn t.
Proof.
  induction t using term_forall_list_ind; intros positive.
  all: match type of positive with
    | positive_argument _ _ ?source = true =>
      destruct (no_ind_occ kn source) eqn:absent
    end; try reflexivity.
  all: cbn [positive_argument] in positive; rw absent in positive; try discriminate.
  - apply andb_and in positive as [domain body].
    specialize (IHt2 body). cbn in absent |- *.
    rw domain in absent. cbn in absent. rw absent in IHt2. exact IHt2.
  - apply andb_and in positive as [prefix body].
    apply andb_and in prefix as [value domain].
    specialize (IHt3 body). cbn in absent |- *.
    rw value domain in absent |- *. cbn in absent |- *.
    rw absent in IHt3. exact IHt3.
  - apply andb_and in positive as [head arguments].
    apply andb_and in head as [same bound].
    cbn. apply eqb_eq in same. now rw same eqb_refl.
Qed.

Lemma model_shape_signature_subst kn t values k :
  recursive_spine_shape kn t ->
  recursive_signature (subst values k t) = recursive_signature t.
Proof.
  induction t in k |- *; cbn; try discriminate.
  - apply IHt2.
  - intros shape. apply andb_and in shape as [_ body]. now apply IHt3.
  - intros _. now rw length_map.
Qed.

Lemma model_shape_instance_subst kn u t values k :
  recursive_spine_shape kn t -> recursive_head_instance kn u t ->
  recursive_head_instance kn u (subst values k t).
Proof.
  induction t in k |- *; cbn; try discriminate.
  - apply IHt2.
  - intros shape. apply andb_and in shape as [_ body]. now apply IHt3.
  - trivial.
Qed.

Lemma recursive_head_instance_absent kn u t :
  no_ind_occ kn t -> recursive_head_instance kn u t.
Proof.
  induction t using term_forall_list_ind; cbn [recursive_head_instance]; intros absent; try exact I.
  - apply IHt2. cbn in absent. now rtoProp.
  - apply IHt3. cbn in absent. now rtoProp.
  - intros own. cbn in absent. rw own in absent. discriminate.
Qed.

Lemma positive_argument_arity_subst kn mib t values k :
  forallb (no_ind_occ kn) values ->
  positive_argument kn #|mib.(ind_bodies)| t = true ->
  recursive_arity_valid kn mib t ->
  recursive_arity_valid kn mib (subst values k t).
Proof.
  intros free accepted arities. destruct (no_ind_occ kn t) eqn:absent.
  - apply recursive_arity_valid_absent. exact (no_ind_occ_subst _ _ _ _ free absent).
  - pose proof (shape := positive_argument_recursive_shape _ _ _ accepted).
    rw absent in shape. cbn in shape.
    intros ind count found own.
    rw (model_shape_signature_subst _ _ _ _ shape) in found. exact (arities ind count found own).
Qed.

Lemma positive_argument_instance_subst kn mib u t values k :
  forallb (no_ind_occ kn) values ->
  positive_argument kn #|mib.(ind_bodies)| t = true ->
  recursive_head_instance kn u t ->
  recursive_head_instance kn u (subst values k t).
Proof.
  intros free accepted instances. destruct (no_ind_occ kn t) eqn:absent.
  - apply recursive_head_instance_absent. exact (no_ind_occ_subst _ _ _ _ free absent).
  - pose proof (shape := positive_argument_recursive_shape _ _ _ accepted).
    rw absent in shape. cbn in shape. exact (model_shape_instance_subst _ _ _ _ _ shape instances).
Qed.

Lemma syntactic_positive_argument_certificate_depth {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn mib : forall depth Γ t,
  recursive_spine_depth t < depth ->
  closedn #|Γ| t -> recursive_arity_valid kn mib t ->
  recursive_head_instance kn (abstract_ind_instance mib) t ->
  positive_argument kn #|mib.(ind_bodies)| t = true ->
  positive_field_certificate kn mib Γ t.
Proof.
  induction depth as [|depth IH]; intros Γ t bound closed arities instances accepted; [lia|].
  destruct (no_ind_occ kn t) eqn:absent.
  - exact (field_block_free kn mib Γ t absent).
  - pose proof (shape := positive_argument_recursive_shape _ _ _ accepted).
    rw absent in shape. cbn in shape.
    destruct t; cbn [positive_argument] in accepted; rw absent in accepted; try discriminate.
    + apply andb_and in accepted as [domain body].
      apply field_product.
      * exact domain.
      * apply (IH (vass na sA t1 :: Γ) t2).
        -- cbn in bound. lia.
        -- cbn in closed. now rtoProp.
        -- exact arities.
        -- exact instances.
        -- exact body.
    + apply andb_and in accepted as [prefix body].
      apply andb_and in prefix as [value domain].
      assert (body_shape : recursive_spine_shape kn t3) by (cbn in shape; now rtoProp).
      apply field_let. apply (IH Γ (subst [t1] 0 t3)).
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
    + apply andb_and in accepted as [head arguments].
      apply andb_and in head as [same index]. apply eqb_eq in same.
      destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [component|] eqn:selected.
      * assert (count : #|args| = ind_realargs component).
        { destruct (arities ind #|args| eq_refl ltac:(symmetry; exact same))
            as [component' [selected' count]].
          rw selected in selected'. injection selected' as <-. exact count. }
        assert (instance : ui = abstract_ind_instance mib).
        { apply instances. now rw same eqb_refl. }
        subst ui. eapply field_recursive_head with (idecl := component).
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

Lemma syntactic_positive_argument_certificate {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn mib Γ t :
  closedn #|Γ| t -> recursive_arity_valid kn mib t ->
  recursive_head_instance kn (abstract_ind_instance mib) t ->
  positive_argument kn #|mib.(ind_bodies)| t = true ->
  positive_field_certificate kn mib Γ t.
Proof.
  apply (syntactic_positive_argument_certificate_depth Σ kn mib
    (S (recursive_spine_depth t)) Γ t). lia.
Qed.

(** Read semantic telescope witnesses directly from accepted constructor syntax. *)
Lemma syntactic_constructor_certificate_telescope {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn mib component : forall n (Γ : context) Δ s args,
  #|Δ| = n ->
  closedn #|Γ| (it_mkProd_or_LetIn Δ s (tInd (mkInd kn component) (abstract_ind_instance mib) args)) ->
  All (fun d => d.(decl_body) = None -> recursive_arity_valid kn mib d.(decl_type)) Δ ->
  All (fun d => d.(decl_body) = None -> recursive_head_instance kn (abstract_ind_instance mib) d.(decl_type)) Δ ->
  positive_constructor kn #|mib.(ind_bodies)| component
    (it_mkProd_or_LetIn Δ s (tInd (mkInd kn component) (abstract_ind_instance mib) args)) = true ->
  constructor_telescope_certificate kn mib component (List.rev Δ)
    (tInd (mkInd kn component) (abstract_ind_instance mib) args).
Proof.
  induction n as [n IH] using (well_founded_induction_type Wf_nat.lt_wf).
  intros Γ Δ s args size closed arities instances accepted.
  destruct Δ as [|d Δ] using rev_ind.
  - apply (telescope_result _ _ _ Σ Γ). intros ind u arguments same. injection same as <- <- <-.
    apply closed_absent_arguments; [exact closed|].
    change (((kn == kn) && (component <? #|mib.(ind_bodies)|) && Nat.eqb component component) &&
      forallb (no_ind_occ kn) args = true) in accepted.
    apply andb_and in accepted as [_ accepted]. exact accepted.
  - rw length_app in size. cbn in size.
    destruct (All_app arities) as [rest_arities last_arities].
    destruct (All_app instances) as [rest_instances last_instances].
    inversion last_arities as [|? ? arity _]. inversion last_instances as [|? ? instance _].
    rw it_mkProd_or_LetIn_app in closed, accepted.
    cbn in closed, accepted. unfold mkProd_or_LetIn in closed, accepted.
    rw List.rev_app_distr. cbn [List.rev app].
    destruct d as [na [b|] A sd]; cbn in closed, accepted, arity, instance |- *.
    + apply andb_and in accepted as [value tail].
      apply (telescope_definition _ _ _ _ b); [reflexivity|exact value|].
      assert (fields := tail). rw positive_constructor_telescope in fields.
      apply andb_and in fields as [fields conclusion].
      pose proof (substituted := subst_it_mkProd_or_LetIn [b] 0 Δ s
        (tInd (mkInd kn component) (abstract_ind_instance mib) args)).
      cbn [subst] in substituted. rw Nat.add_0_r in substituted.
      rw subst_telescope_subst_context List.length_rev.
      cbn [subst].
      apply (IH #|Δ| ltac:(lia) Γ _ s (map (subst [b] #|Δ|) args)).
      * exact (subst_context_length _ _ _).
      * rw -substituted. apply closedn_subst0.
        -- cbn. rtoProp; auto.
        -- replace (#|Γ| + #|[b]|) with (S #|Γ|) by (cbn; lia). now rtoProp.
      * eapply positive_fields_subst; [|exact fields|exact rest_arities].
        intros t offset positive valid. eapply positive_argument_arity_subst; [|exact positive|exact valid].
        cbn. now rw value.
      * eapply positive_fields_subst; [|exact fields|exact rest_instances].
        intros t offset positive valid. eapply positive_argument_instance_subst; [|exact positive|exact valid].
        cbn. now rw value.
      * rw -substituted. apply positive_constructor_subst; [cbn; now rw value|exact tail].
    + apply andb_and in accepted as [field tail].
      eapply telescope_assumption with (Γ := Γ); [reflexivity| |].
      * apply (syntactic_positive_argument_certificate Σ).
        -- now rtoProp.
        -- exact (arity eq_refl).
        -- exact (instance eq_refl).
        -- exact field.
      * apply (IH #|Δ| ltac:(lia) (vass na sd A :: Γ) Δ s args eq_refl).
        -- now rtoProp.
        -- exact rest_arities.
        -- exact rest_instances.
        -- exact tail.
Qed.

Lemma positive_constructor_constructor_field_shapes kn ninds component Δ s t :
  positive_constructor kn ninds component (it_mkProd_or_LetIn Δ s t) = true ->
  constructor_field_shapes kn Δ.
Proof.
  rw positive_constructor_telescope. intros accepted.
  apply andb_and in accepted as [fields conclusion].
  unfold constructor_field_shapes. induction Δ as [|[na [value|] A sd] Δ IH]; [constructor| |].
  - cbn in fields. apply andb_and in fields as [value_free rest]. constructor.
    + cbn. split; [exact value_free|discriminate].
    + exact (IH rest).
  - cbn in fields. apply andb_and in fields as [positive rest]. constructor.
    + cbn. split; [reflexivity|]. intros _.
      exact (positive_argument_recursive_shape _ _ _ positive).
    + exact (IH rest).
Qed.

Lemma block_free_context_All kn (Δ : context) :
  test_context (no_ind_occ kn) Δ ->
  All (fun d => no_ind_occ kn d.(decl_type) /\
    option_default (no_ind_occ kn) d.(decl_body) true) Δ.
Proof.
  induction Δ as [|d Δ IH]; intros absent; [constructor|].
  cbn in absent. apply andb_and in absent as [rest head].
  unfold test_decl in head. apply andb_and in head as [value type].
  constructor; [now split|exact (IH rest)].
Qed.

Lemma block_free_context_arities kn mib (Δ : context) :
  test_context (no_ind_occ kn) Δ ->
  All (fun d => d.(decl_body) = None -> recursive_arity_valid kn mib d.(decl_type)) Δ.
Proof.
  intros absent. eapply All_impl; [exact (block_free_context_All _ _ absent)|].
  intros d [type value] _. exact (recursive_arity_valid_absent _ _ _ type).
Qed.

Lemma block_free_context_instances kn u (Δ : context) :
  test_context (no_ind_occ kn) Δ ->
  All (fun d => d.(decl_body) = None -> recursive_head_instance kn u d.(decl_type)) Δ.
Proof.
  intros absent. eapply All_impl; [exact (block_free_context_All _ _ absent)|].
  intros d [type value] _. exact (recursive_head_instance_absent _ _ _ type).
Qed.

Lemma check_syntactic_positivity_Alli kn mib :
  check_syntactic_positivity kn mib = true ->
  Alli (fun i body => All (fun ctor =>
    positive_constructor kn #|mib.(ind_bodies)| i ctor.(cstr_type) = true)
    body.(ind_ctors)) 0 mib.(ind_bodies).
Proof.
  unfold check_syntactic_positivity. intros accepted.
  pose proof (checks := forallb_All _ _ accepted).
  pose proof (indexed := All_Alli (n := 0) checks (fun _ _ checked => checked)).
  pose proof (bodies := (snd (Alli_mapi _ 0 mib.(ind_bodies))) indexed).
  eapply Alli_impl; [exact bodies|]. intros i body checked.
  exact (forallb_All _ _ checked).
Qed.

Lemma check_syntactic_positivity_of_Alli kn mib :
  Alli (fun i body => All (fun ctor =>
    positive_constructor kn #|mib.(ind_bodies)| i ctor.(cstr_type) = true)
    body.(ind_ctors)) 0 mib.(ind_bodies) ->
  check_syntactic_positivity kn mib = true.
Proof.
  intros accepted. unfold check_syntactic_positivity. apply All_forallb.
  apply All_mapi. eapply Alli_impl; [exact accepted|].
  intros i body checked. exact (All_forallb _ _ checked).
Qed.

(** Formation supplies field arities and closure; the universe agreement is
    a separate restriction, rather than a positivity check. *)
Definition syntactic_model_support kn (mib : mutual_inductive_body) : Type :=
  (inductive_field_shapes kn mib × recursive_instances_are_abstract kn mib ×
   All (fun body => All (fun ctor =>
     (closedn 0 ctor.(cstr_type) ×
      All (fun d => d.(decl_body) = None -> recursive_arity_valid kn mib d.(decl_type)) ctor.(cstr_args))%type)
     body.(ind_ctors)) mib.(ind_bodies))%type.

Section DirectCertificates.
Context {cf : checker_flags} {gc : GuardChecker}.
#[local] Existing Instance syntactic_positivity_criterion.

#[export] Instance syntactic_model_certificates :
  SyntacticPositivityCertificates syntactic_positivity_criterion syntactic_model_support.
Proof.
  constructor.
  - exact syntactic_positivity_stable.
  - intros kn mib [shape rest]. exact shape.
  - intros Σ kn mib i body k ctor sorts [shape [instances metadata]] formed selected chosen checked.
    destruct (nth_error_all chosen (nth_error_all selected metadata)) as [closed arities].
    have fields := nth_error_all chosen (nth_error_all selected instances).
    have accepted := constructor_positivity_of_formation
      syntactic_positivity_checker _ _ _ _ _ _ _ _ formed selected chosen.
    change (positive_constructor kn #|mib.(ind_bodies)| i ctor.(cstr_type) = true) in accepted.
    rw (cstr_eq checked) -it_mkProd_or_LetIn_app in accepted, closed.
    unfold cstr_concl in closed, accepted |- *.
    rw -List.rev_app_distr.
    eapply (syntactic_constructor_certificate_telescope Σ kn mib i
      #|ctor.(cstr_args) ++ mib.(ind_params)| [] _ _ _ eq_refl closed).
    + apply All_app_inv; [exact arities|].
      apply block_free_context_arities.
      destruct shape as [params _]. clear -params. induction params as [|d params [type value] rest IH]; cbn; [reflexivity|].
      rw IH. unfold test_decl. destruct (decl_body d); cbn in *; now rw ?value type.
    + apply All_app_inv; [exact fields|].
      apply block_free_context_instances.
      destruct shape as [params _]. clear -params. induction params as [|d params [type value] rest IH]; cbn; [reflexivity|].
      rw IH. unfold test_decl. destruct (decl_body d); cbn in *; now rw ?value type.
    + exact accepted.
Qed.
End DirectCertificates.

Section Formation.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
#[local] Existing Instance syntactic_positivity_criterion.
#[local] Existing Instance syntactic_positivity_stable.

Lemma syntactic_model_support_from_formation (Σ : global_env) kn mib :
  wf Σ -> fresh_global kn Σ.(declarations) ->
  on_udecl Σ.(universes) mib.(ind_universes) ->
  on_inductive (lift_typing typing) (Σ, mib.(ind_universes)) kn mib ->
  recursive_instances_are_abstract kn mib -> syntactic_model_support kn mib.
Proof.
  intros wellformed fresh universes formed instances.
  have missing : lookup_env Σ kn = None by now apply fresh_global_iff_lookup_global_None.
  have parameters := fresh_inductive_parameters_no_occ (Σ, mib.(ind_universes)) kn mib
    wellformed missing formed.
  specialize (parameters syntactic_positivity_stable).
  split.
  - split.
    + apply All_Forall. exact (block_free_context_All _ _ parameters).
    + apply All_Forall. apply forall_nth_error_All. intros i body selected.
      apply All_Forall. apply forall_nth_error_All. intros k ctor chosen.
      pose proof (component := nth_error_alli selected (onInductives formed)). cbn in component.
      destruct (All2_nth_error_Some k ctor (onConstructors component) chosen) as [sorts [_ checked]].
      have accepted := constructor_positivity_of_formation
      syntactic_positivity_checker _ _ _ _ _ _ _ _ formed selected chosen.
      change (positive_constructor kn #|mib.(ind_bodies)| i ctor.(cstr_type) = true) in accepted.
      rw (cstr_eq checked) positive_constructor_telescope in accepted.
      apply andb_and in accepted as [_ fields].
      exact (positive_constructor_constructor_field_shapes _ _ _ _ _ _ fields).
  - split; [exact instances|].
    apply forall_nth_error_All. intros i body selected.
    apply forall_nth_error_All. intros k ctor chosen. split.
    + exact (fresh_constructor_closed_type (Σ, mib.(ind_universes)) kn mib
        wellformed missing universes formed i body k ctor selected chosen).
    + exact (fresh_constructor_recursive_arities (Σ, mib.(ind_universes)) kn mib
        wellformed missing formed i body k ctor selected chosen).
Qed.

Lemma syntactic_model_supported_from_formation (Σ : global_env) :
  wf Σ -> model_inductive_restrictions Σ ->
  model_supported syntactic_model_support Σ.
Proof.
  destruct Σ as [univs decls retro]. intros [[universes] formed].
  cbn in universes, formed.
  unfold model_inductive_restrictions, model_supported. cbn.
  induction formed as [|rest kn d tail IH checked]; intros restricted; [constructor|].
  inversion restricted as [|entry entries restriction restrictions]; subst.
  constructor; [|exact (IH restrictions)]. destruct d as [cb|mib]; cbn in *; [exact tt|].
  destruct restriction as [[supported elimination] instances]. split; [|now split].
  have prefix_formed : wf (mk_global_env univs rest retro).
  { split; [exact (MRSquash.box universes)|exact tail]. }
  eapply syntactic_model_support_from_formation.
  - exact prefix_formed.
  - exact (kn_fresh _ _ _ _ _ _ checked).
  - exact (on_udecl_udecl _ _ _ _ _ _ checked).
  - exact (on_global_decl_d _ _ _ _ _ _ checked).
  - exact instances.
Qed.
End Formation.

End SyntacticModelCertificates.
