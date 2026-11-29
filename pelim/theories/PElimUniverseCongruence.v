(* Distributed under the terms of the MIT license. *)
(** Typed comparison of a term at comparable universe instances. *)
From Stdlib Require Import Lia ssreflect.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require PCUICUnivSubst PCUICUnivSubstitutionConv.
From MetaRocq.PElim Require Import PElimTyping PElimTypingProperties
  PElimAnnotatedSpine PElimSpineComparison PElimSubstitution PElimWeakening.
From MetaRocq.PElim.Syntax Require Import PElimUnivSubst PElimClosed PElimLiftSubst.
Import PElimEnvironment PElimEnvTyping PElimCumulativitySpec PElimLookup.

Section TypingSorts.
Context {cf : checker_flags} (scheme : PElimEliminators.induction_hypothesis_scheme).
Local Abbreviation typed := (typing scheme).

(** Typing a literal sort certifies its universe. *)
Lemma typing_sort_wf Σ Γ s T :
  typed Σ Γ (tSort s) T -> wf_sort Σ s.
Proof.
  intro sorted. remember (tSort s) as t eqn:shape in sorted.
  induction sorted; try discriminate.
  - now injection shape as <-.
  - now apply IHsorted1.
  - now apply IHsorted1.
  - now apply IHsorted1.
Qed.

(** A typed explicit lift supplies its universe comparison even after conversion. *)
Lemma typing_up_leq Σ Γ lower upper A T :
  typed Σ Γ (tUp lower upper A) T ->
  leq_sort (global_ext_constraints Σ) lower upper.
Proof.
  intro lifted. remember (tUp lower upper A) as t eqn:shape in lifted.
  induction lifted; inversion shape; subst; eauto.
Qed.

Local Lemma lift_sort_inv n k T s :
  lift n k T = tSort s -> T = tSort s.
Proof.
  destruct T; cbn [lift]; try discriminate; try exact (fun eq => eq).
Qed.

Local Lemma subst_one_sort_inv value T s :
  subst0 [value] T = tSort s -> T = tSort s \/ value = tSort s.
Proof.
  destruct T; cbn [subst]; try discriminate.
  - destruct n as [|n].
    + cbn [Nat.sub nth_error]. right. match goal with H : _ |- _ => change (lift0 0 value = tSort s) in H; now rw lift_zero in H end.
    + cbn [Nat.sub nth_error]. destruct n; discriminate.
  - now left.
Qed.

Section ResultSort.
Context (Σ : global_env_ext).
Context (constant_sort : forall c decl u s,
  declared_constant Σ c decl -> consistent_instance_ext Σ decl.(cst_universes) u ->
  decl.(cst_type)@[u] = tSort s -> wf_sort Σ s).
Context (inductive_sort : forall ind mib idecl u,
  declared_inductive Σ ind mib idecl -> consistent_instance_ext Σ mib.(ind_universes) u ->
  wf_sort Σ (subst_instance_sort u idecl.(ind_sort))).
Context (no_constructor : forall pair mib idecl cdecl,
  declared_constructor Σ pair mib idecl cdecl -> False).

(** A sorted judgment certifies the sort it uses. Declaration sorts enter
    through their formation certificates at the chosen universe instance. *)
Lemma typing_result_sort_wf Γ t s :
  typed Σ Γ t (tSort s) -> wf_sort Σ s.
Proof.
  assert (stored : forall Γ t T, typed Σ Γ t T -> forall q, T = tSort q -> wf_sort Σ q).
  { refine ((typing_cumulSpec0_size_ind scheme Σ
      (fun Γ t T => forall q, T = tSort q -> wf_sort Σ q) (fun _ _ _ _ => unit)
      _ (fun _ _ _ _ _ _ _ => tt)).1).
    intros Δ expression T derivation typingIH _.
    remember Σ as env eqn:same in derivation, typingIH.
    destruct derivation as
      [env Δ n decl local found
      |env Δ sort local valid
      |env Δ na A B sA sB binder codomain
      |env Δ na A body B sA sB binder codomain checked
      |env Δ na value A body B sA sB binder codomain checked
      |env Δ f na A B sA sB arg binder codomain function_typed argument_typed
      |env Δ kn u decl local declared consistent
      |env Δ ind u args mib idecl local declared consistent arguments
      |env Δ ind i u args mib idecl cdecl local declared consistent arguments
      |env Δ ind u sort mib idecl T q local declared consistent valid allowed generated signature
      |env Δ p c u mib idecl cdecl pdecl args sort declared consistent scrutinee parameters arguments sorted sorts
      |env Δ primitive kn cdecl local registered declared invariant payload
      |env Δ term A B sort checked sorted comparison
      |env Δ A lower upper sorted target_sorted leq
      |env Δ subject A lower upper checked sorted target_sorted leq
      |env Δ subject A lower upper checked sorted target_sorted leq
      |env Δ na sA sB A B lower upper sT sU f checked arity conclusion relevant target_sorted leq raised
      |env Δ key value md view local declared].
    all: subst env; intros result_sort shape; try discriminate.
    - apply lift_sort_inv in shape.
      pose proof (unlift_TypUniv (All_local_env_nth_error local found)) as sorted.
      rw shape in sorted. eapply typing_sort_wf; exact sorted.
    - injection shape as <-. now apply wf_sort_super.
    - injection shape as <-. apply wf_sort_product.
      + destruct binder as [empty [actual [domain [[recorded relevance]]]]].
        cbn in recorded. subst actual. apply (typingIH _ _ _ domain); [|reflexivity].
        apply Nat.lt_succ_r. cbn [typing_size lift_sorting_size_gen].
        fold (@typing_size cf scheme). apply Nat.le_max_r.
      + apply (typingIH _ _ _ codomain); [|reflexivity].
        apply Nat.lt_succ_r. cbn [typing_size].
        fold (@typing_size cf scheme). apply Nat.le_max_l.
    - clear typingIH. apply subst_one_sort_inv in shape as [shape|shape].
      + rw shape in codomain. eapply typing_sort_wf; exact codomain.
      + pose proof (unlift_TermTyp binder) as value_checked.
        rw shape in value_checked. eapply typing_sort_wf; exact value_checked.
    - clear typingIH. apply subst_one_sort_inv in shape as [shape|shape].
      + rw shape in codomain. eapply typing_sort_wf; exact codomain.
      + rw shape in argument_typed. eapply typing_sort_wf; exact argument_typed.
    - eapply constant_sort; eassumption.
    - injection shape as <-. eapply inductive_sort; eassumption.
    - clear typingIH. rw shape in signature. eapply typing_sort_wf; exact signature.
    - exfalso. eapply no_constructor. exact (proj1 declared).
    - destruct primitive as [tag value]. destruct value; discriminate.
    - clear typingIH. rw shape in sorted. eapply typing_sort_wf; exact sorted.
    - now injection shape as <-.
    - clear typingIH. rw shape in sorted. eapply typing_sort_wf; exact sorted. }
  exact (fun checked => stored _ _ _ checked _ eq_refl).
Qed.
End ResultSort.
End TypingSorts.

Section HeadComparison.
Context {cf : checker_flags} (scheme : PElimEliminators.induction_hypothesis_scheme) (Σ : global_env_ext).
Local Abbreviation typed := (typing scheme Σ).
Local Abbreviation compared := (convSpec0 scheme
  (typing scheme) Σ).

(** Compare eliminator heads at the left generated signature. *)
Lemma cumul_eliminator_heads Γ ind u u' s s' T T' q :
  typed Γ (tElim ind u s) T ->
  typed Γ (tElim ind u' s') T' ->
  typed Γ T (tSort q) ->
  compared Γ T T' (tSort q) ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  compare_sort Σ Conv s s' ->
  compared Γ (tElim ind u s) (tElim ind u' s') T.
Proof.
  intros left right sorted signatures instances sorts.
  eapply conv_Elim; try eassumption.
  eapply type_Conv; [exact right|exact sorted|now apply conv_Sym].
Qed.
End HeadComparison.

Section OrdinaryUniverseInstanceCongruence.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (source target : global_env_ext) (u u' : Instance.t).
Local Abbreviation typed := (PElimTyping.typing scheme).
Local Abbreviation compared := (convSpec0 scheme typed).
Local Abbreviation instantiation_congruent Γ t T :=
  (compared target (subst_instance u Γ) (subst_instance u t) (subst_instance u' t)
    (subst_instance u T)).
Local Abbreviation local env := (All_local_env (lift_typing1 (typed env))).

Context (left_typing : forall Γ t T, typed source Γ t T ->
  typed target (subst_instance u Γ) (subst_instance u t) (subst_instance u T)).
Context (sorts_compare : forall s,
  compare_sort target Conv (subst_instance_sort u s) (subst_instance_sort u' s)).
Context (sort_valid_left : forall s, wf_sort source s ->
  wf_sort target (subst_instance_sort u s)).
Context (sort_valid_right : forall s, wf_sort source s ->
  wf_sort target (subst_instance_sort u' s)).
Context (right_sorted_type : forall Γ t s, typed source Γ t (tSort s) ->
  wf_sort target (subst_instance_sort u' s)).

(** Transport one local checking judgment through the left universe instance. *)
Lemma instantiate_left_binder Γ j :
  lift_typing typed source Γ j ->
  lift_typing typed target (subst_instance u Γ)
    (Judge (option_map (subst_instance u) j.(j_term))
       (subst_instance u j.(j_typ)) (option_map (subst_instance_sort u) j.(j_univ)) j.(j_rel)).
Proof.
  destruct j as [term ty univ rel]. cbn. intros sorting.
  eapply lift_typing_mapu with (f := subst_instance u) (fu := subst_instance_sort u).
  - eapply lift_typing_impl; [exact sorting|exact (left_typing Γ)].
  - reflexivity.
  - intros r s. exact (relevance_subst_opt u r s).
Qed.

Lemma universe_instance_rel_congruent Γ n decl :
  local source Γ ->
  nth_error Γ n = Some decl ->
  instantiation_congruent Γ (tRel n) (lift0 (S n) decl.(decl_type)).
Proof.
  intros local_Γ selected.
  cbn [subst_instance PElimAst.subst_instance_constr].
  apply conv_Refl. exact (left_typing _ _ _ (type_Rel _ _ _ _ _ local_Γ selected)).
Qed.

Lemma universe_instance_sort_congruent Γ s :
  local source Γ ->
  wf_sort source s ->
  instantiation_congruent Γ (tSort s) (tSort (Sort.super s)).
Proof.
  intros local_Γ sort_valid.
  pose proof (left_typing _ _ _ (type_Sort scheme _ _ _ local_Γ sort_valid)) as left_sort.
  pose proof (typing_wf_local _ _ _ _ _ left_sort) as formed.
  pose proof (sort_valid_left s sort_valid) as valid.
  pose proof (sort_valid_right s sort_valid) as valid'.
  cbn [subst_instance PElimAst.subst_instance_constr].
  rw PCUICUnivSubstitutionConv.subst_instance_univ_super.
  eapply comparison_at_comparable_sort.
  - now apply wf_sort_super.
  - now apply wf_sort_super.
  - apply compare_sort_super. symmetry. apply sorts_compare.
  - apply conv_Sort; try assumption. apply sorts_compare.
Qed.

Lemma universe_instance_prod_congruent Γ na A B sA sB :
  lift_typing typed source Γ (j_vass_s na A sA) ->
  typed source (Γ ,, vass na sA A) B (tSort sB) ->
  instantiation_congruent Γ A (tSort sA) ->
  instantiation_congruent (Γ ,, vass na sA A) B (tSort sB) ->
  instantiation_congruent Γ (tProd na sA sB A B) (tSort (Sort.sort_of_product sA sB)).
Proof.
  intros binder codomain domains codomains.
  cbn [subst_instance PElimAst.subst_instance_constr].
  rw PCUICUnivSubst.product_subst_instance.
  eapply conv_Prod.
  - reflexivity.
  - apply sorts_compare.
  - eapply right_sorted_type. exact (unlift_TypUniv binder).
  - apply sorts_compare.
  - eapply right_sorted_type. exact codomain.
  - exact (instantiate_left_binder _ _ binder).
  - exact domains.
  - now rw subst_instance_context_cons in codomains.
Qed.

Lemma universe_instance_lambda_congruent Γ na A t B sA sB :
  lift_typing typed source Γ (j_vass_s na A sA) ->
  typed source (Γ ,, vass na sA A) B (tSort sB) ->
  instantiation_congruent Γ A (tSort sA) ->
  instantiation_congruent (Γ ,, vass na sA A) B (tSort sB) ->
  instantiation_congruent (Γ ,, vass na sA A) t B ->
  instantiation_congruent Γ (tLambda na sA sB A B t) (tProd na sA sB A B).
Proof.
  intros binder codomain domains codomains bodies.
  cbn [subst_instance PElimAst.subst_instance_constr].
  eapply conv_Lambda.
  - reflexivity.
  - apply sorts_compare.
  - eapply right_sorted_type. exact (unlift_TypUniv binder).
  - apply sorts_compare.
  - eapply right_sorted_type. exact codomain.
  - exact (instantiate_left_binder _ _ binder).
  - exact domains.
  - now rw subst_instance_context_cons in codomains.
  - now rw subst_instance_context_cons in bodies.
Qed.

Lemma universe_instance_let_congruent Γ na value A t B sA sB :
  lift_typing typed source Γ (Judge (Some value) A (Some sA) (Some na.(binder_relevance))) ->
  instantiation_congruent Γ value A ->
  instantiation_congruent Γ A (tSort sA) ->
  instantiation_congruent (Γ ,, vdef na sA value A) B (tSort sB) ->
  instantiation_congruent (Γ ,, vdef na sA value A) t B ->
  instantiation_congruent Γ (tLetIn na sA value A t B) (subst0 [value] B).
Proof.
  intros binder values domains codomains bodies.
  cbn [subst_instance PElimAst.subst_instance_constr].
  rw subst_instance_subst.
  eapply conv_LetIn.
  - reflexivity.
  - apply sorts_compare.
  - eapply right_sorted_type. exact (unlift_TypUniv binder).
  - exact (instantiate_left_binder _ _ binder).
  - exact values.
  - exact domains.
  - now rw subst_instance_context_cons in codomains.
  - now rw subst_instance_context_cons in bodies.
Qed.

Lemma universe_instance_app_congruent Γ na A B sA sB t arg :
  lift_typing typed source Γ (j_vass_s na A sA) ->
  typed source (Γ ,, vass na sA A) B (tSort sB) ->
  instantiation_congruent Γ A (tSort sA) ->
  instantiation_congruent (Γ ,, vass na sA A) B (tSort sB) ->
  instantiation_congruent Γ t (tProd na sA sB A B) ->
  instantiation_congruent Γ arg A ->
  instantiation_congruent Γ (tApp na sA sB A B t arg) (subst0 [arg] B).
Proof.
  intros binder codomain domains codomains heads args.
  cbn [subst_instance PElimAst.subst_instance_constr].
  rw subst_instance_subst.
  eapply conv_App.
  - reflexivity.
  - apply sorts_compare.
  - eapply right_sorted_type. exact (unlift_TypUniv binder).
  - apply sorts_compare.
  - eapply right_sorted_type. exact codomain.
  - exact (instantiate_left_binder _ _ binder).
  - exact domains.
  - now rw subst_instance_context_cons in codomains.
  - exact heads.
  - exact args.
Qed.
Section RelatedUniverseContexts.
Context (left_sorted_type : forall Γ t s, typed source Γ t (tSort s) ->
  wf_sort target (subst_instance_sort u s)).
Local Abbreviation checked_related Γ t T := (typed source Γ t T × instantiation_congruent Γ t T).

(** Derive related contexts from typed comparison of each declaration at the
    two instances. The comparison of a declaration uses all prior left binders. *)
Lemma universe_instance_contexts_related Γ Δ :
  All_local_rel (lift_typing1 (fun Γ t T => checked_related Γ t T)) Γ Δ ->
  telescope_comparison scheme target
    (subst_instance u Γ) (subst_instance u Δ) (subst_instance u' Δ).
Proof.
  induction Δ as [|[name body A sd] Δ ih]; intros checked.
  - constructor.
  - destruct (All_local_rel_tip checked) as [tail binder].
    specialize (ih tail).
    assert (original : lift_typing1 (typed source) (Γ ,,, Δ)
      (j_decl_s (mkdecl name body A sd) (Some sd))).
    { eapply lift_typing_impl; [exact binder|]. intros t T pair. exact pair.1. }
    pose proof (instantiate_left_binder _ _ original) as left_binder.
    rw subst_instance_app_ctx in left_binder.
    pose proof (unlift_TypUniv binder) as [domain_sorted domain_compared].
    change (instantiation_congruent (Γ ,,, Δ) A (tSort sd)) in domain_compared.
    rw subst_instance_app_ctx in domain_compared.
    rw !subst_instance_context_cons.
    destruct body as [value|].
    + pose proof (unlift_TermTyp binder) as [_ value_compared].
      change (instantiation_congruent (Γ ,,, Δ) value A) in value_compared.
      rw subst_instance_app_ctx in value_compared.
      eapply telescope_comparison_def; try eassumption.
      * reflexivity.
      * apply sorts_compare.
      * eapply left_sorted_type. exact domain_sorted.
      * eapply right_sorted_type. exact domain_sorted.
    + eapply telescope_comparison_ass; try eassumption.
      * reflexivity.
      * apply sorts_compare.
      * eapply left_sorted_type. exact domain_sorted.
      * eapply right_sorted_type. exact domain_sorted.
Qed.
End RelatedUniverseContexts.
End OrdinaryUniverseInstanceCongruence.

Section ReferenceUniverseInstanceCongruence.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (source target : global_env_ext) (u u' : Instance.t).
Local Abbreviation typed := (PElimTyping.typing scheme).
Local Abbreviation compared := (convSpec0 scheme typed).
Local Abbreviation local env := (All_local_env (lift_typing1 (typed env))).
Local Abbreviation instantiation_congruent Γ t T :=
  (compared target (subst_instance u Γ) (subst_instance u t) (subst_instance u' t)
    (subst_instance u T)).

Context (left_typing : forall Γ t T, typed source Γ t T ->
  typed target (subst_instance u Γ) (subst_instance u t) (subst_instance u T)).
Context (left_comparison : forall Γ t t' T, compared source Γ t t' T ->
  compared target (subst_instance u Γ) (subst_instance u t) (subst_instance u t') (subst_instance u T)).
Context (same_declarations : target.1 = source.1).
Context (sorts_compare : forall s,
  compare_sort target Conv (subst_instance_sort u s) (subst_instance_sort u' s)).
Context (instances_compare : forall ui,
  cmp_universe_instance (compare_universe target Conv) (subst_instance u ui) (subst_instance u' ui)).
Context (left_instance : forall univs ui, consistent_instance_ext source univs ui ->
  consistent_instance_ext target univs (subst_instance u ui)).
Context (right_instance : forall univs ui, consistent_instance_ext source univs ui ->
  consistent_instance_ext target univs (subst_instance u' ui)).
Context (left_universe : forall v, wf_universe source v ->
  wf_universe target (subst_instance_universe u v)).
Context (right_universe : forall v, wf_universe source v ->
  wf_universe target (subst_instance_universe u' v)).

Local Lemma local_universe_instance_left Γ :
  local source Γ -> local target (subst_instance u Γ).
Proof.
  intro formed.
  pose proof (type_Sort scheme source Γ Sort.type1 formed (wf_sort_type1 (Σ := source))) as sort_typed.
  exact (typing_wf_local _ _ _ _ _ (left_typing _ _ _ sort_typed)).
Qed.

Lemma universe_instance_const_congruent Γ c ui decl :
  local source Γ ->
  declared_constant source c decl ->
  consistent_instance_ext source decl.(cst_universes) ui ->
  instantiation_congruent Γ (tConst c ui) (subst_instance ui decl.(cst_type)).
Proof.
  intros formed declared valid.
  cbn [subst_instance PElimAst.subst_instance_constr]. rw subst_instance_compose.
  apply conv_Const.
  - now apply local_universe_instance_left.
  - unfold fst_ctx in *. now rw same_declarations.
  - now apply left_instance.
  - now apply right_instance.
  - apply instances_compare.
Qed.

Local Lemma universe_instance_subst_telescope (values : list term) k Δ :
  subst_instance u (subst_telescope values k Δ) =
  subst_telescope (map (subst_instance u) values) k (subst_instance u Δ).
Proof.
  unfold subst_telescope.
  change (map (subst_instance u)
      (mapi (fun i d => map_decl (subst values (i + k)) d) Δ) =
    mapi (fun i d => map_decl (subst (map (subst_instance u) values) (i + k)) d)
      (map (subst_instance u) Δ)).
  rw map_mapi mapi_map. apply mapi_ext => i [na [body|] A s].
  - change (vdef na (subst_instance_sort u s)
      (subst_instance u (subst values (i + k) body))
      (subst_instance u (subst values (i + k) A)) =
      vdef na (subst_instance_sort u s)
        (subst (map (subst_instance u) values) (i + k) (subst_instance u body))
        (subst (map (subst_instance u) values) (i + k) (subst_instance u A))).
    now rw !subst_instance_subst.
  - change (vass na (subst_instance_sort u s) (subst_instance u (subst values (i + k) A)) =
      vass na (subst_instance_sort u s) (subst (map (subst_instance u) values) (i + k) (subst_instance u A))).
    now rw subst_instance_subst.
Qed.

(** Arguments to an inductive head compare along its instantiated left
    telescope. The walk substitutes the left argument in every domain. *)
Lemma universe_instance_ctx_inst_congruent Γ args Δ :
  ctx_inst (fun Γ t T => typed source Γ t T × instantiation_congruent Γ t T) Γ args Δ ->
  conv_ctx_inst (fun Δ => compared target Δ) (subst_instance u Γ)
    (map (subst_instance u) args) (map (subst_instance u') args) (subst_instance u Δ).
Proof.
  induction 1 as [|na s A arg args Δ typed_arg walk ih|na s body A args Δ walk ih].
  - constructor.
  - rw subst_instance_context_cons. cbn [map]. constructor.
    + exact typed_arg.2.
    + now rw universe_instance_subst_telescope in ih.
  - rw subst_instance_context_cons. constructor.
    now rw universe_instance_subst_telescope in ih.
Qed.

Lemma universe_instance_ind_congruent Γ ind ui args mib idecl :
  local source Γ ->
  declared_inductive source ind mib idecl ->
  consistent_instance_ext source mib.(ind_universes) ui ->
  ctx_inst (fun Γ t T => typed source Γ t T × instantiation_congruent Γ t T)
    Γ args (List.rev (ind_telescope mib idecl ui)) ->
  instantiation_congruent Γ (tInd ind ui args) (tSort (subst_instance_sort ui idecl.(ind_sort))).
Proof.
  intros formed declared valid walk.
  cbn [subst_instance PElimAst.subst_instance_constr].
  rw PCUICUnivSubstitutionConv.subst_instance_univ_two.
  eapply conv_Ind.
  - now apply local_universe_instance_left.
  - unfold fst_ctx in *. now rw same_declarations.
  - now apply left_instance.
  - now apply right_instance.
  - apply instances_compare.
  - pose proof (universe_instance_ctx_inst_congruent _ _ _ walk) as walked.
    rw subst_instance_rev_context /ind_telescope subst_instance_context_compose in walked.
    exact walked.
Qed.

(** The generated type comparison retypes the right eliminator at the
    same type as the left one. *)
Lemma universe_instance_elim_congruent Γ ind ui s T q :
  typed source Γ (tElim ind ui s) T ->
  typed source Γ T (tSort q) ->
  instantiation_congruent Γ T (tSort q) ->
  typed target (subst_instance u Γ)
    (tElim ind (subst_instance u' ui) (subst_instance_sort u' s)) (subst_instance u' T) ->
  instantiation_congruent Γ (tElim ind ui s) T.
Proof.
  intros checked sorted signatures checked_right.
  cbn [subst_instance PElimAst.subst_instance_constr].
  apply conv_Elim.
  - exact (left_typing _ _ _ checked).
  - eapply type_Conv.
    + exact checked_right.
    + exact (left_typing _ _ _ sorted).
    + now apply conv_Sym.
  - apply instances_compare.
  - apply sorts_compare.
Qed.

Local Lemma universe_instance_primitive_type primitive kn :
  subst_instance u (prim_type primitive kn) =
  prim_type (mapu_prim (subst_instance_universe u) (subst_instance u) primitive) kn.
Proof.
  destruct primitive as [tag primitive]; destruct primitive;
    try reflexivity. rw !prim_type_equation_4.
  cbn. rw /subst_instance_sort /=. f_equal. all: f_equal.
  all: now rw [_@[u]](PCUICUnivSubstitutionConv.subst_instance_universe_plus _ 1).
Qed.

Local Lemma universe_instance_primitive_hypotheses Γ primitive v :
  (forall X T, typed source Γ X T ->
    typed target (subst_instance u Γ) (subst_instance v X) (subst_instance v T)) ->
  (forall q, wf_universe source q -> wf_universe target (subst_instance_universe v q)) ->
  primitive_typing_hyps typed source Γ primitive ->
  primitive_typing_hyps typed target (subst_instance u Γ)
    (mapu_prim (subst_instance_universe v) (subst_instance v) primitive).
Proof.
  intros instantiation universe_valid [integer|float|string|a universe sorted default values].
  1-3: constructor.
  constructor.
  - now apply universe_valid.
  - exact (instantiation _ _ sorted).
  - exact (instantiation _ _ default).
  - apply All_map. eapply All_impl; [exact values|]. intros value checked.
    exact (instantiation _ _ checked).
Qed.

Lemma universe_instance_prim_congruent Γ primitive kn decl :
  local source Γ ->
  primitive_constant source (prim_val_tag primitive) = Some kn ->
  declared_constant source kn decl ->
  primitive_invariants (prim_val_tag primitive) decl ->
  primitive_typing_hyps (fun env Γ t T => typed env Γ t T × instantiation_congruent Γ t T)
    source Γ primitive ->
  primitive_typing_hyps typed source Γ primitive ->
  (forall X T, typed source Γ X T ->
    typed target (subst_instance u Γ) (subst_instance u' X) (subst_instance u' T)) ->
  instantiation_congruent Γ (tPrim primitive) (prim_type primitive kn).
Proof.
  intros formed registered declared invariants payload_checked payload right_typing.
  cbn [subst_instance PElimAst.subst_instance_constr].
  rw universe_instance_primitive_type.
  eapply conv_Prim.
  - now apply local_universe_instance_left.
  - unfold fst_ctx in *. rw same_declarations. destruct primitive as [tag value]. now destruct value.
  - unfold fst_ctx in *. now rw same_declarations.
  - destruct primitive as [tag value]. now destruct value.
  - exact (universe_instance_primitive_hypotheses _ _ _ (left_typing Γ) left_universe payload).
  - exact (universe_instance_primitive_hypotheses _ _ _ right_typing right_universe payload).
  - destruct payload_checked as [integer|float|string|a universe [sorted types] [default defaults] values].
    1-3: constructor.
    constructor.
    + pose proof (sorts_compare (sType a.(array_universe))) as levels. exact levels.
    + exact types.
    + exact defaults.
    + cbn. apply All2_map.
      induction values as [|x xs [checked compared] rest ih]; constructor; assumption.
Qed.

Lemma universe_instance_cumul_congruent Γ t A B s :
  typed source Γ B (tSort s) ->
  compared source Γ A B (tSort s) ->
  instantiation_congruent Γ t A ->
  instantiation_congruent Γ t B.
Proof.
  intros sorted types terms.
  eapply conv_Conv.
  - exact terms.
  - exact (left_typing _ _ _ sorted).
  - exact (left_comparison _ _ _ _ types).
Qed.
End ReferenceUniverseInstanceCongruence.

Section UniverseInstanceCongruence.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (source target : global_env_ext) (u u' : Instance.t).
Local Abbreviation typed := (PElimTyping.typing scheme).
Local Abbreviation compared := (convSpec0 scheme typed).
Local Abbreviation local env := (All_local_env (lift_typing1 (typed env))).
Local Abbreviation related Γ t T :=
  (compared target (subst_instance u Γ) (subst_instance u t) (subst_instance u' t)
    (subst_instance u T)).
Local Abbreviation conjoined Γ t T := (typed source Γ t T × related Γ t T).

Context
  (left_typing : forall Γ t T, typed source Γ t T ->
    typed target (subst_instance u Γ) (subst_instance u t) (subst_instance u T))
  (right_typing : forall Γ t T, typed source Γ t T ->
    typed target (subst_instance u' Γ) (subst_instance u' t) (subst_instance u' T))
  (left_comparison : forall Γ t t' T, compared source Γ t t' T ->
    compared target (subst_instance u Γ) (subst_instance u t) (subst_instance u t') (subst_instance u T))
  (same_declarations : target.1 = source.1)
  (sorts_compare : forall s,
    compare_sort target Conv (subst_instance_sort u s) (subst_instance_sort u' s))
  (instances_compare : forall ui,
    cmp_universe_instance (compare_universe target Conv) (subst_instance u ui) (subst_instance u' ui))
  (left_instance : forall univs ui, consistent_instance_ext source univs ui ->
    consistent_instance_ext target univs (subst_instance u ui))
  (right_instance : forall univs ui, consistent_instance_ext source univs ui ->
    consistent_instance_ext target univs (subst_instance u' ui))
  (left_universe : forall v, wf_universe source v ->
    wf_universe target (subst_instance_universe u v))
  (right_universe : forall v, wf_universe source v ->
    wf_universe target (subst_instance_universe u' v))
  (sort_valid_left : forall s, wf_sort source s ->
    wf_sort target (subst_instance_sort u s))
  (sort_valid_right : forall s, wf_sort source s ->
    wf_sort target (subst_instance_sort u' s))
  (left_sorted_type : forall Γ t s, typed source Γ t (tSort s) ->
    wf_sort target (subst_instance_sort u s))
  (right_sorted_type : forall Γ t s, typed source Γ t (tSort s) ->
    wf_sort target (subst_instance_sort u' s))
  (no_constructor : forall c mib idecl d, ~ declared_constructor source.1 c mib idecl d)
  (no_target_constructor : forall c mib idecl d, ~ declared_constructor target.1 c mib idecl d)
  (type_insert : forall Γ t T, typed target Γ t T -> typing_insert_pred scheme (Σ := target) Γ t T)
  (compare_insert : forall Γ t v T, compared target Γ t v T ->
    comparison_insert_pred scheme (Σ := target) Γ t v T).

Local Lemma check_right_instance_in_left_context Γ :
  All_local_env (lift_typing1 (fun Γ t T => conjoined Γ t T)) Γ ->
  forall t T, typed source Γ t T ->
    typed target (subst_instance u Γ) (subst_instance u' t) (subst_instance u' T).
Proof.
  intros formed t T checked.
  pose proof (left_typing _ _ _ checked) as left.
  pose proof (right_typing _ _ _ checked) as right.
  pose proof (All_local_env_app_inv (Γ := []) (Γ' := Γ) ltac:(unfold app_context; now rw app_nil_r)).2 as declarations.
  pose proof (universe_instance_contexts_related scheme source target u u' left_typing
    sorts_compare right_sorted_type left_sorted_type _ _ declarations) as telescopes.
  change (telescope_comparison scheme target [] (subst_instance u Γ) (subst_instance u' Γ)) in telescopes.
  assert (formed_left : local target ([] ,,, subst_instance u Γ)).
  { unfold app_context. rw app_nil_r. exact (typing_wf_local _ _ _ _ _ left). }
  assert (formed_right : local target ([] ,,, subst_instance u' Γ)).
  { unfold app_context. rw app_nil_r. exact (typing_wf_local _ _ _ _ _ right). }
  pose proof (telescope_comparison_transport_right_to_left scheme target
    type_insert compare_insert no_target_constructor
    _ _ _ telescopes formed_left formed_right) as transport.
  unfold app_context in transport. rw !app_nil_r in transport.
  exact (transport.2.1 [] _ _ right).
Qed.

Local Ltac solve_max_bound :=
  first [apply Nat.le_refl | assumption |
    lazymatch goal with
    | |- _ <= Nat.max ?left ?right =>
      first [eapply Nat.le_trans with (m := left); [solve_max_bound | apply Nat.le_max_l]
           | eapply Nat.le_trans with (m := right); [solve_max_bound | apply Nat.le_max_r]]
    | |- _ <= S _ => apply le_S; solve_max_bound
    end].
Local Ltac solve_size_bound := apply Nat.lt_succ_r; solve_max_bound.

Local Ltac compare_binder ty binder :=
  let sorted := fresh "domain_typed" in
  let q := fresh "domain_sort" in
  let recorded := fresh "stored_sort" in
  destruct binder as [? [q [sorted [[recorded ?]]]]];
  cbn in recorded; subst q;
  exact (ty _ _ _ sorted ltac:(cbn [lift_sorting_size_gen j_term option_default_size fst snd]; fold (@typing_size cf scheme); first [solve_size_bound | lia])).

(** Instantiating a typed term at comparable universes gives comparable terms
    in the left instantiated context. *)
Theorem typing_universe_instances_compare : forall Γ t T,
  typed source Γ t T -> related Γ t T.
Proof.
  refine ((typing_cumulSpec0_size_ind scheme source
    (fun Γ t T => related Γ t T) (fun _ _ _ _ => unit)
    _ (fun _ _ _ _ _ _ _ => tt)).1).
  intros ctx term ty derivation ih _.
  remember source as initial eqn:same in derivation, ih.
  destruct derivation as
    [env Γ n decl local_Γ selected
    |env Γ s local_Γ sorted
    |env Γ na A B sA sB binder codomain
    |env Γ na A body B sA sB binder codomain body_typed
    |env Γ na value A body B sA sB binder codomain body_typed
    |env Γ f na A B sA sB arg binder codomain function_typed argument_typed
    |env Γ kn ui decl local_Γ declared consistent
    |env Γ ind ui args mib idecl local_Γ declared consistent arguments
    |env Γ ind i ui args mib idecl cdecl local_Γ declared consistent arguments
    |env Γ ind ui s mib idecl T q local_Γ declared consistent sorted allowed generated signature
    |env Γ p c ui mib idecl cdecl pdecl args s declared consistent scrutinee parameters arguments sorted sorts
    |env Γ primitive kn cdecl local_Γ registered declared invariant payload
    |env Γ t A B s checked sorted comparison
    |env Γ A s s' sorted target_sorted leq
    |env Γ t A s s' checked sorted target_sorted leq
    |env Γ t A s s' checked sorted target_sorted leq
    |env Γ na sA sB A B s s' sT sU f checked arity conclusion relevant target_sorted leq raised
    |env Γ key value md view local_Γ declared].
  all: subst env.
  all: cbn [typing_size] in ih; fold (@typing_size cf scheme) in ih.
  - eapply universe_instance_rel_congruent; eassumption.
  - eapply universe_instance_sort_congruent; eassumption.
  - eapply universe_instance_prod_congruent; try eassumption.
    + compare_binder ih binder.
    + exact (ih _ _ _ codomain ltac:(solve_size_bound)).
  - eapply universe_instance_lambda_congruent; try eassumption.
    + compare_binder ih binder.
    + exact (ih _ _ _ codomain ltac:(solve_size_bound)).
    + exact (ih _ _ _ body_typed ltac:(solve_size_bound)).
  - assert (checked_binder : lift_typing0 (fun t T => typed source Γ t T × related Γ t T)
        (Judge (Some value) A (Some sA) (Some na.(binder_relevance)))).
    { eapply lift_typing_conj_bounded with (proof := binder)
        (P := fun _ Γ t T => related Γ t T);
        [exact (ih Γ)|solve_size_bound]. }
    eapply universe_instance_let_congruent; try eassumption.
    + exact (unlift_TermTyp checked_binder).2.
    + exact (unlift_TypUniv checked_binder).2.
    + exact (ih _ _ _ codomain ltac:(solve_size_bound)).
    + exact (ih _ _ _ body_typed ltac:(solve_size_bound)).
  - eapply universe_instance_app_congruent; try eassumption.
    + compare_binder ih binder.
    + exact (ih _ _ _ codomain ltac:(solve_size_bound)).
    + exact (ih _ _ _ function_typed ltac:(solve_size_bound)).
    + exact (ih _ _ _ argument_typed ltac:(solve_size_bound)).
  - eapply universe_instance_const_congruent; eassumption.
  - eapply universe_instance_ind_congruent; try eassumption.
    eapply ctx_inst_conj_bounded with (P := fun _ Γ t T => related Γ t T) (proof := arguments);
      [exact (ih _)|solve_size_bound].
  - exfalso. eapply no_constructor; eassumption.
  - assert (checked : typed source Γ (tElim ind ui s) T).
    { eapply type_Elim; eassumption. }
    eapply universe_instance_elim_congruent; try eassumption.
    + exact (ih _ _ _ signature ltac:(solve_size_bound)).
    + change (typed target (subst_instance u Γ) (subst_instance u' (tElim ind ui s))
        (subst_instance u' T)).
      eapply check_right_instance_in_left_context; [|exact checked].
      eapply wf_local_conj_bounded with (P := fun _ Γ t T => related Γ t T) (proof := local_Γ);
        [exact ih|solve_size_bound].
  - exfalso. eapply no_constructor. exact (proj1 declared).
  - eapply universe_instance_prim_congruent; try eassumption.
    + eapply primitive_typing_hyps_conj_bounded with
        (P := fun _ Γ t T => related Γ t T) (proof := payload); [exact (ih Γ)|solve_size_bound].
    + eapply check_right_instance_in_left_context.
      eapply wf_local_conj_bounded with (P := fun _ Γ t T => related Γ t T) (proof := local_Γ);
        [exact ih|solve_size_bound].
  - eapply universe_instance_cumul_congruent; try eassumption.
    exact (ih _ _ _ checked ltac:(solve_size_bound)).
  - assert (lifted : typed source Γ (tUp s s' A) (tSort s')) by
        (apply type_Up; assumption).
    cbn [subst_instance PElimAst.subst_instance_constr]. apply conv_Up.
    + exact (left_sorted_type _ _ _ sorted).
    + now apply sort_valid_left.
    + exact (right_sorted_type _ _ _ sorted).
    + now apply sort_valid_right.
    + apply sorts_compare.
    + apply sorts_compare.
    + eapply typing_up_leq. exact (left_typing _ _ _ lifted).
    + eapply typing_up_leq. exact (right_typing _ _ _ lifted).
    + exact (ih _ _ _ sorted ltac:(solve_size_bound)).
  - assert (lifted : typed source Γ (tUp s s' A) (tSort s')) by
        (apply type_Up; assumption).
    cbn [subst_instance PElimAst.subst_instance_constr]. eapply conv_Raise.
    + exact (ih _ _ _ checked ltac:(solve_size_bound)).
    + exact (left_typing _ _ _ sorted).
    + now apply sort_valid_left.
    + eapply typing_up_leq. exact (left_typing _ _ _ lifted).
  - assert (lifted : typed source Γ (tUp s s' A) (tSort s')) by
        (apply type_Up; assumption).
    eapply conv_Lower.
    + exact (ih _ _ _ checked ltac:(solve_size_bound)).
    + exact (left_typing _ _ _ sorted).
    + now apply sort_valid_left.
    + eapply typing_up_leq. exact (left_typing _ _ _ lifted).
  - assert (lifted : typed source Γ
        (tUpA (tProd na sA sB A B) s' f) (arity_up (tProd na sA sB A B) s')) by
        (eapply type_UpA; eassumption).
    pose proof (left_typing _ _ _ lifted) as left_node.
    assert (right_node : typed target (subst_instance u Γ)
        (subst_instance u' (tUpA (tProd na sA sB A B) s' f))
        (subst_instance u' (arity_up (tProd na sA sB A B) s'))).
    { eapply check_right_instance_in_left_context; [|exact lifted].
      pose (formed := typing_wf_local scheme _ _ _ _ checked).
      eapply wf_local_conj_bounded with (P := fun _ Γ t T => related Γ t T)
        (proof := formed); [exact ih|].
      eapply Nat.lt_trans; [apply typing_wf_local_size|solve_size_bound]. }
    assert (right_at_left : typed target (subst_instance u Γ)
        (subst_instance u' (tUpA (tProd na sA sB A B) s' f))
        (subst_instance u (arity_up (tProd na sA sB A B) s'))).
    { eapply type_Conv; [exact right_node|exact (left_typing _ _ _ raised)|].
      apply conv_Sym. exact (ih _ _ _ raised ltac:(solve_size_bound)). }
    rw subst_instance_arity_up in left_node, right_at_left |- *.
    eapply conv_UpA.
    + exact left_node.
    + exact right_at_left.
    + exact (ih _ _ _ arity ltac:(solve_size_bound)).
    + apply sorts_compare.
    + exact (ih _ _ _ checked ltac:(solve_size_bound)).
  - exfalso. eapply no_constructor. exact (literal_nat_has_constructor _ _ _ view declared).
Qed.
End UniverseInstanceCongruence.
