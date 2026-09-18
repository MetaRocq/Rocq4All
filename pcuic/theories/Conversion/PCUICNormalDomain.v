(* Distributed under the terms of the MIT license. *)
(** The domain of the deep normalizer.

   [DeepNormalizationIn] only asserts that normalization derivations exist,
   so the normalizer cannot recurse on a derivation. It recurses instead on a
   [Prop]-valued domain predicate over the INPUTS of the judgments: the
   context and the term, the expected type where the judgment has one, the
   telescope and the arguments of a spine. Each domain constructor mirrors a
   rule of [normal_derivation] and quantifies its recursive premises over
   every value the function may compute for the rule's intermediate results,
   characterised by the property that determines them (a weak-head reduct
   that is a normal form, an inferred type, a spine's result type). The
   function then recurses on these premises directly, in the style of the
   Braga method, and needs no transport along determinism; determinism is
   used once, when the domain is derived from a derivation
   ([dom_of_derivation]), and so from the assumption.

   The domain also records, for every irrelevant match in head position of a
   term the weak-head machine will examine, that the two types its test
   compares are in the domain of type normalization. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICLiftSubst PCUICUnivSubst PCUICCumulativitySpec PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal
  PCUICNormalReduction PCUICNormalDet.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(* ========================================================================== *)
(** * Inputs                                                                  *)
(* ========================================================================== *)

(** The inputs of the normalization judgments. A term is normalized at an
    expected type; the sort of that type is not an input, since it is
    determined by the type up to the comparator. *)
Inductive normalization_input : Type :=
| in_red (Γ : context) (t : term)
| in_type (Γ : context) (A : term)
| in_type_whnf (Γ : context) (A : term)
| in_normal (Γ : context) (t A : term)
| in_normal_whnf (Γ : context) (t A : term)
| in_neutral (Γ : context) (t : term)
| in_spine (Γ : context) (T : term) (args : list term)
| in_context (Γ Δ : context)
| in_branches (Γ : context) (ci : case_info) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) (p : predicate term) (k : nat)
    (ctors : list constructor_body) (brs : list (branch term))
| in_mfix (Γ Ξ : context) (defs : mfixpoint term).

Derive NoConfusion for normalization_input.

Section Domain.
Context {cf : checker_flags} (Σ : global_env_ext).

(* ========================================================================== *)
(** * Irrelevant matches the weak-head machine examines                       *)
(* ========================================================================== *)

(** The irrelevant matches in head position of a term, following the
    positions the weak-head rules look at: the function of an application,
    the scrutinee of a RELEVANT match or of a projection, and the recursive
    argument of a relevant fixpoint application. The machine decides the
    tests of exactly these matches. *)
Inductive head_case_irrel : term -> case_info -> predicate term -> term ->
    list (branch term) -> Prop :=
| hci_here ci p c brs :
    inductive_relevance Σ ci.(ci_ind) = Some Irrelevant ->
    head_case_irrel (tCase ci p c brs) ci p c brs
| hci_app f a ci p c brs :
    head_case_irrel f ci p c brs -> head_case_irrel (tApp f a) ci p c brs
| hci_fix_arg mfix idx args a narg fn ci p c brs :
    unfold_fix mfix idx = Some (narg, fn) -> #|args| = narg ->
    fix_relevance Σ mfix idx = Some Relevant ->
    head_case_irrel a ci p c brs ->
    head_case_irrel (tApp (mkApps (tFix mfix idx) args) a) ci p c brs
| hci_fix_stuck mfix idx args narg fn a ci p c brs :
    unfold_fix mfix idx = Some (narg, fn) -> nth_error args narg = Some a ->
    fix_relevance Σ mfix idx <> Some Irrelevant ->
    head_case_irrel a ci p c brs ->
    head_case_irrel (mkApps (tFix mfix idx) args) ci p c brs
| hci_case ci' p' c' brs' ci p c brs :
    inductive_relevance Σ ci'.(ci_ind) = Some Relevant ->
    head_case_irrel c' ci p c brs -> head_case_irrel (tCase ci' p' c' brs') ci p c brs
| hci_proj pr c' ci p c brs :
    head_case_irrel c' ci p c brs -> head_case_irrel (tProj pr c') ci p c brs.

(* ========================================================================== *)
(** * The raw inferred type of a neutral                                      *)
(* ========================================================================== *)

(** The type the neutral rules infer, before any retyping by
    [dn_neutral_red]: the declared type of a variable or constant, the
    substituted codomain of an application whose function's type reduces to
    a product, the computed type of a projection, a match or a fixpoint
    application. It is a function of the term, and the normalizer computes it
    together with the neutral's normal form. A derivation infers either this
    type or its weak-head normal form ([neutral_infer_raw]). *)
Inductive infer_raw : context -> term -> term -> Prop :=
| ir_rel Γ i decl :
    nth_error Γ i = Some decl ->
    infer_raw Γ (tRel i) (lift0 (S i) decl.(decl_type))
| ir_const Γ c u decl :
    declared_constant Σ c decl ->
    infer_raw Γ (tConst c u) decl.(cst_type)@[u]
| ir_app Γ f a T na A B :
    isFixApp f = false ->
    infer_raw Γ f T -> ∥ whred Σ Γ T (tProd na A B) ∥ ->
    infer_raw Γ (tApp f a) (B {0 := a})
| ir_proj Γ p c T u args mdecl idecl cdecl pdecl :
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    infer_raw Γ c T -> ∥ whred Σ Γ T (mkApps (tInd p.(proj_ind) u) args) ∥ ->
    infer_raw Γ (tProj p c) (subst0 (c :: List.rev args) pdecl.(proj_type)@[u])
| ir_case Γ ci p c brs mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    infer_raw Γ (tCase ci p c brs) (case_result_type ci mdecl idecl p p.(pindices) c)
| ir_fix Γ mfix idx decl args ns A :
    nth_error mfix idx = Some decl ->
    ∥ normal_derivation Σ (nj_spine Γ decl.(dtype) args ns A) ∥ ->
    infer_raw Γ (mkApps (tFix mfix idx) args) A.

(* ========================================================================== *)
(** * The domain                                                              *)
(* ========================================================================== *)

Inductive dom : normalization_input -> Prop :=

(** ** The weak-head machine
    A term is in the machine's domain when it is a normal form, or steps
    and every step leads into the domain; in both cases the tests of the
    irrelevant matches it examines are in the domain of type normalization. *)
| D_red_whnf Γ t :
    ∥ whnf Σ Γ t ∥ ->
    (forall ci p c brs, head_case_irrel t ci p c brs ->
      forall mdecl idecl cdecl br, declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        idecl.(ind_ctors) = [cdecl] -> brs = [br] ->
        dom (in_type (Γ ,,, (case_branch_result ci mdecl idecl p br cdecl).1)
              (case_comparison_left ci mdecl idecl p br cdecl p.(pindices) c))) ->
    (forall ci p c brs, head_case_irrel t ci p c brs ->
      forall mdecl idecl cdecl br, declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        idecl.(ind_ctors) = [cdecl] -> brs = [br] ->
        dom (in_type (Γ ,,, (case_branch_result ci mdecl idecl p br cdecl).1)
              (case_branch_result ci mdecl idecl p br cdecl).2)) ->
    dom (in_red Γ t)
| D_red_step Γ t :
    ∥ ∑ u, whred1 Σ Γ t u ∥ ->
    (forall u, whred1 Σ Γ t u -> dom (in_red Γ u)) ->
    (forall ci p c brs, head_case_irrel t ci p c brs ->
      forall mdecl idecl cdecl br, declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        idecl.(ind_ctors) = [cdecl] -> brs = [br] ->
        dom (in_type (Γ ,,, (case_branch_result ci mdecl idecl p br cdecl).1)
              (case_comparison_left ci mdecl idecl p br cdecl p.(pindices) c))) ->
    (forall ci p c brs, head_case_irrel t ci p c brs ->
      forall mdecl idecl cdecl br, declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        idecl.(ind_ctors) = [cdecl] -> brs = [br] ->
        dom (in_type (Γ ,,, (case_branch_result ci mdecl idecl p br cdecl).1)
              (case_branch_result ci mdecl idecl p br cdecl).2)) ->
    dom (in_red Γ t)

(** ** Types *)
| D_type Γ A :
    dom (in_red Γ A) ->
    (forall A', whred Σ Γ A A' -> whnf Σ Γ A' -> dom (in_type_whnf Γ A')) ->
    dom (in_type Γ A)
| D_type_whnf_sort Γ s : dom (in_type_whnf Γ (tSort s))
| D_type_whnf_prod Γ na A B :
    dom (in_type Γ A) -> dom (in_type (Γ ,, vass na A) B) ->
    dom (in_type_whnf Γ (tProd na A B))
| D_type_whnf_ind Γ i u args mdecl idecl :
    declared_inductive Σ i mdecl idecl ->
    dom (in_spine Γ (idecl.(ind_type)@[u]) args) ->
    dom (in_type_whnf Γ (mkApps (tInd i u) args))
| D_type_whnf_neutral Γ A :
    ∥ whne Σ Γ A ∥ -> dom (in_neutral Γ A) ->
    (forall T, infer_raw Γ A T -> dom (in_red Γ T)) ->
    dom (in_type_whnf Γ A)

(** ** Terms *)
| D_normal_irrel Γ t A :
    ∥ typing Σ Γ A (tSort sProp) ∥ ->
    dom (in_type Γ A) ->
    dom (in_normal Γ t A)
| D_normal_red Γ t A s :
    ∥ typing Σ Γ A (tSort s) ∥ -> Sort.is_prop s = false ->
    dom (in_red Γ A) -> dom (in_red Γ t) ->
    (forall A' t', whred Σ Γ A A' -> whnf Σ Γ A' ->
      whred Σ Γ t t' -> whnf Σ Γ t' -> dom (in_normal_whnf Γ t' A')) ->
    dom (in_normal Γ t A)
| D_nw_sort Γ s S :
    dom (in_type_whnf Γ (tSort S)) ->
    dom (in_normal_whnf Γ (tSort s) (tSort S))
| D_nw_prod Γ na A B S :
    dom (in_type_whnf Γ (tSort S)) ->
    dom (in_type Γ A) -> dom (in_type (Γ ,, vass na A) B) ->
    dom (in_normal_whnf Γ (tProd na A B) (tSort S))
| D_nw_fun Γ na f A B :
    dom (in_type Γ A) -> dom (in_type (Γ ,, vass na A) B) ->
    dom (in_normal (Γ ,, vass na A) (tApp (lift0 1 f) (tRel 0)) B) ->
    dom (in_normal_whnf Γ f (tProd na A B))
| D_nw_ind Γ i u args mdecl idecl S :
    declared_inductive Σ i mdecl idecl ->
    dom (in_type_whnf Γ (tSort S)) ->
    dom (in_spine Γ (idecl.(ind_type)@[u]) args) ->
    dom (in_normal_whnf Γ (mkApps (tInd i u) args) (tSort S))
| D_nw_construct Γ i k u args mdecl idecl cdecl v params :
    declared_constructor Σ (i,k) mdecl idecl cdecl ->
    dom (in_type_whnf Γ (mkApps (tInd i v) params)) ->
    dom (in_spine Γ (type_of_constructor mdecl cdecl (i,k) u) args) ->
    (forall ns T, ∥ normal_derivation Σ
        (nj_spine Γ (type_of_constructor mdecl cdecl (i,k) u) args ns T) ∥ ->
      dom (in_type Γ T)) ->
    dom (in_normal_whnf Γ (mkApps (tConstruct i k u) args) (mkApps (tInd i v) params))
| D_nw_record Γ t p mdecl idecl cdecl pdecl u args :
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    dom (in_type_whnf Γ (mkApps (tInd p.(proj_ind) u) args)) ->
    dom (in_spine Γ (type_of_constructor mdecl cdecl (p.(proj_ind),0) u)
      (args ++ mapi (fun k _ => tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) k) t)
        idecl.(ind_projs))) ->
    dom (in_normal_whnf Γ t (mkApps (tInd p.(proj_ind) u) args))
| D_nw_cofix Γ mfix idx decl args i u params :
    nth_error mfix idx = Some decl ->
    dom (in_type_whnf Γ (mkApps (tInd i u) params)) ->
    dom (in_mfix Γ (fix_context mfix) mfix) ->
    dom (in_spine Γ decl.(dtype) args) ->
    (forall ns T, ∥ normal_derivation Σ (nj_spine Γ decl.(dtype) args ns T) ∥ ->
      dom (in_type Γ T)) ->
    dom (in_normal_whnf Γ (mkApps (tCoFix mfix idx) args) (mkApps (tInd i u) params))
| D_nw_neutral Γ t A :
    dom (in_type_whnf Γ A) -> dom (in_neutral Γ t) ->
    (forall T, infer_raw Γ t T -> dom (in_type Γ T)) ->
    dom (in_normal_whnf Γ t A)

(** ** Neutrals
    The inferred type of a neutral is an output; a rule that needs it in a
    particular shape quantifies over every inferred type and the reducts the
    machine may compute for it. *)
| D_neutral_rel Γ i : dom (in_neutral Γ (tRel i))
| D_neutral_const Γ c u : dom (in_neutral Γ (tConst c u))
| D_neutral_app Γ f a :
    dom (in_neutral Γ f) ->
    (forall T, infer_raw Γ f T -> dom (in_red Γ T)) ->
    (forall T na A B, infer_raw Γ f T -> whred Σ Γ T (tProd na A B) ->
      dom (in_type Γ A)) ->
    (forall T na A B, infer_raw Γ f T -> whred Σ Γ T (tProd na A B) ->
      dom (in_type (Γ ,, vass na A) B)) ->
    (forall T na A B, infer_raw Γ f T -> whred Σ Γ T (tProd na A B) ->
      dom (in_normal Γ a A)) ->
    dom (in_neutral Γ (tApp f a))
| D_neutral_proj Γ p c mdecl idecl cdecl pdecl :
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    dom (in_neutral Γ c) ->
    (forall T, infer_raw Γ c T -> dom (in_red Γ T)) ->
    (forall T u args, infer_raw Γ c T ->
      whred Σ Γ T (mkApps (tInd p.(proj_ind) u) args) ->
      dom (in_type Γ (mkApps (tInd p.(proj_ind) u) args))) ->
    (forall T u args, infer_raw Γ c T ->
      whred Σ Γ T (mkApps (tInd p.(proj_ind) u) args) ->
      dom (in_type Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]))) ->
    dom (in_neutral Γ (tProj p c))
| D_neutral_case Γ ci p c brs mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
    dom (in_spine Γ (idecl.(ind_type)@[p.(puinst)]) p.(pparams)) ->
    dom (in_context Γ (case_predicate_context ci.(ci_ind) mdecl idecl p)) ->
    dom (in_type (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn)) ->
    dom (in_branches Γ ci mdecl idecl p 0 idecl.(ind_ctors) brs) ->
    dom (in_type_whnf Γ (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ p.(pindices)))) ->
    dom (in_neutral Γ c) ->
    (forall Tc, infer_raw Γ c Tc -> dom (in_type Γ Tc)) ->
    dom (in_neutral Γ (tCase ci p c brs))
| D_neutral_case_irrel Γ ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs) :
    dom (in_type (ic_context d) (ic_left d)) ->
    dom (in_type (ic_context d) (ic_right d)) ->
    dom (in_spine Γ (d.(ic_idecl).(ind_type)@[p.(puinst)]) p.(pparams)) ->
    dom (in_context Γ (case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p)) ->
    dom (in_type (Γ ,,, case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p)
      p.(preturn)) ->
    dom (in_branches Γ ci d.(ic_mdecl) d.(ic_idecl) p 0 [d.(ic_cdecl)] [d.(ic_branch)]) ->
    dom (in_normal Γ c (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ d.(ic_indices)))) ->
    dom (in_neutral Γ (tCase ci p c brs))
| D_neutral_case_empty Γ ci p c mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_ctors) = [] ->
    inductive_relevance Σ ci.(ci_ind) = Some Irrelevant ->
    dom (in_spine Γ (idecl.(ind_type)@[p.(puinst)]) p.(pparams)) ->
    dom (in_context Γ (case_predicate_context ci.(ci_ind) mdecl idecl p)) ->
    dom (in_type (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn)) ->
    dom (in_normal Γ c (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ p.(pindices)))) ->
    dom (in_neutral Γ (tCase ci p c []))
| D_neutral_fix Γ mfix idx decl args :
    nth_error mfix idx = Some decl ->
    dom (in_mfix Γ (fix_context mfix) mfix) ->
    dom (in_spine Γ decl.(dtype) args) ->
    dom (in_neutral Γ (mkApps (tFix mfix idx) args))

(** ** Spines, contexts, branches, fixpoint blocks *)
| D_spine_nil Γ T : dom (in_spine Γ T [])
| D_spine_cons Γ na A B a args :
    dom (in_normal Γ a A) -> dom (in_type (Γ ,, vass na A) B) ->
    dom (in_spine Γ (B {0 := a}) args) ->
    dom (in_spine Γ (tProd na A B) (a :: args))
| D_spine_let Γ na b B T args :
    dom (in_spine Γ (T {0 := b}) args) ->
    dom (in_spine Γ (tLetIn na b B T) args)
| D_spine_step Γ T a args :
    ∥ ∑ U, whred1 Σ Γ T U ∥ ->
    (forall U, whred1 Σ Γ T U -> dom (in_spine Γ U (a :: args))) ->
    (forall ci p c brs, head_case_irrel T ci p c brs ->
      forall mdecl idecl cdecl br, declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        idecl.(ind_ctors) = [cdecl] -> brs = [br] ->
        dom (in_type (Γ ,,, (case_branch_result ci mdecl idecl p br cdecl).1)
              (case_comparison_left ci mdecl idecl p br cdecl p.(pindices) c))) ->
    (forall ci p c brs, head_case_irrel T ci p c brs ->
      forall mdecl idecl cdecl br, declared_inductive Σ ci.(ci_ind) mdecl idecl ->
        idecl.(ind_ctors) = [cdecl] -> brs = [br] ->
        dom (in_type (Γ ,,, (case_branch_result ci mdecl idecl p br cdecl).1)
              (case_branch_result ci mdecl idecl p br cdecl).2)) ->
    dom (in_spine Γ T (a :: args))
| D_context_nil Γ : dom (in_context Γ [])
| D_context_assum Γ Δ na A :
    dom (in_context Γ Δ) -> dom (in_type (Γ ,,, Δ) A) ->
    dom (in_context Γ (vass na A :: Δ))
| D_context_def Γ Δ na b A :
    dom (in_context Γ Δ) -> dom (in_type (Γ ,,, Δ) A) ->
    dom (in_normal (Γ ,,, Δ) b A) ->
    dom (in_context Γ (vdef na b A :: Δ))
| D_branches_nil Γ ci mdecl idecl p k : dom (in_branches Γ ci mdecl idecl p k [] [])
| D_branches_cons Γ ci mdecl idecl p k cdecl ctors br brs :
    let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br
      (case_predicate_term ci mdecl idecl p) k cdecl in
    dom (in_context Γ cbty.1) -> dom (in_type (Γ ,,, cbty.1) cbty.2) ->
    dom (in_normal (Γ ,,, cbty.1) br.(bbody) cbty.2) ->
    dom (in_branches Γ ci mdecl idecl p (S k) ctors brs) ->
    dom (in_branches Γ ci mdecl idecl p k (cdecl :: ctors) (br :: brs))
| D_mfix_nil Γ Ξ : dom (in_mfix Γ Ξ [])
| D_mfix_cons Γ Ξ d ds :
    dom (in_type Γ d.(dtype)) ->
    dom (in_normal (Γ ,,, Ξ) d.(dbody) (lift0 #|Ξ| d.(dtype))) ->
    dom (in_mfix Γ Ξ ds) ->
    dom (in_mfix Γ Ξ (d :: ds)).

End Domain.

(* ========================================================================== *)
(** * Spine result types are determined                                       *)
(* ========================================================================== *)

Section SpineResult.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Definition spine_result_prop j : Type :=
  match j with
  | nj_spine Γ T args ns T' =>
      forall ns' T'', normal_derivation Σ (nj_spine Γ T args ns' T'') -> T' = T''
  | _ => unit
  end.

(** With the telescope reduced only while arguments remain, the result type
    of a spine depends on the telescope and the arguments alone. *)
Lemma normal_derivation_spine_result j (h : normal_derivation Σ j) : spine_result_prop j.
Proof using wfΣ.
  induction h; cbn [spine_result_prop]; try exact tt.
  - (* nil *) intros ns' T'' h'. depelim h'. reflexivity.
  - (* cons *) intros ns' T'' h'. depelim h'.
    + exact (IHh3 _ _ h'3).
    + exfalso. exact (deep_whred1_tProd h'1).
  - (* let *) intros ns' T'' h'. depelim h'.
    + exact (IHh _ _ h').
    + unfold whred1 in h'1. depelim h'1. exact (IHh _ _ h'2).
  - (* step *) intros ns' T'' h'. depelim h'.
    + exfalso. exact (deep_whred1_tProd h1).
    + unfold whred1 in h1. depelim h1. exact (IHh2 _ _ h').
    + pose proof (deep_whred1_det h1 h'1) as e. subst U0. exact (IHh2 _ _ h'2).
Qed.

Theorem deep_spine_result_unique {Γ T args ns ns' T' T''} :
  normal_derivation Σ (nj_spine Γ T args ns T') ->
  normal_derivation Σ (nj_spine Γ T args ns' T'') -> T' = T''.
Proof using wfΣ. intros h. exact (normal_derivation_spine_result _ h ns' T''). Qed.

End SpineResult.

(* ========================================================================== *)
(** * The domain of every derivation                                          *)
(* ========================================================================== *)

Section OfDerivation.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The tests of the irrelevant matches in head position of [t] are in the
    domain of type normalization. *)
Definition tests Γ t : Prop :=
  (forall ci p c brs, head_case_irrel Σ t ci p c brs ->
    forall mdecl idecl cdecl br, declared_inductive Σ ci.(ci_ind) mdecl idecl ->
      idecl.(ind_ctors) = [cdecl] -> brs = [br] ->
      dom Σ (in_type (Γ ,,, (case_branch_result ci mdecl idecl p br cdecl).1)
              (case_comparison_left ci mdecl idecl p br cdecl p.(pindices) c)))
  /\ (forall ci p c brs, head_case_irrel Σ t ci p c brs ->
    forall mdecl idecl cdecl br, declared_inductive Σ ci.(ci_ind) mdecl idecl ->
      idecl.(ind_ctors) = [cdecl] -> brs = [br] ->
      dom Σ (in_type (Γ ,,, (case_branch_result ci mdecl idecl p br cdecl).1)
              (case_branch_result ci mdecl idecl p br cdecl).2)).

(** The two types the test of an irrelevant match compares, for the data
    of a derivation, are the ones its syntax determines. *)
Lemma tests_of_case_data {Γ ci p c brs} (d : irrelevant_case_data Σ Γ ci p c brs)
    {mdecl idecl cdecl br} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_ctors) = [cdecl] -> brs = [br] ->
  (Γ ,,, (case_branch_result ci mdecl idecl p br cdecl).1 = ic_context d)
  /\ (case_comparison_left ci mdecl idecl p br cdecl p.(pindices) c = ic_left d)
  /\ ((case_branch_result ci mdecl idecl p br cdecl).2 = ic_right d).
Proof using wfΣ.
  intros hd hc hb.
  destruct (declared_inductive_uniq (ic_declared d) hd) as [<- <-].
  pose proof (ic_one_constructor d) as hc0. rw hc0 in hc. noconf hc.
  pose proof (ic_one_branch d) as hb0. rw hb0 in hb. noconf hb.
  unfold ic_context, ic_left, ic_right. rw (ic_pindices d). auto.
Qed.

(** What a derivation of each judgment contributes to the domain. A
    reduction to a normal form puts its source in the machine's domain once
    the normal form's tests are known; a neutral derivation infers either the
    raw type or its weak-head normal form, and in the second case has reduced
    the raw type. *)
Definition dom_prop (j : normalization_judgment) : Prop :=
  match j with
  | nj_step Γ t u => tests Γ t
  | nj_red Γ t u => ∥ whnf Σ Γ u ∥ -> tests Γ u -> dom Σ (in_red Γ t)
  | nj_red_type Γ A A' s => dom Σ (in_red Γ A)
  | nj_red_term Γ t t' A s => dom Σ (in_red Γ t)
  | nj_whne Γ t | nj_whnf Γ t => tests Γ t
  | nj_type Γ A nA s => dom Σ (in_type Γ A)
  | nj_type_whnf Γ A nA s => dom Σ (in_type_whnf Γ A)
  | nj_normal Γ t n A nA s => dom Σ (in_normal Γ t A)
  | nj_normal_whnf Γ t n A nA s => dom Σ (in_normal_whnf Γ t A)
  | nj_neutral Γ t n A s =>
      dom Σ (in_neutral Γ t)
      /\ (forall T, infer_raw Σ Γ t T ->
            A = T \/ (∥ whred Σ Γ T A × whnf Σ Γ A ∥ /\ dom Σ (in_red Γ T)))
  | nj_spine Γ T args ns T' => dom Σ (in_spine Γ T args)
  | nj_context Γ Δ n => dom Σ (in_context Γ Δ)
  | nj_branches Γ ci mdecl idecl p k ctors brs n =>
      dom Σ (in_branches Γ ci mdecl idecl p k ctors brs)
  | nj_mfix Γ Ξ defs n => dom Σ (in_mfix Γ Ξ defs)
  end.

(** No irrelevant match is in head position of a term whose head former is
    canonical, a variable, a constant or a binder. *)
Lemma head_case_irrel_mkApps {f args ci p c brs} :
  head_case_irrel Σ (mkApps f args) ci p c brs -> ~~ isApp f ->
  match f with
  | tFix _ _ | tCase _ _ _ _ | tProj _ _ => True
  | _ => False
  end.
Proof using Type.
  intros h hf. remember (mkApps f args) as t eqn:et. revert f args et hf.
  induction h; intros f0 args0 et hf.
  - destruct (mkApps_nisApp (eq_sym et) eq_refl) as [-> _]. exact I.
  - destruct args0 as [|x args0].
    + cbn in et. subst f0. cbn in hf. discriminate hf.
    + destruct (tApp_mkApps_inj _ _ _ _ et ltac:(discriminate)) as [ef _].
      exact (IHh _ _ ef hf).
  - destruct args0 as [|x args0].
    + cbn in et. subst f0. cbn in hf. discriminate hf.
    + destruct (tApp_mkApps_inj _ _ _ _ et ltac:(discriminate)) as [ef _].
      destruct (mkApps_notApp_inj (tFix mfix idx) f0 args (removelast (x :: args0))
                  eq_refl (negbTE hf) ef) as [<- _].
      exact I.
  - destruct (mkApps_notApp_inj (tFix mfix idx) f0 args args0 eq_refl (negbTE hf) et)
      as [<- _].
    exact I.
  - destruct (mkApps_nisApp (eq_sym et) eq_refl) as [-> _]. exact I.
  - destruct (mkApps_nisApp (eq_sym et) eq_refl) as [-> _]. exact I.
Qed.

(** A fixpoint spine with at most its recursive argument's index of
    arguments has no irrelevant match in head position. *)
Lemma head_case_irrel_fix_short {mfix idx args narg fn ci p c brs} :
  unfold_fix mfix idx = Some (narg, fn) -> #|args| <= narg ->
  head_case_irrel Σ (mkApps (tFix mfix idx) args) ci p c brs -> False.
Proof using Type.
  intros hu hlen h. remember (mkApps (tFix mfix idx) args) as t eqn:et.
  revert args et hlen. induction h; intros args0 et hlen.
  - destruct (mkApps_nisApp (eq_sym et) eq_refl) as [ef _]. discriminate ef.
  - destruct args0 as [|x args0].
    + cbn in et. discriminate et.
    + destruct (tApp_mkApps_inj _ _ _ _ et ltac:(discriminate)) as [ef _].
      apply (IHh _ ef). pose proof (removelast_length (x :: args0)).
      cbn in hlen. rw H. cbn. lia.
  - destruct args0 as [|x args0].
    + cbn in et. discriminate et.
    + destruct (tApp_mkApps_inj _ _ _ _ et ltac:(discriminate)) as [ef _].
      destruct (mkApps_notApp_inj (tFix mfix0 idx0) (tFix mfix idx) _ _ eq_refl eq_refl ef)
        as [e1 e2].
      noconf e1. rw H in hu. noconf hu.
      pose proof (removelast_length (x :: args0)). cbn in hlen. cbn in H2.
      rw e2 in H0. cbn in H0. lia.
  - destruct (mkApps_notApp_inj (tFix mfix0 idx0) (tFix mfix idx) _ _ eq_refl eq_refl et)
      as [e1 e2].
    noconf e1. subst args0. rw H in hu. noconf hu.
    apply nth_error_Some_length in H0. lia.
  - destruct (mkApps_nisApp (eq_sym et) eq_refl) as [ef _]. discriminate ef.
  - destruct (mkApps_nisApp (eq_sym et) eq_refl) as [ef _]. discriminate ef.
Qed.

(** Inside a fixpoint spine, an irrelevant match in head position sits in
    the recursive argument, and only when the fixpoint is not irrelevant. *)
Lemma head_case_irrel_fix_inv {mfix idx args narg fn ci p c brs} :
  unfold_fix mfix idx = Some (narg, fn) ->
  head_case_irrel Σ (mkApps (tFix mfix idx) args) ci p c brs ->
  fix_relevance Σ mfix idx <> Some Irrelevant
  /\ exists a, nth_error args narg = Some a /\ head_case_irrel Σ a ci p c brs.
Proof using Type.
  intros hu h. remember (mkApps (tFix mfix idx) args) as t eqn:et. revert args et.
  induction h; intros args0 et.
  - destruct (mkApps_nisApp (eq_sym et) eq_refl) as [ef _]. discriminate ef.
  - destruct args0 as [|x args0]; [cbn in et; discriminate et|].
    destruct (tApp_mkApps_inj _ _ _ _ et ltac:(discriminate)) as [ef ea].
    destruct (IHh _ ef) as [hrel [a0 [hn ha0]]]. split; [exact hrel|].
    exists a0. split; [|exact ha0].
    rw (app_removelast_last a (l := x :: args0) ltac:(discriminate)).
    rw nth_error_app1; [exact (nth_error_Some_length hn)|exact hn].
  - destruct args0 as [|x args0]; [cbn in et; discriminate et|].
    destruct (tApp_mkApps_inj _ _ _ _ et ltac:(discriminate)) as [ef ea].
    destruct (mkApps_notApp_inj (tFix mfix0 idx0) (tFix mfix idx) args (removelast (x :: args0))
                eq_refl eq_refl ef) as [e1 e2].
    noconf e1. assert (en : narg = #|args|) by congruence. subst narg.
    split; [rw H1; discriminate|].
    exists a. split; [|exact h].
    rw (app_removelast_last a (l := x :: args0) ltac:(discriminate)).
    rw nth_error_app2; [rw e2; lia|]. rw e2 Nat.sub_diag. cbn.
    change (Some (last (x :: args0) a) = Some a). now rw -ea.
  - destruct (mkApps_notApp_inj (tFix mfix0 idx0) (tFix mfix idx) args args0 eq_refl eq_refl et)
      as [e1 e2].
    noconf e1. subst args0. assert (en : narg = narg0) by congruence. subst narg0.
    split; [exact H1|]. exists a. split; [exact H0|exact h].
  - destruct (mkApps_nisApp (eq_sym et) eq_refl) as [ef _]. discriminate ef.
  - destruct (mkApps_nisApp (eq_sym et) eq_refl) as [ef _]. discriminate ef.
Qed.

Lemma head_case_irrel_fix_undef {mfix idx args ci p c brs} :
  unfold_fix mfix idx = None ->
  head_case_irrel Σ (mkApps (tFix mfix idx) args) ci p c brs -> False.
Proof using Type.
  intros hu h. remember (mkApps (tFix mfix idx) args) as t eqn:et. revert args et.
  induction h; intros args0 et.
  - destruct (mkApps_nisApp (eq_sym et) eq_refl) as [ef _]. discriminate ef.
  - destruct args0 as [|x args0]; [cbn in et; discriminate et|].
    destruct (tApp_mkApps_inj _ _ _ _ et ltac:(discriminate)) as [ef _]. exact (IHh _ ef).
  - destruct args0 as [|x args0]; [cbn in et; discriminate et|].
    destruct (tApp_mkApps_inj _ _ _ _ et ltac:(discriminate)) as [ef _].
    destruct (mkApps_notApp_inj (tFix mfix0 idx0) (tFix mfix idx) args (removelast (x :: args0))
                eq_refl eq_refl ef) as [e1 _].
    noconf e1. congruence.
  - destruct (mkApps_notApp_inj (tFix mfix0 idx0) (tFix mfix idx) args args0 eq_refl eq_refl et)
      as [e1 _].
    noconf e1. congruence.
  - destruct (mkApps_nisApp (eq_sym et) eq_refl) as [ef _]. discriminate ef.
  - destruct (mkApps_nisApp (eq_sym et) eq_refl) as [ef _]. discriminate ef.
Qed.

(** Discharge a test through the induction hypothesis of the term that
    steps. The branch equation is [eq_refl] after [subst]. *)
Local Ltac use_tests IH H :=
  first [ refine ((proj1 IH) _ _ _ _ H _ _ _ _ _ _ _)
        | refine ((proj2 IH) _ _ _ _ H _ _ _ _ _ _ _) ];
  first [ eassumption | reflexivity ].

Theorem normal_derivation_dom j (h : normal_derivation Σ j) : dom_prop j.
Proof using wfΣ.
  induction h; cbn [dom_prop].
  (* Steps: the tests of the term that steps. *)
  - split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; exfalso;
      exact (head_case_irrel_mkApps (f := tLambda na A b) (args := [a]) hh eq_refl).
  - split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; exfalso;
      exact (head_case_irrel_mkApps (f := tLetIn na b B t) (args := []) hh eq_refl).
  - split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; exfalso;
      exact (head_case_irrel_mkApps (f := tRel i) (args := []) hh eq_refl).
  - split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; exfalso;
      exact (head_case_irrel_mkApps (f := tConst c u) (args := []) hh eq_refl).
  - (* dn_iota *)
    split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; inversion hh; subst; try congruence.
    all: try (match goal with H : mkApps (tFix _ _) _ = _ |- _ =>
      destruct (mkApps_nisApp H eq_refl) as [ef _]; discriminate ef end).
    all: match goal with h : head_case_irrel _ (mkApps _ _) _ _ _ _ |- _ =>
      exfalso; exact (head_case_irrel_mkApps h eq_refl) end.
  - (* dn_iota_irrel *)
    split; intros ? ? ? ? hh mdecl' idecl' cdecl' br' hd' hc' hb'; inversion hh; subst;
      try (match goal with H : mkApps (tFix _ _) _ = _ |- _ =>
        destruct (mkApps_nisApp H eq_refl) as [ef _]; discriminate ef end);
      try (match goal with e : inductive_relevance _ _ = Some Relevant |- _ =>
        pose proof (ic_relevance d); congruence end).
    all: destruct (tests_of_case_data d hd' hc' ltac:(first [exact hb' | reflexivity])) as [e1 [e2 e3]].
    all: first [ rw e1 e2; exact IHh1 | rw e1 e3; exact IHh2 ].
  - (* dn_cofix_case *)
    split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; inversion hh; subst; try congruence;
      try (match goal with H : mkApps (tFix _ _) _ = _ |- _ =>
        destruct (mkApps_nisApp H eq_refl) as [ef _]; discriminate ef end);
      try (match goal with h : head_case_irrel _ (mkApps _ _) _ _ _ _ |- _ =>
        exfalso; exact (head_case_irrel_mkApps h eq_refl) end).
  - (* dn_cofix_proj *)
    split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; inversion hh; subst; try congruence;
      try (match goal with H : mkApps (tFix _ _) _ = _ |- _ =>
        destruct (mkApps_nisApp H eq_refl) as [ef _]; discriminate ef end);
      try (match goal with h : head_case_irrel _ (mkApps _ _) _ _ _ _ |- _ =>
        exfalso; exact (head_case_irrel_mkApps h eq_refl) end).
  - (* dn_proj *)
    split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; inversion hh; subst; try congruence;
      try (match goal with H : mkApps (tFix _ _) _ = _ |- _ =>
        destruct (mkApps_nisApp H eq_refl) as [ef _]; discriminate ef end);
      try (match goal with h : head_case_irrel _ (mkApps _ _) _ _ _ _ |- _ =>
        exfalso; exact (head_case_irrel_mkApps h eq_refl) end).
  - (* dn_fix: the recursive argument is a constructor application *)
    split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; inversion hh; subst.
    all: try (match goal with H : head_case_irrel _ (mkApps (tFix _ _) _) _ _ _ _ |- _ =>
      exfalso; eapply head_case_irrel_fix_short; [exact e| |exact H]; lia end).
    all: try (match goal with H : head_case_irrel _ ?a0 _ _ _ _, e2 : isConstruct_app ?a0 = true |- _ =>
      exfalso; unfold isConstruct_app in e2; destruct (decompose_app a0) as [hd l] eqn:ed;
      destruct hd; try discriminate e2; pose proof (decompose_app_inv ed) as ea0;
      rw ea0 in H; exact (head_case_irrel_mkApps H eq_refl) end).
    all: destruct args0 as [|x args0]; [cbn in H; discriminate H|];
      destruct (tApp_mkApps_inj _ _ _ _ (eq_sym H) ltac:(discriminate)) as [ef ea];
      destruct (mkApps_notApp_inj (tFix mfix idx) (tFix mfix0 idx0) args (removelast (x :: args0))
                  eq_refl eq_refl ef) as [e3 e4]; noconf e3;
      assert (en : narg0 = #|args|) by congruence; subst narg0;
      rw (app_removelast_last a (l := x :: args0) ltac:(discriminate)) in H1;
      rw nth_error_app2 in H1; [rw e4; lia|];
      rw e4 Nat.sub_diag in H1; cbn -[last] in H1; noconf H1; rw -ea in H3;
      exfalso; unfold isConstruct_app in e2; destruct (decompose_app a) as [hd l] eqn:ed;
      destruct hd; try discriminate e2; pose proof (decompose_app_inv ed) as ea0;
      rw ea0 in H3; exact (head_case_irrel_mkApps H3 eq_refl).
  - (* dn_fix_arg: the recursive argument steps *)
    split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; inversion hh; subst;
      try (match goal with H : head_case_irrel _ (mkApps (tFix _ _) _) _ _ _ _ |- _ =>
        exfalso; eapply head_case_irrel_fix_short; [exact e| |exact H]; lia end);
      try (match goal with H : head_case_irrel _ a _ _ _ _ |- _ =>
        use_tests IHh H end).
    all: destruct args0 as [|x args0]; [cbn in H; discriminate H|];
      destruct (tApp_mkApps_inj _ _ _ _ (eq_sym H) ltac:(discriminate)) as [ef ea];
      destruct (mkApps_notApp_inj (tFix mfix idx) (tFix mfix0 idx0) args (removelast (x :: args0))
                  eq_refl eq_refl ef) as [e3 e4]; noconf e3;
      assert (en : narg0 = #|args|) by congruence; subst narg0;
      rw (app_removelast_last a (l := x :: args0) ltac:(discriminate)) in H1;
      rw nth_error_app2 in H1; [rw e4; lia|];
      rw e4 Nat.sub_diag in H1; cbn -[last] in H1; noconf H1; rw -ea in H3;
      use_tests IHh H3.
  - (* dn_app: the function steps *)
    split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; inversion hh; subst;
      try (match goal with H : head_case_irrel _ f _ _ _ _ |- _ =>
        use_tests IHh H end).
    1,3: exfalso; exact (deep_whred1_tFix_short H1 (Nat.le_refl _) h).
    all: destruct args as [|x args]; [cbn in H; discriminate H|];
      destruct (tApp_mkApps_inj _ _ _ _ (eq_sym H) ltac:(discriminate)) as [ef ea]; subst f;
      pose proof (nth_error_Some_length H1) as hlen;
      rw (app_removelast_last a (l := x :: args) ltac:(discriminate)) in H1;
      destruct (Nat.lt_ge_cases narg #|removelast (x :: args)|) as [hlt|hge].
    1,3: rw nth_error_app1 in H1; [exact hlt|];
      pose proof (hci_fix_stuck _ _ _ _ _ _ _ _ _ _ _ H0 H1 H2 H3) as hf;
      use_tests IHh hf.
    all: exfalso; eapply deep_whred1_tFix_short; [exact H0| |exact h];
      pose proof (removelast_length (x :: args)); cbn in hlen; lia.
  - (* dn_case *)
    split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; inversion hh; subst; try congruence;
      try (match goal with H : mkApps (tFix _ _) _ = _ |- _ =>
        destruct (mkApps_nisApp H eq_refl) as [ef _]; discriminate ef end);
      match goal with H : head_case_irrel _ c _ _ _ _ |- _ =>
        use_tests IHh H end.
  - (* dn_proj_c *)
    split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; inversion hh; subst;
      try (match goal with H : mkApps (tFix _ _) _ = _ |- _ =>
        destruct (mkApps_nisApp H eq_refl) as [ef _]; discriminate ef end);
      match goal with H : head_case_irrel _ c _ _ _ _ |- _ =>
        use_tests IHh H end.
  (* Reduction to a normal form. *)
  - intros hw ht. exact (D_red_whnf Σ Γ t hw (proj1 ht) (proj2 ht)).
  - intros hw ht. apply (D_red_step Σ Γ t (sq (u; h1))).
    + intros u' hs. rw (deep_whred1_det hs h1). exact (IHh2 hw ht).
    + exact (proj1 IHh1).
    + exact (proj2 IHh1).
  (* Neutrals and normal forms: their tests. *)
  - split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; exfalso;
      exact (head_case_irrel_mkApps (f := tRel i) (args := []) hh eq_refl).
  - split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; exfalso;
      exact (head_case_irrel_mkApps (f := tConst c u) (args := []) hh eq_refl).
  - (* dn_whne_app *)
    split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; inversion hh; subst;
      try (match goal with H : head_case_irrel _ f _ _ _ _ |- _ =>
        use_tests IHh H end);
      try (unfold isFixApp in e; rw head_mkApps in e; discriminate e).
    all: destruct args as [|x args]; [cbn in H; discriminate H|];
      destruct (tApp_mkApps_inj _ _ _ _ (eq_sym H) ltac:(discriminate)) as [ef ea]; subst f;
      unfold isFixApp in e; rw head_mkApps in e; discriminate e.
  - split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; exfalso; exact (head_case_irrel_fix_undef e hh).
  - split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; exfalso;
      exact (head_case_irrel_fix_short e (proj1 (nth_error_None _ _) e0) hh).
  - split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; destruct (head_case_irrel_fix_inv e hh) as [_ [a' [hn ha']]];
      rw e0 in hn; noconf hn;
      use_tests IHh ha'.
  - split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; destruct (head_case_irrel_fix_inv e hh) as [hrel _]; congruence.
  - split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; inversion hh; subst; try congruence;
      try (match goal with H : mkApps (tFix _ _) _ = _ |- _ =>
        destruct (mkApps_nisApp H eq_refl) as [ef _]; discriminate ef end);
      match goal with H : head_case_irrel _ c _ _ _ _ |- _ =>
        use_tests IHh H end.
  - split; intros ? ? ? ? hh mdecl' idecl' cdecl' br' hd' hc' hb'; inversion hh; subst;
      try (match goal with H : mkApps (tFix _ _) _ = _ |- _ =>
        destruct (mkApps_nisApp H eq_refl) as [ef _]; discriminate ef end);
      try (match goal with e : inductive_relevance _ _ = Some Relevant |- _ =>
        pose proof (ic_relevance d); congruence end).
    all: destruct (tests_of_case_data d hd' hc' ltac:(first [exact hb' | reflexivity])) as [e1 [e2 e3]].
    all: first [ rw e1 e2; exact IHh1 | rw e1 e3; exact IHh2 ].
  - split; intros ? ? ? ? hh mdecl' idecl' cdecl' br' hd' hc' hb'; inversion hh; subst;
      try congruence;
      try (match goal with H : mkApps (tFix _ _) _ = _ |- _ =>
        destruct (mkApps_nisApp H eq_refl) as [ef _]; discriminate ef end);
      discriminate hb'.
  - split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; inversion hh; subst;
      try (match goal with H : mkApps (tFix _ _) _ = _ |- _ =>
        destruct (mkApps_nisApp H eq_refl) as [ef _]; discriminate ef end);
      match goal with H : head_case_irrel _ c _ _ _ _ |- _ =>
        use_tests IHh H end.
  - exact IHh.
  - split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; exfalso;
      exact (head_case_irrel_mkApps (f := tSort s) (args := []) hh eq_refl).
  - split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; exfalso;
      exact (head_case_irrel_mkApps (f := tProd na A B) (args := []) hh eq_refl).
  - split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; exfalso;
      exact (head_case_irrel_mkApps (f := tLambda na A t) (args := []) hh eq_refl).
  - split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; exfalso; exact (head_case_irrel_mkApps hh eq_refl).
  - split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; exfalso; exact (head_case_irrel_mkApps hh eq_refl).
  - split; intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; exfalso; exact (head_case_irrel_mkApps hh eq_refl).
  (* Typed reductions. *)
  - exact (IHh1 (sq h2) IHh2).
  - exact (IHh1 (sq h2) IHh2).
  (* Types. *)
  - apply (D_type Σ Γ A IHh1). intros A'' hr hw. depelim h1.
    rw (deep_whnf_unique_det hr hw h1_1 h1_2). exact IHh2.
  - apply D_type_whnf_sort.
  - exact (D_type_whnf_prod Σ Γ na A B IHh1 IHh2).
  - exact (D_type_whnf_ind Σ Γ i u args mdecl idecl d IHh).
  - apply (D_type_whnf_neutral Σ Γ A (sq h1) (proj1 IHh2)).
    intros T hT. destruct ((proj2 IHh2) T hT) as [e'|[_ hd]].
    + subst T. apply (D_red_whnf Σ Γ (tSort s') (sq (dn_whnf_sort Σ Γ s')));
        intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; exfalso;
        exact (head_case_irrel_mkApps (f := tSort s') (args := []) hh eq_refl).
    + exact hd.
  (* Terms. *)
  - exact (D_normal_irrel Σ Γ t A (sq (deep_type_typing _ _ _ _ _ h)) IHh).
  - depelim h1. depelim h2.
    apply (D_normal_red Σ Γ t A s (sq t0) e IHh1 IHh2).
    intros A'' t'' hrA hwA hrt hwt.
    rw (deep_whnf_unique_det hrA hwA h1_1 h1_2) (deep_whnf_unique_det hrt hwt h2_1 h2_2).
    exact IHh3.
  - exact (D_nw_sort Σ Γ s S IHh).
  - exact (D_nw_prod Σ Γ na A B S IHh1 IHh2 IHh3).
  - exact (D_nw_fun Σ Γ na f A B IHh1 IHh2 IHh3).
  - exact (D_nw_ind Σ Γ i u args mdecl idecl S d IHh1 IHh2).
  - apply (D_nw_construct Σ Γ i k u args mdecl idecl cdecl v params d IHh1 IHh2).
    intros ns' T' [hsp]. rw -(deep_spine_result_unique h2 hsp). exact IHh3.
  - exact (D_nw_record Σ Γ t p mdecl idecl cdecl pdecl u args d IHh1 IHh2).
  - apply (D_nw_cofix Σ Γ mfix idx decl args i u params e IHh1 IHh2 IHh3).
    intros ns' T' [hsp]. rw -(deep_spine_result_unique h3 hsp). exact IHh4.
  - (* dn_normal_neutral *)
    apply (D_nw_neutral Σ Γ t A IHh1 (proj1 IHh2)).
    intros T hT. destruct ((proj2 IHh2) T hT) as [e'|[hsq hd]]; [subst T; exact IHh3|].
    destruct hsq as [[hr hw]].
    apply (D_type Σ Γ T hd). intros A'' hr' hw'.
    rw (deep_whnf_unique_det hr' hw' hr hw).
    inversion IHh3; subst.
    match goal with hc : forall x, whred _ _ _ x -> _ |- _ =>
      exact (hc _ (dn_red_refl _ _ _) hw) end.
  (* Spines. *)
  - apply D_spine_nil.
  - exact (D_spine_cons Σ Γ na A B a args IHh1 IHh2 IHh3).
  - exact (D_spine_let Σ Γ na b B T (a :: args) IHh).
  - apply (D_spine_step Σ Γ T a args (sq (U; h1))).
    + intros U' hs. rw (deep_whred1_det hs h1). exact IHh2.
    + exact (proj1 IHh1).
    + exact (proj2 IHh1).
  (* Neutrals: the domain, and the raw inferred type. *)
  - split; [apply D_neutral_rel|]. intros T hT. inversion hT; subst.
    all: try (match goal with H : mkApps (tFix _ _) _ = _ |- _ =>
      destruct (mkApps_nisApp H eq_refl) as [ef _]; discriminate ef end).
    left. congruence.
  - split; [apply D_neutral_const|]. intros T hT. inversion hT; subst.
    all: try (match goal with H : mkApps (tFix _ _) _ = _ |- _ =>
      destruct (mkApps_nisApp H eq_refl) as [ef _]; discriminate ef end).
    left. unshelve epose proof (d1 := declared_constant_to_gen d); eauto.
    unshelve epose proof (d2 := declared_constant_to_gen H3); eauto.
    now rw (PCUICGlobalEnv.declared_constant_inj _ _ d1 d2).
  - (* dn_neutral_app *)
    split.
    + apply (D_neutral_app Σ Γ f a (proj1 IHh2)).
      * intros T hT. destruct ((proj2 IHh2) T hT) as [e'|[hsq hd]]; [subst T|exact hd].
        apply (D_red_whnf Σ Γ (tProd na A B) (sq (dn_whnf_prod Σ Γ na A B)));
          intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; exfalso;
          exact (head_case_irrel_mkApps (f := tProd na A B) (args := []) hh eq_refl).
      * intros T na0 A0 B0 hT hr. destruct ((proj2 IHh2) T hT) as [e'|[hsq hd]].
        { subst T. pose proof (whred_tProd hr) as e''. noconf e''. exact IHh3. }
        { destruct hsq as [[hr0 hw0]].
          pose proof (deep_whnf_unique_det hr (dn_whnf_prod _ _ _ _ _) hr0 hw0) as e''.
          noconf e''. exact IHh3. }
      * intros T na0 A0 B0 hT hr. destruct ((proj2 IHh2) T hT) as [e'|[hsq hd]].
        { subst T. pose proof (whred_tProd hr) as e''. noconf e''. exact IHh4. }
        { destruct hsq as [[hr0 hw0]].
          pose proof (deep_whnf_unique_det hr (dn_whnf_prod _ _ _ _ _) hr0 hw0) as e''.
          noconf e''. exact IHh4. }
      * intros T na0 A0 B0 hT hr. destruct ((proj2 IHh2) T hT) as [e'|[hsq hd]].
        { subst T. pose proof (whred_tProd hr) as e''. noconf e''. exact IHh5. }
        { destruct hsq as [[hr0 hw0]].
          pose proof (deep_whnf_unique_det hr (dn_whnf_prod _ _ _ _ _) hr0 hw0) as e''.
          noconf e''. exact IHh5. }
    + intros T hT. inversion hT; subst.
      * match goal with hsq : ∥ whred _ _ ?T0 (tProd _ _ _) ∥, hT0 : infer_raw _ _ f ?T0 |- _ =>
          destruct hsq as [hr]; destruct ((proj2 IHh2) T0 hT0) as [e'|[hsq' hd]];
          [ subst T0; pose proof (whred_tProd hr) as e''; noconf e''; now left
          | destruct hsq' as [[hr0 hw0]];
            pose proof (deep_whnf_unique_det hr (dn_whnf_prod _ _ _ _ _) hr0 hw0) as e'';
            noconf e''; now left ] end.
      * match goal with H : mkApps (tFix _ _) ?args = tApp _ _ |- _ =>
          destruct args as [|x args]; [cbn in H; discriminate H|];
          destruct (tApp_mkApps_inj _ _ _ _ (eq_sym H) ltac:(discriminate)) as [ef _]; subst f;
          unfold isFixApp in e; rw head_mkApps in e; discriminate e end.
  - (* dn_neutral_proj *)
    split.
    + apply (D_neutral_proj Σ Γ p c mdecl idecl cdecl pdecl d (proj1 IHh4)).
      * intros T hT. destruct ((proj2 IHh4) T hT) as [e'|[hsq hd]]; [subst T|exact hd].
        apply (D_red_whnf Σ Γ _ (sq (dn_whnf_ind Σ Γ _ _ _)));
          intros ? ? ? ? hh m0 i0 c0 b0 hd0 hc0 hb0; exfalso; exact (head_case_irrel_mkApps hh eq_refl).
      * intros T u0 args0 hT hr. destruct ((proj2 IHh4) T hT) as [e'|[hsq hd]].
        { subst T.
          pose proof (deep_whnf_unique_det (dn_red_refl _ _ _) (dn_whnf_ind _ _ _ _ _) hr
                        (dn_whnf_ind _ _ _ _ _)) as e''.
          destruct (mkApps_notApp_inj (tInd (proj_ind p) u) (tInd (proj_ind p) u0) args args0
                      eq_refl eq_refl e'') as [e1 e2].
          noconf e1. subst args0. exact IHh2. }
        { destruct hsq as [[hr0 hw0]].
          pose proof (deep_whnf_unique_det hr (dn_whnf_ind _ _ _ _ _) hr0 hw0) as e''.
          destruct (mkApps_notApp_inj (tInd (proj_ind p) u0) (tInd (proj_ind p) u) args0 args
                      eq_refl eq_refl e'') as [e1 e2].
          noconf e1. subst args0. exact IHh2. }
      * intros T u0 args0 hT hr. destruct ((proj2 IHh4) T hT) as [e'|[hsq hd]].
        { subst T.
          pose proof (deep_whnf_unique_det (dn_red_refl _ _ _) (dn_whnf_ind _ _ _ _ _) hr
                        (dn_whnf_ind _ _ _ _ _)) as e''.
          destruct (mkApps_notApp_inj (tInd (proj_ind p) u) (tInd (proj_ind p) u0) args args0
                      eq_refl eq_refl e'') as [e1 e2].
          noconf e1. subst args0. exact IHh3. }
        { destruct hsq as [[hr0 hw0]].
          pose proof (deep_whnf_unique_det hr (dn_whnf_ind _ _ _ _ _) hr0 hw0) as e''.
          destruct (mkApps_notApp_inj (tInd (proj_ind p) u0) (tInd (proj_ind p) u) args0 args
                      eq_refl eq_refl e'') as [e1 e2].
          noconf e1. subst args0. exact IHh3. }
    + intros T hT. inversion hT; subst.
      * destruct H5 as [hr].
        assert (eq : mkApps (tInd (proj_ind p) u) args = mkApps (tInd (proj_ind p) u0) args0).
        { destruct ((proj2 IHh4) T0 H3) as [e'|[hsq hd]].
          - subst T0.
            exact (deep_whnf_unique_det (dn_red_refl _ _ _) (dn_whnf_ind _ _ _ _ _) hr
                     (dn_whnf_ind _ _ _ _ _)).
          - destruct hsq as [[hr0 hw0]].
            exact (deep_whnf_unique_det hr0 hw0 hr (dn_whnf_ind _ _ _ _ _)). }
        destruct (mkApps_notApp_inj (tInd (proj_ind p) u) (tInd (proj_ind p) u0) args args0
                    eq_refl eq_refl eq) as [e1 e2].
        noconf e1. subst args0.
        destruct (declared_projection_uniq d H1) as [_ [_ [_ ep]]]. subst pdecl0. now left.
      * match goal with H : mkApps (tFix _ _) _ = _ |- _ =>
          destruct (mkApps_nisApp H eq_refl) as [ef _]; discriminate ef end.
  - (* dn_neutral_case *)
    split.
    + apply (D_neutral_case Σ Γ ci p c brs mdecl idecl d e IHh2 IHh3 IHh4 IHh5 IHh6 (proj1 IHh7)).
      intros Tc' hT. destruct ((proj2 IHh7) Tc' hT) as [e'|[hsq hd]]; [subst Tc'; exact IHh8|].
      destruct hsq as [[hr hw]]. apply (D_type Σ Γ Tc' hd). intros A'' hr' hw'.
      rw (deep_whnf_unique_det hr' hw' hr hw). inversion IHh8; subst.
      match goal with hc : forall x, whred _ _ _ x -> _ |- _ =>
        exact (hc _ (dn_red_refl _ _ _) hw) end.
    + intros T1 hT. inversion hT; subst.
      all: try (match goal with H : mkApps (tFix _ _) _ = _ |- _ =>
        destruct (mkApps_nisApp H eq_refl) as [ef _]; discriminate ef end).
      match goal with d0 : declared_inductive _ _ ?m ?i |- _ =>
        tryif constr_eq m mdecl then fail
        else (destruct (declared_inductive_uniq d d0) as [<- <-]; now left) end.
  - (* dn_neutral_case_irrel *)
    split.
    + exact (D_neutral_case_irrel Σ Γ ci p c brs d IHh1 IHh2 IHh3 IHh4 IHh5 IHh6 IHh7).
    + intros T1 hT. inversion hT; subst.
      all: try (match goal with H : mkApps (tFix _ _) _ = _ |- _ =>
        destruct (mkApps_nisApp H eq_refl) as [ef _]; discriminate ef end).
      match goal with d0 : declared_inductive _ _ _ _ |- _ =>
        destruct (declared_inductive_uniq (ic_declared d) d0) as [<- <-];
        left; now rw (ic_pindices d) end.
  - (* dn_neutral_case_empty *)
    split.
    + exact (D_neutral_case_empty Σ Γ ci p c mdecl idecl d e e0 IHh1 IHh2 IHh3 IHh4).
    + intros T1 hT. inversion hT; subst.
      all: try (match goal with H : mkApps (tFix _ _) _ = _ |- _ =>
        destruct (mkApps_nisApp H eq_refl) as [ef _]; discriminate ef end).
      match goal with d0 : declared_inductive _ _ ?m ?i |- _ =>
        tryif constr_eq m mdecl then fail
        else (destruct (declared_inductive_uniq d d0) as [<- <-]; now left) end.
  - (* dn_neutral_fix *)
    split.
    + exact (D_neutral_fix Σ Γ mfix idx decl args e IHh2 IHh3).
    + intros T hT. inversion hT; subst.
      all: try (match goal with H : _ = mkApps (tFix _ _) _ |- _ =>
        destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ef _]; discriminate ef end).
      * match goal with H : tApp ?f ?a = mkApps (tFix _ _) ?args0, hf : isFixApp ?f = false |- _ =>
          destruct args0 as [|x args0]; [cbn in H; discriminate H|];
          destruct (tApp_mkApps_inj _ _ _ _ H ltac:(discriminate)) as [ef _]; subst f;
          unfold isFixApp in hf; rw head_mkApps in hf; discriminate hf end.
      * match goal with H : mkApps (tFix _ _) _ = mkApps (tFix _ _) _ |- _ =>
          apply mkApps_notApp_inj in H; [|reflexivity|reflexivity];
          destruct H as [e1 e2]; noconf e1; subst end.
        match goal with hn : nth_error mfix idx = Some _ |- _ => rw e in hn; noconf hn end.
        match goal with hsp : ∥ normal_derivation _ (nj_spine _ _ _ _ _) ∥ |- _ =>
          destruct hsp as [hsp]; rw -(deep_spine_result_unique h3 hsp); now left end.
  - (* dn_neutral_red *)
    split; [exact (proj1 IHh1)|].
    intros T hT. destruct ((proj2 IHh1) T hT) as [e'|[hsq hd]].
    + subst T. right. depelim h2. split; [exact (sq (h2_1, h2_2))|exact IHh2].
    + right. destruct hsq as [[hr hw]]. depelim h2.
      rw -(deep_whnf_unique_det (dn_red_refl _ _ _) hw h2_1 h2_2).
      split; [exact (sq (hr, hw))|exact hd].
  (* Contexts, branches, fixpoint blocks. *)
  - apply D_context_nil.
  - exact (D_context_assum Σ Γ Δ na A IHh1 IHh2).
  - exact (D_context_def Σ Γ Δ na b A IHh1 IHh2 IHh3).
  - apply D_branches_nil.
  - exact (D_branches_cons Σ Γ ci mdecl idecl p k cdecl ctors br brs IHh1 IHh2 IHh3 IHh4).
  - apply D_mfix_nil.
  - exact (D_mfix_cons Σ Γ Ξ d ds IHh1 IHh2 IHh3).
Qed.

End OfDerivation.

(* ========================================================================== *)
(** * The domain of every typed input                                         *)
(* ========================================================================== *)

(** With the assumption, every typed type and every typed term is in the
    domain of the normalizer: the assumption yields a derivation, in [Prop],
    and the domain is a [Prop], so nothing is lost. *)
Section OfAssumption.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {norm : DeepNormalizationIn Σ}.

Theorem dom_type_of_typing {Γ A s} :
  typing Σ Γ A (tSort s) -> dom Σ (in_type Γ A).
Proof using wfΣ norm.
  intro hA. destruct (deep_type_normalizes Γ A s hA) as [[nA h]].
  exact (normal_derivation_dom _ h).
Qed.

Theorem dom_normal_of_typing {Γ t A s} :
  typing Σ Γ t A -> typing Σ Γ A (tSort s) -> dom Σ (in_normal Γ t A).
Proof using wfΣ norm.
  intros ht hA. destruct (deep_normalizes Γ t A s ht hA) as [[nA [n h]]].
  exact (normal_derivation_dom _ h).
Qed.

End OfAssumption.

