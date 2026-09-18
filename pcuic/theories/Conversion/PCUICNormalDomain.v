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
    head_case_irrel a ci p c brs ->
    head_case_irrel (mkApps (tFix mfix idx) args) ci p c brs
| hci_case ci' p' c' brs' ci p c brs :
    inductive_relevance Σ ci'.(ci_ind) = Some Relevant ->
    head_case_irrel c' ci p c brs -> head_case_irrel (tCase ci' p' c' brs') ci p c brs
| hci_proj pr c' ci p c brs :
    head_case_irrel c' ci p c brs -> head_case_irrel (tProj pr c') ci p c brs.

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
      forall d : irrelevant_case_data Σ Γ ci p c brs,
        dom (in_type (ic_context d) (ic_left d))) ->
    (forall ci p c brs, head_case_irrel t ci p c brs ->
      forall d : irrelevant_case_data Σ Γ ci p c brs,
        dom (in_type (ic_context d) (ic_right d))) ->
    dom (in_red Γ t)
| D_red_step Γ t :
    ∥ ∑ u, whred1 Σ Γ t u ∥ ->
    (forall u, whred1 Σ Γ t u -> dom (in_red Γ u)) ->
    (forall ci p c brs, head_case_irrel t ci p c brs ->
      forall d : irrelevant_case_data Σ Γ ci p c brs,
        dom (in_type (ic_context d) (ic_left d))) ->
    (forall ci p c brs, head_case_irrel t ci p c brs ->
      forall d : irrelevant_case_data Σ Γ ci p c brs,
        dom (in_type (ic_context d) (ic_right d))) ->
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
    ∥ whne Σ Γ t ∥ ->
    dom (in_type_whnf Γ A) -> dom (in_neutral Γ t) ->
    (forall n A' s', ∥ normal_derivation Σ (nj_neutral Γ t n A' s') ∥ ->
      dom (in_type Γ A')) ->
    dom (in_normal_whnf Γ t A)

(** ** Neutrals
    The inferred type of a neutral is an output; a rule that needs it in a
    particular shape quantifies over every inferred type and the reducts the
    machine may compute for it. *)
| D_neutral_rel Γ i : dom (in_neutral Γ (tRel i))
| D_neutral_const Γ c u : dom (in_neutral Γ (tConst c u))
| D_neutral_app Γ f a :
    dom (in_neutral Γ f) ->
    (forall n T s, ∥ normal_derivation Σ (nj_neutral Γ f n T s) ∥ -> dom (in_red Γ T)) ->
    (forall n T s na A B, ∥ normal_derivation Σ (nj_neutral Γ f n T s) ∥ ->
      whred Σ Γ T (tProd na A B) ->
      dom (in_type Γ A)) ->
    (forall n T s na A B, ∥ normal_derivation Σ (nj_neutral Γ f n T s) ∥ ->
      whred Σ Γ T (tProd na A B) ->
      dom (in_type (Γ ,, vass na A) B)) ->
    (forall n T s na A B, ∥ normal_derivation Σ (nj_neutral Γ f n T s) ∥ ->
      whred Σ Γ T (tProd na A B) ->
      dom (in_normal Γ a A)) ->
    dom (in_neutral Γ (tApp f a))
| D_neutral_proj Γ p c mdecl idecl cdecl pdecl :
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    dom (in_neutral Γ c) ->
    (forall n T s, ∥ normal_derivation Σ (nj_neutral Γ c n T s) ∥ -> dom (in_red Γ T)) ->
    (forall n T s u args, ∥ normal_derivation Σ (nj_neutral Γ c n T s) ∥ ->
      whred Σ Γ T (mkApps (tInd p.(proj_ind) u) args) ->
      dom (in_type Γ (mkApps (tInd p.(proj_ind) u) args))) ->
    (forall n T s u args, ∥ normal_derivation Σ (nj_neutral Γ c n T s) ∥ ->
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
    (forall n Tc s, ∥ normal_derivation Σ (nj_neutral Γ c n Tc s) ∥ -> dom (in_type Γ Tc)) ->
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
      forall d : irrelevant_case_data Σ Γ ci p c brs,
        dom (in_type (ic_context d) (ic_left d))) ->
    (forall ci p c brs, head_case_irrel T ci p c brs ->
      forall d : irrelevant_case_data Σ Γ ci p c brs,
        dom (in_type (ic_context d) (ic_right d))) ->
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
