(* Distributed under the terms of the MIT license. *)
(** The substitution that irrelevant iota reduces with.

    [cumul_iota_irrel] instantiates its branch with [make_projections], one
    entry per assumption of the branch context. Each entry is a MATCH on the
    scrutinee, not a projection, so there is no constructor application to
    invert and no appeal to [cumul_proj]: every entry is typed by
    [type_Case] outright. That is what separates this obligation from
    [proj_arg_typing_stmt], which is blocked (COMPLETENESS_PLAN.md section
    3b).

    The rule's new [ind_relevance] premise is what makes the entries
    typeable. [case_side_conditions.elim_relevance] asks that the motive of
    each generated match, which is a FIELD's type, live at a sort of
    relevance [Irrelevant]; [ind_relevance_compat] turns the premise into
    [ind_sort = sProp] and [prop_record_ctor_sorts_gen] then puts every field
    in [sProp]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICCumulativitySpec
     PCUICContextSubst PCUICSubslet PCUICSubstitution
     PCUICEquality PCUICGlobalEnv PCUICWeakeningEnv PCUICValidity
     PCUICOpenStatementsCore PCUICValidityFull PCUICIotaTyping
     PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICProjFieldSort.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCaseRelevance.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section IotaIrrelSubslet.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The declaration data of the rule, with the relevance premise it now
    carries. *)
Context (ci : case_info) (mdecl : mutual_inductive_body)
        (idecl : one_inductive_body) (cdecl : constructor_body).
Context (isdecl : declared_inductive Σ ci.(ci_ind) mdecl idecl).
Context (hindrel : idecl.(ind_relevance) = Irrelevant).
Context (hctors : idecl.(ind_ctors) = [cdecl]).
Context (helim : forall s', is_allowed_elimination idecl.(ind_kelim) s').

(** [ind_relevance_compat] is the invariant of [on_ind_body] that ties the
    stored relevance to the declared sort. Only [sProp] has family [fProp],
    so the premise pins the sort outright. *)
Lemma ind_sort_prop : idecl.(ind_sort) = sProp.
Proof using wfΣ isdecl hindrel.
  pose proof (e := ind_relevance_compat (on_declared_inductive isdecl).2).
  rewrite hindrel in e.
  destruct idecl.(ind_sort) as [|u]; [reflexivity|discriminate e].
Qed.

(** Hence every field of the record is a proposition. *)
Lemma fields_prop :
  ∑ cs, sorts_local_ctx (lift_typing typing) (Σ.1, ind_universes mdecl)
    (arities_context (ind_bodies mdecl) ,,, ind_params mdecl) (cstr_args cdecl) cs
    × (forallb Sort.is_prop cs = true).
Proof using wfΣ isdecl hindrel hctors helim.
  eapply prop_record_ctor_sorts_gen.
  - exact isdecl.
  - exact hctors.
  - (* [IntoAny] is what the rule's elimination premise says *)
    pose proof (h := helim Sort.type0).
    destruct idecl.(ind_kelim); [discriminate h|reflexivity].
  - exact ind_sort_prop.
Qed.

End IotaIrrelSubslet.
