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
     PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICProjTypeValid PCUICProjFieldSort.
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

(** Reading a binder's relevance off [sorts_local_ctx]. Lets consume no
    entry of the sort list, so the assumption at list position [n] is not in
    general the [n]-th sort; the induction carries both at once. *)
Lemma sorts_local_ctx_binder_irrelevant {Σ' Γ' Δ us} :
  sorts_local_ctx (lift_typing typing) Σ' Γ' Δ us ->
  forallb Sort.is_prop us = true ->
  forall n d, nth_error Δ n = Some d -> decl_body d = None ->
  d.(decl_name).(binder_relevance) = Irrelevant.
Proof using Type.
  induction Δ as [|d0 Δ IH] in us |- *; intros h hp n d e hb;
    [destruct n; discriminate e|].
  destruct d0 as [na [b|] t].
  - (* a let: the sort list is untouched *)
    cbn in h. destruct h as [h1 _].
    destruct n as [|n]; [cbn in e; injection e as <-; discriminate hb|].
    exact (IH us h1 hp n d e hb).
  - destruct us as [|u us]; [cbn in h; contradiction|].
    cbn in h. destruct h as [h1 h2].
    move: hp => /andP [hpu hpus].
    destruct n as [|n].
    + cbn in e. injection e as <-. cbn.
      destruct h2 as (_ & s & _ & eu & er). cbn in eu, er. subst u.
      destruct s as [|us0]; [cbn in er; now symmetry|discriminate hpu].
    + exact (IH us h1 hpus n d e hb).
Qed.

(** Hence every assumption of the constructor's argument context is
    declared irrelevant. *)
Lemma cstr_args_binder_irrelevant n d :
  nth_error (cstr_args cdecl) n = Some d -> decl_body d = None ->
  d.(decl_name).(binder_relevance) = Irrelevant.
Proof using wfΣ isdecl hindrel hctors helim.
  intros e hb.
  destruct fields_prop as (cs & hcs & hprop).
  exact (sorts_local_ctx_binder_irrelevant hcs hprop n d e hb).
Qed.

(** ** Transporting the relevance to the branch context

    [cstr_branch_context] is [cstr_args] under a substitution and a lift,
    and [case_branch_context_gen] then overwrites the binders with the
    branch's own. Substituting and lifting keep the binder and keep a
    declaration an assumption, so the only step that can change a relevance
    is the overwrite, and [eq_context_upto_names] forbids it. *)

Lemma nth_error_cstr_branch_context n d :
  nth_error (cstr_branch_context ci.(ci_ind) mdecl cdecl) n = Some d ->
  ∑ d0, (nth_error (cstr_args cdecl) n = Some d0)
        × (d.(decl_name) = d0.(decl_name))
        × (decl_body d0 = None -> decl_body d = None).
Proof using Type.
  unfold cstr_branch_context, expand_lets_ctx, expand_lets_k_ctx.
  rewrite nth_error_subst_context.
  destruct (nth_error (lift_context _ _ (subst_context _ _ (cstr_args cdecl))) n)
    as [dl|] eqn:el; cbn; [|discriminate].
  rewrite nth_error_lift_context_eq' in el.
  destruct (nth_error (subst_context _ _ (cstr_args cdecl)) n) as [ds|] eqn:es;
    cbn in el; [|discriminate el].
  rewrite nth_error_subst_context in es.
  destruct (nth_error (cstr_args cdecl) n) as [d0|] eqn:e0;
    cbn in es; [|discriminate es].
  noconf es. noconf el. intro e. noconf e.
  exists d0. split; [reflexivity|]. split.
  - reflexivity.
  - destruct d0 as [na [b|] t]; cbn; [discriminate|reflexivity].
Qed.

End IotaIrrelSubslet.
