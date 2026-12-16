(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ConsistencySpec.
From MetaRocq.SetModel Require Import GuardShape PositivityShape ModelAxioms ModelNestedShapeC.
From MetaRocq.SetModel Require Import GuardInst PositivityInst NestedDirectConsistency NestedGuardDirect.
From MetaRocq.SetModel Require Import NestedListGuard NestedListSem.
Import NestedListGuard.

(** * The direct route under the guard for recursion through [list] (run 292)

    [list_nested_guard] ([NestedListGuard.v]) extends the structural guard
    by the decidable class [nested_listb].  Its structural part is solved
    by [structural_solution]; for the nested class the unique solution of
    the fixpoint equation in the model is the premise
    [nested_list_semantics], stated exactly as [guard_solutions] asks it,
    restricted to the accepted nested fixpoints ([list_nested_solutions]).
    With it, [env_model_wf_nestedc_guard] gives the model and the
    consistency of environments whose definitions are typed under
    [list_nested_guard] over inductive blocks checked by the direct route.

    What [nested_list_semantics] would need from the generic theory: the
    solution [ModelNestedFix.fix_sol_nested] with its cover from
    [ModelNestedListFix.list_cover], whose premises are facts about the
    interpretation of the tree inductive in the direct model (induction
    through the list spine [list_induction], the field projection
    [project], [inside]/[outside]) and the evaluation of the body
    ([agree]: the interpretation of the matched outer body and of the inner
    list fixpoint against the fold [list_step]).  None of them is proved
    here: see [design/R292-guard-connection.md]. *)

Module NestedListGuardDirectCore (Import Z : IZFU) (Import C : ChoiceOp Z).
Include NestedListSem.NestedListSemCore Z C.
Import L.

(** The semantic premise of the nested class: every accepted nested
    fixpoint, typed under [list_nested_guard] over a model, has a unique
    solution of its equations. *)
Definition nested_list_semantics {cf : checker_flags} : Type :=
  forall (Σ : global_env) φ, env_model Σ -> params_below Σ -> on_global_univs Σ.(universes) ->
  forall Γ mfix, nested_listb Σ mfix = true ->
    @fix_prems cf list_nested_guard (Σ, φ) (genv_of Σ.(declarations)) Γ mfix ->
    Box (forall v γ, satisfies v (global_ext_constraints (Σ, φ)) ->
      sat_ctx (genv_of Σ.(declarations)) v γ Γ ->
      exS (list ZFSet) (uniqueS (fix_sol #|mfix|
        (fix_tys (genv_of Σ.(declarations)) v γ mfix) (fix_bods (genv_of Σ.(declarations)) v γ mfix)))).

(** The guard facts of [list_nested_guard]: structural off the nested class. *)
Theorem list_nested_solutions {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} :
  nested_list_semantics -> guard_solutions_at list_nested_guard.
Proof.
  intros hn Σ φ hm hpb hu Γ mfix hp.
  destruct (nested_listb Σ mfix) eqn:e; [exact (hn Σ φ hm hpb hu Γ mfix e hp)|].
  refine (structural_solution Σ φ (mk_global_env Σ.(universes) [] Retroknowledge.empty) hm
    (wf_univs (cf:=cf) (gc:=gc) (pc:=pc) _ _ hu) eq_refl list_nested_guard Γ mfix _).
  destruct hp as (ctx & gd & ty & bd & wff & obs).
  refine (ctx, (gd, (ty, (bd, (wff, _))))).
  rw (list_nested_obligations (Σ, φ) mfix e) in obs. exact obs.
Qed.

(** [env_model_wf_nestedc_guard] at [list_nested_guard]. *)
Theorem env_model_list_nested {cf : checker_flags} {base : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} {psh : PositivityShape}
    (P : global_declarations -> term -> Prop) univs retro top bottom :
  nested_list_semantics ->
  retro = Retroknowledge.empty ->
  (forall Σr φ T s, env_model Σr -> wf Σr -> P Σr.(declarations) T ->
     (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_ok Σr φ T) ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro bottom ->
  cont_okbA (valtC (snd univs)) (Some (snd univs)) bottom -> nested_env_okcb (snd univs) bottom ->
  axioms_ok P bottom ->
  Forall is_definition top ->
  on_global_decls (lift_typing (@typing cf list_nested_guard)) univs retro (top ++ bottom) ->
  env_model (mk_global_env univs (top ++ bottom) retro).
Proof.
  intros hsem hretro hval hu hbot hc hn hax hdef htop.
  exact (@env_model_wf_nestedc_guard list_nested_guard cf base pc pst gcc gsh psh P univs retro top bottom
    hretro hval hu hbot hc hn hax hdef htop list_nested_rejects_cofix
    (@list_nested_solutions cf base pc pst gcc gsh hsem)).
Qed.

(** The model of a checked environment: inductive blocks and axioms in
    [bottom], checked by the direct route under the structural guard;
    definitions in [top], typed under [list_nested_guard]. *)
Theorem direct_model_guard {cf : checker_flags} (Σ : global_env_ext) top bottom :
  nested_list_semantics (cf:=cf) ->
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  Σ.1.(declarations) = top ++ bottom ->
  @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker
    (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) ->
  axiom_free (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) ->
  direct_okb (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) = true ->
  Forall is_definition top ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf list_nested_guard Σ ->
  env_model Σ.1.
Proof.
  destruct Σ as [[univs decls retro] φ]; cbn. intros hsem hretro -> [[hu] hbot] haf hok hdef [[_ htop] _].
  move/andP: hok => [hc hn].
  refine (env_model_list_nested (base:=structural_guard_checker) (fun _ _ => False) univs retro top bottom
    hsem hretro _ hu hbot hc hn (axiom_free_axioms_ok _ _ haf) hdef htop).
  intros ????? _ [].
Qed.

(** The parameters of the blocks of such an environment are closed below them. *)
Lemma direct_params_below {cf : checker_flags} (Σ : global_env_ext) top bottom :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  Σ.1.(declarations) = top ++ bottom ->
  @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker
    (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) ->
  axiom_free (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) ->
  direct_okb (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) = true ->
  Forall is_definition top ->
  params_below Σ.1.
Proof.
  destruct Σ as [[univs decls retro] φ]; cbn. intros hretro -> [[hu] hbot] haf hok hdef.
  move/andP: hok => [hc hn].
  apply (params_below_defs univs retro top bottom hdef).
  refine (params_below_nestedc (base:=structural_guard_checker) (fun _ _ => False) univs retro bottom
    hretro _ hu hbot hc hn (axiom_free_axioms_ok _ _ haf)).
  intros ????? _ [].
Qed.

Theorem direct_consistency_guard_gen {cf : checker_flags} (Σ : global_env_ext) top bottom na s t :
  nested_list_semantics (cf:=cf) ->
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  Σ.1.(declarations) = top ++ bottom ->
  @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker
    (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) ->
  axiom_free (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) ->
  direct_okb (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) = true ->
  Forall is_definition top ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf list_nested_guard Σ ->
  Sort.is_propositional s = true ->
  @typing cf list_nested_guard Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros hsem hretro hdecls hbot haf hok hdef hwfe hs ht.
  pose proof (direct_model_guard Σ top bottom hsem hretro hdecls hbot haf hok hdef hwfe) as hm.
  pose proof (direct_params_below Σ top bottom hretro hdecls hbot haf hok hdef) as hpb.
  destruct Σ as [Σ1 φ]. destruct hwfe as [[hu _] hud]. destruct hu as [hu]. cbn in *.
  destruct (@sound_in_guard cf structural_guard_checker _ _ _ Σ1 φ
    (mk_global_env Σ1.(universes) [] Retroknowledge.empty) hm
    (wf_univs (cf:=cf) (gc:=structural_guard_checker) (pc:=@pcuic_positivity_criterion cf structural_guard_checker) _ _ hu)
    eq_refl list_nested_guard (list_nested_rejects_cofix _)
    (@list_nested_solutions cf structural_guard_checker _ _ _ _ hsem Σ1 φ hm hpb hu)) as [_ snd].
  destruct (snd [] _ _ ht) as [[_ [hsem']] _].
  destruct hud as [[_ [_ [v hv]]]].
  pose proof (hsem' v (fun _ => ∅) hv ttS) as h. cbn in h. rw hs in h.
  assert (hempty : ∅ ∈ interp_sort v s).
  { rw interp_sort_prop; [exact hs|]. apply empty_in_power. }
  pose proof (propPi_app _ _ _ ∅ h hempty) as hcontra. cbn in hcontra.
  destruct (ZFinempty _ hcontra).
Qed.

Theorem direct_empty_inductive_guard {cf : checker_flags} (Σ : global_env_ext) top bottom ind u args t mdecl idecl :
  nested_list_semantics (cf:=cf) ->
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  Σ.1.(declarations) = top ++ bottom ->
  @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker
    (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) ->
  axiom_free (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) ->
  direct_okb (mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge)) = true ->
  Forall is_definition top ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf list_nested_guard Σ ->
  declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  @typing cf list_nested_guard Σ [] t (tInd ind u args) -> False.
Proof.
  intros hsem hretro hdecls hbot haf hok hdef hwfe hd hc ht.
  pose proof (direct_model_guard Σ top bottom hsem hretro hdecls hbot haf hok hdef hwfe) as hm.
  pose proof (direct_params_below Σ top bottom hretro hdecls hbot haf hok hdef) as hpb.
  destruct Σ as [Σ1 φ]. destruct hwfe as [[hu _] hud]. destruct hu as [hu]. cbn in *.
  destruct (@sound_in_guard cf structural_guard_checker _ _ _ Σ1 φ
    (mk_global_env Σ1.(universes) [] Retroknowledge.empty) hm
    (wf_univs (cf:=cf) (gc:=structural_guard_checker) (pc:=@pcuic_positivity_criterion cf structural_guard_checker) _ _ hu)
    eq_refl list_nested_guard (list_nested_rejects_cofix _)
    (@list_nested_solutions cf structural_guard_checker _ _ _ _ hsem Σ1 φ hm hpb hu)) as [_ snd].
  destruct (snd [] _ _ ht) as [[_ [hsem']] _].
  destruct hud as [[_ [_ [v hv]]]].
  enough (hF : FalseS) by destruct hF.
  pose proof (hsem' v (fun _ => ∅) hv ttS) as h. cbn in h.
  destruct (em_noctors _ hm ind mdecl idecl u v _ _ hd hc h) as [hF]. exact hF.
Qed.

End NestedListGuardDirectCore.

(** The public statements, in any model [Z] of [IZFU]. *)
Module NestedListGuardDirect (Z : IZFU).
Module ZC := NoChoice Z.
Module Import N := NestedListGuardDirectCore Z ZC.

Definition direct_sprop_consistency_guard Σ top bottom na t hsem hretro hdecls hbot haf hok hdef hwf ht :=
  @direct_consistency_guard_gen sprop_checker_flags Σ top bottom na sSProp t hsem hretro hdecls hbot haf hok hdef hwf eq_refl ht.
Definition direct_prop_consistency_guard Σ top bottom na t hsem hretro hdecls hbot haf hok hdef hwf ht :=
  @direct_consistency_guard_gen prop_checker_flags Σ top bottom na sProp t hsem hretro hdecls hbot haf hok hdef hwf eq_refl ht.
Definition direct_empty_inductive_guard {cf : checker_flags} Σ top bottom ind u args t mdecl idecl :=
  @N.direct_empty_inductive_guard cf Σ top bottom ind u args t mdecl idecl.
End NestedListGuardDirect.
