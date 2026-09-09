(* Distributed under the terms of the MIT license. *)

(** * Inversion of a typing at an applied inductive type.

    Two statements assumed elsewhere in the development are proved here, as
    far as this branch reaches:

    - [ind_spine_inversion], assumed as [hIndSpine] in
      Conversion/PCUICAlgoConvSound.v: the instance of a well typed
      [mkApps (tInd ind u) args] is consistent and each of its arguments is
      well typed.

    - [ind_params_subslet], assumed as [hIndParams] in PCUICValidityProj.v:
      when the arguments are exactly the parameters they form, reversed, a
      substitution for the smashed parameter context.

    Upstream both come out of [PCUICInductives.isType_mkApps_Ind_inv], which
    rests on [PCUICSpine.v] and [PCUICArities.v]; neither file is in
    pcuic/_RocqProject.in on this branch. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICGlobalEnv PCUICCumulativitySpec
     PCUICContextSubst PCUICSubslet PCUICSubstitution
     PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICValidity.

From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(* ========================================================================== *)
(** * 1. The types an inductive spine can have                                *)
(*                                                                            *)
(*  The same device as section 2 of Conversion/PCUICTypeShape.v, for a head    *)
(*  [tInd] instead of a head [tConstruct], and keeping track of the spine.     *)
(*  Only three typing rules can conclude at a subject of the form              *)
(*  [mkApps (tInd ind u) args]: [type_Ind] (with [args = []]), [type_App]      *)
(*  (peeling the last argument off the spine) and [type_Cumul].                *)
(* ========================================================================== *)

(** The syntax needed to case on such a derivation. *)
Lemma mkApps_tInd_eq_tApp {ind u args t a} :
  mkApps (tInd ind u) args = tApp t a ->
  ∑ args', (args = args' ++ [a]) × (t = mkApps (tInd ind u) args').
Proof.
  induction args using rev_ind.
  - cbn. intros e. discriminate e.
  - intros e. rewrite mkApps_app in e. cbn in e. noconf e.
    exists args. split; reflexivity.
Qed.

(** Every rule but [type_Ind], [type_App] and [type_Cumul] falls to this: its
    subject is a former that is neither an application nor a [tInd]. *)
Ltac ind_clash :=
  match goal with
  | e : _ = mkApps (tInd _ _) _ |- _ =>
      exfalso;
      let e' := fresh in
      destruct (mkApps_nisApp (eq_sym e) eq_refl) as [e' _]; discriminate e'
  end.

(** The closure of the inductive types under the two moves the typing rules
    make on the way up a spine.  [iat_app] is [type_App], with all three of
    its premises kept; [iat_cumul] is [type_Cumul]. *)
Inductive ind_app_type {cf} (Σ : global_env_ext) (Γ : context)
    (ind : inductive) (u : Instance.t) : list term -> term -> Type :=
| iat_decl mdecl idecl :
    wf_local Σ Γ ->
    declared_inductive Σ ind mdecl idecl ->
    consistent_instance_ext Σ (ind_universes mdecl) u ->
    ind_app_type Σ Γ ind u [] (idecl.(ind_type)@[u])
| iat_app args na A B s a :
    ind_app_type Σ Γ ind u args (tProd na A B) ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    ind_app_type Σ Γ ind u (args ++ [a]) (B {0 := a})
| iat_cumul args A B s :
    ind_app_type Σ Γ ind u args A ->
    Σ ;;; Γ |- B : tSort s ->
    @cumulSpec0 _ typing Σ Γ Cumul A B (tSort s) ->
    ind_app_type Σ Γ ind u args B.
Arguments iat_decl {cf Σ Γ ind u} [mdecl idecl].
Arguments iat_app {cf Σ Γ ind u} [args na A B s a].
Arguments iat_cumul {cf Σ Γ ind u} [args A B s].

(** The whole typing side, in one induction: the three rules that survive
    [ind_clash] are exactly the three constructors above. *)
Lemma typing_ind_app_type {cf} {Σ : global_env_ext} {Γ t T}
  (H : Σ ;;; Γ |- t : T) :
  forall ind u args, t = mkApps (tInd ind u) args -> ind_app_type Σ Γ ind u args T.
Proof.
  induction H; intros ind0 u0 sp Heq; try ind_clash.
  - (* type_App *)
    destruct (mkApps_tInd_eq_tApp (eq_sym Heq)) as [sp' [-> e]].
    refine (iat_app (IHtyping2 ind0 u0 sp' e) _ _); eassumption.
  - (* type_Ind *)
    cbn in Heq.
    destruct (mkApps_nisApp (eq_sym Heq) eq_refl) as [e' ->].
    noconf e'. eapply iat_decl; eassumption.
  - (* type_Cumul *)
    refine (iat_cumul (IHtyping1 ind0 u0 sp Heq) _ _); eassumption.
Qed.

(* ========================================================================== *)
(** * 2. [ind_spine_inversion]                                                *)
(* ========================================================================== *)

Section IndSpine.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Reading the two easy facts off the family: [iat_decl] gives the instance
    (the declaration it produces is the given one by [declared_inductive_inj]),
    [iat_app] adds one typed argument, and [iat_cumul] changes neither. *)
Lemma ind_app_type_args {Γ ind u args T mdecl idecl} :
  declared_inductive Σ ind mdecl idecl ->
  ind_app_type Σ Γ ind u args T ->
  consistent_instance_ext Σ mdecl.(ind_universes) u
  × All (fun a => ∑ T, Σ ;;; Γ |- a : T) args.
Proof using wfΣ.
  intros decli h.
  induction h as [mdecl' idecl' wfΓ decli' cu
                 |args na A B s a h ih hprod ha
                 |args A B s h ih hB hc].
  - pose proof (declared_inductive_to_gen (wfΣ := wfΣ) decli) as decli_.
    pose proof (declared_inductive_to_gen (wfΣ := wfΣ) decli') as decli'_.
    destruct (declared_inductive_inj decli_ decli'_) as [<- <-].
    split; [exact cu|constructor].
  - destruct ih as [cu hall]. split; [exact cu|].
    apply All_app_inv; [exact hall|].
    constructor; [|constructor]. now exists A.
  - exact ih.
Qed.

(** [ind_spine_inversion] of Conversion/PCUICAlgoConvSound.v, verbatim (the
    definition there is exactly this [forall], so this plugs straight into
    [hIndSpine] as [ind_spine_inversion gv]).

    The only thing it needs beyond section 1 is validity, to turn the typing
    of [w] into a typing of its type; validity is parked behind
    [validity_global] on this branch, so it is taken as an argument here
    rather than assumed. *)
Theorem ind_spine_inversion (gv : validity_global Σ) :
  forall Γ (ind : inductive) univ args mdecl idecl w,
    declared_inductive Σ ind mdecl idecl ->
    Σ ;;; Γ |- w : mkApps (tInd ind univ) args ->
    consistent_instance_ext Σ mdecl.(ind_universes) univ
    × All (fun a => ∑ T, Σ ;;; Γ |- a : T) args.
Proof using wfΣ.
  intros Γ ind univ args mdecl idecl w decli hw.
  destruct (validity_mod gv hw) as (_ & s & hs & _).
  exact (ind_app_type_args decli (typing_ind_app_type hs ind univ args eq_refl)).
Qed.

End IndSpine.
