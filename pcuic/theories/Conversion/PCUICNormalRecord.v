(* Distributed under the terms of the MIT license. *)
(** Record telescopes from declaration invariants and deep normalization. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICUnivSubst PCUICTyping PCUICGlobalEnv PCUICSubslet PCUICRecordEta
  PCUICConstructSpine PCUICClosed PCUICClosedTyp PCUICTypeJoin.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal PCUICNormalSpine PCUICChainProdInj.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section Parameters.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma subslet_prod_telescope {Γ Δ ss} :
  subslet Σ Γ ss Δ -> assumption_context Δ ->
  forall B, ∑ tys,
    prod_telescope (Σ := Σ) Γ (it_mkProd_or_LetIn Δ B) (List.rev ss) tys (subst0 ss B) ×
    All2 (fun a A => typing Σ Γ a A) (List.rev ss) tys.
Proof using Type.
  intro h. induction h; intros hass B.
  - exists []. rewrite subst_empty. split; constructor.
  - assert (hass' : assumption_context Δ) by now inversion hass.
    destruct (IHh hass' (tProd na T B)) as [tys [hp ht]].
    exists (tys ++ [subst0 s T]). cbn [List.rev]. split.
    + cbn [it_mkProd_or_LetIn mkProd_or_LetIn].
      eapply prod_telescope_app; [exact hp|].
      cbn [subst0 subst].
      change (prod_telescope (Σ := Σ) Γ (tProd na (subst0 s T) (subst s 1 B))
        [t] [subst0 s T] (subst0 ([t] ++ s) B)).
      rewrite subst_app_simpl. apply pt_prod, pt_nil.
    + apply All2_app; [exact ht|]. constructor; [exact t0|constructor].
  - exfalso. now inversion hass.
Qed.

Context {norm : DeepNormalizationIn Σ}.

Theorem deep_ctor_param_telescope (hParams : ind_params_let_free Σ) :
  @ctor_param_telescope cf Σ.
Proof using wfΣ norm.
  intros Γ p mdecl idecl cdecl pdecl u args w hd hlen hw.
  pose proof (hass := hParams _ _ _ (proj1 (proj1 hd))).
  destruct (deep_ind_params_subslet Γ p.(proj_ind) mdecl idecl u w args
    (proj1 (proj1 hd)) hw hlen) as [hu hs].
  pose proof (hassu := assumption_context_subst_instance u _ hass).
  rewrite (smash_context_assumption_context _ hassu []) in hs. cbn in hs.
  destruct (type_of_constructor_shape (u := u) (proj1 hd))
    as (Δ & l & heq & hcount & hargs & hpars & hΔ & hidx).
  rewrite hΔ in heq.
  change (type_of_constructor mdecl cdecl (p.(proj_ind), 0) u =
    it_mkProd_or_LetIn (ctor_telescope p.(proj_ind) mdecl cdecl u)
      (mkApps (tInd p.(proj_ind) u) l)) in heq.
  rewrite (ctor_telescope_split (declared_inductive_closed_params (proj1 (proj1 hd)))
    hass hu) it_mkProd_or_LetIn_app in heq.
  destruct (subslet_prod_telescope hs hassu
    (it_mkProd_or_LetIn (cstr_branch_context p.(proj_ind) mdecl cdecl)@[u]
      (mkApps (tInd p.(proj_ind) u) l))) as [tys [hp ht]].
  rewrite List.rev_involutive in hp, ht.
  exists tys. eexists. rewrite heq. exact (hp, ht).
Qed.

End Parameters.
