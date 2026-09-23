(* Distributed under the terms of the MIT license. *)
(** Reading the two-sided walk down a declared telescope.

    [cumul_ctx_inst] compares two argument lists along ONE telescope, each
    pair at the type that telescope prescribes once the left-hand arguments
    so far have been substituted into it. It is what [cumul_Case] pins its
    predicate's parameter and index comparisons to, and what the two
    [case_side_conditions] walk with their [ctx_inst].

    Two readings of that walk are needed, and both are unconditional: as a
    [conv_arity_spine], which is the walk seen as a spine and is what a
    congruence at an application of the inductive consumes, and as a
    [conv_subslet2] over the declared context at the two instances, which is
    what the transports between the two predicate contexts consume. Each
    reading is the telescope's induction with one constructor per step; the
    substitution reading additionally takes the two [ctx_inst]s, since
    [conv_subslet2] carries a typing on each side and the walk carries
    none. *)

From Stdlib Require Import ssreflect ssrbool.
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICEquality
  PCUICContextSubst PCUICSubslet PCUICSubstitution PCUICClosed
  PCUICSigmaCalculus PCUICValidity PCUICValidityCase
  PCUICCasePredicate PCUICInduction.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainProdInj.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

Section Walk.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Abbreviation spec := (fun Δ x y z => @cumulSpec0 cf typing Σ Δ Conv x y z).

(** The walk down a let-free telescope IS a spine down it, with the two
    argument lists on the two sides. The telescope is given in walk order, so
    its reversal is the context the products are built from; the left-hand
    spine supplies the product sortings [conv_arity_spine] stores, and the
    trailing arguments [aa] are left alone. The recursion goes through a
    SUBSTITUTED telescope, so it is on the length rather than on the list. *)
Lemma conv_arity_spine_of_walk {Γ} n (Ξ : list context_decl) :
  #|Ξ| <= n ->
  assumption_context (List.rev Ξ) ->
  forall T0 args args' aa T',
  cumul_ctx_inst spec Γ args args' Ξ ->
  arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn (List.rev Ξ) T0) (args ++ aa) T' ->
  conv_arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn (List.rev Ξ) T0)
    (args ++ aa) (args' ++ aa) T'.
Proof using Type.
  revert Ξ. induction n as [n IHn] using Wf_nat.lt_wf_rect.
  intros Ξ hn hass T0 args args' aa T' hw sp.
  destruct Ξ as [|d Ξ0].
  - depelim hw. cbn in sp |- *. exact (conv_arity_spine_refl sp).
  - cbn in hn.
    cbn [List.rev] in hass, sp |- *.
    destruct (assumption_context_app _ _ hass) as [hass0 hassd].
    pose proof (eb := assumption_context_hd _ _ hassd).
    destruct d as [na [b|] A]; [discriminate eb|]. clear eb.
    depelim hw.
    rw it_mkProd_or_LetIn_app in sp |- *.
    cbn [it_mkProd_or_LetIn fold_left mkProd_or_LetIn
         decl_body decl_type decl_name] in sp |- *.
    cbn [List.app] in sp |- *.
    depelim sp.
    econstructor; [exact t|exact c|].
    rw /subst1 subst_it_mkProd_or_LetIn in sp |- *.
    assert (erev : List.rev (subst_telescope [i] 0 Ξ0)
                   = subst_context [i] 0 (List.rev Ξ0)).
    { rw -(List.rev_involutive Ξ0) subst_telescope_subst_context
         !List.rev_involutive. reflexivity. }
    rw -erev in sp |- *.
    refine (IHn #|Ξ0| _ (subst_telescope [i] 0 Ξ0) _ _ _ _ _ _ _ hw sp).
    + lia.
    + rw (subst_telescope_length [i] 0 Ξ0). lia.
    + rw erev. exact (assumption_context_subst_ctx _ _ _ hass0).
Qed.

(** The same walk as a substitution relation over the declared context at the
    two instances. [conv_subslet2] carries a typing on each side, which the
    walk does not, so the two [ctx_inst]s are taken as well: the left one
    types the left arguments along the left telescope and the right one the
    right arguments along the right telescope, which is exactly the pair of
    typings each step of [conv_subslet2] asks for. *)
Lemma conv_subslet2_of_walk {Γ} n (Ξ Ξ' : list context_decl) :
  #|Ξ| <= n ->
  assumption_context (List.rev Ξ) -> assumption_context (List.rev Ξ') ->
  #|Ξ| = #|Ξ'| ->
  forall args args',
  cumul_ctx_inst spec Γ args args' Ξ ->
  ctx_inst (typing Σ) Γ args Ξ ->
  ctx_inst (typing Σ) Γ args' Ξ' ->
  conv_subslet2 (Σ := Σ) Γ (List.rev args) (List.rev args')
    (List.rev Ξ) (List.rev Ξ').
Proof using Type.
  revert Ξ Ξ'. induction n as [n IHn] using Wf_nat.lt_wf_rect.
  intros Ξ Ξ' hn hass hass' elen args args' hw hi hi'.
  destruct Ξ as [|d Ξ0].
  - destruct Ξ' as [|d' Ξ0']; [|discriminate elen].
    depelim hw. depelim hi. depelim hi'. constructor.
  - destruct Ξ' as [|d' Ξ0']; [discriminate elen|].
    cbn in hn, elen.
    cbn [List.rev] in hass, hass' |- *.
    destruct (assumption_context_app _ _ hass) as [hass0 hassd].
    destruct (assumption_context_app _ _ hass') as [hass0' hassd'].
    pose proof (eb := assumption_context_hd _ _ hassd).
    destruct d as [na [b|] A]; [discriminate eb|]. clear eb.
    pose proof (eb' := assumption_context_hd _ _ hassd').
    destruct d' as [na' [b'|] A']; [discriminate eb'|]. clear eb'.
    depelim hw. depelim hi. depelim hi'.
    assert (erev : List.rev (subst_telescope [i] 0 Ξ0)
                   = subst_context [i] 0 (List.rev Ξ0)).
    { rw -(List.rev_involutive Ξ0) subst_telescope_subst_context
         !List.rev_involutive. reflexivity. }
    assert (erev' : List.rev (subst_telescope [i'] 0 Ξ0')
                    = subst_context [i'] 0 (List.rev Ξ0')).
    { rw -(List.rev_involutive Ξ0') subst_telescope_subst_context
         !List.rev_involutive. reflexivity. }
    (* the outermost declaration, which the two heads instantiate *)
    assert (hhead : conv_subslet2 (Σ := Σ) Γ [i] [i']
                      [vass na A] [vass na' A']).
    { refine (conv_subslet2_ass Γ [] [] [] [] na na' A A' i i'
                (conv_subslet2_nil Γ) _ _ _); rw subst_empty; assumption. }
    (* and the rest, at the substituted telescopes *)
    pose proof (ih := IHn #|Ξ0| ltac:(lia) (subst_telescope [i] 0 Ξ0)
                        (subst_telescope [i'] 0 Ξ0')
                        ltac:(rw (subst_telescope_length [i] 0 Ξ0); lia)
                        ltac:(rw erev;
                              exact (assumption_context_subst_ctx _ _ _ hass0))
                        ltac:(rw erev';
                              exact (assumption_context_subst_ctx _ _ _ hass0'))
                        ltac:(rw !subst_telescope_length; lia)
                        _ _ hw hi hi').
    rw erev erev' in ih.
    cbn [List.rev].
    exact (conv_subslet2_app (List.rev Ξ0) (List.rev Ξ0')
             [vass na A] [vass na' A'] ih hhead).
Qed.

(** The two readings at the form the case rule hands them in: the telescope
    is the reversal of a DECLARED context, which is how [cumul_Case] and the
    [ctx_inst] of [case_side_conditions] both write it. *)
Corollary conv_arity_spine_of_walk_ctx {Γ} (Δ : context) {T0 args args' aa T'} :
  assumption_context Δ ->
  cumul_ctx_inst spec Γ args args' (List.rev Δ) ->
  arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ T0) (args ++ aa) T' ->
  conv_arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ T0)
    (args ++ aa) (args' ++ aa) T'.
Proof using Type.
  intros hass hw sp.
  pose proof (h := conv_arity_spine_of_walk #|List.rev Δ| (List.rev Δ) (le_n _)
                     ltac:(rw List.rev_involutive; exact hass)
                     T0 args args' aa T'
                     hw ltac:(rw List.rev_involutive; exact sp)).
  rw List.rev_involutive in h. exact h.
Qed.

Corollary conv_subslet2_of_walk_ctx {Γ} (Δ Δ' : context) {args args'} :
  assumption_context Δ -> assumption_context Δ' -> #|Δ| = #|Δ'| ->
  cumul_ctx_inst spec Γ args args' (List.rev Δ) ->
  ctx_inst (typing Σ) Γ args (List.rev Δ) ->
  ctx_inst (typing Σ) Γ args' (List.rev Δ') ->
  conv_subslet2 (Σ := Σ) Γ (List.rev args) (List.rev args') Δ Δ'.
Proof using Type.
  intros hass hass' elen hw hi hi'.
  pose proof (h := conv_subslet2_of_walk #|List.rev Δ| (List.rev Δ)
                     (List.rev Δ') (le_n _)
                     ltac:(rw List.rev_involutive; exact hass)
                     ltac:(rw List.rev_involutive; exact hass')
                     ltac:(rw !List.length_rev; exact elen)
                     _ _ hw hi hi').
  rw !List.rev_involutive in h. exact h.
Qed.

End Walk.
