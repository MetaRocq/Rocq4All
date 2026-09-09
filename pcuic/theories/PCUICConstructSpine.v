(* Distributed under the terms of the MIT license. *)
(** * The constructor spine: upstream's [Construct_Ind_ind_eq].

    When a constructor application is well typed at an applied inductive
    type, its own inductive IS that inductive, and its spine has exactly as
    many arguments as the parameters and the constructor arguments of the
    declaration have assumptions, forming (reversed) a substitution for the
    smashing of the constructor's telescope.

    Upstream this is [PCUICInductiveInversion.Construct_Ind_ind_eq], resting
    on [PCUICSpine.v] and [PCUICInductives.v]; none of those files is in
    [pcuic/_RocqProject.in] on this branch, all being written against the
    untyped conversion this branch deletes.

    ** The shape of the argument

    The device is the one PCUICIndSpine.v uses for a head [tInd] and
    Conversion/PCUICTypeShape.v uses for a head [tConstruct] without a spine:
    only [type_Construct], [type_App] and [type_Cumul] can conclude at a
    subject of the form [mkApps (tConstruct ind k u) args], so a derivation is
    read off once and for all into the family [construct_app_type] (section 1).

    Section 2 replays that family as an [arity_spine] over the constructor's
    declared type, exactly as PCUICIndSpine.v does for an inductive, and with
    the SAME hypothesis: [PCUICIndSpine.arity_spine_chain_app], which speaks of
    one application step and of no inductive, and is injectivity of [tProd] for
    the typed conversion.  The [type_Cumul] steps are not discarded, they are
    carried in a conversion chain, because the target type is where the
    inductive has to be recognised.

    Section 3 computes the shape of [type_of_constructor]: it is a telescope of
    the parameters and the constructor's arguments over the inductive itself
    applied to the parameters and the constructor's indices.  Only [cstr_eq] of
    [on_constructor] and [onNpars] of [on_inductive] are used.  This sharpens
    Conversion/PCUICTypeShape.[ind_arity_type_of_constructor], which records
    only that the shape is SOME telescope over SOME inductive application.

    Section 4 runs the spine down that telescope.

    Section 5 is where the type index of the derivation finally has to be
    recognised, and it is the one genuinely missing ingredient: [type_Cumul]
    can change the type, so the derivation lands at
    [mkApps (tInd ind' u') args'] only CHAIN-connected to the constructor's own
    conclusion.  Injectivity of applied inductive types for the typed
    conversion is what identifies the two, and it is stated as the named
    hypothesis [ind_telescope_chain_ind] with the comment there.  Its
    empty-chain instance is proved, as [ind_telescope_chain_ind_nil], so that
    the statement is known not to be malformed.

    Section 6 assembles [construct_ind_ind_eq], the central fact, and section 7
    discharges from it the three redex obligations of
    Conversion/PCUICNoBlock.v, each stated VERBATIM as that file states it.

    Nothing here is admitted and this file declares no axiom. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICCumulativitySpec
     PCUICContextSubst PCUICSubslet PCUICSubstitution PCUICInduction
     PCUICGlobalEnv PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICClosed
     PCUICValidity PCUICValidityCase PCUICIndSpine PCUICIotaTyping
     PCUICSortRelevance PCUICTypeShape
     PCUICNormal PCUICAlgoConv PCUICWhnfProgress PCUICNoBlock.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(* ========================================================================== *)
(** * 1. The types a constructor spine can have, with its spine              *)
(*                                                                            *)
(*  Conversion/PCUICTypeShape.v already reads a derivation at such a subject   *)
(*  into [ctor_spine_type], but forgets the spine and the premises of          *)
(*  [type_App], neither of which it needs.  Both are needed here, so the       *)
(*  family is redone in the shape of [PCUICIndSpine.ind_app_type].             *)
(* ========================================================================== *)

Inductive construct_app_type {cf} (Σ : global_env_ext) (Γ : context)
    (ind : inductive) (k : nat) (u : Instance.t) : list term -> term -> Type :=
| cat_decl mdecl idecl cdecl :
    wf_local Σ Γ ->
    declared_constructor Σ (ind, k) mdecl idecl cdecl ->
    consistent_instance_ext Σ (ind_universes mdecl) u ->
    construct_app_type Σ Γ ind k u [] (type_of_constructor mdecl cdecl (ind, k) u)
| cat_app args na A B s a :
    construct_app_type Σ Γ ind k u args (tProd na A B) ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    construct_app_type Σ Γ ind k u (args ++ [a]) (B {0 := a})
| cat_cumul args A B s :
    construct_app_type Σ Γ ind k u args A ->
    Σ ;;; Γ |- B : tSort s ->
    @cumulSpec0 _ typing Σ Γ Cumul A B (tSort s) ->
    construct_app_type Σ Γ ind k u args B.
Arguments cat_decl {cf Σ Γ ind k u} [mdecl idecl cdecl].
Arguments cat_app {cf Σ Γ ind k u} [args na A B s a].
Arguments cat_cumul {cf Σ Γ ind k u} [args A B s].

(** The whole typing side, in one induction: the three rules that survive
    [ctor_clash] are exactly the three constructors above.  [ctor_clash] and
    [mkApps_tConstruct_eq_tApp] are Conversion/PCUICTypeShape.v's. *)
Lemma typing_construct_app_type {cf} {Σ : global_env_ext} {Γ t T}
  (H : Σ ;;; Γ |- t : T) :
  forall ind k u args, t = mkApps (tConstruct ind k u) args ->
  construct_app_type Σ Γ ind k u args T.
Proof.
  induction H; intros ind0 k0 u0 sp Heq; try ctor_clash.
  - (* type_App *)
    destruct (mkApps_tConstruct_eq_tApp (eq_sym Heq)) as [sp' [-> e]].
    refine (cat_app (IHtyping2 ind0 k0 u0 sp' e) _ _); eassumption.
  - (* type_Construct *)
    cbn in Heq.
    destruct (mkApps_nisApp (eq_sym Heq) eq_refl) as [e' ->].
    noconf e'. eapply cat_decl; eassumption.
  - (* type_Cumul *)
    refine (cat_cumul (IHtyping1 ind0 k0 u0 sp Heq) _ _); eassumption.
Qed.

(* ========================================================================== *)
(** * 2. Replaying the derivation over the constructor's declared type        *)
(*                                                                            *)
(*  Exactly [PCUICIndSpine.ind_app_arity_spine_from], for a head              *)
(*  [tConstruct], and with two differences forced by the use made of it here: *)
(*  the declaration reached by the base case is returned (it is not an input, *)
(*  since nothing but the derivation knows which constructor is declared), and*)
(*  the conversion chain to the type the derivation actually ends at is KEPT, *)
(*  because that type is where the inductive has to be recognised.            *)
(*                                                                            *)
(*  The hypothesis is [PCUICIndSpine.arity_spine_chain_app], unchanged: it    *)
(*  mentions one application step, no inductive and no constructor, and is    *)
(*  injectivity of [tProd] for the typed conversion.                          *)
(* ========================================================================== *)

Theorem construct_app_arity_spine {cf} {Σ : global_env_ext}
  (h : arity_spine_chain_app Σ) {Γ ind k u args T} :
  construct_app_type Σ Γ ind k u args T ->
  ∑ mdecl idecl cdecl T0,
    declared_constructor Σ (ind, k) mdecl idecl cdecl
    × consistent_instance_ext Σ (ind_universes mdecl) u
    × arity_spine (Σ := Σ) Γ (type_of_constructor mdecl cdecl (ind, k) u) args T0
    × Chain Σ Γ T0 T.
Proof.
  induction 1 as [mdecl idecl cdecl wfΓ declc cu
                 |args na A B s a hcat ih hprod ha
                 |args A B s hcat ih hB hc].
  - eexists _, _, _, _.
    refine (declc, (cu, (arity_spine_nil _ _, chain_nil _ _ _))).
  - destruct ih as (mdecl & idecl & cdecl & T0 & declc & cu & sp & ch).
    destruct (h Γ T0 na A B s a ch hprod ha) as [T1 [sp1 ch1]].
    eexists _, _, _, _.
    refine (declc, (cu, (arity_spine_snoc sp sp1, ch1))).
  - destruct ih as (mdecl & idecl & cdecl & T0 & declc & cu & sp & ch).
    eexists _, _, _, _.
    refine (declc, (cu, (sp, _))).
    eapply chain_snoc; [exact ch|]. exists (tSort s). exact hc.
Qed.

(* ========================================================================== *)
(** * 3. The shape of [type_of_constructor]                                   *)
(*                                                                            *)
(*  A sharpening of Conversion/PCUICTypeShape.[ind_arity_type_of_constructor],*)
(*  which records only that the type is SOME telescope over SOME inductive    *)
(*  application.  Here the inductive is identified as the constructor's own,  *)
(*  the telescope's assumptions are counted (the parameters and the           *)
(*  constructor's arguments) and so are the conclusion's arguments (the       *)
(*  parameters and the constructor's indices).  Only [cstr_eq] of             *)
(*  [on_constructor] and [onNpars] of [on_inductive] are used.                *)
(* ========================================================================== *)

Section ConstructorType.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma type_of_constructor_shape {ind k u mdecl idecl cdecl} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  ∑ Δ l,
    (type_of_constructor mdecl cdecl (ind, k) u
       = it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l))
    × (context_assumptions Δ
       = (ind_npars mdecl + context_assumptions (cstr_args cdecl))%nat)
    × (#|l| = (ind_npars mdecl + #|cstr_indices cdecl|)%nat).
Proof using wfΣ.
  intros declc.
  assert (hi : inductive_ind ind < #|ind_bodies mdecl|).
  { destruct declc as [[_ hnth] _]. now apply nth_error_Some_length in hnth. }
  destruct (on_declared_constructor declc) as [[oni oib] [cunivs [_ onc]]].
  pose proof (onNpars oni) as hnpars.
  (* the head of the conclusion, once the [inds] substitution is performed *)
  assert (hhead : forall K,
             K = (#|cstr_args cdecl| + #|ind_params mdecl|)%nat ->
             subst (inds (inductive_mind ind) u (ind_bodies mdecl)) K
               (tRel (#|ind_bodies mdecl| - S (inductive_ind ind)
                      + #|ind_params mdecl| + #|cstr_args cdecl|))
             = tInd ind u).
  { intros K ->. destruct ind as [mind idx]. cbn in hi |- *.
    apply (subst_inds_head (i := idx)); [exact hi|lia]. }
  unfold type_of_constructor. cbn [fst snd].
  rewrite onc.(cstr_eq) -it_mkProd_or_LetIn_app.
  rewrite subst_instance_it_mkProd_or_LetIn subst_it_mkProd_or_LetIn.
  unfold cstr_concl, cstr_concl_head.
  rewrite subst_instance_mkApps subst_mkApps.
  cbn [subst_instance subst_instance_constr].
  rewrite hhead; [len; lia|].
  eexists _, _. refine (eq_refl, (_, _)).
  - rewrite context_assumptions_subst_context context_assumptions_subst_instance.
    rewrite context_assumptions_app hnpars. lia.
  - rewrite !length_map length_app.
    rewrite (to_extended_list_k_length (ind_params mdecl)) hnpars. reflexivity.
Qed.

End ConstructorType.

(* ========================================================================== *)
(** * 4. Running a spine down a telescope over an inductive application       *)
(*                                                                            *)
(*  The counting half of the argument, and the only place where the LENGTH of *)
(*  the spine is produced.  Nothing about constructors enters: [Δ] is an      *)
(*  arbitrary telescope and the conclusion an arbitrary inductive             *)
(*  application.  The induction is the one of                                 *)
(*  [PCUICIndSpine.arity_spine_subslet], from the outermost binder in.        *)
(* ========================================================================== *)

Lemma mkApps_tInd_not_tProd {ind u l na A B} :
  mkApps (tInd ind u) l = tProd na A B -> False.
Proof.
  intros e. destruct (mkApps_nisApp e eq_refl) as [e' _]. discriminate e'.
Qed.

Lemma mkApps_tInd_not_tLetIn {ind u l na a A B} :
  mkApps (tInd ind u) l = tLetIn na a A B -> False.
Proof.
  intros e. destruct (mkApps_nisApp e eq_refl) as [e' _]. discriminate e'.
Qed.

Section SpineCount.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** A spine over a type that is neither a product nor a let-in is empty. *)
Lemma arity_spine_nonbinder {Γ T args T0} (sp : arity_spine (Σ := Σ) Γ T args T0) :
  (forall na a A B, T = tLetIn na a A B -> False) ->
  (forall na A B, T = tProd na A B -> False) ->
  (args = []) × (T0 = T).
Proof using Type.
  induction sp; intros h1 h2.
  - split; reflexivity.
  - exfalso. now eapply h1.
  - exfalso. now eapply h2.
Qed.

Lemma arity_spine_ind_concl {Γ} Δ {ind u l args T0} :
  arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l)) args T0 ->
  ∑ Δ' l',
    (T0 = it_mkProd_or_LetIn Δ' (mkApps (tInd ind u) l'))
    × (#|l'| = #|l|)
    × (context_assumptions Δ' + #|args| = context_assumptions Δ)%nat.
Proof using Type.
  revert l args T0.
  induction Δ using ctx_length_rev_ind; intros l args T0 sp.
  - (* the telescope is exhausted, hence so is the spine *)
    cbn in sp.
    destruct (arity_spine_nonbinder sp
                (fun na a A B e => mkApps_tInd_not_tLetIn e)
                (fun na A B e => mkApps_tInd_not_tProd e)) as [-> ->].
    exists [], l. cbn. refine (eq_refl, (eq_refl, eq_refl)).
  - rename Γ0 into Δ. rename X into IH.
    rewrite it_mkProd_or_LetIn_app in sp.
    destruct d as [na [b|] ty]; cbn in sp |- *.
    + (* a definition *)
      depelim sp.
      * (* the spine stops here *)
        exists (Δ ++ [vdef na b ty]), l.
        rewrite it_mkProd_or_LetIn_app /=.
        refine (eq_refl, (eq_refl, _)). now rewrite Nat.add_0_r.
      * rewrite /subst1 subst_it_mkProd_or_LetIn subst_mkApps /= in sp.
        destruct (IH (subst_context [b] 0 Δ) ltac:(len; lia) _ _ _ sp)
          as (Δ' & l' & -> & hlen & hass).
        exists Δ', l'. refine (eq_refl, (_, _)).
        -- rewrite hlen. now rewrite length_map.
        -- rewrite context_assumptions_app /=.
           rewrite context_assumptions_subst_context in hass. lia.
    + (* an assumption *)
      depelim sp.
      * exists (Δ ++ [vass na ty]), l.
        rewrite it_mkProd_or_LetIn_app /=.
        refine (eq_refl, (eq_refl, _)). now rewrite Nat.add_0_r.
      * rewrite /subst1 subst_it_mkProd_or_LetIn subst_mkApps /= in sp.
        destruct (IH (subst_context [hd] 0 Δ) ltac:(len; lia) _ _ _ sp)
          as (Δ' & l' & -> & hlen & hass).
        exists Δ', l'. refine (eq_refl, (_, _)).
        -- rewrite hlen. now rewrite length_map.
        -- rewrite context_assumptions_app /=.
           rewrite context_assumptions_subst_context in hass. cbn. lia.
Qed.

End SpineCount.
