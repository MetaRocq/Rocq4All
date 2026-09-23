(* Distributed under the terms of the MIT license. *)
(** The projected argument of a constructor application, inside the proof of
    endpoint typing.

    [cumul_proj] carries the typing of the whole projection
    [tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args)] as its only premise,
    and endpoint typing has to type the projected argument at the same type.
    Two inversions stand between the two, and both are bounded by that
    premise's [typing_size'], which is under the node's
    [PCUICCumulSize.cumul_size]:

    - the projection's own, which reads the scrutinee's typing at an applied
      inductive off the derivation. That one needs no endpoint typing at all,
      only the size bookkeeping PCUICIotaTyping.inversion_Proj does not carry;
    - the constructor application's, which is
      PCUICBoundedConstructSpine.construct_spine_of_typing, exactly as for
      relevant iota.

    What comes out is the projected argument typed at the constructor's
    DECLARED field type, under the preceding arguments. That is the first of
    the two obstacles COMPLETENESS_PLAN.md section 3b records, and the bounded
    construct spine removes it. The second, identifying that type with the
    stored [proj_type], which is the same type under the preceding
    PROJECTIONS, is not addressed here. *)

From Stdlib Require Import ssreflect ssrbool.
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICCumulSize PCUICEquality
  PCUICContextSubst PCUICSubslet PCUICSubstitution PCUICClosed
  PCUICSigmaCalculus PCUICCasePredicate
  PCUICValidity PCUICValidityCase PCUICValidityCtor PCUICValidityProj
  PCUICProjTypeValid
  PCUICWfUniverses PCUICClosedTyp PCUICSortRelevance PCUICTypeJoin
  PCUICIndSpine PCUICInjectivity PCUICBoundedEndpoint PCUICSortedInjectivity
  PCUICSortedTelescope PCUICConstructSpine PCUICBoundedConstructSpine
  PCUICBoundedIota PCUICIotaTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainProdInj
  PCUICAlgoConvCompleteness.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

(* ========================================================================== *)
(** * 1. A spine either exhausts its telescope or stops at a product          *)
(* ========================================================================== *)

Section SpineSplit.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** [PCUICBoundedIota.arity_spine_ass_concl] takes the length equation as a
    premise, which the iota rule supplies and [cumul_proj] does not. This is
    what replaces it: a spine over a LET-FREE telescope with a rigid
    conclusion either consumed every binder, or it stopped early and what it
    landed at is still a product. The second alternative is refuted by
    no-confusion at the call site, where the residual type is known to convert
    to an applied inductive. *)
Lemma arity_spine_ass_split {Γ} Δ {C args T0} :
  assumption_context Δ -> rigid_concl C ->
  arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ C) args T0 ->
  (#|args| = context_assumptions Δ) + (∑ na A B, T0 = tProd na A B).
Proof using Type.
  revert C args T0.
  induction Δ using PCUICInduction.ctx_length_rev_ind;
    intros C args T0 hass rc sp.
  - cbn in sp.
    destruct (arity_spine_nonbinder sp
                (fun na a A B e => rigid_concl_not_tLetIn rc na a A B e)
                (fun na A B e => rigid_concl_not_tProd rc na A B e)) as [-> _].
    left. reflexivity.
  - rename Γ0 into Δ. rename X into IH.
    rw it_mkProd_or_LetIn_app in sp.
    destruct (assumption_context_app _ _ hass) as [hassΔ hassd].
    destruct d as [na [b|] ty]; cbn in sp |- *.
    + exfalso. inversion hassd.
    + depelim sp.
      * right. exists na, ty, (it_mkProd_or_LetIn Δ C). reflexivity.
      * rw /subst1 subst_it_mkProd_or_LetIn Nat.add_0_r in sp.
        destruct (IH (subst_context [hd] 0 Δ)
                    ltac:(now rw subst_context_length)
                    (subst [hd] #|Δ| C) tl T0
                    (assumption_context_subst_ctx _ _ _ hassΔ)
                    (rigid_concl_subst rc _ _) sp) as [hlen|hprod].
        -- left. cbn. rw context_assumptions_app /=.
           rw context_assumptions_subst_context in hlen. lia.
        -- right. exact hprod.
Qed.

End SpineSplit.

(* ========================================================================== *)
(** * 2. Inverting a projection, with the size                                *)
(* ========================================================================== *)

Section ProjInversionBelow.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** PCUICIotaTyping.inversion_Proj, with the scrutinee's typing measured
    against the derivation it was read off. Only [type_Proj] and [type_Cumul]
    conclude at a [tProj] subject, and in both the scrutinee's typing is a
    SUB-DERIVATION, so it stays under any bound the whole derivation is under.

    The recursion is on [typing_size'] rather than through [depind], for the
    same reason as in PCUICBoundedConstructSpine.v: the size is the point. *)
Lemma inversion_Proj_bounded {m : nat} :
  forall Γ t T (d : Σ ;;; Γ |- t : T), typing_size' d <= m ->
  forall (pr : projection) c, t = tProj pr c ->
  ∑ u mdecl idecl cdecl pdecl args
    (dc : Σ ;;; Γ |- c : mkApps (tInd pr.(proj_ind) u) args),
    declared_projection Σ pr mdecl idecl cdecl pdecl
    × (typing_size' dc < typing_size' d)
    × (#|args| = ind_npars mdecl)
    × (∑ s, Σ ;;; Γ |- subst0 (c :: List.rev args) pdecl.(proj_type)@[u]
              : tSort s)
    × (forall t', Σ ;;; Γ |- t' : subst0 (c :: List.rev args) pdecl.(proj_type)@[u] ->
                  Σ ;;; Γ |- t' : T).
Proof using wfΣ.
  induction m as [m IHm] using Wf_nat.lt_wf_rect.
  intros Γ t T d hm pr c heq.
  depelim d; try solve [exfalso; discriminate heq].
  1:{ (* type_Proj *)
      noconf heq.
      exists u, mdecl, idecl, cdecl, pdecl, args, d2.
      split; [exact d1|].
      split; [cbn; lia|].
      split; [exact e|].
      split; [exists s; exact d3|].
      intros t' ht'. exact ht'. }
  (* type_Cumul *)
  unshelve epose proof
    (ih := IHm (typing_size' d1) _ Γ _ _ d1 (le_n _) pr c0 heq).
  1: cbn in hm |- *; lia.
  destruct ih as (u & mdecl & idecl & cdecl & pdecl & args & dc &
                  hdecl & hlt & hlen & hsort & hret).
  exists u, mdecl, idecl, cdecl, pdecl, args, dc.
  split; [exact hdecl|].
  split; [cbn; lia|].
  split; [exact hlen|].
  split; [exact hsort|].
  intros t' ht'. eapply type_Cumul; [exact (hret _ ht')|exact d2|exact c].
Qed.

(** The form a case of [cumul_typing] uses: the rule hands it the projection's
    typing, and everything the inversion returns stays under the same bound. *)
Corollary inversion_Proj_below {n} {Γ} {pr : projection} {c T}
    (d : Σ ;;; Γ |- tProj pr c : T) :
  typing_size' d < n ->
  ∑ u mdecl idecl cdecl pdecl args
    (dc : Σ ;;; Γ |- c : mkApps (tInd pr.(proj_ind) u) args),
    declared_projection Σ pr mdecl idecl cdecl pdecl
    × (typing_size' dc < n)
    × (#|args| = ind_npars mdecl)
    × (∑ s, Σ ;;; Γ |- subst0 (c :: List.rev args) pdecl.(proj_type)@[u]
              : tSort s)
    × (forall t', Σ ;;; Γ |- t' : subst0 (c :: List.rev args) pdecl.(proj_type)@[u] ->
                  Σ ;;; Γ |- t' : T).
Proof using wfΣ.
  intro hn.
  destruct (inversion_Proj_bounded (m := typing_size' d) Γ _ T d (le_n _)
              pr c eq_refl)
    as (u & mdecl & idecl & cdecl & pdecl & args & dc &
        hdecl & hlt & hlen & hsort & hret).
  exists u, mdecl, idecl, cdecl, pdecl, args, dc.
  split; [exact hdecl|].
  split; [lia|].
  split; [exact hlen|].
  split; [exact hsort|].
  exact hret.
Qed.

End ProjInversionBelow.

(* ========================================================================== *)
(** * 3. The projected argument, at its declared field type                   *)
(* ========================================================================== *)

Section BoundedProj.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hSorts : SortCoherence Σ) (hInj : SortedTypeCtorInjStatement Σ).
Context (hIndLF : ind_telescope_let_free Σ) (hCtorLF : ctor_args_let_free Σ).

(** The length premise the iota rule carries and [cumul_proj] does not.

    A constructor application typed at an APPLIED INDUCTIVE has consumed its
    whole telescope: had it stopped early, the type it landed at would still
    be a product, and a product does not convert to an applied inductive. *)
Theorem construct_args_length_below {n} (gaps : GapsBelow Σ n)
    {Γ ind k u puinst args iargs mdecl idecl cdecl}
    (d : Σ ;;; Γ |- mkApps (tConstruct ind k u) args
                  : mkApps (tInd ind puinst) iargs) :
  typing_size' d < n ->
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  #|args| = (ind_npars mdecl + context_assumptions (cstr_args cdecl))%nat.
Proof using wfΣ hSorts hInj hIndLF hCtorLF.
  intros hn declc.
  destruct (construct_spine_of_typing hSorts hInj gaps d hn)
    as (mdecl' & idecl' & cdecl' & T0 & sT0 & declc' & cu & sp & hsc).
  destruct (declared_constructor_uniq declc' declc) as [<- [<- <-]].
  destruct (type_of_constructor_shape (u := u) declc)
    as (Δ & l & heq & hcount & _ & _ & hΔ & _).
  rw heq in sp.
  assert (hass : assumption_context Δ)
    by (rw hΔ; exact (ctor_telescope_assumption hIndLF hCtorLF declc)).
  destruct (arity_spine_ass_split Δ hass (rigid_concl_ind ind u l) sp)
    as [hlen|(na & A & B & e)].
  - rw hlen. exact hcount.
  - exfalso. subst T0.
    pose proof (hsy := sconv_sym hsc).
    exact (sno_conf_ind_prod hInj (sconv_left hsy) (sconv_right hsy)
             (sconv_conv hsy)).
Qed.

(** The projected argument, at the constructor's DECLARED field type.

    The declaration it is read at is the [j]-th constructor argument counted
    from the INSIDE, which is the one the [on_projection] invariant stores the
    [j]-th projection's type from; under [ctor_args_let_free] the smashing
    that invariant applies to the argument context is the identity, so the two
    lookups agree on the nose.

    What the type carries is the difference this does not close: the preceding
    arguments have been substituted for the preceding binders, where
    [pdecl.(proj_type)] has the preceding PROJECTIONS of the scrutinee
    substituted instead. *)
Theorem proj_field_typing_below {n} (gaps : GapsBelow Σ n)
    {Γ ind u puinst args iargs mdecl idecl cdecl j arg}
    (d : Σ ;;; Γ |- mkApps (tConstruct ind 0 u) args
                  : mkApps (tInd ind puinst) iargs) :
  typing_size' d < n ->
  declared_constructor Σ (ind, 0) mdecl idecl cdecl ->
  nth_error args (ind_npars mdecl + j) = Some arg ->
  ∑ fdecl,
    nth_error (cstr_args cdecl) (context_assumptions (cstr_args cdecl) - S j)
      = Some fdecl
    × (Σ ;;; Γ |- arg
         : subst0 (List.rev (firstn (ind_npars mdecl + j) args))
             (subst (inds (inductive_mind ind) u (ind_bodies mdecl))
                (#|ind_params mdecl| + j)
                (subst_instance u (decl_type fdecl)))).
Proof using wfΣ hSorts hInj hIndLF hCtorLF.
  intros hn declc hnth.
  pose proof (hargs := construct_args_length_below gaps d hn declc).
  destruct (construct_at_ind_below hSorts hInj hIndLF hCtorLF gaps d hn declc
              hargs)
    as (sub & l & s0 & cu & heq & hsp & hlenl & hcs & hsub & hcmp & hspine
        & hpars & hidx & _).
  pose proof (hassT := ctor_telescope_assumption hIndLF hCtorLF (u := u) declc).
  pose proof (hassA := hCtorLF _ _ _ _ _ declc).
  pose proof (hassP := ind_params_let_free_of_telescope hIndLF _ _ _
                         (proj1 declc)).
  pose proof (ea := assumption_context_len hassA).
  pose proof (ep := assumption_context_len hassP).
  destruct (PCUICWeakeningEnvTyp.on_declared_inductive (proj1 declc))
    as [oni _].
  pose proof (enp := onNpars oni).
  assert (hjlt : j < context_assumptions (cstr_args cdecl)).
  { apply nth_error_Some_length in hnth. lia. }
  (* the telescope is let-free, so the smashing is the identity *)
  rw (smash_context_assumption_context _ hassT []) in hsub.
  cbn [List.app] in hsub.
  (* the declaration the [j]-th projection is read off *)
  assert (hfd : ∑ fdecl, nth_error (cstr_args cdecl)
                           (context_assumptions (cstr_args cdecl) - S j)
                         = Some fdecl).
  { destruct (nth_error (cstr_args cdecl)
                (context_assumptions (cstr_args cdecl) - S j)) as [fd|] eqn:e.
    - exists fd; reflexivity.
    - exfalso. apply nth_error_None in e. lia. }
  destruct hfd as [fdecl hfdecl].
  exists fdecl.
  split; [exact hfdecl|].
  (* the same declaration, as the constructor's telescope carries it *)
  assert (hnthT : nth_error (ctor_telescope ind mdecl cdecl u)
                    (context_assumptions (cstr_args cdecl) - S j)
                = Some (subst_decl
                          (inds (inductive_mind ind) u (ind_bodies mdecl))
                          (#|ind_params mdecl| + j)
                          (map_decl (subst_instance u) fdecl))).
  { rw /ctor_telescope nth_error_subst_context.
    rw PCUICUnivSubstitutionConv.subst_instance_app_ctx.
    rw nth_error_app_lt; [len; lia|].
    rw nth_error_map hfdecl /=.
    f_equal. f_equal. len. }
  (* and the argument sitting at that entry of the substitution *)
  destruct (subslet_nth_error hsub hnthT) as (t & hnthr & ht & _).
  cbn in ht.
  assert (et : t = arg).
  { rw (nth_error_rev_inv args) in hnthr; [len; lia|].
    rw hargs in hnthr.
    replace (ind_npars mdecl + context_assumptions (cstr_args cdecl) -
             S (context_assumptions (cstr_args cdecl) - S j))%nat
      with (ind_npars mdecl + j)%nat in hnthr by lia.
    rw hnth in hnthr. now noconf hnthr. }
  subst t.
  assert (esk : skipn (S (context_assumptions (cstr_args cdecl) - S j))
                  (List.rev args)
              = List.rev (firstn (ind_npars mdecl + j) args)).
  { rw skipn_rev. f_equal. f_equal. lia. }
  rw esk in ht. exact ht.
Qed.

End BoundedProj.

(* ========================================================================== *)
(** * 4. What each preceding projection contributes                           *)
(* ========================================================================== *)

Section ProjStep.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The parameter substitution of PCUICValidityProj.v. It is a theorem there
    ([PCUICValidityFull]'s [deep_ind_params_subslet]), and it is taken as a
    hypothesis here for the same reason PCUICValidityProj.v takes it: nothing
    below this line needs its proof, and the two proofs of it live downstream. *)
Context (hIndParams : IndParamsStatement (Σ := Σ)).

(** A projection of a value of the record type is typed at the stored
    projection type, instantiated by that value and the parameters. This is
    [type_Proj] with its sorting premise discharged by
    PCUICValidityProj.validity_Proj; nothing here is new, and it is stated so
    that the step below can be read off it. *)
Theorem proj_typed {Γ} {pr : projection} {c u args mdecl idecl cdecl pdecl} :
  declared_projection Σ pr mdecl idecl cdecl pdecl ->
  Σ ;;; Γ |- c : mkApps (tInd pr.(proj_ind) u) args ->
  #|args| = ind_npars mdecl ->
  Σ ;;; Γ |- tProj pr c : subst0 (c :: List.rev args) pdecl.(proj_type)@[u].
Proof using wfΣ hIndParams.
  intros hd hc hlen.
  destruct (validity_Proj (Σ := Σ) projection_type_valid hIndParams
              (typing_wf_local hc) hd hc hlen) as (_ & s & hs & _).
  exact (type_Proj Σ Γ pr c u mdecl idecl cdecl pdecl args s hd hc hlen hs).
Qed.

(** Why identifying the constructor's field types with the stored projection
    types is an INDUCTION on the projection index and not a circle.

    COMPLETENESS_PLAN.md section 3b records the second obstacle as follows:
    the type the constructor spine gives the projected argument mentions the
    PRECEDING ARGUMENTS, while [pdecl.(proj_type)] mentions the preceding
    PROJECTIONS of the scrutinee, and moving between the two is rule
    [cumul_proj], whose right endpoint is what is being typed.

    It is a circle only if the projection whose conversion is used is the one
    being typed. It is not: the substitution at index [j] mentions the
    projections at indices strictly below [j]. This is that conversion, at any
    index, and it costs nothing beyond the typing above: the rule's only
    premise is the projection's own typing, which [proj_typed] supplies from
    the scrutinee's. What a caller must bring is the typing of the ARGUMENT at
    the same type, so that the conversion has both ends typed and can carry a
    term or a type along; at index [j] that is the statement of the induction
    at every index below [j]. *)
Theorem proj_step_conv {Γ} {pr : projection} {uc cargs u args mdecl idecl cdecl
                        pdecl a} :
  declared_projection Σ pr mdecl idecl cdecl pdecl ->
  Σ ;;; Γ |- mkApps (tConstruct pr.(proj_ind) 0 uc) cargs
           : mkApps (tInd pr.(proj_ind) u) args ->
  #|args| = ind_npars mdecl ->
  nth_error cargs (pr.(proj_npars) + pr.(proj_arg)) = Some a ->
  cumulSpec0 typing Σ Γ Conv
    (tProj pr (mkApps (tConstruct pr.(proj_ind) 0 uc) cargs)) a
    (subst0 (mkApps (tConstruct pr.(proj_ind) 0 uc) cargs :: List.rev args)
       pdecl.(proj_type)@[u]).
Proof using wfΣ hIndParams.
  intros hd hc hlen hnth.
  exact (cumul_proj typing Σ Γ Conv pr cargs uc a _
           (proj_typed hd hc hlen) hnth).
Qed.

End ProjStep.
