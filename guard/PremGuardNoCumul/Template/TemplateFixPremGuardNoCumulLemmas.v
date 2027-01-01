(* Distributed under the terms of the MIT license. *)
From MetaRocq.SafeChecker Require
  PCUICConversionCongruence PCUICRaiseInterpolation PCUICRaiseLift PCUICSafeConversionElChains
  TemplateAnnotationDerivation TemplateAnnotationSearch TemplateBidirectional TemplateCaseTyping
  TemplateConversion TemplateConversionBinderNames TemplateConversionCumul
  TemplateConversionCumulSound TemplateConversionEnvironmentModel TemplateConversionFoundations
  TemplateConversionSimulations TemplateConversionSplitTypes TemplateConversionTwoContexts
  TemplateConversionVerdicts TemplateDirectCheck TemplateDirectCheckApplication
  TemplateDirectCheckApplicationTrace TemplateDirectCheckEliminations TemplateDirectCheckTrace
  TemplateDirectConversionModel TemplateDirectDeclarationCheck TemplateDirectInductiveCorrectness
  TemplateDirectUniverseLevels TemplateGuardSpecification TemplateRecursiveTyping
  TemplateRecursiveWellformed TemplateStaged.
From Equations.Prop Require
  DepElim.
From MetaRocq.PCUIC.Typing Require
  PCUICContextConversionTyp PCUICRenameTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC Require
  PCUICAlphaAdmissible PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICAnnotatedTerm
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotationSkeleton PCUICAst
  PCUICAstUtils PCUICCaseInstantiation PCUICCases PCUICClosed PCUICClosedTyp PCUICContextSubst
  PCUICConversionBoundary PCUICConversionChain PCUICCumulativitySpec PCUICEquality
  PCUICEraseAnnotations PCUICGlobalEnv PCUICGuardSpecification PCUICInduction PCUICInductiveRenaming
  PCUICLiftSubst PCUICNamelessDef PCUICOnFreeVars PCUICPrimitive PCUICPrimitiveFree
  PCUICRecursionSyntax PCUICReflect PCUICRenameTyp PCUICSigmaCalculus PCUICSubslet PCUICSubstCongr
  PCUICSubstitution PCUICTyping PCUICUnivSubst PCUICWfUniverses.
From MetaRocq.Utils Require
  utils.
From MetaRocq.Common Require
  BasicAst Kernames Reflect Universes config.
From MetaRocq.Template Require
  Ast AstUtils TemplateBasicAst.
From MetaRocq.PCUIC.ElimGuard Require
  PCUICFixElimGuardCorrect.
From MetaRocq.PCUIC.PremGuardNoCumul Require
  PCUICFixPremGuardNoCumul PCUICFixPremGuardNoCumulCorrect PCUICFixPremGuardNoCumulLemmas.
From MetaRocq.PCUIC.SyntacticPositivity Require
  PCUICSyntacticPositivityEliminators PCUICSyntacticPositivityUniformParameters
  PCUICSyntacticPositivityUniformParametersLemmas.
From MetaRocq.PCUIC.Conversion Require
  PCUICAlphaCase PCUICArityRaise PCUICChainCollapse PCUICClosedConv PCUICComputationalNormalSound
  PCUICContextSelfInstantiation PCUICErasureNormalDeterminism PCUICFixArgumentRelevance
  PCUICNormalCertificate PCUICNormalComparisonInduction PCUICNormalInjectivity PCUICNormalSound
  PCUICOnFreeVarsConv PCUICOnFreeVarsSpec PCUICRaiseJoin.
From MetaRocq.UntypedSafeChecker Require
  UntypedSpineNormal.
From MetaRocq.SafeChecker.GuardChecker Require
  PCUICFixShape PCUICFixShapeNameless TemplateStructuralGuard TemplateStructuralGuardTyping.
From Partial Require
  Partial Util.
From Stdlib Require
  Lia ssrbool ssreflect.
From MetaRocq.TemplatePCUIC Require
  PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.SafeChecker.SyntacticPositivity Require
  TemplateSyntacticPositivityEliminatorsCorrect.
From MetaRocq.SafeChecker.PremGuardNoCumul Require
  TemplateFixPremGuardNoCumul.
From MetaRocq.SafeChecker.ElimGuard Require
  TemplateFixElimGuard TemplateFixElimGuardCorrect.
From Equations Require
  Equations.

(** * Guardedness under substitution and reduction *)

Module BodyGuard.

Import TemplateAnnotationDerivation.
(** Restricted Template PremGuard correspondence on the original
    reconstruction. The source cast check supplies hypotheses for the
    placement of lifts and the guardedness of stored annotations. *)
Import DepElim.
Import PCUICContextConversionTyp.
Import PCUICSubstCongr.
Import utils.
Import config BasicAst Universes.

Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotationSkeleton PCUICGuardSpecification
  PCUICNamelessDef PCUICAstUtils PCUICEquality PCUICInduction PCUICWfUniverses PCUICOnFreeVars
  PCUICSigmaCalculus PCUICConversionChain PCUICLiftSubst.

Import Kernames.



Import PCUICContextSelfInstantiation PCUICFixArgumentRelevance PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICChainCollapse
  PCUICErasureNormalDeterminism PCUICOnFreeVarsConv PCUICClosedConv PCUICAlphaCase PCUICNormalSound
  PCUICArityRaise PCUICRaiseJoin PCUICComputationalNormalSound PCUICOnFreeVarsSpec.
Import PCUICAlphaAdmissible PCUICConversionBoundary PCUICRecursionSyntax.
Import TemplateStaged TemplateConversion TemplateDirectCheck TemplateDirectUniverseLevels
  TemplateDirectCheckEliminations TemplateDirectConversionModel TemplateDirectInductiveCorrectness
  TemplateConversionFoundations TemplateConversionTwoContexts TemplateGuardSpecification
  TemplateRecursiveWellformed TemplateDirectDeclarationCheck TemplateConversionSimulations.
Import PCUICSafeConversionElChains.

Import PCUICRaiseInterpolation TemplateConversionCumul TemplateConversionCumulSound
  TemplateConversionSplitTypes TemplateConversionVerdicts.


Import TemplateStructuralGuard TemplateStructuralGuardTyping.
Import TemplateRecursiveTyping TemplateConversionEnvironmentModel TemplateDirectCheckApplication.


Import Util Partial.
Import ssreflect ssrbool Lia.

Import PCUICEnvironment TemplateConversionContexts TemplateBidirectional.
Import PCUICPrimitive PCUICCases PCUICClosed PCUICClosedTyp PCUICUnivSubst PCUICContextSubst
  PCUICAnnotatedSpine PCUICGlobalEnv PCUICRenameTyp PCUICAnnotatedTypingUnique PCUICSubstitution
  PCUICAnnotatedCumulTyping PCUICSubslet PCUICAnnotatedTypingBoundary PCUICInductiveRenaming
  PCUICEraseAnnotations.
Import Reflect.
Import PCUICFixShape PCUICFixShapeNameless.
Import PCUICToTemplate TemplateSyntaxEquality.
Module P := PCUICFixPremGuardNoCumul.
Module R := TemplateAnnotationDerivation.


Module FieldSpines := TemplateSyntacticPositivityEliminatorsCorrect.Coincide.

Import TemplateFixPremGuardNoCumul.
Import TemplateConversionBinderNames.


Set Default Goal Selector "!".

Module Uniform := PCUICSyntacticPositivityUniformParameters.
Module Descent := PCUICFixPremGuardNoCumulLemmas.Descent.

(** A cached type with no free references to the mutual block passes
    the annotation traversal, even when it mentions local binders. *)
Lemma annotation_without_recursive_references nfix defs fixed Δ annotation spine :
  on_free_vars (fun i => (i <? #|Δ|) || (#|Δ| + nfix <=? i)) annotation ->
  P.check_annotated_body nfix defs fixed Δ annotation spine = true.
Proof.
  intros scoped.
  pose (outside i := (i <? #|Δ|) || (#|Δ| + nfix <=? i)).
  pose (rename_away i := if outside i then i else #|Δ| + nfix).
  have no_recursive_binder : Descent.guard_outside_window #|Δ| nfix rename_away.
  { intros i. unfold rename_away, outside.
    case e: (_ || _); [|right; reflexivity].
    move/orP: e => [/Nat.ltb_lt below | /Nat.leb_le above]; tauto. }
  have same : rename rename_away annotation = annotation.
  { transitivity (rename ren_id annotation); [|exact (rename_ren_id annotation)].
    eapply (rename_ext_cond outside); [|exact scoped].
    intros i outside_i. unfold rename_away. now rw outside_i. }
  rw -same. now eapply PCUICFixPremGuardNoCumulLemmas.Body.check_annotated_body_outside.
Qed.

(** Extra arguments do not affect a call that already supplies its
    structural argument. The application rule checks each extra
    argument's term and annotations separately. *)
Local Lemma check_recursive_call_app Δ fixed rarg spine arguments :
  P.check_recursive_call Δ fixed rarg spine = true ->
  P.check_recursive_call Δ fixed rarg (spine ++ arguments) = true.
Proof.
  unfold P.check_recursive_call.
  destruct (nth_error spine rarg) as [structural|] eqn:found; [|discriminate].
  have inside : rarg < #|spine| by apply nth_error_Some; rw found; discriminate.
  rw nth_error_app1 // found.
  move/andP => [fixed_ok descent]. apply/andP. split; [|exact descent].
  unfold P.check_fixed_prefix in *.
  apply forallb_forall. intros j occurs.
  have ok := (proj1 (forallb_forall _ _) fixed_ok j occurs).
  destruct (nth_error spine j) as [t|] eqn:position; [|discriminate].
  have bound : j < #|spine| by apply nth_error_Some; rw position; discriminate.
  now rw nth_error_app1 // position.
Qed.

Lemma check_annotated_body_extend_spine nfix defs fixed t Δ spine arguments :
  P.check_annotated_body nfix defs fixed Δ t spine = true ->
  P.check_annotated_body nfix defs fixed Δ t (spine ++ arguments) = true.
Proof.
  induction t in spine |- *; cbn [P.check_annotated_body]; try easy.
  - destruct (P.is_fix_struct nfix defs Δ n); [apply check_recursive_call_app|easy].
  - move/andP => [argument function]. apply/andP. split; [exact argument|].
    exact (IHt3 _ function).
Qed.

(** Removing an ordinary binder above the recursive context shifts
    addresses in the recursive window by one and preserves the member
    and its structural-argument position. *)
Local Lemma is_fix_struct_remove_binder nfix defs
    (inner inner' outer : P.subterm_context) binder index :
  #|inner| = #|inner'| ->
  #|inner| < index ->
  P.is_fix_struct nfix defs (inner' ++ outer) (index - 1) =
  P.is_fix_struct nfix defs (inner ++ (binder, P.NotSubterm) :: outer) index.
Proof.
  intros same shorter.
  unfold P.is_fix_struct. rw !length_app -same. cbn [length].
  have lower :
    ((#|inner| + #|outer|) <=? index - 1) =
    ((#|inner| + S #|outer|) <=? index).
  { destruct (Nat.leb_spec (#|inner| + #|outer|) (index - 1)),
      (Nat.leb_spec (#|inner| + S #|outer|) index); try reflexivity; lia. }
  have upper :
    ((index - 1) <? (#|inner| + #|outer| + nfix)) =
    (index <? (#|inner| + S #|outer| + nfix)).
  { destruct (Nat.ltb_spec (index - 1) (#|inner| + #|outer| + nfix)),
      (Nat.ltb_spec index (#|inner| + S #|outer| + nfix)); try reflexivity; lia. }
  have member : index - 1 - (#|inner| + #|outer|) =
    index - (#|inner| + S #|outer|) by lia.
  now rw lower upper member.
Qed.

(** Substituting an ordinary binder inside the fixed arguments shifts
    each fixed variable by one. The replacement cannot affect them. *)
Lemma check_fixed_prefix_subst_local newer_binders older_binders nfixed args replacement :
  nfixed <= older_binders ->
  P.check_fixed_prefix (newer_binders + S older_binders) nfixed args = true ->
  P.check_fixed_prefix (newer_binders + older_binders) nfixed
    (map (subst [replacement] newer_binders) args) = true.
Proof.
  unfold P.check_fixed_prefix.
  intros within_prefix checked.
  apply forallb_forall. intros j position.
  have fixed_argument := (proj1 (forallb_forall _ _) checked j position).
  apply in_seq in position.
  rw nth_error_map.
  destruct (nth_error args j) as [argument|]; [|discriminate].
  destruct argument; try discriminate fixed_argument.
  apply eqb_eq in fixed_argument. subst n.
  cbn [option_map].
  have outside : newer_binders + S older_binders - S j >= newer_binders + 1 by lia.
  rw (subst_rel_gt [replacement] (newer_binders + S older_binders - S j) newer_binders outside).
  have index : newer_binders + S older_binders - S j - 1 = newer_binders + older_binders - S j by lia.
  cbn [length]. now rw index eqb_refl.
Qed.

Lemma direct_subterm_spec_subst_nonsubterm inner inner' binder outer replacement argument :
  map snd inner = map snd inner' ->
  P.direct_subterm_spec (inner ++ (binder, P.NotSubterm) :: outer) argument = P.StrictSubterm ->
  P.direct_subterm_spec (inner' ++ outer) (subst [replacement] #|inner| argument) = P.StrictSubterm.
Proof.
  intros tags.
  have target_tags : map snd (inner ++ outer) = map snd (inner' ++ outer)
    by now rw !map_app tags.
  rw -(PCUICFixPremGuardNoCumulLemmas.Body.direct_subterm_spec_context _ _ _ target_tags).
  clear inner' tags target_tags.
  induction argument; cbn [P.direct_subterm_spec]; intros strict; try discriminate.
  - destruct (lt_eq_lt_dec n #|inner|) as [[before|same]|after].
    + rw (subst_rel_lt _ _ _ before).
      cbn [P.direct_subterm_spec].
      rw (nth_error_app_lt _ _ _ before).
      now rw (nth_error_app_lt _ _ _ before) in strict.
    + subst n. rw (nth_error_app_ge _ _ _ (Nat.le_refl _)) in strict.
      replace (#|inner| - #|inner|) with 0 in strict by lia. discriminate.
    + have outside : n >= #|inner| + #|[replacement]| by cbn; lia.
      rw (subst_rel_gt [replacement] n #|inner| outside).
      cbn [P.direct_subterm_spec List.length].
      have shifted : #|inner| <= n - 1 by lia.
      rw (nth_error_app_ge _ _ _ shifted).
      have bound : #|inner| <= n by lia.
      rw (nth_error_app_ge _ _ _ bound) in strict.
      replace (n - #|inner|) with (S (n - 1 - #|inner|)) in strict by lia.
      exact strict.
  - cbn [subst P.direct_subterm_spec]. now apply IHargument3.
Qed.

Local Lemma check_recursive_call_subst_local fixed rarg
    (inner inner' outer : P.subterm_context) binder replacement spine :
  map snd inner = map snd inner' ->
  fixed <= #|outer| ->
  P.check_recursive_call (inner ++ (binder, P.NotSubterm) :: outer)
    fixed rarg spine = true ->
  P.check_recursive_call (inner' ++ outer) fixed rarg
    (map (subst [replacement] #|inner|) spine) = true.
Proof.
  intros tags fixed_inside checked.
  have inner_length := Descent.context_tags_length _ _ tags.
  unfold P.check_recursive_call in *.
  rw nth_error_map.
  destruct (nth_error spine rarg) as [argument|]; [|discriminate].
  move/andP: checked => [fixed_ok descent].
  apply/andP. split.
  - rw length_app /= in fixed_ok. rw length_app -inner_length.
    have transported := check_fixed_prefix_subst_local _ _ _ _ replacement fixed_inside fixed_ok.
    exact transported.
  - have smaller : P.direct_subterm_spec (inner ++ (binder, P.NotSubterm) :: outer) argument =
      P.StrictSubterm.
    { destruct (P.direct_subterm_spec _ _) in descent |- *; try discriminate; reflexivity. }
    cbn [fst]. now rw (direct_subterm_spec_subst_nonsubterm _ _ _ _ replacement argument tags smaller).
Qed.

Local Lemma check_annotated_variable_subst_local nfix defs fixed
    (inner inner' outer : P.subterm_context) binder replacement index spine :
  map snd inner = map snd inner' ->
  fixed <= #|outer| ->
  P.check_annotated_body nfix defs fixed (inner' ++ outer) (lift0 #|inner| replacement) [] = true ->
  P.check_annotated_body nfix defs fixed
    (inner ++ (binder, P.NotSubterm) :: outer) (tRel index) spine = true ->
  P.check_annotated_body nfix defs fixed (inner' ++ outer)
    (subst [replacement] #|inner| (tRel index))
    (map (subst [replacement] #|inner|) spine) = true.
Proof.
  intros tags fixed_inside replacement_ok checked.
  have inner_length := Descent.context_tags_length _ _ tags.
  destruct (Nat.lt_trichotomy index #|inner|) as [before|[same|after]].
  - rw (subst_rel_lt _ _ _ before).
    cbn [P.check_annotated_body]. suffices outside : P.is_fix_struct nfix defs (inner' ++ outer) index = None by now rw outside.
    apply Descent.is_fix_struct_outside. left.
    rw length_app -inner_length. lia.
  - subst index.
    have substituted : subst [replacement] #|inner| (tRel #|inner|) = lift0 #|inner| replacement.
    { eapply (subst_rel_eq _ _ 0); [reflexivity|lia]. }
    rw substituted. change (P.check_annotated_body nfix defs fixed
      (inner' ++ outer) (lift0 #|inner| replacement)
      ([] ++ map (subst [replacement] #|inner|) spine) = true).
    now apply check_annotated_body_extend_spine.
  - have moved : index >= #|inner| + #|[replacement]| by cbn; lia.
    rw (subst_rel_gt _ _ _ moved).
    cbn [length P.check_annotated_body] in checked |- *.
    rw (is_fix_struct_remove_binder nfix defs inner inner' outer binder index inner_length after).
    destruct (P.is_fix_struct _ _ _ _); [|reflexivity].
    exact (check_recursive_call_subst_local fixed n inner inner' outer binder replacement spine tags fixed_inside checked).
Qed.

(** Transport the body check under a substitution acting below the local
    binders. Only the variable case depends on the change of context. *)
Local Lemma check_annotated_body_inst_local nfix defs fixed t
    (base target_base : P.subterm_context) σ :
  (forall inner target index spine, map snd inner = map snd target ->
    P.check_annotated_body nfix defs fixed (inner ++ base) (tRel index) spine = true ->
    P.check_annotated_body nfix defs fixed (target ++ target_base)
      (inst (up #|inner| σ) (tRel index))
      (map (inst (up #|inner| σ)) spine) = true) ->
  forall inner target spine, map snd inner = map snd target ->
  P.check_annotated_body nfix defs fixed (inner ++ base) t spine = true ->
  P.check_annotated_body nfix defs fixed (target ++ target_base)
    (inst (up #|inner| σ) t)
    (map (inst (up #|inner| σ)) spine) = true.
Proof.
  intros variables.
  induction t using term_forall_list_ind; intros inner target spine tags checked.
  all: try solve [eapply variables; eassumption].
  all: cbn [inst P.check_annotated_body] in checked |- *; try exact checked.
  all: rw ?Descent.guard_inst_up_add.
  all: try solve [
    rw forallb_map; apply All_forallb; apply forallb_All in checked;
    eapply All_impl; [exact (All_prod _ _ _ _ X checked)|];
    intros d [[ih_type ih_body] guarded]; cbn [map_def dtype dbody];
    move/andP: guarded => [type_guarded body_guarded]; apply/andP;
    split; [exact (ih_type _ _ [] tags type_guarded)|];
    let new_context := lazymatch goal with
      | |- context [P.check_annotated_body _ _ _ (?prefix ++ _) _ _] => prefix
      end in
    let old_context := lazymatch type of body_guarded with
      | context [P.check_annotated_body _ _ _ (?prefix ++ _) _ _] => prefix
      end in
    have transferred := ih_body (old_context ++ inner) (new_context ++ target) []
      ltac:(now rw !map_app !Descent.tag_context_tags !fix_context_length length_map tags);
    rw -!app_assoc length_app Descent.tag_context_length fix_context_length in transferred;
    rw ?Descent.guard_inst_up_add; exact (transferred body_guarded)].
  - move/andP: checked => [domain codomain].
    apply/andP. split; [exact (IHt1 _ _ [] tags domain)|].
    exact (IHt2 ((vass n sA t1, P.NotSubterm) :: inner)
      ((vass n sA (inst (up #|inner| σ) t1), P.NotSubterm) :: target)
      [] ltac:(now cbn; rw tags) codomain).
  - move/andP: checked => [/andP [domain codomain] body].
    apply/andP. split; [apply/andP; split|].
    + exact (IHt1 _ _ [] tags domain).
    + exact (IHt2 ((vass n sA t1, P.NotSubterm) :: inner)
        ((vass n sA (inst (up #|inner| σ) t1), P.NotSubterm) :: target)
        [] ltac:(now cbn; rw tags) codomain).
    + exact (IHt3 ((vass n sA t1, P.NotSubterm) :: inner)
        ((vass n sA (inst (up #|inner| σ) t1), P.NotSubterm) :: target)
        [] ltac:(now cbn; rw tags) body).
  - move/andP: checked => [/andP [/andP [value domain] codomain] body].
    apply/andP. split; [apply/andP; split; [apply/andP; split|]|].
    + exact (IHt1 _ _ [] tags value).
    + exact (IHt2 _ _ [] tags domain).
    + exact (IHt4 ((vdef n sB t1 t2, P.NotSubterm) :: inner)
        ((vdef n sB (inst (up #|inner| σ) t1)
          (inst (up #|inner| σ) t2), P.NotSubterm) :: target)
        [] ltac:(now cbn; rw tags) codomain).
    + exact (IHt3 ((vdef n sB t1 t2, P.NotSubterm) :: inner)
        ((vdef n sB (inst (up #|inner| σ) t1)
          (inst (up #|inner| σ) t2), P.NotSubterm) :: target)
        [] ltac:(now cbn; rw tags) body).
  - move/andP: checked => [/andP [/andP [domain codomain] argument] fn].
    apply/andP. split; [apply/andP; split; [apply/andP; split|]|].
    + exact (IHt1 _ _ [] tags domain).
    + exact (IHt2 ((vass n sA t1, P.NotSubterm) :: inner)
        ((vass n sA (inst (up #|inner| σ) t1), P.NotSubterm) :: target)
        [] ltac:(now cbn; rw tags) codomain).
    + exact (IHt4 _ _ [] tags argument).
    + exact (IHt3 _ _ (t4 :: spine) tags fn).
  - rw forallb_map. apply All_forallb. apply forallb_All in checked.
    eapply All_impl; [exact (All_prod _ _ _ _ X checked)|].
    intros term [ih guarded]. exact (ih _ _ [] tags guarded).
  - rw forallb_map. apply All_forallb. apply forallb_All in checked.
    eapply All_impl; [exact (All_prod _ _ _ _ X checked)|].
    intros term [ih guarded]. exact (ih _ _ [] tags guarded).
  - destruct X as [parameters [indices [_ predicate]]].
    move/andP: checked => [/andP [/andP [/andP [params indices_ok] subject] result] branches].
    cbn [inst_predicate map_predicate_k map_branch_k pparams pindices pcontext preturn bcontext bbody].
    apply/andP. split; [apply/andP; split; [apply/andP; split; [apply/andP; split|]|]|].
    + rw forallb_map. apply All_forallb. apply forallb_All in params.
      eapply All_impl; [exact (All_prod _ _ _ _ parameters params)|].
      intros parameter [ih guarded]. exact (ih _ _ [] tags guarded).
    + rw forallb_map. apply All_forallb. apply forallb_All in indices_ok.
      eapply All_impl; [exact (All_prod _ _ _ _ indices indices_ok)|].
      intros index [ih guarded]. exact (ih _ _ [] tags guarded).
    + exact (IHt _ _ [] tags subject).
    + have transferred := predicate (P.tag_context P.NotSubterm p.(pcontext) ++ inner)
        (P.tag_context P.NotSubterm p.(pcontext) ++ target) []
        ltac:(now rw !map_app tags).
      rw -!app_assoc length_app Descent.tag_context_length in transferred.
      rw ?Descent.guard_inst_up_add; exact (transferred result).
    + rw forallb_map. apply All_forallb. apply forallb_All in branches.
      eapply All_impl; [exact (All_prod _ _ _ _ X0 branches)|].
      intros branch [[_ ih] guarded].
      cbn [inst_branch map_branch_k bcontext bbody].
      have transferred := ih (P.tag_context P.NotSubterm branch.(bcontext) ++ inner)
        (P.tag_context P.NotSubterm branch.(bcontext) ++ target) []
        ltac:(now rw !map_app tags).
      rw -!app_assoc length_app Descent.tag_context_length in transferred.
      rw ?Descent.guard_inst_up_add; exact (transferred guarded).
  - move/andP: checked => [params subject].
    apply/andP. split; [|exact (IHt _ _ [] tags subject)].
    rw forallb_map. apply All_forallb. apply forallb_All in params.
    eapply All_impl; [exact (All_prod _ _ _ _ X params)|].
    intros parameter [ih guarded]. exact (ih _ _ [] tags guarded).
  - destruct p as [tag []]; cbn in *; try reflexivity.
    destruct a; cbn in *.
    destruct X as [ht [hd hv]].
    move/andP: checked => [/andP [values_guarded default_guarded] type_guarded].
    apply/andP. split; [apply/andP; split|].
    + rw forallb_map. apply All_forallb. apply forallb_All in values_guarded.
      eapply All_impl; [exact (All_prod _ _ _ _ hv values_guarded)|].
      intros value [ih guarded]. exact (ih _ _ [] tags guarded).
    + exact (hd _ _ [] tags default_guarded).
    + exact (ht _ _ [] tags type_guarded).
  - now apply (IHt _ _ [] tags).
  - move/andP: checked => [arity body]. apply/andP. split.
    + exact (IHt1 _ _ [] tags arity).
    + exact (IHt2 _ _ [] tags body).
  - now apply (IHt _ _ [] tags).
Qed.

(** Insert binders inside the fixed prefix. Each fixed variable crosses
    the cutoff and its index increases by the number inserted. *)
Lemma check_fixed_prefix_lift_local newer_binders inserted_binders older_binders nfixed args :
  nfixed <= older_binders ->
  P.check_fixed_prefix (newer_binders + older_binders) nfixed args = true ->
  P.check_fixed_prefix (newer_binders + inserted_binders + older_binders) nfixed
    (map (lift inserted_binders newer_binders) args) = true.
Proof.
  unfold P.check_fixed_prefix.
  intros within_prefix checked.
  apply forallb_forall. intros j position.
  have fixed_argument := (proj1 (forallb_forall _ _) checked j position).
  apply in_seq in position.
  rw nth_error_map.
  destruct (nth_error args j) as [argument|]; [|discriminate].
  destruct argument; try discriminate fixed_argument.
  apply eqb_eq in fixed_argument. subst n.
  cbn [option_map].
  have above_cutoff : newer_binders <= newer_binders + older_binders - S j by lia.
  rw (lift_rel_ge inserted_binders _ _ above_cutoff).
  have shifted_index :
    inserted_binders + (newer_binders + older_binders - S j) =
    newer_binders + inserted_binders + older_binders - S j by lia.
  now rw shifted_index eqb_refl.
Qed.

Lemma direct_subterm_spec_lift_local
    (inner inner' inserted outer : P.subterm_context) argument :
  map snd inner = map snd inner' ->
  P.direct_subterm_spec (inner' ++ inserted ++ outer)
    (lift #|inserted| #|inner| argument) =
  P.direct_subterm_spec (inner ++ outer) argument.
Proof.
  intros same_tags.
  have inner_length := Descent.context_tags_length _ _ same_tags.
  induction argument; try solve [reflexivity].
  - destruct (Nat.lt_ge_cases n #|inner|) as [in_inner|in_outer].
    + rw (lift_rel_lt _ _ _ in_inner).
      have same := PCUICFixPremGuardNoCumulLemmas.Body.direct_subterm_spec_context
        inner inner' (tRel n) same_tags.
      cbn [P.direct_subterm_spec] in same |- *.
      have in_inner' : n < #|inner'| by lia.
      rw (nth_error_app1 inner outer in_inner)
        (nth_error_app1 inner' (inserted ++ outer) in_inner').
      exact (eq_sym same).
    + rw (lift_rel_ge _ _ _ in_outer).
      cbn [P.direct_subterm_spec].
      have past_inner' : #|inner'| <= #|inserted| + n by lia.
      have past_inserted : #|inserted| <= #|inserted| + n - #|inner'| by lia.
      rw (nth_error_app2 inner outer in_outer)
        (nth_error_app2 inner' (inserted ++ outer) past_inner')
        (nth_error_app2 inserted outer past_inserted).
      have same_index : #|inserted| + n - #|inner'| - #|inserted| = n - #|inner| by lia.
      now rw same_index.
  - exact IHargument3.
Qed.

Local Lemma lift_inst_local inserted cutoff t :
  lift inserted cutoff t = inst (up cutoff (ren (rshiftk inserted))) t.
Proof.
  rw lift_rename lift_renaming_spec rename_inst.
  apply inst_ext. symmetry. apply ren_shiftn.
Qed.

Local Lemma is_fix_struct_lift_local nfix defs
    (inner inner' inserted outer : P.subterm_context) index :
  #|inner| = #|inner'| ->
  #|inner| <= index ->
  P.is_fix_struct nfix defs (inner' ++ inserted ++ outer) (#|inserted| + index) =
  P.is_fix_struct nfix defs (inner ++ outer) index.
Proof.
  intros inner_length cutoff.
  unfold P.is_fix_struct. rw !length_app -inner_length.
  have lower :
    ((#|inner| + (#|inserted| + #|outer|)) <=? #|inserted| + index) =
    ((#|inner| + #|outer|) <=? index).
  { destruct (Nat.leb_spec (#|inner| + (#|inserted| + #|outer|)) (#|inserted| + index)),
      (Nat.leb_spec (#|inner| + #|outer|) index); try reflexivity; lia. }
  have upper :
    ((#|inserted| + index) <? (#|inner| + (#|inserted| + #|outer|) + nfix)) =
    (index <? (#|inner| + #|outer| + nfix)).
  { destruct (Nat.ltb_spec (#|inserted| + index) (#|inner| + (#|inserted| + #|outer|) + nfix)),
      (Nat.ltb_spec index (#|inner| + #|outer| + nfix)); try reflexivity; lia. }
  have member : #|inserted| + index - (#|inner| + (#|inserted| + #|outer|)) =
    index - (#|inner| + #|outer|) by lia.
  now rw lower upper member.
Qed.

Local Lemma check_annotated_variable_lift_local nfix defs fixed
    (inner inner' inserted outer : P.subterm_context) index spine :
  map snd inner = map snd inner' ->
  fixed <= #|outer| ->
  P.check_annotated_body nfix defs fixed (inner ++ outer) (tRel index) spine = true ->
  P.check_annotated_body nfix defs fixed (inner' ++ inserted ++ outer)
    (lift #|inserted| #|inner| (tRel index))
    (map (lift #|inserted| #|inner|) spine) = true.
Proof.
  intros tags fixed_scope checked.
  have inner_length := Descent.context_tags_length _ _ tags.
  destruct (Nat.lt_ge_cases index #|inner|) as [before|after].
  - rw (lift_rel_lt _ _ _ before).
    cbn [P.check_annotated_body].
    suffices outside : P.is_fix_struct nfix defs (inner' ++ inserted ++ outer) index = None by now rw outside.
    apply Descent.is_fix_struct_outside. left. rw !length_app -inner_length. lia.
  - rw (lift_rel_ge _ _ _ after).
    cbn [P.check_annotated_body] in checked |- *.
    rw (is_fix_struct_lift_local nfix defs inner inner' inserted outer index inner_length after).
    destruct (P.is_fix_struct _ _ _ _) as [rarg|]; [|reflexivity].
    unfold P.check_recursive_call in checked |- *.
    rw nth_error_map.
    destruct (nth_error spine rarg) as [argument|]; [|discriminate].
    move/andP: checked => [fixed_ok descent].
    apply/andP. split.
    + rw length_app in fixed_ok. rw !length_app -inner_length.
      replace (#|inner| + (#|inserted| + #|outer|)) with
        (#|inner| + #|inserted| + #|outer|) by lia.
      have transported := check_fixed_prefix_lift_local _ #|inserted| _ _ _ fixed_scope fixed_ok.
      exact transported.
    + cbn [fst]. now rw (direct_subterm_spec_lift_local inner inner' inserted outer argument tags).
Qed.

Local Lemma check_annotated_body_lift_local nfix defs fixed t
    (inserted outer : P.subterm_context) :
  fixed <= #|outer| ->
  forall inner target spine, map snd inner = map snd target ->
  P.check_annotated_body nfix defs fixed (inner ++ outer) t spine = true ->
  P.check_annotated_body nfix defs fixed (target ++ inserted ++ outer)
    (lift #|inserted| #|inner| t)
    (map (lift #|inserted| #|inner|) spine) = true.
Proof.
  intros fixed_scope inner target spine tags checked.
  rw lift_inst_local.
  under map_ext do rw lift_inst_local.
  eapply check_annotated_body_inst_local; [|exact tags|exact checked].
  intros inner' target' index spine' tags' checked'.
  rw -lift_inst_local.
  under map_ext do rw -lift_inst_local.
  now eapply check_annotated_variable_lift_local.
Qed.

(** Dependent annotation copying substitutes the checked argument for a
    local binder tagged [NotSubterm]. The replacement is weakened under
    the binders already present at each occurrence. *)
Lemma check_annotated_body_subst_local nfix defs fixed t
    (outer : P.subterm_context) binder replacement :
  fixed <= #|outer| ->
  P.check_annotated_body nfix defs fixed outer replacement [] = true ->
  forall inner target spine, map snd inner = map snd target ->
  P.check_annotated_body nfix defs fixed (inner ++ (binder, P.NotSubterm) :: outer) t spine = true ->
  P.check_annotated_body nfix defs fixed (target ++ outer)
    (subst [replacement] #|inner| t)
    (map (subst [replacement] #|inner|) spine) = true.
Proof.
  intros fixed_scope replacement_guarded.
  intros inner target spine tags checked.
  rw subst_inst_aux.
  have map_subst :
    map (subst [replacement] #|inner|) spine =
    map (inst (up #|inner| (subst_fn [replacement]))) spine.
  { apply map_ext. intro t0. now rw subst_inst_aux. }
  rw map_subst.
  eapply check_annotated_body_inst_local; [|exact tags|exact checked].
  intros inner' target' index spine' tags' checked'.
  rw -subst_inst_aux.
  under map_ext do rw -subst_inst_aux.
  eapply check_annotated_variable_subst_local; try eassumption.
  rw (Descent.context_tags_length _ _ tags').
  exact (check_annotated_body_lift_local nfix defs fixed replacement
    target' outer fixed_scope [] [] [] eq_refl replacement_guarded).
Qed.

(** Reconstructing an application copies its argument into the result
    type. The argument and the cached codomain are already checked at
    the application node. *)
Lemma check_annotated_application_type nfix defs fixed Δ na sa sb A B f a spine :
  fixed <= #|Δ| ->
  P.check_annotated_body nfix defs fixed Δ (tApp na sa sb A B f a) spine = true ->
  P.check_annotated_body nfix defs fixed Δ (subst0 [a] B) [] = true.
Proof.
  intros fixed_scope. cbn [P.check_annotated_body].
  move/andP => [/andP [/andP [_ codomain] argument] _].
  exact (check_annotated_body_subst_local nfix defs fixed B Δ
    (vass na sa A) a fixed_scope argument [] [] [] eq_refl codomain).
Qed.

(** Guarded values stored in the local context stay guarded when a new
    declaration is pushed. This is the invariant needed by the relative
    variable step of head reduction. *)
Definition guarded_relative_values nfix defs fixed
    (Δ : P.subterm_context) (Γ : context) : Prop :=
  forall i body,
    option_map decl_body (nth_error Γ i) = Some (Some body) ->
    P.check_annotated_body nfix defs fixed Δ (lift0 (S i) body) [] = true.

Lemma guarded_relative_values_cons nfix defs fixed Δ Γ decl tag :
  fixed <= #|Δ| ->
  guarded_relative_values nfix defs fixed Δ Γ ->
  (forall value, decl.(decl_body) = Some value ->
    P.check_annotated_body nfix defs fixed Δ value [] = true) ->
  guarded_relative_values nfix defs fixed ((decl, tag) :: Δ) (decl :: Γ).
Proof.
  intros fixed_scope older_ok decl_ok [|i] body lookup.
  - cbn [nth_error option_map] in lookup. injection lookup as lookup.
    exact (check_annotated_body_lift_local nfix defs fixed body
      [(decl, tag)] Δ fixed_scope [] [] [] eq_refl (decl_ok body lookup)).
  - cbn [nth_error] in lookup. rw (simpl_lift0 body (S i)).
    exact (check_annotated_body_lift_local nfix defs fixed (lift0 (S i) body)
      [(decl, tag)] Δ fixed_scope [] [] [] eq_refl (older_ok i body lookup)).
Qed.

Lemma check_annotated_body_lift_prefix nfix defs fixed Δ prefix t :
  fixed <= #|Δ| ->
  P.check_annotated_body nfix defs fixed Δ t [] = true ->
  P.check_annotated_body nfix defs fixed
    (P.tag_context P.NotSubterm prefix ++ Δ) (lift0 #|prefix| t) [] = true.
Proof.
  intros fixed_scope checked.
  rw -(Descent.tag_context_length P.NotSubterm prefix).
  exact (check_annotated_body_lift_local nfix defs fixed t
    (P.tag_context P.NotSubterm prefix) Δ fixed_scope [] [] [] eq_refl checked).
Qed.

Definition guarded_relative_types nfix defs fixed
    (Δ : P.subterm_context) (Γ : context) : Prop :=
  forall i decl, nth_error Γ i = Some decl ->
    P.check_annotated_body nfix defs fixed Δ (lift0 (S i) decl.(decl_type)) [] = true.

Lemma guarded_relative_types_cons nfix defs fixed Δ Γ decl tag :
  fixed <= #|Δ| ->
  guarded_relative_types nfix defs fixed Δ Γ ->
  P.check_annotated_body nfix defs fixed Δ decl.(decl_type) [] = true ->
  guarded_relative_types nfix defs fixed ((decl, tag) :: Δ) (decl :: Γ).
Proof.
  intros fixed_scope older_ok decl_ok [|i] selected lookup.
  - cbn [nth_error] in lookup. injection lookup as <-.
    exact (check_annotated_body_lift_local nfix defs fixed decl.(decl_type)
      [(decl, tag)] Δ fixed_scope [] [] [] eq_refl decl_ok).
  - cbn [nth_error] in lookup. rw (simpl_lift0 selected.(decl_type) (S i)).
    exact (check_annotated_body_lift_local nfix defs fixed (lift0 (S i) selected.(decl_type))
      [(decl, tag)] Δ fixed_scope [] [] [] eq_refl (older_ok i selected lookup)).
Qed.

(** The recursive declarations contain lifted signatures from the
    ambient context. Looking up one of their types cannot introduce a
    recursive occurrence into an annotation. *)
Lemma guarded_initial_fix_context Γ defs fixed :
  guarded_relative_values #|defs| defs fixed [] (Γ ,,, fix_context defs) /\
  guarded_relative_types #|defs| defs fixed [] (Γ ,,, fix_context defs).
Proof.
  have relative_in_block index :
    index < #|defs| ->
    nth_error (Γ ,,, fix_context defs) index =
    option_map (fun d => vass d.(dname) d.(dsort)
      (lift0 (#|defs| - S index) d.(dtype)))
      (nth_error defs (#|defs| - S index)).
  { intros bound.
    have in_context : index < #|fix_context defs| by now rw fix_context_length.
    unfold app_context.
    rw (nth_error_app_lt _ _ _ in_context).
    set (declaration := fun i (d : def sort term) =>
      vass d.(dname) d.(dsort) (lift0 i d.(dtype))).
    have in_list : index < #|mapi declaration defs| by now rw mapi_length.
    unfold fix_context. fold declaration.
    now rw (nth_error_rev_inv _ _ in_list) mapi_length nth_error_mapi. }
  have outside_lift t extra :
    #|defs| <= extra ->
    P.check_annotated_body #|defs| defs fixed [] (lift0 extra t) [] = true.
  { intros outside. rw lift0_rename.
    apply PCUICFixPremGuardNoCumulLemmas.Body.check_annotated_body_outside.
    intros i. right. change (#|defs| <= extra + i). lia. }
  split.
  - intros index value found.
    destruct (lt_dec index #|defs|) as [inside|outside].
    + rw (relative_in_block _ inside) in found.
      destruct (nth_error defs (#|defs| - S index)); discriminate.
    + apply outside_lift. lia.
  - intros index decl found.
    destruct (lt_dec index #|defs|) as [inside|outside].
    + rw (relative_in_block _ inside) in found.
      destruct (nth_error defs (#|defs| - S index)) as [d|]; [|discriminate].
      injection found as <-. cbn [decl_type].
      rw (simpl_lift d.(dtype) (#|defs| - S index) 0 (S index) 0 ltac:(lia) ltac:(lia)).
      apply outside_lift. lia.
    + apply outside_lift. lia.
Qed.


(** After exposing a complete recursive call, reattaching its result
    lifts requires checking each stored arity. *)
Local Fixpoint lifted_arities_guarded nfix defs fixed Δ (t : term) : Prop :=
  match t with
  | tUp _ _ body => lifted_arities_guarded nfix defs fixed Δ body
  | tUpA arity _ body =>
      P.check_annotated_body nfix defs fixed Δ arity [] = true /\
      lifted_arities_guarded nfix defs fixed Δ body
  | _ => True
  end.

Local Lemma check_annotated_body_with_result_lifts nfix defs fixed Δ t :
  lifted_arities_guarded nfix defs fixed Δ t ->
  P.check_annotated_body nfix defs fixed Δ (strip_lifts t) [] = true ->
  forall spine, P.check_annotated_body nfix defs fixed Δ t spine = true.
Proof.
  induction t; cbn [lifted_arities_guarded strip_lifts];
    try solve [intros _ guarded spine;
      exact (check_annotated_body_extend_spine _ _ _ _ _ [] spine guarded)].
  - intros arities guarded spine. now apply IHt.
  - intros [arity_ok arities] guarded spine.
    cbn [P.check_annotated_body]. apply/andP. split; [exact arity_ok|now apply IHt2].
Qed.

(** Removing universe wrappers preserves the guard check with the same pending
    arguments. The wrapper's operand was checked with an empty spine. *)
Lemma check_annotated_body_surface_core nfix defs fixed Δ t spine :
  P.check_annotated_body nfix defs fixed Δ t spine = true ->
  P.check_annotated_body nfix defs fixed Δ (TemplateConversionReduction.source_surface_core t) spine = true.
Proof.
  induction t in spine |- *; cbn [TemplateConversionReduction.source_surface_core]; try easy.
  - intros guarded. apply (check_annotated_body_extend_spine _ _ _ _ _ [] spine).
    apply IHt. exact guarded.
  - move/andP => [_ guarded]. apply (check_annotated_body_extend_spine _ _ _ _ _ [] spine).
    now apply IHt2.
Qed.

Lemma check_annotated_body_beta nfix defs fixed Δ
    na sa sb A B na' sa' sb' A' B' body arg spine :
  fixed <= #|Δ| ->
  P.check_annotated_body nfix defs fixed Δ
    (tApp na sa sb A B (tLambda na' sa' sb' A' B' body) arg) spine = true ->
  P.check_annotated_body nfix defs fixed Δ (subst0 [arg] body) spine = true.
Proof.
  intros fixed_scope. cbn [P.check_annotated_body].
  move/andP => [/andP [_ arg_ok] /andP [_ guarded]].
  apply (check_annotated_body_extend_spine _ _ _ _ _ [] spine).
  exact (check_annotated_body_subst_local nfix defs fixed body Δ (vass na' sa' A') arg
    fixed_scope arg_ok [] [] [] eq_refl guarded).
Qed.

Lemma check_annotated_body_zeta nfix defs fixed Δ na s arg A body B spine :
  fixed <= #|Δ| ->
  P.check_annotated_body nfix defs fixed Δ
    (tLetIn na s arg A body B) spine = true ->
  P.check_annotated_body nfix defs fixed Δ (subst0 [arg] body) spine = true.
Proof.
  intros fixed_scope. cbn [P.check_annotated_body].
  move/andP => [/andP [/andP [arg_ok _] _] body_ok].
  apply (check_annotated_body_extend_spine _ _ _ _ _ [] spine).
  exact (check_annotated_body_subst_local nfix defs fixed body Δ (vdef na s arg A) arg
    fixed_scope arg_ok [] [] [] eq_refl body_ok).
Qed.

Lemma check_annotated_body_closed
    nfix defs fixed Δ body spine :
  closed body ->
  P.check_annotated_body nfix defs fixed Δ body spine = true.
Proof.
  intros closed_body. apply annotation_without_recursive_references.
  exact (closed_on_free_vars closed_body).
Qed.

Lemma check_annotated_body_subst_context nfix defs fixed
    (outer : P.subterm_context) removable values :
  fixed <= #|outer| ->
  #|removable| = #|values| ->
  All (fun value => P.check_annotated_body nfix defs fixed outer value [] = true) values ->
  forall t inner,
    P.check_annotated_body nfix defs fixed
      (inner ++ P.tag_context P.NotSubterm removable ++ outer) t [] = true ->
    P.check_annotated_body nfix defs fixed
      (inner ++ outer) (subst values #|inner| t) [] = true.
Proof.
  intros fixed_scope matching guarded_values.
  induction guarded_values as [|value values value_ok values_ok ih] in removable, matching |- *;
    intros t inner checked.
  - destruct removable; [|discriminate].
    cbn [P.tag_context List.map List.app] in checked. now rw subst_empty.
  - destruct removable as [|binder removable]; [discriminate|].
    injection matching as matching.
    assert (tagged : P.tag_var_only P.NotSubterm binder = (binder, P.NotSubterm)).
    { destruct binder as [? [] ? ?]; reflexivity. }
    cbn [P.tag_context List.map List.app] in checked.
    rw tagged in checked.
    assert (prepended :
      P.check_annotated_body nfix defs fixed
        ((inner ++ [(binder, P.NotSubterm)]) ++ P.tag_context P.NotSubterm removable ++ outer)
        t [] = true).
    { now rw -app_assoc. }
    specialize (ih removable matching _ _ prepended).
    rw -app_assoc in ih.
    rw length_app /= in ih.
    change (P.check_annotated_body nfix defs fixed
      (inner ++ (binder, P.NotSubterm) :: outer)
      (subst values (#|inner| + 1) t) [] = true) in ih.
    rw (subst_app_simpl [value] values #|inner| t).
    exact (check_annotated_body_subst_local nfix defs fixed _ outer binder value
             fixed_scope value_ok inner inner [] eq_refl ih).
Qed.

Lemma check_annotated_body_delta {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable}
    nfix defs fixed Δ (Σ : global_env) c decl body u spine :
  wf Σ ->
  declared_constant Σ c decl ->
  decl.(cst_body) = Some body ->
  P.check_annotated_body nfix defs fixed Δ (subst_instance u body) spine = true.
Proof.
  intros wf_env declared body_eq. apply check_annotated_body_closed.
  change (closedn 0 body@[u] = true). rw closedn_subst_instance.
  exact (declared_constant_closed_body Σ c decl body wf_env declared body_eq).
Qed.

Lemma check_annotated_body_apps nfix defs fixed Δ f g args spine :
  (forall spine', P.check_annotated_body nfix defs fixed Δ f spine' = true ->
     P.check_annotated_body nfix defs fixed Δ g spine' = true) ->
  P.check_annotated_body nfix defs fixed Δ (mkApps f args) spine = true ->
  P.check_annotated_body nfix defs fixed Δ (mkApps g args) spine = true.
Proof.
  induction args as [|arg args ih] in f, g |- *; cbn [mkApps]; [auto|].
  intros head. apply ih.
  cbn [mkApp P.check_annotated_body].
  intros spine'. move/andP => [annotations fn]. apply/andP. split; auto.
Qed.

Lemma check_annotated_body_fix_unfold nfix defs fixed Δ mfix idx narg fn args spine :
  fixed <= #|Δ| ->
  unfold_fix mfix idx = Some (narg, fn) ->
  P.check_annotated_body nfix defs fixed Δ (mkApps (tFix mfix idx) args) spine = true ->
  P.check_annotated_body nfix defs fixed Δ (mkApps fn args) spine = true.
Proof.
  intros fixed_scope unfolded.
  apply check_annotated_body_apps. intros spine' guarded.
  unfold unfold_fix in unfolded.
  destruct (nth_error mfix idx) as [selected|] eqn:nth; [|discriminate].
  injection unfolded as <- <-.
  cbn [P.check_annotated_body] in guarded.
  pose proof (selected_ok := forallb_nth_error _ _ idx guarded).
  rw nth in selected_ok. move/andP: selected_ok => [_ selected_ok].
  apply (check_annotated_body_extend_spine _ _ _ _ _ [] spine').
  refine (check_annotated_body_subst_context nfix defs fixed Δ (fix_context mfix) (fix_subst mfix)
    fixed_scope _ _ selected.(dbody) [] selected_ok).
  - now rw fix_context_length fix_subst_length.
  - clear selected_ok. unfold fix_subst.
    induction #|mfix|; [constructor|]. constructor; assumption.

Qed.

Lemma check_annotated_body_upA_beta nfix defs fixed Δ
    na sa sb A B na' sa' sb' A' B' s f a spine :
  fixed <= #|Δ| ->
  P.check_annotated_body nfix defs fixed Δ
    (tApp na sa sb A B (tUpA (tProd na' sa' sb' A' B') s f) a) spine = true ->
  P.check_annotated_body nfix defs fixed Δ
    (up_at (subst0 [a] B') s (tApp na' sa' sb' A' B' f a)) spine = true.
Proof.
  intros fixed_scope. cbn [P.check_annotated_body].
  move/andP => [/andP [_ arg_ok] /andP [/andP [dom_ok cod_ok] fun_ok]].
  have body_ok : P.check_annotated_body nfix defs fixed Δ
      (tApp na' sa' sb' A' B' f a) [] = true.
  { cbn [P.check_annotated_body]. apply/andP. split.
    - now rw dom_ok cod_ok arg_ok.
    - apply (check_annotated_body_extend_spine _ _ _ _ _ [] [a]). exact fun_ok. }
  have arity_ok := check_annotated_application_type nfix defs fixed Δ na' sa' sb' A' B' f a
    [] fixed_scope body_ok.
  unfold up_at. destruct (subst0 [a] B'); cbn [P.check_annotated_body]; try exact body_ok;
    apply/andP; now split.
Qed.

Lemma check_annotated_body_proj nfix defs fixed Δ p u params s u' args i arg spine :
  P.check_annotated_body nfix defs fixed Δ
    (tProj p u params s (tConstruct i 0 u' args)) spine = true ->
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  P.check_annotated_body nfix defs fixed Δ arg spine = true.
Proof.
  cbn [P.check_annotated_body]. move/andP => [_ guarded] nth.
  pose proof (arg_ok := forallb_nth_error _ _ (p.(proj_npars) + p.(proj_arg)) guarded).
  rw nth in arg_ok.
  exact (check_annotated_body_extend_spine _ _ _ _ _ [] spine arg_ok).
Qed.

Lemma check_annotated_body_iota_assumptions nfix defs fixed Δ ci p brs
    ctor u args br spine :
  fixed <= #|Δ| ->
  P.check_annotated_body nfix defs fixed Δ
    (tCase ci p (tConstruct ci.(ci_ind) ctor u args) brs) spine = true ->
  nth_error brs ctor = Some br ->
  assumption_context (inst_case_branch_context p br) ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  P.check_annotated_body nfix defs fixed Δ (iota_red ci.(ci_npar) p args br) spine = true.
Proof.
  intros fixed_scope. cbn [P.check_annotated_body].
  move/andP => [/andP [/andP [/andP [_ _] args_ok] _] branches_ok] nth assume args_count.
  pose proof (br_ok := forallb_nth_error _ _ ctor branches_ok). rw nth in br_ok.
  apply (check_annotated_body_extend_spine _ _ _ _ _ [] spine).
  unfold iota_red. rw (expand_lets_assumption_context _ _ assume).
  refine (check_annotated_body_subst_context nfix defs fixed Δ br.(bcontext)
    (List.rev (List.skipn ci.(ci_npar) args)) fixed_scope _ _ br.(bbody) [] br_ok).
  - rw List.length_rev List.length_skipn args_count.
    change (#|bcontext br| = (ci_npar ci + context_assumptions (bcontext br) - ci_npar ci)%nat).
    unfold inst_case_branch_context in assume.
    pose proof (context_assumptions_context assume) as assume_length.
    rw inst_case_context_assumptions in assume_length.
    change (context_assumptions (bcontext br) = #|inst_case_context (pparams p) (puinst p) (bcontext br)|)
      in assume_length.
    pose proof (inst_case_branch_context_length p br) as hlen.
    unfold inst_case_branch_context in hlen.
    lia.
  - apply forallb_All. apply forallb_forall. intros arg hin.
    apply (proj2 (in_rev _ _)) in hin.
    have hin_args : In arg args.
    { rw -(firstn_skipn (ci_npar ci) args). apply in_or_app. now right. }
    now apply (proj1 (forallb_forall _ _) args_ok arg hin_args).
Qed.

(** A telescope's definitions are guarded in their own suffix. The
    assumption entries contribute no bodies. *)
Fixpoint guarded_context_definitions nfix defs fixed
    (outer : P.subterm_context) (ctx : context) : Prop :=
  match ctx with
  | [] => True
  | decl :: older =>
      (forall body, decl.(decl_body) = Some body ->
        P.check_annotated_body nfix defs fixed
          (P.tag_context P.NotSubterm older ++ outer) body [] = true) /\
      guarded_context_definitions nfix defs fixed outer older
  end.

Lemma check_annotated_body_context_subst nfix defs fixed outer ctx args values :
  fixed <= #|outer| ->
  context_subst ctx args values ->
  guarded_context_definitions nfix defs fixed outer ctx ->
  All (fun arg => P.check_annotated_body nfix defs fixed outer arg [] = true) args ->
  All (fun value => P.check_annotated_body nfix defs fixed outer value [] = true) values.
Proof.
  intros fixed_scope generated.
  induction generated as [|older args values na sT A arg generated ih|
    older args values na sT body A generated ih]; cbn [guarded_context_definitions]; intros guards args_ok;
    try solve [constructor].
  - destruct (All_app args_ok) as [older_args next_arg].
    constructor; [now inversion next_arg|now apply ih].
  - destruct guards as [body_ok older_ok].
    have values_ok := ih older_ok args_ok. constructor; [|exact values_ok].
    refine (check_annotated_body_subst_context nfix defs fixed outer older values
      fixed_scope _ values_ok body [] (body_ok body eq_refl)).
    exact (context_subst_length generated).
Qed.

Lemma check_annotated_body_iota_substituted nfix defs fixed outer ci p br
    args values spine :
  fixed <= #|outer| ->
  context_subst (inst_case_branch_context p br) (List.skipn ci.(ci_npar) args) values ->
  guarded_context_definitions nfix defs fixed outer (inst_case_branch_context p br) ->
  All (fun arg => P.check_annotated_body nfix defs fixed outer arg [] = true)
    (List.skipn ci.(ci_npar) args) ->
  P.check_annotated_body nfix defs fixed
    (P.tag_context P.NotSubterm br.(bcontext) ++ outer) br.(bbody) [] = true ->
  P.check_annotated_body nfix defs fixed outer (iota_red ci.(ci_npar) p args br) spine = true.
Proof.
  intros fixed_scope generated let_bodies args_ok body_ok.
  have values_ok := check_annotated_body_context_subst nfix defs fixed
    outer _ _ _ fixed_scope generated let_bodies args_ok.
  unfold iota_red. change (expand_lets _ _) with
    (expand_lets_k (inst_case_branch_context p br) 0 br.(bbody)).
  rw -(context_subst_subst_expand_lets _ _ _ _ 0 generated).
  apply (check_annotated_body_extend_spine _ _ _ _ _ [] spine).
  refine (check_annotated_body_subst_context nfix defs fixed outer br.(bcontext) values
    fixed_scope _ values_ok br.(bbody) [] body_ok).
  pose proof (len := context_subst_length generated).
  now rw inst_case_branch_context_length in len.
Qed.

Lemma check_annotated_body_subst_closed_telescope nfix defs fixed
    (outer inner : P.subterm_context) values t :
  fixed <= #|outer| ->
  closedn (#|values| + #|inner|) t = true ->
  All (fun value => P.check_annotated_body nfix defs fixed outer value [] = true) values ->
  P.check_annotated_body nfix defs fixed
    (inner ++ outer) (subst values #|inner| t) [] = true.
Proof.
  intros fixed_scope t_closed values_ok.
  set (parameter_context := repeat (vass (mkBindAnn nAnon Relevant) Sort.type0 (tSort Sort.type0)) #|values|).
  refine (check_annotated_body_subst_context nfix defs fixed outer parameter_context values
    fixed_scope _ values_ok t inner _).
  - unfold parameter_context. now rw repeat_length.
  - apply annotation_without_recursive_references.
    rw closedP_on_free_vars in t_closed.
    eapply on_free_vars_impl; [|exact t_closed].
    intros i only_local. apply/orP. left.
    unfold closedP in only_local. destruct (i <? _) eqn:bound; [|discriminate].
    apply Nat.ltb_lt in bound. apply Nat.ltb_lt.
    rw !length_app Descent.tag_context_length.
    unfold parameter_context. rw repeat_length. lia.
Qed.

Lemma guarded_context_definitions_closed_instantiation nfix defs fixed
    (outer : P.subterm_context) ctx values :
  fixed <= #|outer| ->
  closedn_ctx #|values| ctx = true ->
  All (fun value => P.check_annotated_body nfix defs fixed outer value [] = true) values ->
  guarded_context_definitions nfix defs fixed outer (subst_context values 0 ctx).
Proof.
  intros fixed_scope ctx_closed values_ok.
  induction ctx as [|decl older ih]; [exact I|].
  move: ctx_closed. rw closedn_ctx_cons => /andP [older_closed decl_closed].
  rw subst_context_snoc. cbn [guarded_context_definitions]. split; [|exact (ih older_closed)].
  destruct decl as [name [value|] A s]; cbn [subst_decl map_decl decl_body]; [|discriminate].
  rw Nat.add_0_r. intros body [= <-].
  move/andP: decl_closed => [value_closed _].
  pose proof (scoped := check_annotated_body_subst_closed_telescope nfix defs fixed outer
    (P.tag_context P.NotSubterm (subst_context values 0 older)) values value fixed_scope).
  rw Descent.tag_context_length subst_context_length in scoped.
  exact (scoped value_closed values_ok).
Qed.

Fixpoint guarded_context_types nfix defs fixed
    (outer : P.subterm_context) (ctx : context) : Prop :=
  match ctx with
  | [] => True
  | decl :: older =>
      P.check_annotated_body nfix defs fixed
        (P.tag_context P.NotSubterm older ++ outer) decl.(decl_type) [] = true /\
      guarded_context_types nfix defs fixed outer older
  end.

(** Constructor tags can only improve the ordinary-context checks.
    The tags are read from a declaration schema, while relative
    annotations are read from the instantiated context. *)
Lemma guarded_relative_tagged_prefix nfix defs fixed Δ Γ ctx (tags : P.subterm_context) :
  fixed <= #|Δ| ->
  #|tags| = #|ctx| ->
  guarded_relative_values nfix defs fixed Δ Γ ->
  guarded_relative_types nfix defs fixed Δ Γ ->
  guarded_context_definitions nfix defs fixed Δ ctx ->
  guarded_context_types nfix defs fixed Δ ctx ->
  guarded_relative_values nfix defs fixed (tags ++ Δ) (Γ ,,, ctx) *
  guarded_relative_types nfix defs fixed (tags ++ Δ) (Γ ,,, ctx).
Proof.
  intros fixed_scope same_length values types.
  have ordinary : guarded_context_definitions nfix defs fixed Δ ctx ->
    guarded_context_types nfix defs fixed Δ ctx ->
    guarded_relative_values nfix defs fixed
      (P.tag_context P.NotSubterm ctx ++ Δ) (Γ ,,, ctx) *
    guarded_relative_types nfix defs fixed
      (P.tag_context P.NotSubterm ctx ++ Δ) (Γ ,,, ctx).
  { clear tags same_length.
    induction ctx as [|decl older ih]; [now split|].
    intros [decl_value older_defs] [decl_type_ok older_types].
    destruct (ih older_defs older_types) as [older_values older_decl_types].
    have fixed_available : fixed <= #|P.tag_context P.NotSubterm older ++ Δ|.
    { rw length_app. lia. }
    destruct decl as [name [value|] A s];
      split; [eapply guarded_relative_values_cons|eapply guarded_relative_types_cons|
        eapply guarded_relative_values_cons|eapply guarded_relative_types_cons]; eassumption. }
  intros ctx_defs ctx_types. destruct (ordinary ctx_defs ctx_types) as [scoped_values scoped_types].
  have flags : Descent.context_le (P.tag_context P.NotSubterm ctx) tags.
  { clear -same_length. revert tags same_length.
    induction ctx as [|[name [value|] A s] older ih];
      intros [|[decl tag] tags] same_length; try discriminate.
    - constructor.
    - constructor; [reflexivity|apply ih; cbn in same_length; lia].
    - constructor; [reflexivity|apply ih; cbn in same_length; lia]. }
  have with_outer := Descent.context_le_app _ _ _ _ flags (Descent.context_le_refl Δ).
  split.
  - intros index value found.
    eapply PCUICFixPremGuardNoCumulLemmas.Body.check_annotated_body_mono;
      [exact with_outer|exact (scoped_values _ _ found)].
  - intros index decl found.
    eapply PCUICFixPremGuardNoCumulLemmas.Body.check_annotated_body_mono;
      [exact with_outer|exact (scoped_types _ _ found)].
Qed.

Lemma guarded_context_types_closed_instantiation nfix defs fixed
    (outer : P.subterm_context) ctx values :
  fixed <= #|outer| ->
  closedn_ctx #|values| ctx = true ->
  All (fun value => P.check_annotated_body nfix defs fixed outer value [] = true) values ->
  guarded_context_types nfix defs fixed outer (subst_context values 0 ctx).
Proof.
  intros fixed_scope ctx_closed values_ok.
  induction ctx as [|decl older ih]; [exact I|].
  move: ctx_closed. rw closedn_ctx_cons => /andP [older_closed decl_closed].
  rw subst_context_snoc. cbn [guarded_context_types]. split; [|exact (ih older_closed)].
  have scoped t := check_annotated_body_subst_closed_telescope nfix defs fixed outer
    (P.tag_context P.NotSubterm (subst_context values 0 older)) values t fixed_scope.
  rw Descent.tag_context_length subst_context_length in scoped.
  destruct decl as [name [value|] A s]; cbn [subst_decl map_decl decl_type]; rw Nat.add_0_r.
  - move/andP: decl_closed => [_ type_closed]. exact (scoped A type_closed values_ok).
  - exact (scoped A decl_closed values_ok).
Qed.

Section GuardedBranchLocals.
Context {cf : checker_flags} {gc : GuardChecker}
  {pc : PositivityCriterion} {pst : PositivityStable}
  {Σ : global_env_ext} (wfΣ : wf Σ).

(** In a branch the checker tags the uninstantiated constructor fields.
    The typing context uses those same fields instantiated by the case
    parameters. Their annotations can use the parameters and field binders. *)
Lemma guarded_case_branch_locals nfix defs fixed Δ Γ ci p br k md id cd tags :
  declared_constructor Σ (ci.(ci_ind), k) md id cd ->
  wf_predicate md id p ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) ->
  #|tags| = #|br.(bcontext)| ->
  fixed <= #|Δ| ->
  guarded_relative_values nfix defs fixed Δ Γ ->
  guarded_relative_types nfix defs fixed Δ Γ ->
  forallb (fun t => P.check_annotated_body nfix defs fixed Δ t []) p.(pparams) = true ->
  guarded_relative_values nfix defs fixed
    (tags ++ Δ) (Γ ,,, inst_case_branch_context p br) *
  guarded_relative_types nfix defs fixed
    (tags ++ Δ) (Γ ,,, inst_case_branch_context p br).
Proof.
  intros declared predicate cache count fixed_scope values types parameters.
  have cached_closed : closedn_ctx #|p.(pparams)| br.(bcontext) = true.
  { rw (closedn_ctx_alpha cache) (wf_predicate_length_pars predicate).
    exact (closed_cstr_branch_context_npars (wfΣ := wfΣ) declared). }
  have closed_inst : closedn_ctx #|List.rev p.(pparams)| br.(bcontext)@[p.(puinst)] = true.
  { now rw List.length_rev closedn_subst_instance_context. }
  have params_ok :
    All (fun t => P.check_annotated_body nfix defs fixed Δ t [] = true)
      (List.rev p.(pparams)).
  { apply forallb_All. now rw forallb_rev. }
  apply guarded_relative_tagged_prefix; try assumption.
  - now rw inst_case_branch_context_length.
  - now apply guarded_context_definitions_closed_instantiation.
  - now apply guarded_context_types_closed_instantiation.
Qed.
End GuardedBranchLocals.

Lemma check_annotated_body_projection_terms nfix defs fixed Δ
    ci c params indices u pctx branch_ctx full_ctx ctx :
  fixed <= #|Δ| ->
  P.check_annotated_body nfix defs fixed Δ c [] = true ->
  forallb (fun t => P.check_annotated_body nfix defs fixed Δ t []) params = true ->
  forallb (fun t => P.check_annotated_body nfix defs fixed Δ t []) indices = true ->
  #|full_ctx| = #|branch_ctx| ->
  #|ctx| <= #|full_ctx| ->
  guarded_context_definitions nfix defs fixed Δ ctx ->
  guarded_context_types nfix defs fixed Δ ctx ->
  All (fun t => P.check_annotated_body nfix defs fixed Δ t [] = true)
    (make_projections ci c params indices u pctx branch_ctx full_ctx ctx).
Proof.
  intros fixed_scope subject_ok params_ok indices_ok context_length.
  induction ctx as [|[name [value|] A s] older ih];
    cbn [guarded_context_definitions guarded_context_types make_projections];
    intros length_bound defs_ok types_ok; [constructor| |];
    destruct defs_ok as [_ older_defs]; destruct types_ok as [field_type older_types].
  - apply ih; [cbn [length] in length_bound; lia|exact older_defs|exact older_types].
  - have older_bound : #|older| <= #|full_ctx| by cbn [length] in length_bound; lia.
    have generated_ok := ih older_bound older_defs older_types.
    constructor; [|exact generated_ok].
    set (previous := make_projections ci c params indices u pctx branch_ctx full_ctx older) in *.
    have count : context_assumptions older = #|List.rev previous|.
    { unfold previous. now rw List.length_rev make_projections_length. }
    pose proof (subst_trace := mk_ctx_subst_spec count).
    have generated_values := check_annotated_body_context_subst nfix defs fixed
      Δ _ _ _ fixed_scope subst_trace older_defs (All_rev _ _ _ generated_ok).
    have projected_type : P.check_annotated_body nfix defs fixed Δ
        (subst0 previous (expand_lets older A)) [] = true.
    { pose proof (eq_subst := context_subst_subst_expand_lets _ _ _ A 0 subst_trace).
      rw List.rev_involutive in eq_subst. rw -eq_subst.
      refine (check_annotated_body_subst_context nfix defs fixed Δ older _
        fixed_scope (context_subst_length subst_trace) generated_values A [] field_type). }
    pose proof (lifted := check_annotated_body_lift_prefix nfix defs fixed Δ pctx
      _ fixed_scope projected_type).
    have closed_branch :
      P.is_fix_struct nfix defs (P.tag_context P.NotSubterm branch_ctx ++ Δ)
        (#|full_ctx| - S #|older|) = None.
    { apply Descent.is_fix_struct_outside. left.
      rw length_app Descent.tag_context_length -context_length.
      cbn [length] in length_bound. lia. }
    cbn [P.check_annotated_body pparams pindices pcontext preturn bcontext bbody forallb].
    now rw params_ok indices_ok subject_ok lifted closed_branch.
Qed.

Section HeadReduction.
Import TypingCertificates.
Context {cf : checker_flags} {gc : GuardChecker}
  {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Context (nfix : nat) (defs : mfixpoint) (fixed : nat)
  (Δ : P.subterm_context) (fixed_scope : fixed <= #|Δ|).
Local Definition guarded t spine :=
  P.check_annotated_body nfix defs fixed Δ t spine = true.

Local Definition guard_frame (arg : app_annot) :=
  P.check_annotated_body nfix defs fixed Δ arg.(aa_dom) [] &&
  P.check_annotated_body nfix defs fixed
    (Δ ,, (vass arg.(aa_name) arg.(aa_sdom) arg.(aa_dom), P.NotSubterm)) arg.(aa_cod) [] &&
  P.check_annotated_body nfix defs fixed Δ arg.(aa_arg) [].

Lemma check_guarded_apps head args spine :
  guarded (mkApps head args) spine <->
  forallb guard_frame args = true /\
  guarded head (map aa_arg args ++ spine).
Proof.
  induction args as [|arg args ih] in head, spine |- *; cbn [mkApps]; [intuition|].
  rw ih. unfold guarded. cbn [mkApp P.check_annotated_body forallb map app].
  repeat rw andb_true_iff. unfold guard_frame. intuition.
Qed.

Lemma check_guarded_apps_arg head pre (arg : app_annot) replacement suffix spine :
  (forall spine' spine'', guarded head spine' -> guarded head spine'') ->
  (guarded arg.(aa_arg) [] -> guarded replacement []) ->
  guarded (mkApps head (pre ++ arg :: suffix)) spine ->
  guarded (mkApps head (pre ++
    mk_app_annot arg.(aa_name) arg.(aa_sdom) arg.(aa_scod)
      arg.(aa_dom) arg.(aa_cod) replacement :: suffix)) spine.
Proof.
  intros head_independent argument_step. rw !check_guarded_apps.
  move=> [frames head_ok]. split; last now eapply head_independent.
  rw !forallb_app in frames |- *. cbn [forallb] in frames |- *.
  move/andP: frames => [pre_ok /andP [arg_ok suf_ok]].
  unfold guard_frame in arg_ok |- *. cbn.
  move/andP: arg_ok => [annotations old_arg]. change (guarded arg.(aa_arg) []) in old_arg.
  have new_arg := argument_step old_arg.
  unfold guarded in new_arg. now rw pre_ok suf_ok annotations new_arg.
Qed.

Lemma check_guarded_apps_arg_in head args spine arg :
  guarded (mkApps head args) spine ->
  List.In arg args ->
  guarded arg.(aa_arg) [].
Proof.
  rw check_guarded_apps.
  move=> [frames _] member.
  pose proof (selected := proj1 (forallb_forall _ _) frames arg member).
  move/andP: selected => [_ arg_ok]. exact arg_ok.
Qed.

Lemma check_guarded_quotient_domain c decl u n1 n2 n3 na sa sb A B :
  declared_constant Σ c decl ->
  quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sa sb A B) ->
  guarded n1.(aa_arg) [] ->
  guarded n2.(aa_arg) [] ->
  guarded n3.(aa_arg) [] ->
  guarded (tProd na sa sb A B) [].
Proof.
  intros declared.
  have closed_decl := declared_constant_closed_type (wfΣ := wfΣ) declared.
  change (closedn 0 decl.(cst_type) = true) in closed_decl.
  have closed_inst : closedn 0 decl.(cst_type)@[u] = true by now rw closedn_subst_instance.
  unfold quot_function_domain.
  destruct decl.(cst_type)@[u]; try discriminate.
  destruct t2; try discriminate.
  destruct t2_2; try discriminate.
  destruct t2_2_2; try discriminate.
  intros [= domain_eq] arg1 arg2 arg3.
  cbn [closedn] in closed_inst.
  move/andP: closed_inst => [_ /andP [_ /andP [_ /andP [domain_closed _]]]].
  rw -domain_eq.
  refine (check_annotated_body_subst_context nfix defs fixed Δ
    [vass n3.(aa_name) n3.(aa_sdom) n3.(aa_dom);
     vass n2.(aa_name) n2.(aa_sdom) n2.(aa_dom);
     vass n1.(aa_name) n1.(aa_sdom) n1.(aa_dom)]
    [n3.(aa_arg); n2.(aa_arg); n1.(aa_arg)] fixed_scope eq_refl _ _ [] _).
  - repeat constructor; assumption.
  - apply annotation_without_recursive_references.
    rw closedP_on_free_vars in domain_closed.
    eapply on_free_vars_impl; [|exact domain_closed].
    intros i only_local. apply/orP. left.
    unfold closedP in only_local. destruct (i <? 3) eqn:bound; [|discriminate].
    apply Nat.ltb_lt in bound.
    apply Nat.ltb_lt. cbn. lia.
Qed.

Lemma check_guarded_quotient_application c decl u n1 n2 n3 n4 later
    mk u' mk1 mk2 mk3 na sa sb A B spine :
  declared_constant Σ c decl ->
  quot_function_domain decl.(cst_type) u n1 n2 n3 =
    Some (tProd na sa sb A B) ->
  (exists used, List.In used later /\ aa_arg used = mkApps (tConst mk u') [mk1; mk2; mk3]) ->
  guarded (mkApps (tConst c u) ([n1; n2; n3; n4] ++ later)) spine ->
  guarded (tApp na sa sb A B n4.(aa_arg) mk3.(aa_arg)) spine.
Proof.
  intros declared domain [used [used_mem used_eq]] checked.
  have argument_ok arg : List.In arg ([n1; n2; n3; n4] ++ later) -> guarded (aa_arg arg) [].
  { now eapply check_guarded_apps_arg_in. }
  have used_ok := argument_ok used (in_or_app _ _ _ (or_intror used_mem)).
  rw used_eq in used_ok.
  have mk3_ok : guarded (aa_arg mk3) [].
  { eapply check_guarded_apps_arg_in; [exact used_ok|now right; right; left]. }
  have product_ok := check_guarded_quotient_domain _ _ _ _ _ _ _ _ _ _ _
    declared domain (argument_ok _ (or_introl eq_refl)) (argument_ok _ (or_intror (or_introl eq_refl)))
    (argument_ok _ (or_intror (or_intror (or_introl eq_refl)))).
  unfold guarded in product_ok |- *. cbn [P.check_annotated_body] in product_ok |- *.
  move/andP: product_ok => [domain_ok codomain_ok].
  move: mk3_ok (argument_ok _ (or_intror (or_intror (or_intror (or_introl eq_refl))))).
  unfold guarded. intros mk3_ok n4_ok.
rw domain_ok codomain_ok mk3_ok /=.
  exact (check_annotated_body_extend_spine _ _ _ _ _ [] _ n4_ok).
Qed.

Lemma check_guarded_constructor_iota Γ ci p brs ctor u args br T spine :
  Σ ⨾ Γ ⊢ tCase ci p (tConstruct ci.(ci_ind) ctor u args) brs : T ->
  guarded (tCase ci p (tConstruct ci.(ci_ind) ctor u args) brs) spine ->
  nth_error brs ctor = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  guarded (iota_red ci.(ci_npar) p args br) spine.
Proof.
  intros case_typed. unfold guarded. cbn [P.check_annotated_body].
  move/andP => [/andP [/andP [/andP [params_ok _] args_ok] _] branches_ok] nth args_count.
  destruct (inversion_tCase (wfΣ := wfΣ) case_typed)
    as [md [id [indices [ps [declared [_ [_ [side [branches _]]]]]]]]].
  destruct branches as [_ annotated_branches].
  destruct side as [npars pred_wf].
  destruct (All2i_nth_error_r _ _ _ _ _ _ annotated_branches nth) as [cd [selected [cache _]]].
  have cached_closed : closedn_ctx #|p.(pparams)| br.(bcontext) = true.
  { rw (closedn_ctx_alpha cache)
      (wf_predicate_length_pars pred_wf).
    exact (closed_cstr_branch_context_npars (wfΣ := wfΣ) (ind := ci.(ci_ind)) (i := ctor) (mdecl := md) (idecl := id) (cdecl := cd) (conj declared selected)). }
  set (ctx := inst_case_branch_context p br).
  set (actual_args := List.skipn ci.(ci_npar) args).
  have count : context_assumptions ctx = #|actual_args|.
  { unfold ctx, inst_case_branch_context, actual_args.
    rw inst_case_context_assumptions List.length_skipn args_count. lia. }
  refine (check_annotated_body_iota_substituted nfix defs fixed Δ ci p br args
    (mk_ctx_subst ctx actual_args) spine fixed_scope (mk_ctx_subst_spec count) _ _ _).
  - unfold ctx, inst_case_branch_context, inst_case_context.
    apply guarded_context_definitions_closed_instantiation; [exact fixed_scope| |].
    + now rw List.length_rev closedn_subst_instance_context.
    + apply forallb_All. now rw forallb_rev.
  - apply forallb_All. apply forallb_forall. intros arg hin.
    have hin_args : In arg args.
    { rw -(firstn_skipn (ci_npar ci) args). apply in_or_app. now right. }
    now apply (proj1 (forallb_forall _ _) args_ok arg hin_args).
  - pose proof (selected_ok := forallb_nth_error _ _ ctor branches_ok).
    now rw nth in selected_ok.
Qed.

Lemma check_guarded_irrelevant_iota Γ ci p c brs
    (data : irrelevant_case_data Σ Γ ci p c brs) spine :
  guarded (tCase ci p c brs) spine ->
  guarded (ic_reduct data) spine.
Proof.
  unfold guarded at 1. cbn [P.check_annotated_body].
  move/andP => [/andP [/andP [/andP [params_ok indices_ok] subject_ok] _] branches_ok].
  destruct (inversion_tCase (wfΣ := wfΣ) (ic_case_typing data))
    as [md [id [indices [ps [declared [_ [_ [side [branches _]]]]]]]]].
  pose proof (ic_declared data) as declared_input.
  unshelve eapply declared_inductive_to_gen in declared_input, declared; tea.
  destruct (declared_inductive_inj declared_input declared) as [-> ->].
  destruct side as [npars pred_wf].
  destruct branches as [_ annotated_branches].
  have branch_nth : nth_error brs 0 = Some (ic_branch data).
  { generalize (ic_one_branch data). generalize (ic_branch data).
    intros branch only_branch. now rw only_branch. }
  destruct (All2i_nth_error_r _ _ _ _ _ _ annotated_branches branch_nth)
    as [cd [selected [cache _]]].
  rw (ic_one_constructor data) in selected. injection selected as <-.
  have constructor_declared :
    declared_constructor Σ (ci.(ci_ind), 0) (ic_mdecl data) (ic_idecl data) (ic_cdecl data).
  { split; [exact (ic_declared data)|now rw (ic_one_constructor data)]. }
  have cached_closed : closedn_ctx #|p.(pparams)| (ic_branch data).(bcontext) = true.
  { rw (closedn_ctx_alpha cache) (wf_predicate_length_pars pred_wf).
    exact (closed_cstr_branch_context_npars (wfΣ := wfΣ) constructor_declared). }
  have params_guard :
    All (fun t => P.check_annotated_body nfix defs fixed Δ t [] = true)
      (List.rev p.(pparams)).
  { apply forallb_All. now rw forallb_rev. }
  set (ctx := inst_case_branch_context p (ic_branch data)).
  have closed_inst : closedn_ctx #|List.rev p.(pparams)|
      (ic_branch data).(bcontext)@[p.(puinst)] = true.
  { now rw List.length_rev closedn_subst_instance_context. }
  have ctx_defs : guarded_context_definitions nfix defs fixed Δ ctx.
  { exact (guarded_context_definitions_closed_instantiation nfix defs fixed Δ _ _
      fixed_scope closed_inst params_guard). }
  have ctx_types : guarded_context_types nfix defs fixed Δ ctx.
  { exact (guarded_context_types_closed_instantiation nfix defs fixed Δ _ _
      fixed_scope closed_inst params_guard). }
  unfold guarded, ic_reduct, case_branch_result.
  rw case_branch_type_fst (case_branch_context_eq cache).
  fold ctx.
  set (projection_list := make_projections
    (mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant) c p.(pparams) p.(pindices)
    p.(puinst) p.(pcontext) (cstr_branch_context ci.(ci_ind) (ic_mdecl data) (ic_cdecl data))
    ctx ctx).
  have projections_count : context_assumptions ctx = #|List.rev projection_list|.
  { unfold projection_list. now rw List.length_rev make_projections_length. }
  have projections_guard :
    All (fun t => P.check_annotated_body nfix defs fixed Δ t [] = true) projection_list.
  { unfold projection_list.
    eapply check_annotated_body_projection_terms;
      try eassumption; [|lia].
    unfold ctx. rw inst_case_branch_context_length. exact (All2_length cache). }
  refine (check_annotated_body_iota_substituted nfix defs fixed Δ
    (mk_case_info ci.(ci_ind) 0 ci.(ci_relevance)) p (ic_branch data) (List.rev projection_list)
    (mk_ctx_subst ctx (List.rev projection_list)) spine fixed_scope
    (mk_ctx_subst_spec projections_count) ctx_defs (All_rev _ _ _ projections_guard) _).
  pose proof (selected_ok := forallb_nth_error _ _ 0 branches_ok).
  now rw branch_nth in selected_ok.
Qed.

Context (Γ : context)
  (guarded_relative_body : guarded_relative_values nfix defs fixed Δ Γ).

Local Definition guarded_reduction_property (j : normalization_judgment) : Prop :=
  match j with
  | nj_step Γ' t u | nj_red Γ' t u =>
      Γ' = Γ -> forall spine, guarded t spine -> guarded u spine
  | _ => True
  end.

Lemma check_annotated_body_certified_head_reduction j
    (derivation : certified_derivation Σ j) :
  guarded_reduction_property j.
Proof.
  induction derivation; cbn [guarded_reduction_property] in *; try exact I;
    intros same_context spine input_guard; subst;
    try solve [exact input_guard |
      eapply check_annotated_body_beta; eassumption |
      eapply check_annotated_body_zeta; eassumption |
      eapply check_annotated_body_delta; eassumption |
      eapply check_annotated_body_fix_unfold; eassumption |
      eapply check_annotated_body_proj; eassumption |
      eapply check_annotated_body_upA_beta; eassumption |
      eapply check_guarded_constructor_iota; eassumption |
      eapply check_guarded_irrelevant_iota; eassumption |
      eapply (check_annotated_body_extend_spine _ _ _ _ _ [] spine);
        exact (guarded_relative_body _ _ e) |
      eapply IHderivation2; [reflexivity | eapply IHderivation1; [reflexivity|eassumption]]].
  - unfold guarded in *. cbn [P.check_annotated_body] in input_guard |- *.
    move/andP: input_guard => [parameters cofix_guarded].
    apply/andP. split; [exact parameters|].
    eapply check_annotated_body_apps; [|exact cofix_guarded].
    intros spine' checked.
    unfold unfold_cofix in e. destruct (nth_error mfix idx) as [selected|] eqn:nth; [|discriminate].
    injection e as <- <-.
    cbn [P.check_annotated_body] in checked.
    pose proof (selected_ok := forallb_nth_error _ _ idx checked).
    rw nth in selected_ok. move/andP: selected_ok => [_ selected_ok].
    apply (check_annotated_body_extend_spine _ _ _ _ _ [] spine').
    refine (check_annotated_body_subst_context nfix defs fixed Δ (fix_context mfix)
      (cofix_subst mfix) fixed_scope _ _ selected.(dbody) [] selected_ok).
    + now rw fix_context_length cofix_subst_length.
    + clear selected_ok. unfold cofix_subst. induction #|mfix|; [constructor|].
      constructor; assumption.
  - eapply check_guarded_apps_arg.
    + intros; assumption.
    + now apply IHderivation.
    + exact input_guard.
  - change (guarded (mkApps (tConst lift u) ([n1; n2; n3; n4] ++ [n5; n6])) spine)
      in input_guard.
    eapply check_guarded_quotient_application with (later := [n5; n6]);
      [exact d|exact e3| |exact input_guard].
    exists n6. cbn. intuition.
  - change (guarded (mkApps (tConst lift u) ([n1; n2; n3; n4; n5] ++ n6 :: [])) spine)
      in input_guard.
    change (guarded (mkApps (tConst lift u) ([n1; n2; n3; n4; n5] ++
      mk_app_annot n6.(aa_name) n6.(aa_sdom) n6.(aa_scod) n6.(aa_dom) n6.(aa_cod) q' :: [])) spine).
    eapply check_guarded_apps_arg.
    + intros; assumption.
    + now apply IHderivation.
    + exact input_guard.
  - change (guarded (mkApps (tConst ind u) ([n1; n2; n3; n4] ++ [n5])) spine)
      in input_guard.
    eapply check_guarded_quotient_application with (later := [n5]);
      [exact d|eassumption| |exact input_guard].
    exists n5. cbn. intuition.
  - change (guarded (mkApps (tConst ind u) ([n1; n2; n3; n4] ++ n5 :: [])) spine)
      in input_guard.
    change (guarded (mkApps (tConst ind u) ([n1; n2; n3; n4] ++
      mk_app_annot n5.(aa_name) n5.(aa_sdom) n5.(aa_scod) n5.(aa_dom) n5.(aa_cod) q' :: [])) spine).
    eapply check_guarded_apps_arg.
    + intros; assumption.
    + now apply IHderivation.
    + exact input_guard.
  - unfold guarded in *. cbn [P.check_annotated_body] in input_guard |- *.
    move/andP: input_guard => [annotations fn]. apply/andP. split; [exact annotations|].
    now apply IHderivation.
  - unfold guarded in *. cbn [P.check_annotated_body] in input_guard |- *.
    move/andP: input_guard => [/andP [/andP [parameters scrutinee] codomain] branches].
    apply/andP. split; [|exact branches]. apply/andP. split; [|exact codomain].
    apply/andP. split; [exact parameters|]. now apply IHderivation.
  - unfold guarded in *. cbn [P.check_annotated_body] in input_guard |- *.
    move/andP: input_guard => [parameters scrutinee]. apply/andP. split; [exact parameters|].
    now apply IHderivation.
  - exact (check_annotated_body_extend_spine _ _ _ _ _ [] spine input_guard).
  - unfold guarded in *. cbn [P.check_annotated_body] in input_guard |- *.
    now apply IHderivation.
  - unfold guarded in *. cbn [P.check_annotated_body] in input_guard |- *.
    move/andP: input_guard => [cached_arity operand]. apply/andP. split; [exact cached_arity|].
    now apply IHderivation.
  - unfold nat_literal_view. destruct (NatLit.pred_view value); reflexivity.
  - exact (check_annotated_body_extend_spine _ _ _ _ _ [] spine input_guard).
Qed.

Lemma check_annotated_body_whred t u spine :
  TypingCertificates.whred Σ Γ t u ->
  guarded t spine ->
  guarded u spine.
Proof.
  intros reduced.
  exact (check_annotated_body_certified_head_reduction _ reduced eq_refl spine).
Qed.
Lemma check_annotated_body_head_exposure t exposed spine :
  R.head_exposure (Σ := Σ) Γ t exposed ->
  guarded t spine ->
  guarded exposed spine.
Proof.
  intros [head [reduced exposed_eq]] checked.
  rw -exposed_eq.
  apply check_annotated_body_surface_core.
  exact (check_annotated_body_whred t head spine reduced checked).
Qed.
End HeadReduction.

(** Building the motive of a case copies the types and values of its
    predicate context into lambda and let annotations. *)
Local Lemma guarded_case_motive nfix defs fixed Δ ctx T s body :
  fixed <= #|Δ| ->
  guarded_context_definitions nfix defs fixed Δ ctx ->
  guarded_context_types nfix defs fixed Δ ctx ->
  P.check_annotated_body nfix defs fixed (P.tag_context P.NotSubterm ctx ++ Δ) T [] = true ->
  P.check_annotated_body nfix defs fixed (P.tag_context P.NotSubterm ctx ++ Δ) body [] = true ->
  P.check_annotated_body nfix defs fixed Δ (it_mkLambda_or_LetIn ctx T s body) [] = true.
Proof.
  intros fixed_scope.
  induction ctx as [|[na [value|] A sa] older ih] in T, s, body |- *;
    cbn [guarded_context_definitions guarded_context_types P.tag_context List.map List.app].
  - auto.
  - intros [value_ok defs_ok] [domain_ok types_ok] type_ok body_ok.
    rw it_mkLambda_or_LetIn_cons. cbn [type_of_lambda_or_LetIn mkLambda_or_LetIn decl_body decl_type decl_sort decl_name fst snd].
    apply ih; try assumption.
    + have scope_under_binders : fixed <= #|P.tag_context P.NotSubterm older ++ Δ|.
      { rw length_app. lia. }
      exact (check_annotated_body_subst_local nfix defs fixed T
        (P.tag_context P.NotSubterm older ++ Δ) (vdef na sa value A) value
        scope_under_binders (value_ok value eq_refl) [] [] [] eq_refl type_ok).
    + cbn [P.check_annotated_body]. now rw (value_ok value eq_refl) domain_ok type_ok body_ok.
  - intros [_ defs_ok] [domain_ok types_ok] type_ok body_ok.
    rw it_mkLambda_or_LetIn_cons. cbn [type_of_lambda_or_LetIn mkLambda_or_LetIn decl_body decl_type decl_sort decl_name fst snd].
    apply ih; try assumption.
    + cbn [P.check_annotated_body]. now rw domain_ok type_ok.
    + cbn [P.check_annotated_body]. now rw domain_ok type_ok body_ok.
Qed.

Local Lemma tag_context_app ctx older :
  P.tag_context P.NotSubterm (ctx ++ older) =
  P.tag_context P.NotSubterm ctx ++ P.tag_context P.NotSubterm older.
Proof. exact (map_app _ _ _). Qed.

Local Lemma guarded_case_context_app nfix defs fixed Δ ctx older :
  guarded_context_definitions nfix defs fixed Δ (ctx ++ older) ->
  guarded_context_types nfix defs fixed Δ (ctx ++ older) ->
  guarded_context_definitions nfix defs fixed
    (P.tag_context P.NotSubterm older ++ Δ) ctx /\
  guarded_context_types nfix defs fixed
    (P.tag_context P.NotSubterm older ++ Δ) ctx /\
  guarded_context_definitions nfix defs fixed Δ older /\
  guarded_context_types nfix defs fixed Δ older.
Proof.
  induction ctx as [|decl ctx ih]; [cbn [List.app guarded_context_definitions guarded_context_types]; tauto|].
  cbn [List.app guarded_context_definitions guarded_context_types].
  intros [body body_ctx] [ty ty_ctx].
  rw tag_context_app -app_assoc in body, ty.
  destruct (ih body_ctx ty_ctx) as [defs_ctx [types_ctx [defs_older types_older]]].
  tauto.
Qed.

Local Lemma guarded_case_product nfix defs fixed Δ ctx T s :
  guarded_context_definitions nfix defs fixed Δ ctx ->
  guarded_context_types nfix defs fixed Δ ctx ->
  P.check_annotated_body nfix defs fixed (P.tag_context P.NotSubterm ctx ++ Δ) T [] = true ->
  P.check_annotated_body nfix defs fixed Δ (it_mkProd_or_LetIn ctx s T) [] = true.
Proof.
  induction ctx as [|[na [value|] A sa] older ih] in T, s |- *.
  - auto.
  - intros [value_ok defs_ok] [domain_ok types_ok] type_ok.
    rw it_mkProd_or_LetIn_cons. cbn [mkProd_or_LetIn sort_of_prod_or_LetIn decl_body decl_type decl_sort decl_name].
    apply ih; try assumption.
    cbn [P.check_annotated_body]. now rw (value_ok value eq_refl) domain_ok type_ok.
  - intros [_ defs_ok] [domain_ok types_ok] type_ok.
    rw it_mkProd_or_LetIn_cons. cbn [mkProd_or_LetIn sort_of_prod_or_LetIn decl_body decl_type decl_sort decl_name].
    apply ih; try assumption.
    cbn [P.check_annotated_body]. now rw domain_ok type_ok.
Qed.

(** The spine of the motive substitutes a growing list of checked
    arguments and let values into the cached product at each application. *)
Local Lemma guarded_case_spine nfix defs fixed Δ telescope consumed values args T s :
  fixed <= #|Δ| ->
  #|consumed| = #|values| ->
  All (fun t => P.check_annotated_body nfix defs fixed Δ t [] = true) values ->
  All (fun t => P.check_annotated_body nfix defs fixed Δ t [] = true) args ->
  guarded_context_definitions nfix defs fixed Δ (List.rev telescope ++ consumed) ->
  guarded_context_types nfix defs fixed Δ (List.rev telescope ++ consumed) ->
  P.check_annotated_body nfix defs fixed
    (P.tag_context P.NotSubterm (List.rev telescope ++ consumed) ++ Δ) T [] = true ->
  forallb (guard_frame nfix defs fixed Δ)
    (app_spine_tel telescope s T values args) = true.
Proof.
  induction telescope as [|[na [value|] A sa] rest ih] in consumed, values, args |- *;
    cbn [List.rev app_spine_tel]; intros fixed_scope count values_ok args_ok defs_ok types_ok type_ok;
    [reflexivity| |].
  - repeat rw -app_assoc in defs_ok, types_ok, type_ok.
    destruct (guarded_case_context_app nfix defs fixed Δ
      (List.rev rest) (vdef na sa value A :: consumed) defs_ok types_ok)
      as [_ [_ [[decl_ok _] _]]].
    apply (ih (vdef na sa value A :: consumed)); try assumption.
    + now cbn.
    + constructor; [|exact values_ok].
      exact (check_annotated_body_subst_context nfix defs fixed Δ consumed values
        fixed_scope count values_ok value [] (decl_ok value eq_refl)).
  - destruct args as [|arg args]; [reflexivity|].
    inversion args_ok as [|? ? arg_ok args_ok']; subst.
    repeat rw -app_assoc in defs_ok, types_ok, type_ok.
    destruct (guarded_case_context_app nfix defs fixed Δ
      (List.rev rest) (vass na sa A :: consumed) defs_ok types_ok)
      as [defs_rest [types_rest [_ [decl_ok _]]]].
    cbn [forallb guard_frame aa_dom aa_name aa_sdom aa_cod aa_arg].
    apply/andP. split; [apply/andP; split; [apply/andP; split|exact arg_ok]|].
    + exact (check_annotated_body_subst_context nfix defs fixed Δ consumed values
        fixed_scope count values_ok A [] decl_ok).
    + have product_ok := guarded_case_product nfix defs fixed
        (P.tag_context P.NotSubterm (vass na sa A :: consumed) ++ Δ)
        (List.rev rest) T s defs_rest types_rest.
      rw tag_context_app -app_assoc in type_ok.
      specialize (product_ok type_ok).
      have transported := check_annotated_body_subst_context nfix defs fixed Δ consumed values
        fixed_scope count values_ok (it_mkProd_or_LetIn (List.rev rest) s T)
        [(vass na sa A, P.NotSubterm)] product_ok.
      have relabeled := PCUICFixPremGuardNoCumulLemmas.Body.check_annotated_body_inst
        nfix defs fixed (subst values 1 (it_mkProd_or_LetIn (List.rev rest) s T))
        (subst_fn [])
        ((vass na sa A, P.NotSubterm) :: Δ)
        ((vass na sa (subst values 0 A), P.NotSubterm) :: Δ) [] eq_refl.
      cbn [List.app List.map] in transported, relabeled.
      rw -subst_inst_aux subst_empty in relabeled.
      now rw -relabeled.
    + apply (ih (vass na sa A :: consumed)); try assumption.
      * now cbn.
      * now constructor.
Qed.

Section InferredCaseType.
Context {cf : checker_flags} {gc : GuardChecker}
  {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

(** The case inference rule builds a motive application as its result
    type. Its annotations are guarded because they are assembled from the
    checked predicate and arguments and the closed declaration schema. *)
Lemma check_inferred_case_type Γ ci p c brs md id nfix defs fixed Δ :
  declared_inductive Σ ci.(ci_ind) md id ->
  Σ ⨾ Γ ⊢ tCase ci p c brs :
    case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c ->
  fixed <= #|Δ| ->
  forallb (fun t => P.check_annotated_body nfix defs fixed Δ t []) p.(pparams) = true ->
  forallb (fun t => P.check_annotated_body nfix defs fixed Δ t []) p.(pindices) = true ->
  P.check_annotated_body nfix defs fixed Δ c [] = true ->
  P.check_annotated_body nfix defs fixed
    (P.tag_context P.NotSubterm p.(pcontext) ++ Δ) p.(preturn) [] = true ->
  P.check_annotated_body nfix defs fixed Δ
    (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c) [] = true.
Proof.
  intros declared typed fixed_scope params_ok indices_ok subject_ok return_ok.
  destruct (inversion_tCase (wfΣ := wfΣ) typed)
    as (actual_md & actual_id & indices & ps & actual_declared &
      predicate & scrutinee & side & branches & result).
  pose proof declared as declared_gen.
  pose proof actual_declared as actual_declared_gen.
  unshelve eapply declared_inductive_to_gen in declared_gen, actual_declared_gen; tea.
  destruct (declared_inductive_inj declared_gen actual_declared_gen) as [<- <-].
  destruct side as [npars pred_wf instance_ok pred_local cache elimination
    relevance instantiated finite eta indices_eq sort_eq].
  set (predctx := case_predicate_context ci.(ci_ind) actual_md actual_id p) in *.
  have pred_cache : predctx = inst_case_predicate_context p by exact (case_predicate_context_eq cache).
  have closed_cache : closedn_ctx #|p.(pparams)| p.(pcontext) = true.
  { rw (closedn_ctx_alpha cache) (wf_predicate_length_pars pred_wf).
    rw (declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)).
    apply (closed_ind_predicate_context (Σ := Σ.1) declared).
    exact (declared_minductive_closed (wfΣ := wfΣ) (proj1 declared)). }
  have closed_inst : closedn_ctx #|List.rev p.(pparams)| p.(pcontext)@[p.(puinst)] = true.
  { now rw List.length_rev closedn_subst_instance_context. }
  have checked_params : All
    (fun t => P.check_annotated_body nfix defs fixed Δ t [] = true)
    (List.rev p.(pparams)).
  { apply forallb_All. now rw forallb_rev. }
  have ctx_defs : guarded_context_definitions nfix defs fixed Δ predctx.
  { rw pred_cache. exact (guarded_context_definitions_closed_instantiation nfix defs fixed Δ _ _
      fixed_scope closed_inst checked_params). }
  have ctx_types : guarded_context_types nfix defs fixed Δ predctx.
  { rw pred_cache. exact (guarded_context_types_closed_instantiation nfix defs fixed Δ _ _
      fixed_scope closed_inst checked_params). }
  have return_predctx : P.check_annotated_body nfix defs fixed
      (P.tag_context P.NotSubterm predctx ++ Δ) p.(preturn) [] = true.
  { have tags : map snd (P.tag_context P.NotSubterm predctx ++ Δ) =
      map snd (P.tag_context P.NotSubterm p.(pcontext) ++ Δ).
    { now rw !map_app !Descent.tag_context_tags pred_cache inst_case_predicate_context_length. }
    have relabeled := PCUICFixPremGuardNoCumulLemmas.Body.check_annotated_body_inst
      nfix defs fixed p.(preturn) (subst_fn []) _ _ [] tags.
    cbn [List.map] in relabeled. now rw -subst_inst_aux subst_empty in relabeled. }
  have motive_guard := guarded_case_motive nfix defs fixed Δ predctx
    (tSort p.(psort)) (Sort.super p.(psort)) p.(preturn) fixed_scope ctx_defs ctx_types
    eq_refl return_predctx.
  have args_ok : All (fun t => P.check_annotated_body nfix defs fixed Δ t [] = true)
    (p.(pindices) ++ [c]).
  { apply All_app_inv; [now apply forallb_All|now repeat constructor]. }
  have frames_guard : forallb (guard_frame nfix defs fixed Δ)
    (app_spine predctx (Sort.super p.(psort)) (tSort p.(psort)) (p.(pindices) ++ [c])) = true.
  { unfold app_spine.
    apply (guarded_case_spine nfix defs fixed Δ _ []); try assumption;
      try constructor; try reflexivity;
      now rw List.rev_involutive app_nil_r. }
  unfold case_type, case_motive.
  apply (proj2 (check_guarded_apps nfix defs fixed Δ _ _ [])).
  split; [exact frames_guard|].
  now apply check_annotated_body_extend_spine with (spine := []).
Qed.
End InferredCaseType.



Lemma check_annotated_projection_type {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env} (wfΣ : wf Σ) nfix defs fixed Δ p md id cd pd u pars subject :
  declared_projection Σ p md id cd pd ->
  #|pars| = md.(ind_npars) ->
  fixed <= #|Δ| ->
  P.check_annotated_body nfix defs fixed Δ subject [] = true ->
  forallb (fun arg => P.check_annotated_body nfix defs fixed Δ arg []) pars = true ->
  P.check_annotated_body nfix defs fixed Δ
    (subst0 (subject :: List.rev pars) pd.(proj_type)@[u]) [] = true.
Proof.
  intros declared count fixed_scope subject_ok pars_ok.
  have scoped := declared_projection_closed (wfΣ := wfΣ) declared.
  have scoped_instance : closedn (S #|pars|) pd.(proj_type)@[u].
  { now rw closedn_subst_instance count. }
  set (values := subject :: List.rev pars).
  set (binders := repeat (vass {| binder_name := nAnon; binder_relevance := Relevant |}
    Sort.type0 (tSort Sort.type0)) #|values|).
  refine (check_annotated_body_subst_context nfix defs fixed Δ binders values
    fixed_scope _ _ _ [] _).
  - exact (repeat_length _ _).
  - unfold values. constructor; [exact subject_ok|].
    apply forallb_All. apply forallb_forall. intros arg appears.
    apply (proj2 (in_rev _ _)) in appears.
    exact (proj1 (forallb_forall _ _) pars_ok arg appears).
  - apply annotation_without_recursive_references.
    cbn [List.app].
    rw /P.tag_context length_app length_map /binders repeat_length /values /=.
    try rw List.length_rev.
    rw closedP_on_free_vars in scoped_instance.
    eapply on_free_vars_impl; [|exact scoped_instance].
    intros i below. apply/orP. left.
    unfold closedP in below.
    destruct (i <? S #|pars|) eqn:bound; [|discriminate].
    apply Nat.ltb_lt in bound. apply Nat.ltb_lt. lia.
Qed.

End BodyGuard.

(** * Structural shape and inductive lookups *)

Module GuardShape.

Import utils.
Import config BasicAst Universes Reflect Kernames.

Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotationSkeleton PCUICGuardSpecification
  PCUICNamelessDef PCUICAstUtils PCUICInduction PCUICOnFreeVars PCUICEquality PCUICSigmaCalculus
  PCUICRecursionSyntax PCUICWfUniverses PCUICClosed.

Import PCUICConversionBoundary.




Import TemplateStaged TemplateDirectInductiveCorrectness TemplateConversionFoundations
  TemplateGuardSpecification TemplateConversionTwoContexts.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
Import TemplateStructuralGuard TemplateStructuralGuardTyping PCUICFixShape PCUICFixShapeNameless.
Import PCUICToTemplate.

Import TemplateFixPremGuardNoCumul.
Import DepElim.
Import ssreflect ssrbool Lia.
Import PCUICEnvironment TemplateConversionContexts.

Module P := PCUICFixPremGuardNoCumul.
Module FieldSpines := TemplateSyntacticPositivityEliminatorsCorrect.Coincide.
Module Uniform := PCUICSyntacticPositivityUniformParameters.
Module Descent := PCUICFixPremGuardNoCumulLemmas.Descent.
Set Default Goal Selector "!".

Local Lemma recursive_field_view_recognizes_head kn t s :
  isSome (P.recursive_field_view kn t s) =
  match (PCUICAnnotatedTerm.decompose_prod_decls t s).1.2 with
  | tInd ind _ _ => eqb kn ind.(inductive_mind)
  | _ => false
  end.
Proof.
  unfold P.recursive_field_view.
  destruct (PCUICAnnotatedTerm.decompose_prod_decls t s) as [[ctx head] r].
  destruct head; cbn; try reflexivity.
  now destruct (eqb kn (inductive_mind ind)).
Qed.

(** The skeleton may erase arity lifts, so field recognition can only be
    read from it once the declaration's type spine has been checked. *)
Lemma recursive_field_view_skeleton_isSome kn t s s' :
  FieldSpines.type_spine_without_arity_lifts t ->
  isSome (P.recursive_field_view kn (annotation_skeleton t) s') =
  isSome (P.recursive_field_view kn t s).
Proof.
  rw !recursive_field_view_recognizes_head.
  induction t in s, s' |- *;
    cbn [FieldSpines.type_spine_without_arity_lifts annotation_skeleton PCUICAnnotatedTerm.decompose_prod_decls];
    intros valid; try reflexivity; try contradiction.
  - now apply IHt.
  - specialize (IHt2 sB Sort.type0 valid).
    destruct (PCUICAnnotatedTerm.decompose_prod_decls t2 sB) as [[ctx head] r].
    destruct (PCUICAnnotatedTerm.decompose_prod_decls (annotation_skeleton t2) Sort.type0)
      as [[ctx' head'] r'].
    exact IHt2.
  - specialize (IHt3 s s' valid).
    destruct (PCUICAnnotatedTerm.decompose_prod_decls t3 s) as [[ctx head] r].
    destruct (PCUICAnnotatedTerm.decompose_prod_decls (annotation_skeleton t3) s')
      as [[ctx' head'] r'].
    exact IHt3.
Qed.

Lemma declared_constructor_field_spines
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : GuardCheckerCorrect}
    (kernel : direct_kernel_assumptions) (Σ : global_env_ext) ind j mib component ctor
    (wfΣ : wf Σ) (declared : declared_constructor Σ (ind, j) mib component ctor) :
  forallb FieldSpines.method_field_type_spineb ctor.(cstr_args).
Proof.
  destruct (kernel_normalization kernel (Σ.1, mib.(ind_universes)) wfΣ) as [normalize].
  destruct (kernel_injectivity kernel (Σ.1, mib.(ind_universes)) wfΣ) as [injective_types].
  pose proof (conv_boundary_cstr_telescope_decl (wfΣ := wfΣ) declared) as local.
  exact (FieldSpines.local_method_field_type_spines (Σ := (Σ.1, mib.(ind_universes)))
    wfΣ normalize injective_types _ _ local).
Qed.

(** Constructor field classification does not depend on binder names. *)
Local Lemma recursive_field_selection_nl ind Δ :
  P.recursive_field_selection ind (nlctx Δ) = P.recursive_field_selection ind Δ.
Proof.
  unfold P.recursive_field_selection, nlctx.
  induction Δ as [|[na [body|] ty s] Δ ih]; cbn;
    now rw ?Descent.recursive_field_view_isSome_nl ?ih.
Qed.

Local Lemma recursive_field_selection_skeleton ind fields :
  forallb FieldSpines.method_field_type_spineb fields ->
  P.recursive_field_selection ind (recursive_skeleton_context fields) =
    P.recursive_field_selection ind fields.
Proof.
  unfold P.recursive_field_selection, recursive_skeleton_context, map_context_su.
  induction fields as [|[na [value|] A s] fields ih]; cbn [map forallb];
    intros spines; [reflexivity| |].
  - cbn [FieldSpines.method_field_type_spineb decl_body andb] in spines.
    cbn [map_decl_su decl_body isSome andb negb].
    now rw ih.
  - move/andP: spines => [spine remaining].
    have valid := proj1 (FieldSpines.type_spine_without_arity_liftsb_spec A) spine.
    cbn [map_decl_su decl_body decl_type decl_sort isSome andb negb].
    now rw (recursive_field_view_skeleton_isSome _ _ s Sort.type0 valid) (ih remaining).
Qed.

Local Lemma branch_selection_nl m ci k :
  P.recursive_branch_selection_block
    (guard_block_without_projections (nl_mutual_inductive_body m)) ci k =
  P.recursive_branch_selection_block m ci k.
Proof.
  unfold P.recursive_branch_selection_block. cbn.
  destruct (ci_npar ci == ind_npars m); [|reflexivity].
  rw !nth_error_map.
  destruct (nth_error (ind_bodies m) (inductive_ind (ci_ind ci))) as [o|]; cbn; [|reflexivity].
  rw nth_error_map.
  destruct (nth_error (ind_ctors o) k); cbn; [|reflexivity].
  apply recursive_field_selection_nl.
Qed.

Local Lemma parameter_reference_nl refs t :
  Uniform.parameter_reference refs (nl t) = Uniform.parameter_reference refs t.
Proof. induction t; cbn; auto. Qed.

Local Lemma uniform_prefix_nl refs next remaining args :
  Uniform.uniform_prefix refs next remaining (map nl args) =
  Uniform.uniform_prefix refs next remaining args.
Proof.
  induction remaining in next, args |- *; destruct args; cbn; try reflexivity.
  rw parameter_reference_nl.
  destruct (Uniform.parameter_reference refs t); cbn; [|reflexivity].
  now rw IHremaining.
Qed.

Local Lemma uniform_field_nl kn ninds npars refs t :
  Uniform.uniform_field kn ninds npars refs (nl t) =
  Uniform.uniform_field kn ninds npars refs t.
Proof.
  induction t in refs |- *; cbn; try now auto.
  destruct (_ && _); [apply uniform_prefix_nl|reflexivity].
Qed.

Local Lemma parameter_references_nl Δ next refs :
  Uniform.parameter_references (nlctx Δ) next refs =
  Uniform.parameter_references Δ next refs.
Proof.
  induction Δ as [|[na [body|] ty s] Δ ih] in next, refs |- *;
    cbn [nlctx map Uniform.parameter_references]; now rw ?ih.
Qed.

Local Lemma uniform_fields_nl kn ninds npars refs Δ :
  Uniform.uniform_fields kn ninds npars refs (nlctx Δ) =
  Uniform.uniform_fields kn ninds npars refs Δ.
Proof.
  induction Δ as [|[na [body|] ty s] Δ ih] in refs |- *;
    cbn [nlctx map Uniform.uniform_fields]; now rw ?uniform_field_nl ?ih.
Qed.

Local Lemma count_uniform_parameters_nl kn m :
  Uniform.count_uniform_parameters kn
    (guard_block_without_projections (nl_mutual_inductive_body m)) =
  Uniform.count_uniform_parameters kn m.
Proof.
  unfold Uniform.count_uniform_parameters.
  cbn [guard_block_without_projections nl_mutual_inductive_body ind_params ind_bodies ind_npars].
  rw !length_map.
  have refs : forall Δ, Uniform.parameter_references (List.rev (nlctx Δ)) 0 [] =
    Uniform.parameter_references (List.rev Δ) 0 [].
  { intros Δ. unfold nlctx. rw -map_rev. apply parameter_references_nl. }
  rw refs.
  set (ninds := #|ind_bodies m|).
  set (npars := ind_npars m).
  set (refs' := Uniform.parameter_references (List.rev (ind_params m)) 0 []).
  have fields : forall Δ,
    Uniform.uniform_fields kn ninds npars refs' (List.rev (nlctx Δ)) =
    Uniform.uniform_fields kn ninds npars refs' (List.rev Δ).
  { intros Δ. unfold nlctx. rw -map_rev. apply uniform_fields_nl. }
  have constructors : forall ctors initial,
    fold_left (fun count ctor => Nat.min count
      (Uniform.uniform_fields kn ninds npars refs' (List.rev (cstr_args ctor))))
      (map nl_constructor_body ctors) initial =
    fold_left (fun count ctor => Nat.min count
      (Uniform.uniform_fields kn ninds npars refs' (List.rev (cstr_args ctor))))
      ctors initial.
  { induction ctors as [|ctor ctors ih]; intros initial; cbn; [reflexivity|].
    rw fields. apply ih. }
  generalize (ind_bodies m). intros bodies.
  enough (general : forall bs initial,
    fold_left (fun count body => fold_left (fun count ctor => Nat.min count
      (Uniform.uniform_fields kn ninds npars refs' (List.rev (cstr_args ctor))))
      (ind_ctors body) count) (map guard_inductive_without_projections (map nl_one_inductive_body bs)) initial =
    fold_left (fun count body => fold_left (fun count ctor => Nat.min count
      (Uniform.uniform_fields kn ninds npars refs' (List.rev (cstr_args ctor))))
      (ind_ctors body) count) bs initial) by apply general.
  clear bodies. intros bodies initial.
  induction bodies as [|body bodies ih] in initial |- *; cbn; [reflexivity|].
  rw constructors. apply ih.
Qed.

Local Lemma erased_context_upto_names Δ :
  eq_context_upto_names (erased_context Δ) (nlctx (erased_context Δ)).
Proof.
  induction Δ as [|d Δ ih]; cbn [erased_context nlctx map]; constructor;
    try exact ih. constructor. reflexivity.
Qed.

Local Lemma nl_skeleton_names t : forall napp,
  eq_term_upto_univ_napp empty_global_env eq eq napp
    (annotation_skeleton t) (nl (annotation_skeleton t)).
Proof.
  induction t using term_forall_list_ind; intros napp; cbn [annotation_skeleton nl].
  all: try solve [reflexivity].
  all: try constructor; try reflexivity; eauto.
  all: try solve [rw map_map; apply All2_map;
    eapply All_All2; [eassumption|]; intros a ih; apply ih].
  all: try solve [apply All2_same; reflexivity].
  - unfold eq_predicate, nl_predicate. cbn.
    destruct X as [params [indices [cached result]]].
    repeat split; try reflexivity; try apply erased_context_upto_names; eauto.
    all: try solve [rw map_map; apply All2_map;
      eapply All_All2; [eassumption|]; intros a ih; apply ih].
    all: try solve [apply box; apply All2_same; reflexivity].
  - unfold eq_branches. rw map_map. apply All2_map.
    eapply All_All2; [eassumption|].
    intros branch [context_names body]. split.
    + apply erased_context_upto_names.
    + exact (body 0).
  - unfold eq_mfixpoint. rw map_map. apply All2_map.
    eapply All_All2; [eassumption|].
    intros def [ty body]. repeat split; try reflexivity; auto.
  - unfold eq_mfixpoint. rw map_map. apply All2_map.
    eapply All_All2; [eassumption|].
    intros def [ty body]. repeat split; try reflexivity; auto.
  - destruct p as [? []]; constructor; cbn in X; intuition eauto.
    destruct a; cbn in *.
    rw map_map. apply All2_map.
    eapply All_All2; [eassumption|]. intros a ih. apply ih.
Qed.

Local Lemma map_All2_eq {A C} (P : A -> Type) (R : A -> A -> Type) (f : A -> C) l l' :
  All P l -> All2 R l l' -> (forall x y, P x -> R x y -> f x = f y) -> map f l = map f l'.
Proof.
  intros a r h; induction r in a |- *; depelim a; cbn; f_equal; eauto.
Qed.

Local Lemma cmp_universe_instance_eq u u' :
  cmp_universe_instance eq u u' -> u = u'.
Proof. apply Forall2_eq. Qed.

Local Lemma anonymize_eq (na na' : aname) :
  eq_binder_annot na na' -> anonymize na = anonymize na'.
Proof. rw /eq_binder_annot /anonymize /map_binder_annot => e. now rw e. Qed.

(** The full nameless syntax retains all stored type annotations. *)
Local Lemma nl_exact_context Γ Δ :
  eq_context_upto_names Γ Δ ->
  map (map_decl_anon nl) Γ = map (map_decl_anon nl) Δ.
Proof.
  induction 1 as [|d d' Γ Δ e _ IH]; cbn; [done|].
  f_equal; [|done].
  destruct e as [na na' s T e|na na' s b T e];
    rw /map_decl_anon /=; now rw (anonymize_eq _ _ e).
Qed.

Lemma nl_upto_names_gen t : forall  napp t',
  eq_term_upto_univ_napp empty_global_env eq eq  napp t t' ->
  nl t = nl t'.
Proof.
  induction t using term_forall_list_ind; intros  napp t' e; depelim e; cbn in *; subst;
    try reflexivity.
  - (* Evar *)
    f_equal. eapply map_All2_eq; tea. cbn. eauto.
  - f_equal; eauto using anonymize_eq.
  - f_equal; eauto using anonymize_eq.
  - f_equal; eauto using anonymize_eq.
  - f_equal; eauto using anonymize_eq.
  - (* Const *)
    f_equal. now apply cmp_universe_instance_eq.
  - (* Ind *)
    f_equal.
    + (* at the empty environment the variance is [AllEqual] *) now apply cmp_universe_instance_eq.
    + eapply map_All2_eq; tea. cbn. eauto.
  - (* Construct *)
    f_equal.
    + (* at the empty environment the variance is [AllEqual] *) now apply cmp_universe_instance_eq.
    + eapply map_All2_eq; tea. cbn. eauto.
  - (* Case *)
    destruct X as [Xpars [Xidx [Xctx Xret]]].
    destruct e as [hpars [hidx [[hsort] [[hinst] [hctx hret]]]]].
    rw /nl_predicate /=. f_equal.
    + f_equal.
      * eapply map_All2_eq; tea. cbn. eauto.
      * eapply map_All2_eq; tea. cbn. eauto.
      * exact hsort.
      * now apply cmp_universe_instance_eq.
      * now apply nl_exact_context.
      * eauto.
    + eauto.
    + eapply map_All2_eq; tea.
      intros x y [hcx hbx] [hcxy hbxy]. rw /nl_branch /=.
      f_equal; eauto using nl_exact_context.
  - (* Proj *)
    f_equal; eauto.
    + now apply cmp_universe_instance_eq.
    + eapply map_All2_eq; tea. cbn. eauto.
  - (* Fix *)
    f_equal. eapply map_All2_eq; tea.
    intros x y [hty hbo] (hty' & hbo' & [hr] & [hn] & [hs]).
    rw /map_def_anon /=. f_equal; eauto using anonymize_eq.
  - (* CoFix *)
    f_equal. eapply map_All2_eq; tea.
    intros x y [hty hbo] (hty' & hbo' & [hr] & [hn] & [hs]).
    rw /map_def_anon /=. f_equal; eauto using anonymize_eq.
  - (* Prim *)
    depelim o; cbn in *; try reflexivity.
    destruct X as [Xty [Xdef Xval]].
    rw /mapu_array_model /=. do 2 f_equal.
    destruct a as [u ty def val], a' as [u' ty' def' val']; cbn in *; subst.
    rw (Xty _ _ e1) (Xdef _ _ e0)
      (map_All2_eq _ _ (fun x => nl x) val val' Xval a0) //.
    cbn. eauto.
  - f_equal; eauto.
  - f_equal; eauto.
  - (* string literal *)
    f_equal; eauto.
Qed.

Local Definition inductive_view (m : mutual_inductive_body) :=
  guard_block_without_projections (nl_mutual_inductive_body (guard_block_skeleton m)).

Local Definition inductive_component_view c :=
  guard_inductive_without_projections (nl_one_inductive_body (guard_inductive_skeleton c)).

Lemma singleton_branch_selection_named {cf : checker_flags} {pc : PositivityCriterion}
    {pst : PositivityStable} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    (Σ : global_env_ext) (kernel : direct_kernel_assumptions) kn m :
  wf Σ ->
  lookup_env Σ kn = Some (InductiveDecl m) ->
  forall ci k,
    ci.(ci_ind).(inductive_mind) = kn ->
    P.recursive_branch_selection
      (add_global_decl empty_global_env (kn, InductiveDecl (inductive_view m))) ci k =
    P.recursive_branch_selection Σ ci k.
Proof.
  intros wfΣ declared ci k same.
  unfold P.recursive_branch_selection at 1.
  cbn [lookup_env lookup_global add_global_decl declarations empty_global_env fst snd].
  unfold P.recursive_branch_selection. rw same eqb_refl declared.
  unfold inductive_view. rw branch_selection_nl.
  unfold P.recursive_branch_selection_block.
  cbn [guard_block_skeleton ind_npars ind_bodies].
  destruct (ci_npar ci == ind_npars m); [|reflexivity].
  rw nth_error_map.
  destruct (nth_error (ind_bodies m) (inductive_ind (ci_ind ci))) as [component|] eqn:component_at;
    cbn; [|reflexivity].
  rw nth_error_map.
  destruct (nth_error (ind_ctors component) k) as [ctor|] eqn:ctor_at; cbn; [|reflexivity].
  apply recursive_field_selection_skeleton.
  apply (declared_constructor_field_spines
    kernel Σ (ci_ind ci) k m component ctor wfΣ).
  split; [split|exact ctor_at].
  - unfold declared_minductive. cbn. rw same. now apply lookup_global_Some_if_In.
  - exact component_at.
Qed.

Local Lemma singleton_branch_selection {cf : checker_flags} {pc : PositivityCriterion}
    {pst : PositivityStable} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    (Σ : global_env_ext) (kernel : direct_kernel_assumptions) kn m :
  wf Σ ->
  lookup_env Σ kn = Some (InductiveDecl m) ->
  forall ci k,
    P.recursive_branch_selection
      (add_global_decl empty_global_env (kn, InductiveDecl (inductive_view m))) ci k = [] \/
    P.recursive_branch_selection
      (add_global_decl empty_global_env (kn, InductiveDecl (inductive_view m))) ci k =
    P.recursive_branch_selection Σ ci k.
Proof.
  intros wfΣ declared ci k.
  unfold P.recursive_branch_selection at 1 2.
  cbn [lookup_env lookup_global add_global_decl declarations empty_global_env fst snd].
  case: eqb_spec => [same|different]; [right|now left].
  unfold P.recursive_branch_selection. rw same declared.
  unfold inductive_view. rw branch_selection_nl.
  unfold P.recursive_branch_selection_block.
  cbn [guard_block_skeleton ind_npars ind_bodies].
  destruct (ci_npar ci == ind_npars m); [|reflexivity].
  rw nth_error_map.
  destruct (nth_error (ind_bodies m) (inductive_ind (ci_ind ci))) as [component|] eqn:component_at;
    cbn; [|reflexivity].
  rw nth_error_map.
  destruct (nth_error (ind_ctors component) k) as [ctor|] eqn:ctor_at; cbn; [|reflexivity].
  apply recursive_field_selection_skeleton.
  apply (declared_constructor_field_spines
    kernel Σ (ci_ind ci) k m component ctor wfΣ).
  split; [split|exact ctor_at].
  - unfold declared_minductive. cbn. rw same. now apply lookup_global_Some_if_In.
  - exact component_at.
Qed.

Local Lemma read_prefix_inductive_view kn m c d :
  P.read_prefix (inductive_view m) (inductive_component_view c) kn d =
  P.read_prefix m c kn d.
Proof.
  unfold P.read_prefix.
  destruct (P.structural_view d) as [[[[Δ ind] u] args]|]; [|reflexivity].
  cbn beta iota zeta.
  have uniform := PCUICFixElimGuardCorrect.PCUICFixElimGuardRegeneration.count_uniform_parameters_skeleton.
  cbn [inductive_view inductive_component_view guard_block_without_projections
    guard_inductive_without_projections nl_mutual_inductive_body nl_one_inductive_body
    ind_npars ind_indices].
  rw !uniform count_uniform_parameters_nl context_assumptions_nlctx
    PCUICFixPremGuardNoCumulCorrect.component_assumptions_skeleton uniform.
  reflexivity.
Qed.

Lemma check_shape_singleton {cf : checker_flags} {pc : PositivityCriterion}
    {pst : PositivityStable} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    (Σ : global_env_ext) (kernel : direct_kernel_assumptions) kn m defs :
  wf Σ ->
  lookup_env Σ kn = Some (InductiveDecl m) ->
  P.check_fix_shape (add_global_decl empty_global_env
    (kn, InductiveDecl (inductive_view m))) defs = true ->
  P.check_fix_shape Σ defs = true.
Proof.
  intros wfΣ declared.
  have branches := @singleton_branch_selection cf pc pst gc gcc Σ kernel kn m wfΣ declared.
  unfold P.check_fix_shape.
  destruct (map skeleton_def defs) as [|d rest] eqn:skeleton; [discriminate|].
  unfold P.recover_fixpoint_block.
  destruct (P.structural_view d) as [[[[Δ ind] u] args]|]; [|discriminate].
  cbn beta iota zeta.
  cbn [lookup_env lookup_global add_global_decl declarations empty_global_env fst snd].
  case: eqb_spec => [same|different]; [|discriminate].
  fold (lookup_env Σ (inductive_mind ind)).
  rw same declared.
  have bodies : ind_bodies (inductive_view m) = map inductive_component_view (ind_bodies m).
  { unfold inductive_view, inductive_component_view.
    cbn [guard_block_without_projections nl_mutual_inductive_body guard_block_skeleton ind_bodies].
    now rw !map_map. }
  rw bodies.
  destruct (ind_bodies m) as [|c cs] eqn:members; [discriminate|].
  cbn [map nth_error inductive_component_view guard_inductive_without_projections
    nl_one_inductive_body guard_inductive_skeleton ind_kelim].
  destruct (ind_kelim c); [|discriminate].
  rw read_prefix_inductive_view.
  destruct (P.read_prefix m c kn d) as [[[first v] prefix]|]; [|discriminate].
  cbn beta iota zeta.
  rw bodies members.
  generalize (mapi (fun i d => (i,d)) (d :: rest)) (c :: cs).
  intros entries components.
  induction entries as [|[i entry] entries ih] in components |- *;
    destruct components as [|component components]; cbn [map forallb2];
    try discriminate; try reflexivity.
  move/andP => [head tail]. apply/andP. split; [|now apply ih].
  unfold P.check_fixpoint_definition, P.check_fixpoint_prefix in *.
  rw read_prefix_inductive_view in head.
  move/andP: head => [prefix_ok body_ok].
  apply/andP. split; [exact prefix_ok|].
  unfold P.check_one_fix_with_prefix in *.
  destruct (P.decompose_fix_body _ _ _ _ _) as [[tagged core]|]; [|discriminate].
  destruct core; try discriminate.
  move/andP: body_ok => [same_ind body_ok]. apply/andP. split; [exact same_ind|].
  now eapply PCUICFixPremGuardNoCumulCorrect.check_elim_case_environment.
Qed.


Lemma recover_fixpoint_block_singleton Σ kn m defs kn' block u prefix :
  lookup_env Σ kn = Some (InductiveDecl m) ->
  P.recover_fixpoint_block (add_global_decl empty_global_env
    (kn, InductiveDecl (inductive_view m))) defs =
    Some (kn', block, u, prefix) ->
  kn' = kn /\
  P.recover_fixpoint_block Σ defs = Some (kn, m, u, prefix).
Proof.
  intros declared.
  destruct defs as [|d rest]; [discriminate|].
  unfold P.recover_fixpoint_block.
  destruct (P.structural_view d) as [[[[Δ ind] inst] args]|]; [|discriminate].
  cbn [lookup_env lookup_global add_global_decl declarations empty_global_env fst snd].
  case: eqb_spec => [same|different]; [|discriminate].
  fold (lookup_env Σ (inductive_mind ind)).
  rw same declared.
  have bodies : ind_bodies (inductive_view m) = map inductive_component_view (ind_bodies m).
  { unfold inductive_view, inductive_component_view.
    cbn [guard_block_without_projections nl_mutual_inductive_body guard_block_skeleton ind_bodies].
    now rw !map_map. }
  rw bodies.
  destruct (ind_bodies m) as [|c cs] eqn:members; [discriminate|].
  cbn [map nth_error inductive_component_view guard_inductive_without_projections
    nl_one_inductive_body guard_inductive_skeleton ind_kelim].
  destruct (ind_kelim c); [|discriminate].
  rw read_prefix_inductive_view.
  destruct (P.read_prefix m c kn d) as [[[first v] p]|]; [|discriminate].
  intros [= <- <- <- <-]. now split.
Qed.

Section Shape.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
  {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (ds : template_staged_declarations)
  (wfΣ : wf Σ) (assumptions : direct_kernel_assumptions)
  (translated : staged_declarations_translation Σ.1.(declarations) ds).

Lemma template_premguard_shape Γ raw defs :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ->
  template_guard_view Σ ds raw = map template_erased_definition defs ->
  check_raw_fix Σ.1.(universes) Σ.2 ds raw = true ->
  P.check_fix_shape Σ.1 defs = true.
Proof.
  intros types bodies erased accepted.
  destruct (kernel_injectivity assumptions Σ wfΣ) as [injectivity].
  destruct (kernel_normalization assumptions Σ wfΣ) as [normalization].
  destruct (kernel_comparison assumptions Σ wfΣ) as [comparison].
  have heads := comparison_neutral_injectivity comparison.
  have skeletons := template_guard_definitions_of_typed injectivity heads normalization
    Γ defs wfΣ (All_def_type_c_of types) (All_def_body_c_of bodies).
  unfold check_raw_fix in accepted.
  rw -map_map -/(template_guard_view Σ ds raw) erased skeletons in accepted.
  destruct (map FixShape.guard_skeleton_def defs) as [|d rest] eqn:skeleton; [discriminate accepted|].
  cbn [recover_source_environment] in accepted.
  destruct (P.structural_view d) as [[[[Δ ind] u] args]|]; [|discriminate].
  set (kn := inductive_mind ind) in *.
  destruct (template_guard_lookup ds kn) as [block|] eqn:found; [|discriminate].
  cbn [option_map] in accepted.
  move/andP: accepted => [accepted _].
  have fields : forall name mib, lookup_env Σ.1 name = Some (InductiveDecl mib) ->
    guard_block_fields_exact mib.
  { intros name mib declared. exact (guard_block_fields_of_wf assumptions Σ name mib wfΣ declared). }
  have declaration := template_guard_lookup_sound ds Σ.1 translated fields kn block found.
  unfold FixShape.skeleton_lookup_ind, FixShape.lookup_ind in declaration.
  destruct (lookup_env Σ.1 kn) as [[constant|mib]|] eqn:declared; try discriminate.
  injection declaration as <-.
  have checked := @check_shape_singleton cf pc pst gc gcc
    Σ assumptions kn mib (d :: rest) wfΣ declared accepted.
  rw -skeleton in checked.
  rw -(PCUICFixPremGuardNoCumulCorrect.check_fix_shape_skeleton Σ.1 defs).
  have names : upto_names (tFix (map skeleton_def defs) 0)
      (tFix (map FixShape.guard_skeleton_def defs) 0).
  { constructor. unfold eq_mfixpoint.
    rw -map_map. apply All2_map_right. apply All2_map.
    apply All2_same. intros def.
    repeat split; try reflexivity.
    - exact (nl_skeleton_names def.(dtype) 0).
    - exact (nl_skeleton_names def.(dbody) 0). }
  now rw (PCUICFixPremGuardNoCumulCorrect.check_fix_shape_upto_names _ _ _ _ names).
Qed.

(** Extract the raw checks in the declaration and prefix recovered by
    the executable guard, with the corresponding PCUIC declaration. *)
Lemma template_premguard_casts Γ raw defs :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) defs ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context defs) Γ) defs ->
  template_guard_view Σ ds raw = map template_erased_definition defs ->
  check_raw_fix Σ.1.(universes) Σ.2 ds raw = true ->
  exists kn mib u prefix,
    lookup_env Σ.1 kn = Some (InductiveDecl mib) /\
    P.recover_fixpoint_block Σ.1 (map skeleton_def defs) = Some (kn, mib, u, prefix) /\
    check_casts (staged_term_guard_view Σ.1.(universes) Σ.2 ds)
      (add_global_decl empty_global_env (kn, InductiveDecl (inductive_view mib)))
      (map FixShape.guard_skeleton_def defs) prefix raw = true.
Proof.
  intros types bodies erased accepted.
  destruct (kernel_injectivity assumptions Σ wfΣ) as [injectivity].
  destruct (kernel_normalization assumptions Σ wfΣ) as [normalization].
  destruct (kernel_comparison assumptions Σ wfΣ) as [comparison].
  have heads := comparison_neutral_injectivity comparison.
  have skeletons := template_guard_definitions_of_typed injectivity heads normalization
    Γ defs wfΣ (All_def_type_c_of types) (All_def_body_c_of bodies).
  unfold check_raw_fix in accepted.
  rw -map_map -/(template_guard_view Σ ds raw) erased skeletons in accepted.
  destruct (map FixShape.guard_skeleton_def defs) as [|d rest] eqn:skeleton; [discriminate accepted|].
  cbn [recover_source_environment] in accepted.
  destruct (P.structural_view d) as [[[[Δ ind] inst] args]|]; [|discriminate].
  set (kn := inductive_mind ind) in *.
  destruct (template_guard_lookup ds kn) as [block|] eqn:found; [|discriminate].
  cbn [option_map] in accepted.
  move/andP: accepted => [_ casts].
  have fields : forall name mib, lookup_env Σ.1 name = Some (InductiveDecl mib) ->
    guard_block_fields_exact mib.
  { intros name mib declared. exact (guard_block_fields_of_wf assumptions Σ name mib wfΣ declared). }
  have declaration := template_guard_lookup_sound ds Σ.1 translated fields kn block found.
  unfold FixShape.skeleton_lookup_ind, FixShape.lookup_ind in declaration.
  destruct (lookup_env Σ.1 kn) as [[constant|mib]|] eqn:declared; try discriminate.
  injection declaration as <-.
  change (match P.recover_fixpoint_block
    (add_global_decl empty_global_env (kn, InductiveDecl (inductive_view mib))) (d :: rest)
    with
    | Some (_, _, _, prefix) => check_casts (staged_term_guard_view Σ.1.(universes) Σ.2 ds)
        (add_global_decl empty_global_env (kn, InductiveDecl (inductive_view mib)))
        (d :: rest) prefix raw
    | None => false
    end = true) in casts.
  destruct (P.recover_fixpoint_block
    (add_global_decl empty_global_env (kn, InductiveDecl (inductive_view mib))) (d :: rest))
    as [[[[k m] u] prefix]|] eqn:recovery; [|discriminate casts].
  have [key full] := recover_fixpoint_block_singleton _ _ _ _ _ _ _ _ declared recovery.
  subst k. rw -skeleton in full.
  exists kn, mib, u, prefix. split; [exact declared|]. split; [|exact casts].
  rw -full.
  unfold FixShape.guard_skeleton_def.
  destruct defs as [|first tail]; [reflexivity|].
  cbn [map].
  apply PCUICFixPremGuardNoCumulCorrect.recover_fixpoint_block_names; [|reflexivity].
  exact (nl_upto_names_gen _ 0 _ (nl_skeleton_names first.(dtype) 0)).
Qed.

End Shape.

Section Targets.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
  {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (injectivity : DeepTypeCtorInjStatement Σ)
  (heads : DeclarativeNeutralInjectivity Σ)
  (normalization : TypingCertificates.DeepNormalizationIn Σ).

(** Recover the check on the skeleton of a reconstructed target from the
    executable check of its Template view. Branch tags may carry different
    placeholders, but must classify the same binders in the same way. *)
Lemma check_target_sound view raw t T Γ defs skeleton fixed tags raw_tags :
  Σ ⨾ Γ ⊢ t : T ->
  trans t = view raw ->
  map rarg skeleton = map rarg defs ->
  map snd raw_tags = map snd tags ->
  check_target view skeleton fixed raw_tags raw = true ->
  P.check_annotated_body #|defs| defs fixed tags (annotation_skeleton t) [] = true.
Proof.
  intros typed erased signature classification checked.
  unfold check_target in checked. rw -erased in checked.
  rw (template_guard_skeleton_of_typed injectivity heads normalization _ _ _ wfΣ typed)
    in checked.
  have length_agrees : #|skeleton| = #|defs|.
  { now rw -(length_map rarg skeleton) signature length_map. }
  rw length_agrees in checked.
  rw (PCUICFixPremGuardNoCumulLemmas.Body.check_annotated_body_signature
    _ _ _ _ _ signature) in checked.
  have names := nl_skeleton_names t 0.
  have agrees := @PCUICFixPremGuardNoCumulLemmas.Body.annotated_body_upto
    #|defs| defs fixed empty_global_env eq eq (annotation_skeleton t)
    0 (nl (annotation_skeleton t)) tags raw_tags [] []
    (eq_sym classification) All2_nil names.
  now rw agrees.
Qed.
End Targets.

End GuardShape.

(** * Variable scopes and reduction *)

Module VariableScope.

(** Scope of reconstructed annotations used by the local PremGuardNoCumul proof. *)
Import ssreflect ssrbool Lia.
Import utils.
Import config BasicAst Universes Reflect.

Import PCUICAst PCUICTyping PCUICCases PCUICOnFreeVars PCUICPrimitive PCUICInduction PCUICLiftSubst
  PCUICClosed PCUICClosedTyp PCUICUnivSubst PCUICContextSubst PCUICAnnotatedSpine PCUICGlobalEnv
  PCUICAnnotationSkeleton PCUICGuardSpecification PCUICConversionBoundary PCUICPrimitiveFree
  PCUICRecursionSyntax PCUICReflect PCUICWfUniverses PCUICContextSubst PCUICCaseInstantiation.
Import PCUICComputationalNormalSound PCUICOnFreeVarsSpec PCUICNormalCertificate PCUICAlphaCase.
Import PCUICRenameTyp.

Import TemplateDirectCheck TemplateDirectCheckApplication TemplateDirectCheckEliminations
  TemplateDirectConversionModel TemplateConversionFoundations TemplateConversionSimulations.
Import TemplateFixPremGuardNoCumul.
Import PCUICToTemplate.
Import PCUICEnvironment.

Module P := PCUICFixPremGuardNoCumul.

Set Default Goal Selector "!".

Lemma noccur_between_mkApps depth width head args :
  Ast.noccur_between depth width (Ast.mkApps head args) =
    (Ast.noccur_between depth width head &&
       forallb (Ast.noccur_between depth width) args).
Proof.
  destruct args as [|a args]; [now rw andb_true_r|].
  destruct head; try reflexivity.
  cbn [Ast.mkApps Ast.noccur_between].
  now rw forallb_app andb_assoc.
Qed.

Definition entry_prefix_scope depth width (index : nat) :=
  (index <? depth) || (depth + width <=? index).

Lemma entry_scope_shift more depth width :
  shiftnP more (entry_prefix_scope depth width) ≐1
  entry_prefix_scope (more + depth) width.
Proof.
  intros index. unfold shiftnP, entry_prefix_scope.
  apply Bool.eq_true_iff_eq.
  rw !orb_true_iff !Nat.ltb_lt !Nat.leb_le. lia.
Qed.


Lemma raw_scope_checks_cast_targets raw :
  forall depth width,
    Ast.noccur_between depth width raw = true ->
    cast_targets_avoid depth width raw = true.
Proof.
  revert raw. fix descend 1. intros raw depth width scope.
  destruct raw; cbn [Ast.noccur_between cast_targets_avoid] in *; try reflexivity.
  - induction args as [|a args ih]; [reflexivity|].
    move/andP: scope => [head tail]. apply/andP. split; [now apply descend|now apply ih].
  - move/andP: scope => [operand target]. apply/andP. split; [exact target|now apply descend].
  - move/andP: scope => [domain codomain]. apply/andP. split; now apply descend.
  - move/andP: scope => [domain body]. apply/andP. split; now apply descend.
  - move/andP: scope => [/andP [value dtype] body].
    apply/andP. split; [apply/andP; split|]; now apply descend.
  - move/andP: scope => [head arguments]. apply/andP. split; [now apply descend|].
    clear head raw. induction args as [|a args ih]; [reflexivity|].
    move/andP: arguments => [first rest]. apply/andP. split; [now apply descend|now apply ih].
  - destruct type_info as [instance params context motive indices].
    cbn [Ast.test_predicate Ast.pparams Ast.pcontext Ast.preturn Ast.pinvert] in *.
    move/andP: scope => [/andP [predicate subject] branch].
    move/andP: predicate => [/andP [params_ok motive_ok] indices_ok].
    apply/andP. split; [apply/andP; split|].
    + apply/andP. split; [apply/andP; split|].
      * clear motive_ok indices_ok subject branch.
        change (forallb (Ast.noccur_between depth width) params = true) in params_ok.
        change (forallb (cast_targets_avoid depth width) params = true).
        induction params as [|a args ih]; [reflexivity|].
        move/andP: params_ok => [head tail]. apply/andP. split; [now apply descend|now apply ih].
      * now apply descend.
      * destruct indices as [indices|]; [|reflexivity].
        clear params_ok motive_ok subject branch. cbn [option_default] in *.
        induction indices as [|a args ih]; [reflexivity|].
        move/andP: indices_ok => [head tail]. apply/andP. split; [now apply descend|now apply ih].
    + now apply descend.
    + clear params_ok motive_ok indices_ok subject.
      induction branches as [|[names body] branches ih]; [reflexivity|].
      move/andP: branch => [head tail]. apply/andP. split; [now apply descend|now apply ih].
  - now apply descend.
  - set (body_depth := (#|mfix| + depth)%nat) in *. clearbody body_depth.
    induction mfix as [|d defs ih]; [reflexivity|].
    move/andP: scope => [/andP [dtype body] tail].
    apply/andP. split; [apply/andP; split; now apply descend|now apply ih].
  - set (body_depth := (#|mfix| + depth)%nat) in *. clearbody body_depth.
    induction mfix as [|d defs ih]; [reflexivity|].
    move/andP: scope => [/andP [dtype body] tail].
    apply/andP. split; [apply/andP; split; now apply descend|now apply ih].
  - move/andP: scope => [/andP [entries default] dtype].
    apply/andP. split; [apply/andP; split; [|now apply descend]|now apply descend].
    clear default dtype. induction arr as [|a args ih]; [reflexivity|].
    move/andP: entries => [head tail]. apply/andP. split; [now apply descend|now apply ih].
  - now apply descend.
Qed.


Section CastScopeTransfer.
Context {declarations : Ast.Env.global_declarations}
  `{signature_backend : direct_signature_backend declarations}
  (valid_instance : universes_decl -> Instance.t -> bool).
Local Abbreviation view := (direct_cast_view declarations valid_instance).

(** Restore the erased cast targets using the separately checked scope of
    every target. *)
Lemma cast_targets_restore_scope raw :
  forall depth width,
    cast_targets_avoid depth width raw = true ->
    Ast.noccur_between depth width (view raw) = true ->
    Ast.noccur_between depth width raw = true.
Proof.
  revert raw. fix IH 1. intros raw depth width casts visible.
  destruct raw; cbn [cast_targets_avoid direct_cast_view Ast.noccur_between] in *; try exact visible;
    try reflexivity.
  - move/andP: casts => [target body].
    apply/andP. split; [eapply IH; eassumption|exact target].
  - move/andP: casts => [cdomain ccodomain].
    move/andP: visible => [vdomain vcodomain].
    apply/andP. split; eapply IH; eassumption.
  - move/andP: casts => [cdomain cbody].
    move/andP: visible => [vdomain vbody].
    apply/andP. split; eapply IH; eassumption.
  - move/andP: casts => [/andP [cvalue ctype] cbody].
    move/andP: visible => [/andP [vvalue vtype] vbody].
    apply/andP. split; [apply/andP; split|]; eapply IH; eassumption.
  - destruct (Ast.isApp raw); [exact visible|].
    destruct args as [|first args]; [exact visible|].
    rw noccur_between_mkApps in visible.
    move/andP: casts => [chead cargs].
    move/andP: visible => [vhead vargs].
    apply/andP. split.
    + destruct (direct_saturated declarations raw #|first :: args|);
        [exact vhead|eapply IH; eassumption].
    + clear chead vhead. induction (first :: args) as [|arg args' iargs]; [reflexivity|].
      cbn [map forallb] in *.
      move/andP: cargs => [cv ctail].
      move/andP: vargs => [vv vtail].
      apply/andP. split; [eapply IH; eassumption|exact (iargs ctail vtail)].
  - destruct type_info as [instance params context motive indices].
    cbn [Ast.map_predicate Ast.test_predicate Ast.pcontext Ast.pparams Ast.preturn Ast.pinvert] in *.
    move/andP: casts => [/andP [cpredicate cscrutinee] cbranches].
    move/andP: visible => [/andP [vpredicate vscrutinee] vbranches].
    apply/andP. split; [apply/andP; split|].
    + change (forallb (cast_targets_avoid depth width) params &&
        cast_targets_avoid (#|context| + depth) width motive &&
        option_default (forallb (cast_targets_avoid depth width)) indices true = true) in cpredicate.
      change (forallb (Ast.noccur_between depth width) (map view params) &&
        Ast.noccur_between (#|context| + depth) width (view motive) &&
        option_default (forallb (Ast.noccur_between depth width)) (option_map (map view) indices) true = true)
        in vpredicate.
      change (forallb (Ast.noccur_between depth width) params &&
        Ast.noccur_between (#|context| + depth) width motive &&
        option_default (forallb (Ast.noccur_between depth width)) indices true = true).
      move/andP: cpredicate => [/andP [cparams cmotive] cindices].
      move/andP: vpredicate => [/andP [vparams vmotive] vindices].
      apply/andP. split; [apply/andP; split|].
      * clear cmotive vmotive cindices vindices. induction params as [|param params ip]; [reflexivity|].
        cbn [map forallb] in *.
        move/andP: cparams => [cv ctail].
        move/andP: vparams => [vv vtail].
        apply/andP. split; [eapply IH; eassumption|exact (ip ctail vtail)].
      * eapply IH; eassumption.
      * destruct indices as [indices|]; [|reflexivity].
        clear cmotive vmotive cparams vparams.
        cbn [option_default option_map] in *.
        induction indices as [|index indices ii]; [reflexivity|].
        cbn [map forallb] in *.
        move/andP: cindices => [cv ctail].
        move/andP: vindices => [vv vtail].
        apply/andP. split; [eapply IH; eassumption|exact (ii ctail vtail)].
    + eapply IH; eassumption.
    + clear cpredicate vpredicate cscrutinee vscrutinee.
      induction branches as [|[brctx brbody] branches ib]; [reflexivity|].
      cbn [map forallb Ast.bcontext Ast.bbody Ast.map_branch Ast.test_branch Ast.test_branches_k] in *.
      move/andP: cbranches => [cb ctail].
      move/andP: vbranches => [vb vtail].
      apply/andP. split; [eapply IH; eassumption|exact (ib ctail vtail)].
  - eapply IH; eassumption.
  - rw length_map in visible.
    set (body_depth := (#|mfix| + depth)%nat) in *. clearbody body_depth.
    induction mfix as [|[name dtype body rarg] defs idefs]; [reflexivity|].
    cbn [map forallb TemplateBasicAst.map_def TemplateBasicAst.test_def
      TemplateBasicAst.dtype TemplateBasicAst.dbody] in *.
    move/andP: casts => [/andP [ctype cbody] ctail].
    move/andP: visible => [/andP [vtype vbody] vtail].
    apply/andP. split; [apply/andP; split|exact (idefs ctail vtail)];
      eapply IH; eassumption.
  - rw length_map in visible.
    set (body_depth := (#|mfix| + depth)%nat) in *. clearbody body_depth.
    induction mfix as [|[name dtype body rarg] defs idefs]; [reflexivity|].
    cbn [map forallb TemplateBasicAst.map_def TemplateBasicAst.test_def
      TemplateBasicAst.dtype TemplateBasicAst.dbody] in *.
    move/andP: casts => [/andP [ctype cbody] ctail].
    move/andP: visible => [/andP [vtype vbody] vtail].
    apply/andP. split; [apply/andP; split|exact (idefs ctail vtail)];
      eapply IH; eassumption.
  - move/andP: casts => [/andP [cvalues cdefault] ctype].
    move/andP: visible => [/andP [vvalues vdefault] vtype].
    apply/andP. split; [apply/andP; split|].
    + clear cdefault vdefault ctype vtype.
      induction arr as [|item arr iarr]; [reflexivity|].
      cbn [map forallb] in *.
      move/andP: cvalues => [cv ctail].
      move/andP: vvalues => [vv vtail].
      apply/andP. split; [eapply IH; eassumption|exact (iarr ctail vtail)].
    + eapply IH; eassumption.
    + eapply IH; eassumption.
Qed.

End CastScopeTransfer.


Lemma older_relative_type_avoids_scope depth width index (d : context_decl) :
  depth + width <= index ->
  on_free_vars xpredT d.(decl_type) ->
  on_free_vars (fun i => (i <? depth) || (depth + width <=? i))
    (lift0 (S index) d.(decl_type)).
Proof.
  intros older schemas.
  apply on_free_vars_lift0.
  eapply on_free_vars_impl; [|exact schemas].
  intros i _. unfold addnP.
  apply/orP. right. apply Nat.leb_le. lia.
Qed.


Lemma annotation_free_vars_of_scope t :
  forall scope mode, on_free_vars scope t -> P.annotation_free_vars mode scope t = true.
Proof.
  induction t using term_forall_list_ind; intros scope mode scoped;
    cbn [on_free_vars P.annotation_free_vars] in scoped |- *;
    try solve [destruct mode; auto];
    try solve [rtoProp; intuition eauto].
  all: try solve [
    apply forallb_forall; intros arg member;
    destruct (All_In _ _ _ member X) as [ih];
    apply ih; exact (proj1 (forallb_forall _ _) scoped arg member)].
  - move/and4P: scoped => [value dtype body codomain].
    apply/and4P. split; eauto.
  - move/and4P: scoped => [domain codomain head arg].
    apply/and4P. split; eauto.
  - destruct X as [params [indices [_ ret]]].
    move/and5P: scoped => [pars_ok ret_ok _ subject_ok branches_ok].
    move/andP: pars_ok => [pars_ok indices_ok'].
    apply/and4P. split.
    + apply/andP. split.
      * apply forallb_All in pars_ok; apply All_forallb.
        eapply All_impl; [exact (All_prod _ _ _ _ params pars_ok)|].
        intros arg [ih scoped_arg]. now apply ih.
      * apply forallb_All in indices_ok'; apply All_forallb.
        eapply All_impl; [exact (All_prod _ _ _ _ indices indices_ok')|].
        intros arg [ih scoped_arg]. now apply ih.
    + now apply ret.
    + now apply IHt.
    + apply forallb_All in branches_ok; apply All_forallb.
      eapply All_impl; [exact (All_prod _ _ _ _ X0 branches_ok)|].
      intros br [[_ ih] scoped_branch].
      move/andP: scoped_branch => [_ body_ok]. now apply ih.
  - move/andP: scoped => [params_ok argument_ok]. apply/andP. split; [|now apply IHt].
    apply forallb_All in params_ok; apply All_forallb.
    eapply All_impl; [exact (All_prod _ _ _ _ X params_ok)|].
    intros arg [ih scoped_arg]. now apply ih.
  - apply forallb_All in scoped; apply All_forallb.
    eapply All_impl; [exact (All_prod _ _ _ _ X scoped)|].
    intros def [[ih_type ih_body] scoped_def]. unfold test_def in *.
    move/andP: scoped_def => [type_ok body_ok]. apply/andP. split; eauto.
  - apply forallb_All in scoped; apply All_forallb.
    eapply All_impl; [exact (All_prod _ _ _ _ X scoped)|].
    intros def [[ih_type ih_body] scoped_def]. unfold test_def in *.
    move/andP: scoped_def => [type_ok body_ok]. apply/andP. split; eauto.
  - destruct p as [? []]; cbn in *; try reflexivity.
    destruct X as [type_ih [default_ih values_ih]].
    move/andP: scoped => [/andP [values_ok default_ok] type_ok].
    apply/andP. split; [apply/andP; split|]; try now auto.
    apply forallb_All in values_ok; apply All_forallb.
    eapply All_impl; [exact (All_prod _ _ _ _ values_ih values_ok)|].
    intros value [ih scoped_value]. now apply ih.
Qed.


Lemma check_uniform_arguments_from_scope nuniform nfixed (member : def sort term) args :
  P.structural_arguments member.(rarg) member.(dtype) = Some args ->
  forallb (on_free_vars (Nat.leb (member.(rarg) - nfixed))) (firstn nuniform args) = true ->
  P.check_uniform_arguments nuniform nfixed member = true.
Proof.
  intros arguments scoped.
  unfold P.check_uniform_arguments. rw arguments.
  apply forallb_forall. intros arg appears.
  apply annotation_free_vars_of_scope.
  exact (proj1 (forallb_forall _ _) scoped arg appears).
Qed.


(** The varying arguments occupy the inner part of the context. Older
    declarations cannot depend on these binders. *)
Lemma context_avoids_initial_interval Γ width :
  is_closed_context Γ ->
  on_ctx_free_vars (Nat.leb width) Γ.
Proof.
  intro closed.
  rw -on_free_vars_ctx_on_ctx_free_vars_closedP in closed.
  unfold on_ctx_free_vars.
  apply alli_Alli. apply forall_nth_error_Alli.
  intros index d found. cbn [Nat.add].
  apply/implyP. intro older.
  have within : closedP #|Γ| xpredT (0 + index)%nat.
  { unfold closedP.
    pose proof (below := nth_error_Some_length found). apply Nat.ltb_lt in below.
    now rw below. }
  pose proof (scoped := nth_error_on_free_vars_ctx
    (closedP #|Γ| xpredT) 0 Γ index d closed within found).
  unfold on_free_vars_decl.
  eapply test_decl_impl; [|exact scoped].
  intros t typed_decl.
  eapply on_free_vars_impl; [|exact typed_decl].
  intros i _. unfold addnP.
  apply Nat.leb_le in older. apply Nat.leb_le. lia.
Qed.

Lemma scoped_relative_type Γ scope index d :
  on_ctx_free_vars scope Γ ->
  scope index ->
  nth_error Γ index = Some d ->
  on_free_vars scope (lift0 (S index) d.(decl_type)).
Proof.
  intros context_ok allowed found.
  pose proof (scoped := nth_error_on_free_vars_ctx scope 0 Γ index d context_ok allowed found).
  apply on_free_vars_lift0.
  now move/andP: scoped => [_ type_scope].
Qed.

Lemma scoped_relative_value Γ scope index body :
  on_ctx_free_vars scope Γ ->
  scope index ->
  option_map decl_body (nth_error Γ index) = Some (Some body) ->
  on_free_vars scope (lift0 (S index) body).
Proof.
  intros context_ok allowed found.
  destruct (nth_error Γ index) as [d|] eqn:declared; [|discriminate].
  injection found as body_eq.
  pose proof (scoped := nth_error_on_free_vars_ctx scope 0 Γ index d context_ok allowed declared).
  apply on_free_vars_lift0.
  move/andP: scoped => [body_scope _].
  cbn in body_eq. now rw body_eq in body_scope.
Qed.

Local Lemma scoped_up_at scope arity target subject :
  on_free_vars scope arity ->
  on_free_vars scope subject ->
  on_free_vars scope (up_at arity target subject).
Proof.
  destruct arity; cbn [up_at on_free_vars]; intros arity_ok subject_ok;
    first [exact subject_ok|now apply/andP; split].
Qed.

Local Lemma scoped_application_argument scope f args arg :
  on_free_vars scope (mkApps f args) ->
  In arg args ->
  on_free_vars scope arg.(aa_arg).
Proof.
  rw on_free_vars_mkApps.
  move/andP => [_ scoped] member.
  pose proof (selected := proj1 (forallb_forall _ _) scoped arg member).
  move/and3P: selected => [_ _ arg_scope]. exact arg_scope.
Qed.

Local Lemma scoped_application_argument_step scope f pre a suffix replacement :
  (on_free_vars scope a.(aa_arg) -> on_free_vars scope replacement) ->
  on_free_vars scope (mkApps f (pre ++ a :: suffix)) ->
  on_free_vars scope (mkApps f (pre ++
    mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
      a.(aa_dom) a.(aa_cod) replacement :: suffix)).
Proof.
  intros arg_step.
  rw !on_free_vars_mkApps !forallb_app.
  move/andP => [head /andP [prefix tail]].
  cbn [forallb] in tail |- *.
  move/andP: tail => [/and3P [domain codomain operand] rest].
  have replacement_ok :
    on_free_vars_annot scope (mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
      a.(aa_dom) a.(aa_cod) replacement).
  { apply/and3P. split; [exact domain|exact codomain|now apply arg_step]. }
  now rw head prefix replacement_ok rest.
Qed.

Section ScopedReduction.
Import TypingCertificates.
Context {cf : checker_flags} {gc : GuardChecker}
  {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

Local Lemma scoped_quotient_domain scope constant declaration inst n1 n2 n3 na sa sb A B :
  declared_constant Σ constant declaration ->
  quot_function_domain declaration.(cst_type) inst n1 n2 n3 =
    Some (tProd na sa sb A B) ->
  on_free_vars scope n1.(aa_arg) ->
  on_free_vars scope n2.(aa_arg) ->
  on_free_vars scope n3.(aa_arg) ->
  on_free_vars scope (tProd na sa sb A B).
Proof.
  intros declared.
  pose proof (closed_type := declared_constant_closed_type (wfΣ := wfΣ) declared).
  have closed_inst : closedn 0 declaration.(cst_type)@[inst] by now rw closedn_subst_instance.
  unfold quot_function_domain.
  destruct declaration.(cst_type)@[inst]; try discriminate.
  destruct t2; try discriminate.
  destruct t2_2; try discriminate.
  destruct t2_2_2; try discriminate.
  intros [= domain_eq] arg1 arg2 arg3.
  cbn [closedn] in closed_inst.
  move/andP: closed_inst => [_ /andP [_ /andP [_ /andP [domain_closed _]]]].
  rw -domain_eq. apply on_free_vars_subst; [cbn; now rw arg1 arg2 arg3|].
  rw closedP_on_free_vars in domain_closed.
  eapply on_free_vars_impl; [|exact domain_closed].
  intros i below. apply/orP. left.
  unfold closedP in below. destruct (i <? 3) eqn:bound; [exact bound|discriminate].
Qed.

Local Lemma scoped_quotient_application scope constant declaration inst n1 n2 n3 n4 later
    mk inst_mk mk1 mk2 mk3 na sa sb A B :
  declared_constant Σ constant declaration ->
  quot_function_domain declaration.(cst_type) inst n1 n2 n3 =
    Some (tProd na sa sb A B) ->
  (exists used, In used later /\ aa_arg used = mkApps (tConst mk inst_mk) [mk1; mk2; mk3]) ->
  on_free_vars scope (mkApps (tConst constant inst) ([n1; n2; n3; n4] ++ later)) ->
  on_free_vars scope (tApp na sa sb A B n4.(aa_arg) mk3.(aa_arg)).
Proof.
  intros declared domain [used [used_mem used_eq]] scoped.
  have argument_ok arg : In arg ([n1; n2; n3; n4] ++ later) -> on_free_vars scope (aa_arg arg).
  { now eapply scoped_application_argument. }
  pose proof (used_ok := argument_ok used (in_or_app _ _ _ (or_intror used_mem))).
  rw used_eq in used_ok.
  have mk3_ok : on_free_vars scope (aa_arg mk3).
  { eapply scoped_application_argument; [exact used_ok|now right; right; left]. }
  have product_ok := scoped_quotient_domain _ _ _ _ _ _ _ _ _ _ _ _ declared domain
    (argument_ok _ (or_introl eq_refl)) (argument_ok _ (or_intror (or_introl eq_refl)))
    (argument_ok _ (or_intror (or_intror (or_introl eq_refl)))).
  move/andP: product_ok => [domain_ok codomain_ok].
  cbn [on_free_vars]. apply/and4P. split; try assumption.
  exact (argument_ok _ (or_intror (or_intror (or_intror (or_introl eq_refl))))).
Qed.

Local Lemma scoped_constructor_iota scope ci p brs ctor u args br :
  on_free_vars scope (tCase ci p (tConstruct ci.(ci_ind) ctor u args) brs) ->
  nth_error brs ctor = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  on_free_vars scope (iota_red ci.(ci_npar) p args br).
Proof.
  cbn [on_free_vars].
  move/and5P => [/andP [params_ok _] _ _ args_ok branches_ok] nth args_count.
  pose proof (selected := nth_error_forallb nth branches_ok).
  move/andP: selected => [cache_ok body_ok].
  now apply on_free_vars_iota_red.
Qed.

Local Lemma scoped_irrelevant_iota scope Γ ci p c brs
    (data : irrelevant_case_data Σ Γ ci p c brs) :
  on_free_vars scope (tCase ci p c brs) ->
  on_free_vars scope (ic_reduct data).
Proof.
  cbn [on_free_vars].
  move/and5P => [/andP [params_ok indices_ok] _ predicate_ok subject_ok branches_ok].
  destruct (inversion_tCase (wfΣ := wfΣ) (ic_case_typing data))
    as [md [id [indices [ps [declared [_ [_ [side [branches _]]]]]]]]].
  pose proof (ic_declared data) as declared_input.
  unshelve eapply declared_inductive_to_gen in declared_input, declared; tea.
  destruct (declared_inductive_inj declared_input declared) as [-> ->].
  destruct side as [npars pred_wf].
  destruct branches as [_ annotated_branches].
  have branch_nth : nth_error brs 0 = Some (ic_branch data).
  { generalize (ic_one_branch data). generalize (ic_branch data).
    intros branch only_branch. now rw only_branch. }
  destruct (All2i_nth_error_r _ _ _ _ _ _ annotated_branches branch_nth)
    as [cd [selected [cache _]]].
  rw (ic_one_constructor data) in selected. injection selected as <-.
  have constructor_declared :
    declared_constructor Σ (ci.(ci_ind), 0) (ic_mdecl data) (ic_idecl data) (ic_cdecl data).
  { split; [exact (ic_declared data)|now rw (ic_one_constructor data)]. }
  have cached_schema : test_context_k (fun k => on_free_vars (closedP k xpredT))
      #|p.(pparams)| (cstr_branch_context ci.(ci_ind) (ic_mdecl data) (ic_cdecl data)).
  { rw test_context_k_closed_on_free_vars_ctx -closedn_ctx_on_free_vars
      (wf_predicate_length_pars pred_wf).
    exact (closed_cstr_branch_context_npars (wfΣ := wfΣ) constructor_declared). }
  pose proof (selected_ok := nth_error_forallb branch_nth branches_ok).
  move/andP: selected_ok => [stored_ok body_ok].
  set (ctx := inst_case_branch_context p (ic_branch data)).
  have ctx_ok : on_free_vars_ctx scope ctx.
  { unfold ctx, inst_case_branch_context.
    eapply PCUICOnFreeVars.on_free_vars_ctx_inst_case_context; [reflexivity|exact params_ok|exact stored_ok]. }
  unfold ic_reduct, case_branch_result.
  rw case_branch_type_fst (case_branch_context_eq cache).
  fold ctx.
  eapply on_free_vars_iota_red;
    [|exact params_ok|exact stored_ok|exact body_ok|].
  - rw forallb_rev.
    apply on_free_vars_make_projections;
      try assumption; [|lia].
    unfold ctx. rw inst_case_branch_context_length. symmetry. exact (All2_length cache).
  - rw List.length_rev make_projections_length.
    unfold ctx. now rw inst_case_context_assumptions.
Qed.

Local Definition scoped_reduction (scope : nat -> bool) (j : normalization_judgment) : Prop :=
  match j with
  | nj_step Γ t u | nj_red Γ t u =>
      on_ctx_free_vars scope Γ -> on_free_vars scope t -> on_free_vars scope u
  | _ => True
  end.

Lemma scoped_certified_head_reduction scope j (derivation : certified_derivation Σ j) :
  scoped_reduction scope j.
Proof.
  induction derivation; cbn [scoped_reduction] in *; try exact I;
    intros context_ok scoped;
    try solve [
      exact scoped |
      cbn [on_free_vars] in scoped |- *; repeat match goal with
      | H : is_true (_ && _) |- _ => move/andP: H => [? ?]
      | H : (_ && _) = true |- _ => move/andP: H => [? ?]
      end;
      first [apply on_free_vars_subst1; assumption | solve [repeat (apply/andP; split); eauto]] |
      eapply scoped_relative_value; eassumption |
      eapply scoped_constructor_iota; eassumption |
      eapply scoped_irrelevant_iota; eassumption |
      eapply IHderivation2; [exact context_ok|eapply IHderivation1; eassumption] |
      eapply scoped_application_argument_step; [exact (IHderivation context_ok)|exact scoped] ].
  - rw on_free_vars_subst_instance.
    apply closed_on_free_vars. eapply declared_constant_closed_body; [exact wfΣ|eassumption|eassumption].
  - cbn [on_free_vars] in scoped |- *.
    move/andP: scoped => [parameters application].
    rw on_free_vars_mkApps in application.
    move/andP: application => [cofix_ok args_ok].
    apply/andP. split; [exact parameters|].
    rw on_free_vars_mkApps args_ok andb_true_r.
    eapply on_free_vars_unfold_cofix; eassumption.
  - cbn [on_free_vars] in scoped.
    move/andP: scoped => [_ args_ok].
    eapply nth_error_forallb; eassumption.
  - rw on_free_vars_mkApps in scoped. rw on_free_vars_mkApps.
    move/andP: scoped => [fix_ok args_ok].
    rw args_ok andb_true_r. eapply on_free_vars_unfold_fix; eassumption.
  - change (on_free_vars scope (mkApps (tConst lift u) ([n1; n2; n3; n4] ++ [n5; n6])) = true)
      in scoped.
    eapply scoped_quotient_application with (constant := lift) (declaration := decl) (later := [n5; n6]);
      [eassumption|eassumption| |exact scoped].
    exists n6. split; [now right; left|eassumption].
  - change (on_free_vars scope (mkApps (tConst lift u) ([n1; n2; n3; n4; n5] ++ [n6])) = true)
      in scoped.
    change (on_free_vars scope (mkApps (tConst lift u) ([n1; n2; n3; n4; n5] ++
      [mk_app_annot n6.(aa_name) n6.(aa_sdom) n6.(aa_scod) n6.(aa_dom) n6.(aa_cod) q'])) = true).
    eapply scoped_application_argument_step; [exact (IHderivation context_ok)|exact scoped].
  - change (on_free_vars scope (mkApps (tConst ind u) ([n1; n2; n3; n4] ++ [n5])) = true)
      in scoped.
    eapply scoped_quotient_application with (constant := ind) (declaration := decl) (later := [n5]);
      [eassumption|eassumption| |exact scoped].
    exists n5. split; [now left|eassumption].
  - change (on_free_vars scope (mkApps (tConst ind u) ([n1; n2; n3; n4] ++ [n5])) = true)
      in scoped.
    change (on_free_vars scope (mkApps (tConst ind u) ([n1; n2; n3; n4] ++
      [mk_app_annot n5.(aa_name) n5.(aa_sdom) n5.(aa_scod) n5.(aa_dom) n5.(aa_cod) q'])) = true).
    eapply scoped_application_argument_step; [exact (IHderivation context_ok)|exact scoped].
  - cbn [on_free_vars] in scoped.
    move/and4P: scoped => [_ _ /andP [/andP [domain codomain] function] argument].
    apply scoped_up_at.
    + now apply on_free_vars_subst1.
    + cbn [on_free_vars]. apply/and4P. now repeat split.
  - unfold nat_literal_view. destruct (NatLit.pred_view value); reflexivity.
Qed.

Lemma scoped_whred Γ scope t u :
  on_ctx_free_vars scope Γ ->
  whred Σ Γ t u ->
  on_free_vars scope t ->
  on_free_vars scope u.
Proof.
  intros context_ok reduced scoped.
  exact (scoped_certified_head_reduction scope _ reduced context_ok scoped).
Qed.

End ScopedReduction.

End VariableScope.

(** * Constructor types and recursive signatures *)

Module ConstructorTypes.

Import TemplateAnnotationDerivation.
Import TemplateDirectCheckTrace TemplateDirectCheckApplicationTrace.
Import DepElim.
Import PCUICContextConversionTyp.
Import PCUICSubstCongr.
Import utils.
Import config BasicAst Universes.

Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotationSkeleton PCUICGuardSpecification
  PCUICNamelessDef PCUICAstUtils PCUICEquality PCUICInduction PCUICWfUniverses PCUICOnFreeVars
  PCUICSigmaCalculus PCUICConversionChain PCUICLiftSubst.

Import Kernames.



Import PCUICContextSelfInstantiation PCUICFixArgumentRelevance PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICChainCollapse
  PCUICErasureNormalDeterminism PCUICOnFreeVarsConv PCUICClosedConv PCUICAlphaCase PCUICNormalSound
  PCUICArityRaise PCUICRaiseJoin PCUICComputationalNormalSound PCUICOnFreeVarsSpec.
Import PCUICAlphaAdmissible PCUICConversionBoundary PCUICRecursionSyntax.
Import TemplateStaged TemplateConversion TemplateDirectCheck TemplateDirectUniverseLevels
  TemplateDirectCheckEliminations TemplateDirectConversionModel TemplateDirectInductiveCorrectness
  TemplateConversionFoundations TemplateConversionTwoContexts TemplateGuardSpecification
  TemplateRecursiveWellformed TemplateDirectDeclarationCheck TemplateConversionSimulations.
Import PCUICSafeConversionElChains.

Import PCUICRaiseInterpolation TemplateConversionCumul TemplateConversionCumulSound
  TemplateConversionSplitTypes TemplateConversionVerdicts.


Import TemplateStructuralGuard TemplateStructuralGuardTyping.
Import TemplateRecursiveTyping TemplateConversionEnvironmentModel TemplateDirectCheckApplication.


Import Util Partial.
Import ssreflect ssrbool Lia.

Import PCUICEnvironment TemplateConversionContexts TemplateBidirectional.
Import PCUICPrimitive PCUICCases PCUICClosed PCUICClosedTyp PCUICUnivSubst PCUICContextSubst
  PCUICAnnotatedSpine PCUICGlobalEnv PCUICRenameTyp PCUICAnnotatedTypingUnique PCUICSubstitution
  PCUICAnnotatedCumulTyping PCUICSubslet PCUICAnnotatedTypingBoundary PCUICInductiveRenaming
  PCUICEraseAnnotations.
Import Reflect.
Import PCUICFixShape PCUICFixShapeNameless.
Import PCUICToTemplate TemplateSyntaxEquality.
Module P := PCUICFixPremGuardNoCumul.
Module R := TemplateAnnotationDerivation.


Module FieldSpines := TemplateSyntacticPositivityEliminatorsCorrect.Coincide.

Import TemplateFixPremGuardNoCumul.
Import TemplateConversionBinderNames.


Set Default Goal Selector "!".

Module Uniform := PCUICSyntacticPositivityUniformParameters.
Module Descent := PCUICFixPremGuardNoCumulLemmas.Descent.


Import BodyGuard.

Section ReconstructedResults.
Context {pc : PositivityCriterion} {pst : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma direct_global_eta_closed raw subject signature :
  direct_global_eta_trace (Σ := Σ) raw subject signature ->
  closed subject * closed signature.
Proof.
  intros eta.
  destruct eta as [ind u md body declared instance_ok|ind ctor u md body cd declared instance_ok].
  - pose proof (boundary := conv_boundary_ind_telescope (wfΣ := wfΣ) (Γ := [])
      localenv_nil declared instance_ok).
    pose proof boundary.1 as closed_telescope. rw app_context_nil_l in closed_telescope.
    have walk := ctx_inst_closed_self (positivity_stable := pst)
      (gcc := gcc)
      (wfΣ := wfΣ) (Γ := []) closed_telescope localenv_nil.
    have core := type_Ind Σ _ ind u _ md body boundary.1 declared instance_ok walk.
    have sort_typed := type_Sort Σ _ _ boundary.1 boundary.2.
    destruct (type_annotated_lambda (wfΣ := wfΣ) core sort_typed) as [closed_term closed_type].
    exact (subject_closed (wfΣ := wfΣ) closed_term, subject_closed (wfΣ := wfΣ) closed_type).
  - pose proof (boundary := conv_boundary_cstr_telescope (wfΣ := wfΣ) (Γ := [])
      localenv_nil declared instance_ok).
    pose proof boundary as closed_telescope. rw app_context_nil_l in closed_telescope.
    have walk := ctx_inst_closed_self (positivity_stable := pst)
      (gcc := gcc)
      (wfΣ := wfΣ) (Γ := []) closed_telescope localenv_nil.
    have sorted := conv_boundary_cstr_type_sorting (positivity_stable := pst)
      (gcc := gcc)
      (wfΣ := wfΣ) boundary declared instance_ok walk.
    have core := type_Construct Σ _ ind ctor u _ md body cd boundary declared instance_ok walk.
    destruct (type_annotated_lambda (wfΣ := wfΣ) core sorted) as [closed_term closed_type].
    exact (subject_closed (wfΣ := wfΣ) closed_term, subject_closed (wfΣ := wfΣ) closed_type).
Qed.

Lemma direct_global_empty_closed Γ raw subject signature :
  Σ ⨾ Γ ⊢ subject : signature ->
  direct_global_application_trace (Σ := Σ) (fun _ _ _ => unit) raw [] subject signature ->
  closed subject * closed signature.
Proof.
  intros typed saturated.
  have no_values sources values telescope :
      direct_argument_trace (fun _ _ _ => unit) sources values telescope ->
      sources = [] -> values = [].
  { induction 1; intro no_sources; try discriminate; auto. }
  have move_empty_arguments Ξ : ctx_inst (typing Σ) Γ [] Ξ -> ctx_inst (typing Σ) [] [] Ξ.
  { intros walk. remember (@nil term) as arguments eqn:no_arguments in walk.
    induction walk; try discriminate no_arguments; constructor; auto. }
  remember (@nil Ast.term) as raw_arguments eqn:empty in saturated.
  destruct saturated as [ind u md body raw_args args declared walk|
    ind ctor u md body cd raw_args args declared walk].
  - pose proof (no_values _ _ _ walk empty) as ->.
    split; reflexivity.
  - pose proof (no_values _ _ _ walk empty) as ->.
    destruct (inversion_tConstruct typed) as [actual_md [actual_body [actual_cd
      [_ [actual_declared [instance_ok typed_args]]]]]].
    pose proof (declared_constructor_to_gen (wfΣ := wfΣ) declared) as declared_gen.
    pose proof (declared_constructor_to_gen (wfΣ := wfΣ) actual_declared) as actual_declared_gen.
    destruct (declared_constructor_inj declared_gen actual_declared_gen) as [-> [-> ->]].
    have core := type_Construct Σ [] ind ctor u [] _ _ _
      localenv_nil actual_declared instance_ok (move_empty_arguments _ typed_args).
    exact (subject_closed (wfΣ := wfΣ) core, type_closed (wfΣ := wfΣ) core).
Qed.

Section GuardedConstructorResult.
Context (nfix : nat) (defs : mfixpoint) (fixed : nat) .
Lemma guarded_constructor_result Γ tags i k md id cd u args :
  declared_constructor Σ (i,k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope i md cd u)) ->
  fixed <= #|tags| ->
  All (fun a => P.check_annotated_body nfix defs fixed tags a [] = true) args ->
  P.check_annotated_body nfix defs fixed tags (cstr_node_type i md cd u args) [] = true.
Proof.
  intros declared consistent arguments in_scope guarded_arguments.
  have empty_wf : wf_local Σ [] by constructor.
  pose proof (conclusion := conv_boundary_cstr_conclusion (wfΣ := wfΣ) empty_wf declared consistent).
  have telescope_wf := typing_wf_local conclusion.
  rw app_context_nil_l in telescope_wf.
  have telescope_closed := closed_wf_local wfΣ telescope_wf.
  have telescope_definitions : guarded_context_definitions nfix defs fixed tags (cstr_telescope i md cd u).
  { pose proof (definitions := guarded_context_definitions_closed_instantiation nfix defs fixed tags
      (cstr_telescope i md cd u) [] in_scope telescope_closed ltac:(constructor)).
    now rw subst0_context in definitions. }
  pose proof (generated := PCUICCtxInst.ctx_inst_context_subst arguments).
  pose proof (guarded_values := check_annotated_body_context_subst nfix defs fixed tags _ _ _
    in_scope generated telescope_definitions guarded_arguments).
  have closed_conclusion := subject_closed (wfΣ := wfΣ) conclusion.
  have values_length := context_subst_length generated.
  rw app_context_nil_l values_length in closed_conclusion.
  rw -(PCUICConversionBoundary.cstr_concl_subst consistent generated).
  refine (check_annotated_body_subst_closed_telescope nfix defs fixed tags [] _ _
    in_scope _ guarded_values).
  now rw Nat.add_0_r.
Qed.

End GuardedConstructorResult.


End ReconstructedResults.
Section Block.
Context {pc : PositivityCriterion} {pst : PositivityStable}
  {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

Context {declarations : Ast.Env.global_declarations}
  `{signature_backend : direct_signature_backend declarations}
  (valid_instance : universes_decl -> Instance.t -> bool).
Local Abbreviation derives :=
  (R.annotation_derivation (Σ := Σ) (declarations := declarations)
    valid_instance).
Local Abbreviation raw_member := (TemplateBasicAst.def Ast.term).
Local Abbreviation member := (def sort term).

Record member_reconstruction Γ Ξ (raw : raw_member) (original : member) := {
  raw_name : TemplateBasicAst.dname raw = original.(dname);
  raw_rarg : TemplateBasicAst.rarg raw = original.(rarg);
  raw_sort_trace : derives (ej_sort Γ (TemplateBasicAst.dtype raw) original.(dtype) original.(dsort));
  raw_body_trace : derives (ej_check (Γ ,,, Ξ) (TemplateBasicAst.dbody raw)
    original.(dbody) (lift0 #|Ξ| original.(dtype)))
}.

Lemma split_block_derivation Γ Ξ raw original :
  derives (ej_mfix Γ Ξ raw original) ->
  All2 (member_reconstruction Γ Ξ) raw original.
Proof.
  induction raw in original |- *; intros traced; inversion traced; subst; constructor.
  - now constructor.
  - now apply IHraw.
Qed.
(** The final body choice keeps every field used by the recursive context
    and the guard's structural-argument lookup. *)
Definition reconstructed_signature (signature final : member) : Type :=
  recursive_signature signature final * Box (signature.(rarg) = final.(rarg)).
End Block.

End ConstructorTypes.

(** * Typing of re-annotation derivations *)

Module ReconstructionTyping.

Import TemplateAnnotationDerivation.
Import utils.
Import config Universes.

Import PCUICAst PCUICTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping
  PCUICConversionBoundary PCUICGlobalEnv PCUICGuardSpecification.
Import TemplateBidirectional TemplateConversion TemplateConversionTwoContexts
  TemplateDirectConversionModel TemplateAnnotationSearch TemplateDirectCheckTrace
  TemplateDirectCheckApplicationTrace.
Import Equations.
Import ssreflect ssrbool.


Section NoncumulativeChecking.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}
  {signatures : direct_signature_backend declarations}
  (valid_instance : universes_decl -> Instance.t -> bool).

Local Abbreviation reconstruct :=
  (@TemplateAnnotationDerivation.annotation_derivation cf gc Σ declarations signatures valid_instance).

(** Checking against a convertible type preserves the reconstructed term.
    The alternative in [checking] requires a cumulative typing rule. *)
Lemma noncumulative_checking_inversion Γ raw t A :
  use_cumulativity = false ->
  reconstruct (ej_check Γ raw t A) ->
  {T : term & reconstruct (ej_infer Γ raw t T) * (Σ ⨾ Γ ⊢ t : A)}%type.
Proof.
  intros disabled traced. depelim traced; try discriminate.
  match goal with [same : ej_check _ _ _ _ = ej_check _ _ _ _ |- _] => inversion same; subst; clear same end.
  match goal with
  | [shape : (_ = _) + _ |- _] =>
      destruct shape as [same|[P [b lifted]]]
  end.
  - subst. eexists. split; eassumption.
  - subst. exfalso.
    match goal with
    | [typed : ?sigma ⨾ ?gamma ⊢ up_at P b ?t : ?expected |- _] =>
        destruct P; cbn [up_at] in typed;
        first [pose proof (typing_tUp_cumulative typed)
              |pose proof (typing_tUpA_cumulative typed)]; congruence
    end.
Qed.
Context {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}
  (wfΣ : wf Σ).

Definition direct_trace_typing_goal (j : elaboration_judgment) : Type :=
  match j with
  | ej_infer Γ _ subject inferred => forall T, Σ ⨾ Γ ⊢ subject : T -> Σ ⨾ Γ ⊢ subject : inferred
  | ej_check Γ _ subject expected => Σ ⨾ Γ ⊢ subject : expected
  | ej_sort Γ _ subject s => Σ ⨾ Γ ⊢ subject : tSort s
  | _ => unit
  end.

Lemma direct_trace_typing j (trace : reconstruct j) : direct_trace_typing_goal j.
Proof.
  induction trace; cbn [direct_trace_typing_goal] in *.
  all: try solve [assumption | exact tt].
  all: intros actual typed.
  all: try solve [assumption].
  all: try solve [eapply (TemplateAnnotationSearch.principal_type_typing wfΣ typed); reflexivity].
  all: try solve [match goal with converted : _ ⨾ _ ⊢ _ ≡ _ : _ |- _ =>
    exact (conv_typing wfΣ _ _ _ _ converted).2 end].
  - match goal with origin : context [@direct_leaf_origin] |- _ => destruct origin end.
    all: eapply (TemplateAnnotationSearch.principal_type_typing wfΣ typed);
      cbn [TemplateAnnotationSearch.principal_type]; try solve [reflexivity | congruence].
    all: try solve [match goal with primitive : primitive_constant _ _ = Some _ |- _ => now rw primitive end].
    pose proof (declared_constant_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d) as lookup.
    apply declared_constant_lookup_gen in lookup.
    change (lookup_constant Σ kn = Some cb) in lookup.
    now rw lookup.
  - eapply (TemplateAnnotationSearch.principal_type_typing wfΣ typed).
    cbn [TemplateAnnotationSearch.principal_type].
    match goal with lookup : nth_error _ _ = Some _ |- _ => now rw lookup end.
  - match goal with saturated : context [@direct_global_application_trace] |- _ =>
      destruct saturated as
        [ind_ref univs block_decl ind_decl raw_argv argv declared argv_trace
        |ind_ref ctor univs block_decl ind_decl ctor_decl raw_argv argv declared argv_trace]
    end.
    + eapply (TemplateAnnotationSearch.principal_type_typing wfΣ typed).
      cbn [TemplateAnnotationSearch.principal_type].
      pose proof (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared) as lookup.
      apply declared_inductive_lookup_gen in lookup.
      change (lookup_inductive Σ ind_ref = Some (block_decl, ind_decl)) in lookup.
      now rw lookup.
    + eapply (TemplateAnnotationSearch.principal_type_typing wfΣ typed).
      cbn [TemplateAnnotationSearch.principal_type].
      pose proof (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared) as lookup.
      apply declared_constructor_lookup_gen in lookup.
      change (lookup_constructor Σ ind_ref ctor = Some (block_decl, ind_decl, ctor_decl)) in lookup.
      now rw lookup.
  - eapply (TemplateAnnotationSearch.principal_type_typing wfΣ typed).
    cbn [TemplateAnnotationSearch.principal_type].
    match goal with declaration : context [@declared_inductive] |- _ => rename declaration into declared end.
    pose proof (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared) as lookup.
    apply declared_inductive_lookup_gen in lookup.
    change (lookup_inductive Σ ci.(ci_ind) = Some (md, id)) in lookup.
    now rw lookup.
Qed.

Lemma direct_inference_trace_typing Γ raw source signature :
  reconstruct (ej_infer Γ raw source signature) ->
  forall T, Σ ⨾ Γ ⊢ source : T -> Σ ⨾ Γ ⊢ source : signature.
Proof. exact (direct_trace_typing (ej_infer Γ raw source signature)). Qed.
End NoncumulativeChecking.

End ReconstructionTyping.
