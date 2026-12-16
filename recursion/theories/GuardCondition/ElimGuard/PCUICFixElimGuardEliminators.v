(* Distributed under the terms of the MIT license. *)
(** Generated PCUIC eliminators pass ElimGuard. Both comparisons use the
    same annotated reference. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.Common Require Import BasicAst Universes config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICAnnotationSkeleton
  PCUICAstUtils PCUICWeakeningEnv PCUICAnnotationSkeletonLemmas PCUICInstConv
  PCUICSigmaCalculus PCUICInduction PCUICNamelessDef PCUICReflect PCUICEquality
  PCUICOnFreeVars PCUICUnivSubst PCUICClosed PCUICClosedTyp PCUICCases
  PCUICLiftSubst PCUICUnivSubstitutionConv PCUICOnOne
  PCUICAnnotatedSpine PCUICContextSubst PCUICBranchInstantiation.
From MetaRocq.PCUIC.Conversion Require Import PCUICConstructorObserver PCUICOnFreeVarsConv.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SafeChecker.GuardChecker Require PCUICFixShapeSkeleton.
From MetaRocq.Recursion.Specification Require Import EliminatorGuardAcceptsSpecification.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity Require Import
  PCUICSyntacticPositivity PCUICSyntacticPositivityCorrect PCUICSyntacticPositivityLemmas.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity.Eliminators Require Import
  PCUICEliminators PCUICUniformParameters PCUICEliminatorsCorrect.
From MetaRocq.Recursion.GuardCondition.ElimGuard Require Import PCUICFixElimGuard
  PCUICFixElimGuardUniverses PCUICFixElimGuardCorrect.
From MetaRocq.Recursion.GuardCondition.ElimGuard
  Require Export PCUICFixElimGuardRegeneration.
Import PCUICEnvironment OptionMonadNotation.
Import GenerationLayout BodyTyping.

Module Regeneration.
(** The guarded argument lies inside the retained telescope after skipping
    the shared prefix. Counting assumptions skips let-ins. *)
Lemma structural_domain_after_products ctx ty sd n :
  structural_domain (context_assumptions ctx + n) (it_mkProd_or_LetIn ctx sd ty) =
  structural_domain n ty.
Proof.
  induction ctx as [|decl ctx ih] using rev_ind; [reflexivity|].
  rw it_mkProd_or_LetIn_app context_assumptions_app.
  destruct decl as [na [value|] A sA]; cbn [it_mkProd_or_LetIn fold_left
    mkProd_or_LetIn context_assumptions decl_body decl_type decl_sort decl_name
    structural_domain].
  - now rw Nat.add_0_r.
  - replace (context_assumptions ctx + 1 + n) with (S (context_assumptions ctx + n)) by lia.
    apply ih.
Qed.

Lemma decompose_generated_products ctx s ty :
  P.decompose_prod_decls ty s = ([],ty,s) ->
  P.decompose_prod_decls (it_mkProd_or_LetIn ctx s ty) (it_sort_of_prod ctx s) =
    (ctx,ty,s).
Proof.
  induction ctx using rev_ind; [easy|].
  rw it_mkProd_or_LetIn_app it_sort_of_prod_app.
  destruct x as [na [value|] A sd]; cbn [it_mkProd_or_LetIn it_sort_of_prod
    fold_left mkProd_or_LetIn sort_of_prod_or_LetIn decl_body decl_name decl_sort decl_type fst snd
    P.decompose_prod_decls]; intros exposed; now rw IHctx.
Qed.

Lemma first_motive_in_layout kn u mib s uniform nonuniform ctors inner component :
  nth_error mib.(ind_bodies) 0 = Some component ->
  nth_error (List.rev (inner ++ body_outer kn u mib s uniform nonuniform ctors)) #|uniform| =
    Some (let ty := P.make_type_pred kn u 0 component s uniform nonuniform 0 in
      vass (mkBindAnn (nNamed "P") Relevant) ty.2 ty.1).
Proof.
  intros first.
  unfold body_outer. rw !List.rev_app_distr -!app_assoc.
  rw (nth_error_app2 (List.rev uniform) _ ltac:(now rw List.length_rev)) List.length_rev Nat.sub_diag.
  unfold P.make_pred_context. rw List.rev_involutive.
  destruct mib.(ind_bodies) eqn:bodies; [discriminate first|].
  injection first as <-. reflexivity.
Qed.

(** The type of the first closed definition exposes the source block and
    its motive's result sort, even on the checker’s annotation skeleton. *)
Lemma direct_eliminator_first_def_layout mib ind u s ty body
    (layout : body_generation_layout mib ind u s ty body) :
  let kn := ind.(inductive_mind) in
  let n := count_uniform_parameters kn mib in
  let uniform := layout_uniform _ _ _ _ _ _ layout in
  let nonuniform := layout_nonuniform _ _ _ _ _ _ layout in
  let closed := layout_defs _ _ _ _ _ _ layout in
  context_assumptions mib.(ind_params) = mib.(ind_npars) ->
  exists header,
    nth_error closed 0 = Some header /\
    (exists args, structural_domain header.(rarg) (annotation_skeleton header.(dtype)) =
      Some (tInd (mkInd kn 0) u args)) /\
    eliminator_sort #|uniform| (skeleton_def header) = Some s.
Proof.
  intros kn n uniform nonuniform closed npars.
  set (ctors := layout_ctors _ _ _ _ _ _ layout).
  set (types := layout_types _ _ _ _ _ _ layout).
  set (outer := body_outer kn u mib s uniform nonuniform ctors).
  have split_params := layout_split _ _ _ _ _ _ layout.
  have body_at := layout_selected _ _ _ _ _ _ layout.
  have methods := layout_methods _ _ _ _ _ _ layout.
  have returns := layout_returns _ _ _ _ _ _ layout.
  have definitions := layout_definitions _ _ _ _ _ _ layout.
  fold kn n uniform nonuniform ctors types outer closed in split_params, body_at, methods, returns, definitions |- *.
  have body_count := nth_error_Some_length body_at.
  destruct (nth_error mib.(ind_bodies) 0) as [component|] eqn:first.
  2: { apply nth_error_None in first. lia. }
  destruct (sequence_options_spec _ _ definitions) as [_ definitions_at].
  destruct (sequence_options_spec _ _ returns) as [_ types_at].
  specialize (definitions_at 0). specialize (types_at 0).
  rw nth_error_mapi first in definitions_at, types_at.
  cbn [option_map] in definitions_at, types_at.
  fold outer in definitions_at. rw nth_error_map in definitions_at.
  destruct (nth_error types 0) as [inner_type|] eqn:inner_at.
  2: { destruct (nth_error closed 0); discriminate definitions_at || discriminate types_at. }
  cbn [option_map] in definitions_at.
  set shared := lift_context #|mib.(ind_bodies)| 0 outer in definitions_at.
  set full_types := map (fun ty => P.close_prods outer ty.2 ty.1) types in definitions_at.
  destruct (P.make_case kn u mib s 0 component uniform nonuniform #|ctors| shared
    (body_component_context kn u mib s uniform nonuniform ctors 0 component ++
      shared ++ generated_fix_context s full_types)) as [out|] eqn:case_generated.
  2: { destruct (nth_error closed 0); discriminate definitions_at. }
  destruct (nth_error closed 0) as [header|] eqn:header_at; [|discriminate definitions_at].
  injection definitions_at as desc.
  rw nth_error_mapi first in types_at. cbn [option_map] in types_at.
  injection types_at as returned.
  set (tail := P.make_return_context kn u 0 component uniform nonuniform
    (#|mib.(ind_bodies)| + #|ctors|)).
  unfold P.make_return_type in returned. fold tail in returned. fold outer in returned.
  destruct (P.make_pred _ _ _ _ _) as [result|] eqn:motive_applied; [|discriminate returned].
  injection returned as <-.
  exists header. split; [reflexivity|]. subst header. cbn [dtype dsort rarg P.close_prods fst snd].
  split.
  - rw structural_domain_skeleton structural_domain_after_products.
    have [_ nonuniform_count] := get_params_sep_counts n mib u uniform nonuniform
      npars (count_uniform_parameters_bound kn mib) split_params.
    have [uniform_count _] := get_params_sep_counts n mib u uniform nonuniform
      npars (count_uniform_parameters_bound kn mib) split_params.
    rw context_arguments_length.
    unfold tail, P.make_return_context. cbn zeta.
    set (indices := P.get_indices u component).
    set (suffix := lift_context (#|mib.(ind_bodies)| + #|ctors|) #|nonuniform| indices ++
      lift_context (#|mib.(ind_bodies)| + #|ctors|) 0 nonuniform).
    rw it_mkProd_or_LetIn_cons.
    have suffix_count : context_assumptions suffix =
      (mib.(ind_npars) - n) + context_assumptions component.(ind_indices).
    { unfold suffix, indices, P.get_indices.
      rw context_assumptions_app !context_assumptions_lift_context context_assumptions_subst_instance. lia. }
    rw -suffix_count -(Nat.add_0_r (context_assumptions suffix)) structural_domain_after_products.
    cbn [mkProd_or_LetIn decl_body decl_type structural_domain P.make_ind annotation_skeleton].
    eexists. reflexivity.
  - rw eliminator_sort_skeleton. unfold eliminator_sort.
    rw -it_mkProd_or_LetIn_app -it_sort_of_prod_app.
    have exposed : P.decompose_prod_decls result.(P.generated_value) s =
      ([], result.(P.generated_value), s).
    { pose proof (make_pred_isApp _ _ _ _ _ _ motive_applied) as applied.
      destruct result as [result result_ty result_sort]. cbn in applied |- *.
      destruct result; try discriminate applied. reflexivity. }
    rw (decompose_generated_products _ _ _ exposed).
    rw (first_motive_in_layout _ _ _ _ _ _ _ _ _ first).
    cbn [option_map decl_sort decl_type].
    unfold P.make_type_pred, P.close_prods. cbn [fst snd].
    now rw MotiveTyping.decompose_closed_sort.
Qed.

(** The generated definitions contain the information needed to recover
    their source declaration, universe instance, and target sort. *)
Lemma direct_eliminator_recovered_header (Σ : global_env) mib ind u s ty body
    (layout : body_generation_layout mib ind u s ty body) :
  let kn := ind.(inductive_mind) in
  let closed := layout_defs _ _ _ _ _ _ layout in
  let n := count_uniform_parameters kn mib in
  lookup_env Σ kn = Some (InductiveDecl mib) ->
  context_assumptions mib.(ind_params) = mib.(ind_npars) ->
  All (fun component => component.(ind_kelim) <> None) mib.(ind_bodies) ->
  eliminator_header Σ (map skeleton_def closed) = Some (mib, kn, u, s).
Proof.
  intros kn closed n lookup npars complete.
  destruct (direct_eliminator_first_def_layout _ _ _ _ _ _ layout npars)
    as [header [first [[arguments domain] sorted]]].
  fold closed in first.
  destruct closed as [|definition tail]; [discriminate first|].
  injection first as <-.
  cbn [map]. unfold eliminator_header.
  cbn [skeleton_def map_def_su rarg dtype]. rw domain.
  cbn [inductive_mind]. rw lookup.
  have body_at := layout_selected _ _ _ _ _ _ layout.
  have bound := nth_error_Some_length body_at.
  destruct mib.(ind_bodies) as [|component bodies] eqn:components; [cbn in bound; lia|].
  have completed : component.(ind_kelim) <> None.
  { now inversion complete. }
  have first_skeleton : nth_error (guard_block_skeleton mib).(ind_bodies) 0 =
    Some (guard_inductive_skeleton component).
  { cbn [guard_block_skeleton ind_bodies]. now rw nth_error_map components. }
  rw first_skeleton. cbn [guard_inductive_skeleton ind_kelim].
  destruct component.(ind_kelim) as [permission|]; [|contradiction].
  have count_uniform :
    count_uniform_parameters kn (guard_block_skeleton mib) = n.
  { unfold n. apply count_uniform_parameters_skeleton. }
  rw count_uniform -(get_params_sep_uniform_length u n (guard_block_skeleton mib))
    get_params_sep_skeleton.
  have split_params := layout_split _ _ _ _ _ _ layout.
  fold kn n in split_params. rw split_params.
  cbn beta iota zeta.
  unfold recursive_skeleton_context, map_context_su. rw length_map sorted.
  reflexivity.
Qed.

Lemma gen_elim_term_block mib ind u s defs :
  P.gen_elim_term mib ind u s = Some (tFix defs ind.(inductive_ind)) ->
  P.gen_elim_block mib ind.(inductive_mind) u s = Some defs.
Proof.
  unfold P.gen_elim_term.
  destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)); [|discriminate].
  destruct (P.gen_elim_block mib ind.(inductive_mind) u s); [|discriminate].
  now intros [= <-].
Qed.

End Regeneration.

Import Regeneration.

Section Acceptance.
Context {cf : checker_flags}.
Local Existing Instance elim_guard_checker.
Local Existing Instance syntactic_positivity_criterion.

Local Lemma result_sort_close_prods ctx s ty :
  eliminator_result_sort (P.close_prods ctx s ty).1 (P.close_prods ctx s ty).2 =
  eliminator_result_sort ty s.
Proof.
  unfold P.close_prods. cbn [fst snd].
  induction ctx as [|decl ctx ih] using rev_ind; [reflexivity|].
  rw it_mkProd_or_LetIn_app it_sort_of_prod_app.
  destruct decl as [na [value|] A sort]; exact ih.
Qed.

Local Lemma match_sort_close_lambdas ctx ty sd body :
  match_result_sort (it_mkLambda_or_LetIn ctx ty sd body) =
  match_result_sort body.
Proof.
  induction ctx as [|decl ctx ih] using rev_ind; [reflexivity|].
  rw it_mkLambda_or_LetIn_app.
  destruct decl as [na [value|] A sort]; exact ih.
Qed.

Local Lemma make_return_type_result_sort kn u i component s uniform nonuniform ninds nctors outer ret :
  P.make_return_type kn u i component s uniform nonuniform ninds nctors outer = Some ret ->
  eliminator_result_sort ret.1 ret.2 = Some s.
Proof.
  unfold P.make_return_type.
  match goal with
  | |- context [P.make_pred ?ctx ?pos ?pars ?inds ?value] =>
    destruct (P.make_pred ctx pos pars inds value) as [out|] eqn:applied
  end; [|discriminate].
  injection 1 as <-. rw result_sort_close_prods.
  have app := make_pred_isApp _ _ _ _ _ _ applied.
  destruct out as [value ty sort]; cbn in app |- *.
  now destruct value.
Qed.

Local Lemma make_case_match_sort kn u mib s i component uniform nonuniform nctors shared Γ out :
  P.make_case kn u mib s i component uniform nonuniform nctors shared Γ = Some out ->
  match_result_sort out.(P.generated_value) = Some s.
Proof.
  unfold P.make_case.
  repeat match goal with
  | |- context [P.make_pred ?ctx ?pos ?pars ?inds ?value] =>
    destruct (P.make_pred ctx pos pars inds value) as [?|]; [|discriminate]
  | |- context [map_option_out ?choices] =>
    destruct (map_option_out choices) as [?|]; [|discriminate]
  end.
  now injection 1 as <-.
Qed.

Local Lemma generated_block_result_sorts kn u mib s uniform nonuniform ctors types defs :
  body_return_types kn u mib s uniform nonuniform ctors = Some types ->
  body_definitions kn u mib s uniform nonuniform ctors types = Some defs ->
  forallb (check_result_sorts s) defs.
Proof.
  intros returned generated.
  destruct (sequence_options_spec _ _ returned) as [_ return_at].
  destruct (sequence_options_spec _ _ generated) as [_ def_at].
  apply forallb_forall. intros def member.
  apply In_nth_error in member. destruct member as [i found].
  specialize (return_at i). specialize (def_at i).
  rw found nth_error_mapi in def_at.
  destruct (nth_error mib.(ind_bodies) i) as [component|] eqn:component_at;
    [|discriminate def_at].
  cbn [option_map] in def_at.
  rw nth_error_map in def_at.
  destruct (nth_error types i) as [ret|] eqn:return_type; [|discriminate def_at].
  rw nth_error_mapi component_at in return_at. cbn [option_map] in return_at.
  injection return_at as return_at.
  cbn [option_map] in def_at.
  match type of def_at with
  | context [P.make_case ?kn ?u ?mib ?s ?i ?component ?uniform ?nonuniform ?nctors ?shared ?ctx] =>
    destruct (P.make_case kn u mib s i component uniform nonuniform nctors shared ctx)
      as [out|] eqn:made; [|discriminate def_at]
  end.
  injection def_at as <-.
  unfold check_result_sorts. cbn [dtype dsort dbody].
  rw result_sort_close_prods (make_return_type_result_sort _ _ _ _ _ _ _ _ _ _ _ return_at)
    !match_sort_close_lambdas (make_case_match_sort _ _ _ _ _ _ _ _ _ _ _ _ made).
  now rw Bool.eqb_reflx.
Qed.

Local Lemma generated_block_model_view Σ defs :
  forallb2 (check_component_model_view (equal_model_bound Σ)) defs defs = true.
Proof.
  apply forallb2_refl, check_component_model_view_refl.
Qed.

Lemma generated_eliminator_passes_guard (Σ : global_env_ext) mib ind u s defs :
  wf Σ ->
  lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mib) ->
  on_inductive (lift_typing typing) (Σ.1, mib.(ind_universes)) ind.(inductive_mind) mib ->
  All (fun component => component.(ind_kelim) <> None) mib.(ind_bodies) ->
  closedn 0 (tFix defs 0) ->
  P.gen_elim_term mib ind u s = Some (tFix defs ind.(inductive_ind)) ->
  check_fix Σ [] defs.
Proof.
  intros wfΣ lookup formed completed closed generated.
  set kn := ind.(inductive_mind).
  have declared : declared_minductive Σ kn mib.
  { now apply declared_minductive_from_gen. }
  have focus_bound : ind.(inductive_ind) < #|mib.(ind_bodies)|.
  { unfold P.gen_elim_term in generated.
    destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [idecl|] eqn:chosen; [|discriminate].
    exact (nth_error_Some_length chosen). }
  destruct (Generation.eliminator_type_generation_success_with_lets Σ mib ind u s wfΣ declared formed focus_bound)
    as [ty type_generated].
  have layout := gen_elim_body_layout _ _ _ _ _ _ type_generated generated.
  have target : defs = layout_defs _ _ _ _ _ _ layout.
  { pose proof (layout_body _ _ _ _ _ _ layout) as same. now injection same. }
  have raw := gen_elim_term_block _ _ _ _ _ generated.
  have recovered := direct_eliminator_recovered_header Σ.1 mib ind u s ty _ layout
    lookup (onNpars formed) completed.
  cbn zeta in recovered. rw -target in recovered.
  have skeleton_closed := PCUICFixShapeSkeleton.closedn_annotation_skeleton _ _ closed.
  change (closedn 0 (tFix (map skeleton_def defs) 0) = true) in skeleton_closed.
  unfold check_fix.
  rw skeleton_closed recovered raw.
  cbn [andb].
  apply/andP; split.
  - apply/andP; split.
    + apply (introP (eqb_term_spec _ _)). reflexivity.
    + rw target.
      eapply generated_block_result_sorts;
        [exact (layout_returns _ _ _ _ _ _ layout)|
         exact (layout_definitions _ _ _ _ _ _ layout)].
  - apply generated_block_model_view.
Qed.

Global Instance elim_guard_accepts_eliminators :
  GuardAcceptsEliminators syntactic_positivity_criterion P.gen_elim_term.
Proof.
  constructor.
  - reflexivity.
  - exact generated_eliminator_passes_guard.
Qed.
End Acceptance.
