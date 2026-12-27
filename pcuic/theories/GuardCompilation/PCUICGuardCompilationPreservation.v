(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import
  utils MROption.
From MetaRocq.PCUIC Require Import
  PCUICAst PCUICCases PCUICInduction PCUICRecursionSyntax PCUICTyping PCUICAstUtils PCUICCumulSize PCUICEquality PCUICClosedTyp PCUICWeakeningTyp PCUICCumulativitySpec PCUICNatLiteralShape PCUICNatRegistration PCUICEraseAnnotations PCUICSigmaCalculus PCUICGuardSpecification.
From MetaRocq.PCUIC.GuardCompilation Require Import
  PCUICGuardCompilationLemmas PCUICGuardCompilationSpecification PCUICGuardCompilation PCUICGuardCompilationRules.
From MetaRocq.Common Require Import
  config.
From Equations.Prop Require Import
  DepElim.
Import PCUICEnvironment OptionMonadNotation.
Local Open Scope type_scope.

(** * Simultaneous induction and the compilation theorem *)

Section Preservation.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}
  {stable : @PositivityStable pc}
  {source_correct : @GuardCheckerCorrect cf gc_source}
  {target_correct : @GuardCheckerCorrect cf gc_target}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ Σ' : global_env_ext)
  (wfΣ : @wf pc cf gc_source Σ.1) (wfΣ' : @wf pc cf gc_target Σ'.1)
  (env : translated_declarations (translate_fixpoints compile_tFix) Σ Σ')
  (spec : FixpointCompilationSpecification cf gc_source gc_target compile_tFix Σ Σ')
  (reject_cofix : forall Γ defs, @cofix_guard gc_source Σ Γ defs -> False).
(* The syntax lemmas used by this proof still commute with de Bruijn lifts
   and substitutions on arbitrary terms. Keep these premises separate from
   the local specification on typed source blocks. *)
Context (lift_ok : compile_tFix_lift compile_tFix Σ')
  (subst_ok : compile_tFix_subst compile_tFix Σ').
Local Abbreviation F := (translate_fixpoints compile_tFix Σ').
Local Abbreviation P := (@typing_compilation_motive cf gc_source gc_target compile_tFix Σ Σ').
Local Abbreviation Pt := (@translated_typing cf gc_target compile_tFix Σ').
Local Abbreviation Pc := (@translated_conversion cf gc_target compile_tFix Σ').
Local Abbreviation src := (@typing cf gc_source Σ).
Local Abbreviation TP := (fun Γ t T => ((src Γ t T) × P Γ t T)%type).
Local Abbreviation CP := (fun Γ t u T => ((@convSpec0 cf gc_source (@typing cf gc_source) Σ Γ t u T) × Pc Γ t u T)%type).
Local Abbreviation inst_ok := (compilation_fixpoint_instance _ _ _ spec).

Local Lemma typing_ih_under_binder Γ j :
  lift_typing1 TP Γ j -> lift_typing1 Pt Γ j.
Proof.
  intros h. eapply lift_typing_impl; [exact h|].
  intros t T [_ ih]. exact ih.1.
Qed.

Local Lemma typing_ih_context Γ :
  All_local_env (lift_typing1 TP) Γ -> All_local_env (lift_typing1 Pt) Γ.
Proof. intros h. eapply All_local_env_impl; [exact h|]. apply typing_ih_under_binder. Qed.

Local Lemma typing_ih_ctx_inst Γ args Δ :
  ctx_inst TP Γ args Δ -> ctx_inst Pt Γ args Δ.
Proof. intros h. eapply ctx_inst_impl; [exact h|]. intros t T [_ ih]; exact ih.1. Qed.

Local Lemma conv_ih_ctx_inst Γ args args' Δ :
  conv_ctx_inst CP Γ args args' Δ -> conv_ctx_inst Pc Γ args args' Δ.
Proof. intros h. eapply conv_ctx_inst_impl; [exact h|]. intros t u T [_ ih]; exact ih. Qed.

Local Lemma typing_ih_def_types Γ defs :
  All (on_def_type (lift_typing1 TP) Γ) defs ->
  All (on_def_type (lift_typing1 Pt) Γ) defs.
Proof. intros h. eapply All_impl; [exact h|]. intros d. apply typing_ih_under_binder. Qed.

Local Lemma typing_ih_def_bodies Γ Δ defs :
  All (on_def_body (lift_typing1 TP) Δ Γ) defs ->
  All (on_def_body (lift_typing1 Pt) Δ Γ) defs.
Proof. intros h. eapply All_impl; [exact h|]. intros d. apply typing_ih_under_binder. Qed.

Local Ltac project_typing :=
  let ih := fresh "typing_ih" in
  intros ? ? ? _ ih; exact ih.1.
Local Ltac project_conversion :=
  intros ? ? ? ? _ ?; assumption.
Local Ltac transport_sort :=
  first [eapply compile_wf_sort; eassumption
        |now rewrite (compile_global_ext_constraints _ _ _ env)].
Local Ltac project_case :=
  first [eapply (csc_conj_impl (gc := gc_source));
          [eassumption|auto|apply typing_ih_context|project_typing]
        |eapply (cbt_conj_impl (gc := gc_source));
          [eassumption|apply typing_ih_context|project_typing]].
Local Ltac project_relevance :=
  first [eapply (is_relevant_conj_impl (gc := gc_source)); [eassumption|project_typing]
        |eapply (is_irrelevant_conj_impl (gc := gc_source)); [eassumption|project_typing]].

Local Ltac solve_no_fix_head :=
  intros defs i e; discriminate e.

Lemma typing_conversion_compilation :
  (forall Γ t T, src Γ t T -> P Γ t T) ×
  (forall Γ t u T, @convSpec0 cf gc_source (@typing cf gc_source) Σ Γ t u T -> Pc Γ t u T).
Proof.
  apply (typing_convSpec0_ind Σ P Pc).
  (* Variables and sorts. *)
  - intros Γ n d hΓ hn. split; [|solve_no_fix_head].
    eapply translate_type_Rel; [exact lift_ok|now apply typing_ih_context|exact hn].
  - intros Γ s hΓ hs. split; [|solve_no_fix_head].
    eapply translate_type_Sort; [now apply typing_ih_context|].
    eapply compile_wf_sort; eassumption.
  (* Products, lambdas, let binders and applications. *)
  - intros Γ na A B sA sB hA _ ihB. split; [|solve_no_fix_head].
    apply translate_type_Prod; [now apply typing_ih_under_binder|exact ihB.1].
  - intros Γ na A t B sA sB hA _ ihB _ iht. split; [|solve_no_fix_head].
    apply translate_type_Lambda; [now apply typing_ih_under_binder|exact ihB.1|exact iht.1].
  - intros Γ na b B t A s sA hB _ ihA _ iht. split; [|solve_no_fix_head].
    eapply translate_type_LetIn; [exact lift_ok|exact subst_ok|now apply typing_ih_under_binder|exact ihA.1|exact iht.1].
  - intros Γ t na A B sA sB u hA _ ihB _ iht _ ihu. split.
    + eapply translate_type_App; [exact lift_ok|exact subst_ok|now apply typing_ih_under_binder|exact ihB.1|exact iht.1|exact ihu.1].
    + now apply compiled_fixpoint_head_App, iht.
  (* Constants, inductives and constructors. *)
  - intros Γ kn u cd hΓ hd hu. split; [|solve_no_fix_head].
    eapply (translate_type_Const _ _ _ wfΣ env inst_ok); try eassumption. now apply typing_ih_context.
  - intros Γ ind u args md id hΓ hd hu ha. split; [|solve_no_fix_head].
    eapply (translate_type_Ind _ _ _ wfΣ env lift_ok subst_ok inst_ok); try eassumption.
    + now apply typing_ih_context.
    + now apply typing_ih_ctx_inst.
  - intros Γ ind k u args md id cd hΓ hd hu ha. split; [|solve_no_fix_head].
    eapply (translate_type_Construct _ _ _ wfΣ env lift_ok subst_ok inst_ok); try eassumption.
    + now apply typing_ih_context.
    + now apply typing_ih_ctx_inst.
  (* Case and projection use the translated declaration schemas. *)
  - cbv zeta.
    intros Γ ci p c brs indices ps md idecl hd _ ihret _ ihc hs hb _ ihsort.
    split; [|solve_no_fix_head].
    eapply (translate_type_Case _ _ _ env lift_ok subst_ok inst_ok wfΣ);
      [exact hd|exact ihret.1|exact ihc.1| | |exact ihsort.1].
    + eapply (csc_conj_impl (gc := gc_source)); [exact hs|auto| |].
      * apply typing_ih_context.
      * intros Δ t T _ ih; exact ih.1.
    + eapply (cbt_conj_impl (gc := gc_source)); [exact hb| |].
      * apply typing_ih_context.
      * intros Δ t T _ ih; exact ih.1.
  - intros Γ p c u md id cd pd args s hd hu _ ihc hl ha _ ihs heq.
    split; [|solve_no_fix_head].
    eapply (translate_type_Proj _ _ _ wfΣ env lift_ok subst_ok inst_ok);
      try eassumption; [exact ihc.1|now apply typing_ih_ctx_inst|exact ihs.1].
  (* Fixpoints and absence of source cofixpoints. *)
  - intros Γ defs i d hΓ hg hi htypes hbodies hfixctx hwf _.
    eapply (compile_type_Fix _ _ _ spec lift_ok); try eassumption.
    + now apply typing_ih_context.
    + now apply typing_ih_context.
    + constructor; try eassumption.
      * exact (wfl_conj_fst hΓ).
      * apply All_def_type_c_of. eapply All_impl; [exact htypes|].
        intros d'. apply lt_conj_fst.
      * apply All_def_body_c_of. eapply All_impl; [exact hbodies|].
        intros d'. apply lt_conj_fst.
    + now apply typing_ih_def_types.
    + now apply typing_ih_def_bodies.
  - intros Γ defs i d _ hguard. contradiction (reject_cofix _ _ hguard).
  - intros Γ p key cd hΓ hk hd hi hp. split; [|solve_no_fix_head].
    eapply (translate_type_Prim _ _ _ env wfΣ); try eassumption.
    + now apply typing_ih_context.
    + eapply (prim_hyps_conj_impl (gc := gc_source)); [exact hp|auto|].
      intros Δ t T _ ih; exact ih.1.
  - intros Γ t A B s _ iht _ ihB _ ihc. split; [|exact iht.2].
    eapply translate_type_Conv; [exact iht.1|exact ihB.1|exact ihc].
  - intros Γ A s s' cumulative _ ihA hs he. split; [|solve_no_fix_head].
    apply translate_type_Up; [exact cumulative|exact ihA.1|eapply compile_wf_sort; eassumption|].
    now rewrite (compile_global_ext_constraints _ _ _ env).
  - intros Γ t A s s' cumulative _ iht _ ihA hs he. split; [|exact iht.2].
    apply translate_type_Raise; [exact cumulative|exact iht.1|exact ihA.1|eapply compile_wf_sort; eassumption|].
    now rewrite (compile_global_ext_constraints _ _ _ env).
  - intros Γ t A s s' cumulative _ iht _ ihA hs he. split; [|exact iht.2].
    eapply translate_type_Lower; [exact cumulative|exact iht.1|exact ihA.1|eapply compile_wf_sort; eassumption|].
    now rewrite (compile_global_ext_constraints _ _ _ env).
  - intros Γ na sa sb A B s s' sT sU t cumulative _ _ iht _ ihT hcon hrel hs hle _ ihU.
    split; [|solve_no_fix_head].
    eapply translate_type_UpA; [exact cumulative|exact iht.1|exact ihT.1|exact hcon|exact hrel|
      eapply compile_wf_sort; eassumption|now rewrite (compile_global_ext_constraints _ _ _ env)|exact ihU.1].
  - intros Γ key value md view hΓ hd. split; [|solve_no_fix_head].
    eapply (translate_type_Nat _ _ _ env Γ key value md view); [now apply typing_ih_context|exact hd].
  - intros Γ name payload expansion hΓ _ ih hr hshape. split; [|solve_no_fix_head].
    eapply (translate_type_Str _ _ _ env); [exact ih.1|exact hr|exact hshape].
  (* Conversion. *)
  - intros Γ t u v A _ _ ih1 _ ih2. eapply translate_conv_Trans; eassumption.
  - intros Γ t u A _ ih. now apply translate_conv_Sym.
  - intros Γ t A _ ih. exact (translate_conv_Refl _ _ Γ t A ih.1).
  - intros Γ t u A B s _ ih _ ihB _ ihAB.
    eapply translate_conv_Conv; [exact ih|exact ihB.1|exact ihAB].
  - intros Γ ind u u' args args' md id hΓ hd hu hu' he ha.
    eapply (translate_conv_Ind _ _ _ wfΣ env lift_ok subst_ok inst_ok); try eassumption.
    + now apply typing_ih_context.
    + now apply conv_ih_ctx_inst.
  - intros Γ ind k u u' args args' md id cd hΓ hd hu hu' he ha.
    eapply (translate_conv_Construct _ _ _ wfΣ env lift_ok subst_ok inst_ok); try eassumption.
    + now apply typing_ih_context.
    + now apply conv_ih_ctx_inst.
  - intros Γ s s' hΓ hs hs' he. apply translate_conv_Sort.
    + now apply typing_ih_context.
    + eapply compile_wf_sort; eassumption.
    + eapply compile_wf_sort; eassumption.
    + now rewrite (compile_global_ext_constraints _ _ _ env).
  - intros Γ kn cd u u' hΓ hd hu hu' hcmp Γ' eΓ.
    destruct (compile_declared_constant _ _ _ wfΣ env _ _ hd)
      as [cd' [hd' [eT [_ hdecl_universes]]]].
    exists (tConst kn u), (tConst kn u'), (subst_instance_constr u cd'.(cst_type)).
    repeat split; try reflexivity.
    + exact (translate_fixpoints_subst_instance _ _ inst_ok _ u _ eT).
    + eapply conv_Const; [|exact hd'| | |].
      * eapply translate_local_env_at; [now apply typing_ih_context|exact eΓ].
      * rewrite <- hdecl_universes. eapply compile_consistent_instance; eassumption.
      * rewrite <- hdecl_universes. eapply compile_consistent_instance; eassumption.
      * change (cmp_universe_instance (eq_universe Σ') u u').
        unfold eq_universe in *. now rewrite (compile_global_ext_constraints _ _ _ env).
  - intros Γ na na' t t' u u' A A' B B' sa sa' sb sb'
      hn hsa wsa hsb wsb hbind _ ihA _ ihB _ iht _ ihu.
    eapply (translate_conv_App _ _ lift_ok subst_ok); try eassumption;
      first [apply typing_ih_under_binder; exact hbind
            |eapply compile_wf_sort; eassumption
            |now rewrite (compile_global_ext_constraints _ _ _ env)].
  - intros Γ na na' A A' B B' sa sa' sb sb' t t'
      hn hsa wsa hsb wsb hbind _ ihA _ ihB _ iht.
    eapply translate_conv_Lambda; try eassumption;
      first [apply typing_ih_under_binder; exact hbind
            |eapply compile_wf_sort; eassumption
            |now rewrite (compile_global_ext_constraints _ _ _ env)].
  - intros Γ na na' A A' B B' sa sa' sb sb'
      hn hsa wsa hsb wsb hbind _ ihA _ ihB.
    eapply translate_conv_Prod; try eassumption;
      first [apply typing_ih_under_binder; exact hbind
            |eapply compile_wf_sort; eassumption
            |now rewrite (compile_global_ext_constraints _ _ _ env)].
  - intros Γ na na' b b' A A' B B' sa sa' sb t t'
      hn hsa wsa hbind _ ihb _ ihA _ ihB _ iht.
    eapply (translate_conv_LetIn _ _ lift_ok subst_ok); try eassumption;
      first [apply typing_ih_under_binder; exact hbind
            |eapply compile_wf_sort; eassumption
            |now rewrite (compile_global_ext_constraints _ _ _ env)].
  - cbv zeta.
    intros Γ ci p q ps qs c d brs brs' typs indices indices' md id hd he
      _ ihp hs hb _ ihsort _ ihq hs' hb' hp _ ihc hbr _ ihcase.
    apply (translate_conv_Case _ _ _ env lift_ok subst_ok inst_ok wfΣ
      Γ ci p q ps qs c d brs brs' typs indices indices' md id);
      try eassumption; try project_case.
    + exact ihp.1.
    + exact ihsort.1.
    + exact ihq.1.
    + eapply (conv_predicate_conj_impl (gc := gc_source)); [exact hp|auto|project_conversion].
    + eapply (conv_branches_conj_impl (gc := gc_source)); [exact hbr|project_conversion].
    + exact ihcase.1.
  - intros Γ p c c' u u' md id cd pd args args' s s' hd he hs hcmp hu hu' hlen
      _ ihs ha _ ihc hps.
    eapply (translate_conv_Proj _ _ _ wfΣ env lift_ok subst_ok inst_ok);
      try eassumption; [exact ihs.1|now apply conv_ih_ctx_inst].
  - intros Γ defs other i d selected ctx guard other_guard types bodies
      other_types other_bodies fix_ctx other_fix_ctx shape other_shape comparison _ _.
    exact (compile_conv_Fix_rule _ _ _ env spec lift_ok wfΣ' Γ defs other i d
      selected ctx guard other_guard types bodies other_types other_bodies
      fix_ctx other_fix_ctx shape other_shape comparison).
  - intros Γ defs defs' i d hi hΓ hg. contradiction (reject_cofix _ _ hg).
  - intros Γ p q key cd hΓ hk hd hi hp hq hc.
    apply (translate_conv_Prim _ _ _ env wfΣ Γ p q key cd);
      try eassumption.
    + now apply typing_ih_context.
    + eapply (prim_hyps_conj_impl (gc := gc_source)); [exact hp|auto|project_typing].
    + eapply (prim_hyps_conj_impl (gc := gc_source)); [exact hq|auto|project_typing].
    + eapply conv_prims_impl; [exact hc|]. intros Δ t u T [_ ih]; exact ih.
  - intros Γ na A t a B sa sb na' A' B' sa' sb' hbind _ ihB _ iht _ iha _ ihlam.
    eapply (translate_conv_beta _ _ lift_ok subst_ok);
      [now apply typing_ih_under_binder|exact ihB.1|exact iht.1|exact iha.1|exact ihlam.1].
  - intros Γ na A t a B sa sb hbind _ iht _ ihB.
    eapply (translate_conv_zeta _ _ lift_ok subst_ok);
      [now apply typing_ih_under_binder|exact iht.1|exact ihB.1].
  - intros Γ i body d hΓ hi hb.
    eapply (translate_conv_rel _ _ lift_ok); [now apply typing_ih_context|exact hi|exact hb].
  - cbv zeta.
    intros Γ ci md id cd k u args p ps brs br indices hd hcmp hrel _ ihc hir
      hcd ha hcty _ ihret hs hb _ ihsort hbr hlen.
    apply (translate_conv_iota_rel _ _ _ env lift_ok subst_ok inst_ok wfΣ
      Γ ci md id cd k u args p ps brs br indices);
      try eassumption; try project_case; try project_relevance.
    + exact ihc.1.
    + now apply typing_ih_ctx_inst.
    + exact ihret.1.
    + exact ihsort.1.
  - cbv zeta.
    intros Γ ci md id cd indices c p ps brs br s hd hir helim hfields _ ihc hirr
      _ ihret hs hb _ ihsort hcd hbr _ ihconv.
    apply (translate_conv_iota_irrel _ _ _ env lift_ok subst_ok inst_ok wfΣ
      Γ ci md id cd indices c p ps brs br s);
      try eassumption; try project_case; try project_relevance.
    + exact ihc.1.
    + exact ihret.1.
    + exact ihsort.1.
  - intros Γ defs i args narg fn arg Targ T ht iht hunf hcon ha hta _ hr.
    eapply (compile_conv_fix _ _ _ spec wfΣ' lift_ok subst_ok); try eassumption.
    eapply (is_relevant_conj_impl (gc := gc_source)); [exact hr|intros Δ t A h _; exact h].
  - intros Γ p u pars s defs i args narg fn T ht.
    contradiction (reject_typed_cofix_projection reject_cofix Γ p u pars s defs i args T ht).
  - intros Γ kn cd body hd u _ iht hb.
    eapply (translate_conv_delta _ _ _ wfΣ env inst_ok); [exact hd|exact iht.1|exact hb].
  - intros Γ p u pars sp md id cd pd args u' arg T _ ihproj _ iharg hn hd ha he.
    eapply (translate_conv_proj _ _ _ wfΣ env lift_ok subst_ok inst_ok); try eassumption;
      [exact ihproj.1|exact iharg.1|now apply typing_ih_ctx_inst].
  - intros Γ lift u cd mk u' cd' n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T
      hd hl hd' hm hn hf hs _ ihq hr _ iht _ ihr.
    apply (translate_conv_quot_lift _ _ _ wfΣ env Γ lift u cd mk u' cd'
      n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T);
      [exact hd|exact hl|exact hd'|exact hm|exact hn|exact hf|exact hs|exact ihq.1|
       |exact iht.1|exact ihr.1].
    destruct hr as [s [[_ ihs] hrel]]. exact (s; (ihs.1, hrel)).
  - intros Γ ind u cd mk u' cd' n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T
      hd hl hd' hm hn hf _ ihq hr _ iht _ ihr.
    apply (translate_conv_quot_ind _ _ _ wfΣ env Γ ind u cd mk u' cd'
      n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T);
      [exact hd|exact hl|exact hd'|exact hm|exact hn|exact hf|exact ihq.1|
       |exact iht.1|exact ihr.1].
    destruct hr as [s [[_ ihs] hrel]]. exact (s; (ihs.1, hrel)).
  - intros Γ t u A _ iht _ ihu hir.
    apply translate_conv_PI; [exact iht.1|exact ihu.1|].
    destruct hir as [s [[_ ihs] hrel]]. exact (s; (ihs.1, hrel)).
  - intros Γ na t u A B sa sb hbind _ ihB _ iht _ ihu _ ih.
    eapply (translate_conv_eta_fun _ _ lift_ok); try eassumption;
      [now apply typing_ih_under_binder|exact ihB.1|exact iht.1|exact ihu.1].
  - intros Γ t u ind md id cd univ args hd he _ iht _ ihu _ ih.
    eapply (translate_conv_η_record _ _ _ wfΣ env); try eassumption;
      [exact iht.1|exact ihu.1].
  - intros Γ t u A s s' cumulative _ ih _ ihA hs he.
    eapply translate_conv_Raise; [exact cumulative|exact ih|exact ihA.1|transport_sort|transport_sort].
  - intros Γ t u A s s' cumulative _ ih _ ihA hs he.
    eapply translate_conv_Lower; [exact cumulative|exact ih|exact ihA.1|transport_sort|transport_sort].
  - intros Γ A A' s s' t t' cumulative hs hs' ht ht' he he' hl hl' _ ih.
    eapply translate_conv_Up; try exact cumulative; try exact ih; transport_sort.
  - intros Γ A s s' cumulative _ ih hs he.
    eapply translate_conv_up_refl; [exact cumulative|exact ih.1|transport_sort|transport_sort].
  - intros Γ A s s' s'' cumulative _ ih hs hs' he he'.
    eapply translate_conv_up_up; try exact cumulative; try exact ih.1; transport_sort.
  - intros Γ na A B sa sb s' cumulative hbind _ ih hs he.
    eapply translate_conv_up_Prod; [exact cumulative|now apply typing_ih_under_binder|exact ih.1|transport_sort|transport_sort].
  - intros Γ na A B s1 s1' s2 cumulative hbind _ ih _ ih' hs hs' he.
    eapply translate_conv_up_dom;
      [exact cumulative|now apply typing_ih_under_binder|exact ih.1|exact ih'.1|transport_sort|transport_sort|transport_sort].
  - intros Γ ci p c brs s T cumulative hs he _ ih _ ih'.
    eapply (translate_conv_case_up _ _ _ env); [exact cumulative|exact hs|exact he|exact ih.1|exact ih'.1].
  - intros Γ defs defs' i T cumulative _ ih' _ ih hm.
    eapply (translate_conv_fix_up _ _ _ env spec wfΣ' wfΣ); [exact cumulative|exact ih|exact ih'|].
    eapply (conv_mfixpoint_up_conj_impl (gc := gc_source)); [exact hm|project_conversion].
  - intros Γ defs defs' i T _ ht.
    contradiction (reject_typed_cofix reject_cofix Γ defs' i T ht).
  - intros Γ T T' s t f f' sU cumulative htf ihf _ ihf' _ ihT he _ ih.
    eapply (@translate_conv_UpA cf gc_source gc_target compile_tFix Σ Σ'); [exact cumulative|exact htf|exact ihf.1|exact ihf'.1|exact ihT|
      transport_sort|exact ih].
  - intros Γ na sa sb A B na' sa' sb' A' B' s s' f a cumulative hbind _ ihB _ iha
      hcon _ ihf _ ihr.
    eapply (translate_conv_upA_beta _ _ lift_ok subst_ok);
      [exact cumulative|now apply typing_ih_under_binder|exact ihB.1|exact iha.1|exact hcon|exact ihf.1|exact ihr.1].
  - intros Γ ind u u' args args' md id v s cumulative hΓ hd hv hm hu hu' hcmp ha ha' hshape hs hle heq.
    eapply (translate_conv_up_Ind _ _ _ wfΣ env lift_ok subst_ok inst_ok);
      try eassumption; [now apply typing_ih_context|now apply typing_ih_ctx_inst|now apply typing_ih_ctx_inst].
  - intros Γ i k u u' pars pars' fields fields' md id cd v T hΓ hd hv hu hu' hc hl hl'
      _ iht _ iht' ha.
    eapply (translate_conv_Construct_irr _ _ _ wfΣ env lift_ok subst_ok inst_ok);
      try eassumption; [now apply typing_ih_context|exact iht.1|exact iht'.1|now apply conv_ih_ctx_inst].
  - intros Γ ind n T _ ihn _ ihview. apply translate_conv_nat_view; [exact ihn.1|exact ihview.1].
  - intros Γ name payload expansion T _ ih _ ihexp.
    apply translate_conv_str_view; [exact ih.1|exact ihexp.1].
Qed.
Local Lemma compile_well_formed_context Γ :
  All_local_env (lift_typing1 src) Γ ->
  ∑ Γ', (translate_context F Γ = Some Γ') × All_local_env (lift_typing1 (@typing cf gc_target Σ')) Γ'.
Proof.
  intros hΓ. apply translate_local_env.
  eapply All_local_env_impl; [exact hΓ|].
  intros Δ j hj. eapply lift_typing_impl; [exact hj|].
  intros t T ht. exact (typing_conversion_compilation.1 _ _ _ ht).1.
Qed.

(** A source conversion supplies a translated context, both translated
    terms, and their translated common type. *)
Theorem fixpoint_compilation_preserves_conversion Γ t u T :
  @convSpec0 cf gc_source (@typing cf gc_source) Σ Γ t u T ->
  ∑ Γ' t' u' T',
      (translate_context F Γ = Some Γ')
    × (F t = Some t') × (F u = Some u') × (F T = Some T')
    × @convSpec0 cf gc_target (@typing cf gc_target) Σ' Γ' t' u' T'.
Proof.
  intros h.
  destruct (compile_well_formed_context _ (convSpec0_wf_local h)) as [Γ' [hΓ _]].
  destruct (typing_conversion_compilation.2 _ _ _ _ h _ hΓ)
    as [t' [u' [T' [et [eu [eT h']]]]]].
  exists Γ', t', u', T'. exact (hΓ, (et, (eu, (eT, h')))).
Qed.

End Preservation.

Section FixpointCompilationAssembly.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}
  {stable : @PositivityStable pc}
  {source_correct : @GuardCheckerCorrect cf gc_source}
  {target_correct : @GuardCheckerCorrect cf gc_target}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term).
Local Abbreviation compile := (translate_fixpoints compile_tFix).
Local Abbreviation Declarations := (translated_declarations compile).
Local Abbreviation LocalSpec := (FixpointCompilationSpecification cf gc_source gc_target compile_tFix).
Local Abbreviation RejectCofix Σ := (forall Γ defs, @cofix_guard gc_source Σ Γ defs -> False).
Context
  (preserve_environment : compilation_preserves_environment cf pc gc_source gc_target compile)
  (prefix_coherent : compile_tFix_prefix_coherent compile_tFix)
  (local_spec : forall Σ Σ', @wf_ext pc cf gc_source Σ -> @wf_ext pc cf gc_target Σ' ->
    translate_environment compile Σ = Some Σ' ->
    Declarations Σ Σ' -> LocalSpec Σ Σ')
  (reject_cofix : forall Σ, @wf_ext pc cf gc_source Σ -> RejectCofix Σ)
  (lift_ok : forall Σ', compile_tFix_lift compile_tFix Σ')
  (subst_ok : forall Σ', compile_tFix_subst compile_tFix Σ').

Theorem fixpoint_compilation_preserves_typing :
  compilation_preserves_typing cf pc gc_source gc_target compile.
Proof.
  intros Σ Σ' Γ t T wf_source henv ht.
  destruct (preserve_environment Σ wf_source) as [target [htarget wf_target]].
  rewrite henv in htarget. injection htarget as <-.
  pose proof (wf_ext_wf _ wf_source) as wf_source_env.
  pose proof (wf_ext_wf _ wf_target) as wf_target_env.
  assert (names : NoDup (map fst Σ'.1.(declarations))).
  { destruct wf_target_env as [_ hdecls]. eapply NoDup_on_global_decls; exact hdecls. }
  pose proof (translate_environment_declarations _ _ _ prefix_coherent henv names) as e_decls.
  pose proof (local_spec _ _ wf_source wf_target henv e_decls) as spec.
  pose proof (typing_conversion_compilation _ _ _ wf_source_env wf_target_env e_decls spec
    (reject_cofix _ wf_source) (lift_ok Σ') (subst_ok Σ')).1 as translate_typing.
  destruct (compile_well_formed_context _ _ _ wf_source_env wf_target_env
    e_decls spec (reject_cofix _ wf_source) (lift_ok Σ') (subst_ok Σ') _ (typing_wf_local ht)) as [Γ' [eΓ _]].
  destruct ((translate_typing _ _ _ ht).1 _ eΓ) as [t' [T' [et [eT ht']]]].
  exists Γ', t', T'. exact (eΓ, (et, (eT, ht'))).
Qed.

(** Fixpoint compilation preserves typing for source guards that reject
    cofixpoints, provided the translated declarations are well-formed and
    compilation respects extension of the declaration prefix. *)
Definition compile_fixpoints_correct
    (source_empty : forall Σ defs, @guard_obligations gc_source Σ defs = [])
    (target_empty : forall Σ defs, @guard_obligations gc_target Σ defs = []) :
  GuardCompilationSpecification cf pc gc_source gc_target compile :=
  fixpoint_compilation_specification compile_tFix preserve_environment
    fixpoint_compilation_preserves_typing.
End FixpointCompilationAssembly.
