(* Distributed under the terms of the MIT license. *)
(** * A direct Template environment walk

    Prefixes and successful results contain only Template declarations.
    Annotated environments are existential witnesses in Prop. The inductive
    worker is an explicit parameter, with separate correctness and acceptance
    contracts; constants use the structural direct checker. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst UniversesDec Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComplete.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateEnvUniverses TemplateEnvWalk
  TemplateBidirectional TemplateDirectCheck TemplateDirectCheckEliminations
  TemplateDirectCheckCompleteness TemplateDirectDeclarationCheck.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateConversionTwoContexts TemplateConversionFoundations.
From MetaRocq.SafeChecker Require Import TemplateConversionCumul
  TemplateFenv TemplateConversionReader.
From MetaRocq.SafeChecker Require Import TemplateDirectNatLit.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition direct_sortb (sprop : bool) (levels : LevelSet.t) (s : sort) : bool :=
  match s with
  | sSProp => sprop
  | sProp => negb sprop
  | sType u => LevelExprSet.for_all
      (fun l => LevelSet.mem (LevelExpr.get_level l) levels) u
  end.

Lemma direct_sortb_spec {cf : checker_flags} (Σ : global_env_ext) s :
  direct_sortb use_sprop (global_ext_levels Σ) s = true <-> wf_sort Σ s.
Proof.
  change (wf_sortb Σ s = true <-> wf_sort Σ s).
  split; [apply (elimT (wf_sort_reflect Σ (s := s)))|apply (introT (wf_sort_reflect Σ (s := s)))].
Qed.

Definition direct_ext_levels (univs : ContextSet.t) (udecl : universes_decl) :=
  LevelSet.union (levels_of_udecl udecl) (global_levels univs).
Definition direct_ext_constraints (univs : ContextSet.t) (udecl : universes_decl) :=
  UnivConstraintSet.union (constraints_of_udecl udecl) (snd univs).

(** Share the ambient model across monomorphic constants. Polymorphic
    declarations keep independent models of their own full constraint sets. *)
Definition direct_declaration_universes univs ambient udecl :=
 match udecl with
 | Monomorphic_ctx => ambient
 | Polymorphic_ctx _ => prepare_universes (direct_ext_constraints univs udecl)
 end.

Lemma direct_declaration_universes_prepare univs udecl :
 direct_declaration_universes univs (prepare_ambient_universes univs) udecl =
 prepare_universes (direct_ext_constraints univs udecl).
Proof. destruct udecl; reflexivity. Qed.

Definition direct_freshb (kn : kername) (decls : Ast.Env.global_declarations) :=
  forallb (fun kd => negb (eqb kd.1 kn)) decls.

Lemma direct_freshb_spec kn ds raws (translated : trans_global_decls ds = Some raws) :
  direct_freshb kn raws = true <-> fresh_global kn ds.
Proof.
  revert raws translated. induction ds as [|[name d] ds ih]; intros raws translated.
  - cbn in translated. injection translated as <-. split; [intro; constructor|intro; reflexivity].
  - unfold trans_global_decls in translated. cbn [map map_option_out option_map fst snd] in translated.
    destruct (trans_global_decl name d) as [rd|] eqn:decl;
      cbn [option_map] in translated; [|discriminate].
    destruct (map_option_out _) as [rs|] eqn:tail; [|discriminate].
    injection translated as <-.
    cbn [direct_freshb forallb]. rw andb_true_iff negb_true_iff (ih _ tail).
    assert (different : eqb name kn = false <-> name <> kn).
    { destruct (eqb_spec name kn); split; intros; congruence. }
    rw different.
    split.
    + intros [neq fresh]. constructor; assumption.
    + intro fresh. inversion fresh; subst. split; assumption.
Qed.

Definition direct_inductive_worker := fenv -> Ast.Env.global_env_ext -> kername ->
  Ast.Env.mutual_inductive_body -> partial (option Ast.Env.mutual_inductive_body).
Definition direct_environment_guard := fenv -> Ast.Env.global_env_ext -> bool ->
  Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool.

(** ** Registered primitive constants

    A constant registered in the retroknowledge must have exactly the shape
    the primitive invariants demand; the kernel checks that shape and
    elaborates it by hand, which keeps [retroknowledge_wellformed_env] an
    invariant of every prefix it builds. *)

Definition direct_primitive_constant (retro : MetaRocq.Common.Environment.Retroknowledge.t) (tag : prim_tag) : option kername :=
  match tag with
  | primInt => retro.(MetaRocq.Common.Environment.Retroknowledge.retro_int63)
  | primFloat => retro.(MetaRocq.Common.Environment.Retroknowledge.retro_float64)
  | primString => retro.(MetaRocq.Common.Environment.Retroknowledge.retro_string)
  | primArray => retro.(MetaRocq.Common.Environment.Retroknowledge.retro_array)
  end.

Definition direct_registered retro kn tag : bool :=
  match direct_primitive_constant retro tag with Some c => eqb c kn | None => false end.

Definition direct_registered_tags retro kn : list prim_tag :=
  filter (direct_registered retro kn) [primInt; primFloat; primString; primArray].

Definition direct_array_sort : sort := sType (Universe.of_level (Level.lvar 0)).

Definition direct_primitive_shape (tag : prim_tag) (c : Ast.Env.constant_body) : bool :=
  match c.(Ast.Env.cst_body) with
  | Some _ => false
  | None =>
    match c.(Ast.Env.cst_quot) with Some _ => false | None => true end &&
    eqb c.(Ast.Env.cst_relevance) rel_of_Type &&
    match tag with
    | primInt | primFloat | primString =>
        eqb c.(Ast.Env.cst_type) (Ast.tSort Sort.type0) && eqb c.(Ast.Env.cst_universes) Monomorphic_ctx
    | primArray =>
        eqb c.(Ast.Env.cst_type) (Ast.tProd {| binder_name := nAnon; binder_relevance := rel_of_Type |}
          (Ast.tSort direct_array_sort) (Ast.tSort direct_array_sort))
        && eqb c.(Ast.Env.cst_universes) (Polymorphic_ctx array_uctx)
    end
  end.

Lemma direct_registered_tags_spec retro kn tag :
  In tag (direct_registered_tags retro kn) <-> direct_primitive_constant retro tag = Some kn.
Proof.
  unfold direct_registered_tags. rw filter_In. unfold direct_registered.
  destruct (direct_primitive_constant retro tag) as [c|] eqn:e.
  - split.
    + intros [_ h]. apply eqb_eq in h. now subst.
    + intro h. injection h as <-. split; [destruct tag; cbn; auto|apply eqb_refl].
  - split; [intros [_ h]; discriminate h|intro h; discriminate h].
Qed.

Lemma direct_primitive_constant_env univs ds retro tag :
  primitive_constant (mk_global_env univs ds retro) tag = direct_primitive_constant retro tag.
Proof. destruct tag; reflexivity. Qed.

Lemma retroknowledge_wellformed_env_of_decls univs retro ds
  (h : forall kn d, In (kn, d) ds -> forall tag cdecl, direct_primitive_constant retro tag = Some kn ->
     d = ConstantDecl cdecl -> primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None)
  (hnat : natlit_wellformed (mk_global_env univs ds retro)) :
  retroknowledge_wellformed_env (mk_global_env univs ds retro).
Proof.
  split; [|exact hnat].
  intros tag c cdecl hc hd. rw direct_primitive_constant_env in hc.
  exact (h c (ConstantDecl cdecl) hd tag cdecl hc eq_refl).
Qed.

Lemma direct_primitive_constant_any (Σ : global_env) tag :
  primitive_constant Σ tag = direct_primitive_constant Σ.(retroknowledge) tag.
Proof. destruct tag; reflexivity. Qed.

Lemma retroknowledge_wellformed_decls (Σ : global_env) (hretro : retroknowledge_wellformed_env Σ) :
  forall kn d, In (kn, d) Σ.(declarations) -> forall tag cdecl,
    direct_primitive_constant Σ.(retroknowledge) tag = Some kn -> d = ConstantDecl cdecl ->
    primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None.
Proof.
  intros kn d hin tag cdecl hc e. subst d. apply (proj1 hretro tag kn cdecl); [|exact hin].
  rw direct_primitive_constant_any. exact hc.
Qed.

Lemma direct_primitive_adaptation tag raw :
  direct_primitive_shape tag raw = true ->
  global_decl_adaptation template_adaptation (Ast.Env.ConstantDecl raw) (Ast.Env.ConstantDecl raw).
Proof.
  unfold direct_primitive_shape. destruct raw as [ty [b|] univs rel q op]; [discriminate|]. intros _.
  exact (adapt_refl _, (tt, (eq_refl, (eq_refl, eq_refl)))).
Qed.

Lemma direct_primitive_shape_sound {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env) kn tag raw :
  direct_primitive_shape tag raw = true ->
  ∑ d, on_constant_decl (lift_typing typing) (Σ, raw.(Ast.Env.cst_universes)) kn d ×
    (trans_constant_body d = raw) ×
    (forall tag', direct_primitive_shape tag' raw = true -> primitive_invariants tag' d /\ d.(cst_quot) = None).
Proof.
  unfold direct_primitive_shape. destruct raw as [ty [b|] univs rel [q|] op]; try (intro h; discriminate h). cbn.
  intro h. apply andb_true_iff in h as [hrel h]. apply (elimT (eqb_specT _ _)) in hrel. subst rel.
  destruct tag; apply andb_true_iff in h as [hty hu]; apply eqb_eq in hty; apply eqb_eq in hu; subst ty univs.
  1-3: exists (prim_scalar_decl op); split; [apply prim_scalar_decl_typed|split; [reflexivity|]];
    intros tag' h'; destruct tag'; try (split; [constructor; reflexivity|reflexivity]);
    apply andb_true_iff in h' as [_ h']; apply andb_true_iff in h' as [h' _]; apply (elimT (eqb_specT _ _)) in h'; discriminate h'.
  exists (prim_array_decl op); split; [apply prim_array_decl_typed|split; [reflexivity|]].
  intros tag' h'; destruct tag'; try (split; [constructor; reflexivity|reflexivity]);
    apply andb_true_iff in h' as [_ h']; apply andb_true_iff in h' as [h' _]; apply (elimT (eqb_specT _ _)) in h'; discriminate h'.
Qed.

Lemma direct_constant_relevance {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    (Σ : global_env_ext) (wfΣ : wf Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
    ty s crel s0 :
  Σ ;;; [] |- ty : tSort s -> relevance_of_sort s = crel -> Σ ;;; [] |- ty : tSort s0 ->
  relevance_of_sort s0 = rel_of_Type -> crel = rel_of_Type.
Proof.
  intros h1 e h2 e0. rw -e -e0.
  exact (compare_sort_relevance _ _ _ (sort_of_type_unique wfΣ hNorm hInj h1 h2)).
Qed.

Lemma direct_primitive_shape_complete {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    (Σ : global_env) (c : constant_body) (kn : kername)
    (wfΣ : wf Σ) (hNorm : TypingCertificates.DeepNormalizationIn (Σ, c.(cst_universes)))
    (hInj : DeepTypeCtorInjStatement (Σ, c.(cst_universes))) tag :
  primitive_invariants tag c /\ c.(cst_quot) = None -> on_constant_decl (lift_typing typing) (Σ, c.(cst_universes)) kn c ->
  direct_primitive_shape tag (trans_constant_body c) = true.
Proof.
  intros [inv hq] [typed _]. destruct typed as [_ [s [typedT [[_ rel]]]]].
  destruct tag; destruct c as [ty [b|] univs crel q]; cbn in inv, hq; subst q; destruct inv as [ety eb eu];
    try discriminate eb; subst ty univs; cbn in typedT, rel, wfΣ, hNorm, hInj.
  1-3: assert (relevant : crel = rel_of_Type) by
    exact (direct_constant_relevance (Σ, Monomorphic_ctx) wfΣ hNorm hInj _ _ _ _ typedT rel
      (type_Sort _ [] Sort.type0 localenv_nil (wf_sort_type0 _)) (relevance_super _)).
  4: destruct (prim_array_decl_typed (gc := gc) Σ kn None) as [[_ [s0 [h0 [[_ e0]]]]] _];
     assert (relevant : crel = rel_of_Type) by
       exact (direct_constant_relevance (Σ, Polymorphic_ctx array_uctx) wfΣ hNorm hInj _ _ _ _ typedT rel h0 e0).
  all: subst crel; unfold direct_primitive_shape, tImpl, prim_array_sort, direct_array_sort;
    cbn -[eqb]; rw relevant !eqb_refl; reflexivity.
Qed.

Section Algorithm.
Context (sprop : bool) (guard : direct_environment_guard) (check_ind : direct_inductive_worker)
  (univs : ContextSet.t) (retro : MetaRocq.Common.Environment.Retroknowledge.t).

Definition direct_prefix (decls : Ast.Env.global_declarations) : Ast.Env.global_env :=
  {| Ast.Env.universes := univs; Ast.Env.declarations := decls; Ast.Env.retroknowledge := retro |}.

(** One declaration, against the indexed environment [fe] of the checked
    prefix (as the kernel looks globals up in a map): freshness and the
    conversion engine read [fe]'s index, the quotient names and Nat
    operations its incrementally kept lists [fe_quots] and [fe_nats],
    everything else its list. *)
Definition direct_global_declaration : fenv ->
    kername -> Ast.Env.global_decl -> partial (option Ast.Env.global_decl) :=
  let ambient := prepare_ambient_universes univs in
  let check_universes := on_prepared_udecl_dec univs ambient (prepare_ambient_universes_constraints univs) in
  fun fe kn raw => let decls := fe_list fe in if fe_freshb fe kn then
    if check_universes (raw_universes_decl raw) then
      let udecl := raw_universes_decl raw in
      let levels := direct_ext_levels univs udecl in
      let constraints := direct_ext_constraints univs udecl in
      let Σ := (direct_prefix decls, udecl) in
      match raw with
      | Ast.Env.ConstantDecl c =>
          match direct_registered_tags retro kn with
          | [] =>
            let prepared := direct_declaration_universes univs ambient udecl in
            let valid_instance := direct_prepared_instanceb levels prepared in
            let signatures := fenv_direct_signatures decls fe in
            direct_bind (direct_constant_check decls (template_prepared_universes_nat prepared retro (fe_quots fe) (fe_nats fe) NatLit.nat_max_bits)
              (signature_backend := signatures)
              (backend := reader_split_model (fe_lookup fe) decls
                (template_prepared_universes_nat prepared retro (fe_quots fe) (fe_nats fe) NatLit.nat_max_bits))
              (direct_sortb sprop levels) valid_instance (guard fe Σ) retro kn c)
              (fun checked => p_ret (Some (Ast.Env.ConstantDecl checked)))
          | tags =>
            if forallb (fun tag => direct_primitive_shape tag c) tags
            then p_ret (Some (Ast.Env.ConstantDecl c)) else p_ret None
          end
      | Ast.Env.InductiveDecl m =>
          direct_bind (check_ind fe Σ kn m) (fun checked =>
            if natlit_registered_shapeb retro kn checked
            then p_ret (Some (Ast.Env.InductiveDecl checked)) else p_ret None)
      end
    else p_ret None
  else p_ret None.

(** The walk extends the indexed environment one declaration at a time
    ([fe_step]); its list is the checked declarations. *)
Definition direct_global_fenv : Ast.Env.global_declarations -> partial (option fenv) :=
  let check_declaration := direct_global_declaration in
  fix walk raws := match raws with
  | [] => p_ret (Some fe_empty)
  | (kn, raw) :: rest => direct_bind (walk rest) (fun fe =>
      direct_bind (check_declaration fe kn raw) (fun d => p_ret (Some (fe_step (kn, d) fe))))
  end.

Definition direct_global_declarations (raws : Ast.Env.global_declarations) :
    partial (option Ast.Env.global_declarations) :=
  direct_bind (direct_global_fenv raws) (fun fe => p_ret (Some (fe_list fe))).
End Algorithm.

(** ** The walk over the list

    The indexed environment of a checked prefix is the one built from its
    list ([fenv_built_pin]), so the walk is the structural recursion over
    the list, with [fenv_of decls] for the checked prefix [decls]. *)
Lemma direct_bind_hasdef {X Y} (p : partial (option X)) (k : X -> partial (option Y)) v :
  direct_bind p k ↦ v <-> (p ↦ None /\ v = None) \/ (exists x, p ↦ Some x /\ k x ↦ v).
Proof.
  split.
  - unfold direct_bind. intros h. destruct (reader_bind_inv _ _ _ h) as [[x|] [hp hk]].
    + right. now exists x.
    + left. split; [exact hp|]. destruct hk as [d e]. exact (eq_sym (e d)).
  - intros [[hp ->]|[x [hp hk]]]; [now apply direct_bind_none|exact (direct_bind_some _ _ _ _ hp hk)].
Qed.

Lemma hasdef_ret_iff {A} (a v : A) : p_ret a ↦ v <-> a = v.
Proof. split; [intros [d e]; exact (e d)|intros <-; apply hasdef_ret]. Qed.

Lemma fe_freshb_direct decls kn : fe_freshb (fenv_of decls) kn = direct_freshb kn decls.
Proof. apply fe_freshb_of. Qed.

(** Unfold one declaration step at [fenv_of decls] to the list reading. *)
Ltac fenv_decl_unfold :=
  unfold direct_global_declaration; cbv beta zeta; rewrite ?fe_freshb_direct ?fe_quots_of ?fe_nats_of ?fe_list_of.
Ltac fenv_decl_unfold_in h :=
  unfold direct_global_declaration in h; cbv beta zeta in h; rewrite ?fe_freshb_direct ?fe_quots_of ?fe_nats_of ?fe_list_of in h.

Section Walk.
Context (sprop : bool) (guard : direct_environment_guard) (check_ind : direct_inductive_worker)
  (univs : ContextSet.t) (retro : MetaRocq.Common.Environment.Retroknowledge.t).

Lemma direct_global_fenv_built raws fe :
  direct_global_fenv sprop guard check_ind univs retro raws ↦ Some fe -> fenv_built fe.
Proof.
  induction raws as [|[kn raw] rest ih] in fe |- *; cbn [direct_global_fenv].
  - intros h. apply hasdef_ret_iff in h. injection h as <-. constructor.
  - intros h. apply direct_bind_hasdef in h as [[_ e]|[fe' [hrest h]]]; [discriminate|].
    apply direct_bind_hasdef in h as [[_ e]|[d [_ h]]]; [discriminate|].
    apply hasdef_ret_iff in h. injection h as <-. constructor. now apply ih.
Qed.

Lemma direct_global_declarations_nil v :
  direct_global_declarations sprop guard check_ind univs retro [] ↦ v <-> v = Some [].
Proof.
  unfold direct_global_declarations. cbn [direct_global_fenv]. rewrite direct_bind_hasdef.
  split.
  - intros [[h _]|[fe [h hv]]].
    + apply hasdef_ret_iff in h. discriminate.
    + apply hasdef_ret_iff in h, hv. injection h as <-. now subst v.
  - intros ->. right. exists fe_empty. split; apply hasdef_ret.
Qed.

Lemma direct_global_declarations_cons kn raw rest v :
  direct_global_declarations sprop guard check_ind univs retro ((kn, raw) :: rest) ↦ v <->
  direct_bind (direct_global_declarations sprop guard check_ind univs retro rest) (fun decls =>
    direct_bind (direct_global_declaration sprop guard check_ind univs retro (fenv_of decls) kn raw)
      (fun d => p_ret (Some ((kn, d) :: decls)))) ↦ v.
Proof.
  unfold direct_global_declarations. cbn [direct_global_fenv].
  split; intros h; apply direct_bind_hasdef in h; apply direct_bind_hasdef; revert h.
  - intros [[h ->]|[fe [h hv]]].
    + apply direct_bind_hasdef in h as [[hrest _]|[fe' [hrest h]]].
      * left. split; [|reflexivity]. now apply direct_bind_none.
      * pose proof (built := direct_global_fenv_built _ _ hrest).
        apply direct_bind_hasdef in h as [[hd _]|[d [_ h]]].
        2: { apply hasdef_ret_iff in h. discriminate. }
        right. exists (fe_list fe'). split.
        { eapply direct_bind_some; [exact hrest|apply hasdef_ret]. }
        rewrite <- (fenv_built_pin _ built). apply direct_bind_hasdef. left. now split.
    + apply direct_bind_hasdef in h as [[_ e]|[fe' [hrest h]]]; [discriminate|].
      pose proof (built := direct_global_fenv_built _ _ hrest).
      apply direct_bind_hasdef in h as [[_ e]|[d [hd h]]]; [discriminate|].
      apply hasdef_ret_iff in h. injection h as <-.
      right. exists (fe_list fe'). split.
      { eapply direct_bind_some; [exact hrest|apply hasdef_ret]. }
      rewrite <- (fenv_built_pin _ built). apply direct_bind_hasdef. right. exists d. split; [exact hd|exact hv].
  - intros [[h ->]|[decls [h hv]]].
    + left. split; [|reflexivity].
      apply direct_bind_hasdef in h as [[hrest _]|[fe [_ h]]].
      * now apply direct_bind_none.
      * apply hasdef_ret_iff in h. discriminate.
    + apply direct_bind_hasdef in h as [[_ e]|[fe [hrest h]]]; [discriminate|].
      apply hasdef_ret_iff in h. injection h as <-.
      pose proof (built := direct_global_fenv_built _ _ hrest).
      rewrite <- (fenv_built_pin _ built) in hv.
      apply direct_bind_hasdef in hv as [[hd ->]|[d [hd hv]]].
      * left. split; [|reflexivity]. eapply direct_bind_some; [exact hrest|]. now apply direct_bind_none.
      * apply hasdef_ret_iff in hv. subst v. right. exists (fe_step (kn, d) fe). split; [|apply hasdef_ret].
        eapply direct_bind_some; [exact hrest|]. eapply direct_bind_some; [exact hd|apply hasdef_ret].
Qed.
End Walk.

(** The annotated argument of [direct_raw_ext] is used only in specifications. *)
Definition direct_raw_ext (Σ : global_env_ext) (decls : Ast.Env.global_declarations) : Ast.Env.global_env_ext :=
  (direct_prefix Σ.1.(universes) Σ.1.(retroknowledge) decls, Σ.2).

(** A constant body checked by the top level Cumul check is elaborated by
    eta expansions (notes 46 and 63): constants are read back up to them. *)
Definition template_eta_adaptation (raw t : Ast.term) : Type :=
  ∑ m, template_adaptation raw m × template_eta_expansion m t.

Definition direct_decl_adaptation (raw d : Ast.Env.global_decl) : Type :=
  match raw, d with
  | Ast.Env.ConstantDecl a, Ast.Env.ConstantDecl b => constant_adaptation template_eta_adaptation a b
  | _, _ => global_decl_adaptation template_adaptation raw d
  end.

Lemma constant_adaptation_eta raw d :
  constant_adaptation template_adaptation raw d -> constant_adaptation template_eta_adaptation raw d.
Proof.
  intros [ty [body rest]]. split; [exact (_; (ty, eta_refl _))|split; [|exact rest]].
  destruct raw.(Ast.Env.cst_body), d.(Ast.Env.cst_body); cbn in body |- *; try exact body.
  exact (_; (body, eta_refl _)).
Qed.

Definition direct_declarations_adaptation :=
  All2 (fun (a b : kername * Ast.Env.global_decl) =>
    (a.1 = b.1) * direct_decl_adaptation a.2 b.2).

Definition direct_environment_adaptation (raw checked : Ast.Env.global_env) :=
  (raw.(Ast.Env.universes) = checked.(Ast.Env.universes)) *
  (raw.(Ast.Env.retroknowledge) = checked.(Ast.Env.retroknowledge)) *
  direct_declarations_adaptation raw.(Ast.Env.declarations) checked.(Ast.Env.declarations).

Lemma direct_constant_view_adaptation {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (Σ : global_env_ext) decls
    (wfΣ : wf Σ) (translated : trans_global_decls Σ.1.(declarations) = Some decls) raw :
  constant_adaptation template_adaptation raw
    (direct_constant_view decls (signature_backend := fenv_direct_signatures decls (fenv_of decls))
      (direct_instanceb (global_ext_levels Σ) Σ) raw).
Proof.
  pose proof (environment := fenv_direct_environment_contract wfΣ decls translated).
  unfold constant_adaptation, direct_constant_view. cbn.
  split; [eapply direct_cast_view_adaptation; eauto using direct_instanceb_spec|].
  split.
  - destruct raw.(Ast.Env.cst_body); cbn [option_adaptation option_map]; [|exact tt].
    eapply direct_cast_view_adaptation; eauto using direct_instanceb_spec.
  - split; [reflexivity|split; reflexivity].
Qed.

Lemma direct_constant_check_adaptation {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (Σ : global_env_ext) decls
    (wfΣ : wf Σ) (translated : trans_global_decls Σ.1.(declarations) = Some decls) raw c
    (shape : (c = direct_constant_view decls (signature_backend := fenv_direct_signatures decls (fenv_of decls))
        (direct_instanceb (global_ext_levels Σ) Σ) raw) +
      ∑ b plan, (raw.(Ast.Env.cst_body) = Some b) *
        (c = direct_constant_eta_view decls (signature_backend := fenv_direct_signatures decls (fenv_of decls))
          (direct_instanceb (global_ext_levels Σ) Σ) raw
          (template_cumul_elaborate plan (direct_cast_view decls (signature_backend := fenv_direct_signatures decls (fenv_of decls)) (direct_instanceb (global_ext_levels Σ) Σ) b)))) :
  direct_decl_adaptation (Ast.Env.ConstantDecl raw) (Ast.Env.ConstantDecl c).
Proof.
  destruct shape as [->|[b [plan [hb ->]]]].
  { exact (constant_adaptation_eta _ _ (direct_constant_view_adaptation Σ decls wfΣ translated raw)). }
  pose proof (environment := fenv_direct_environment_contract wfΣ decls translated).
  cbn. unfold constant_adaptation, direct_constant_eta_view. cbn.
  split; [eexists; split; [|apply eta_refl]; eapply direct_cast_view_adaptation; eauto using direct_instanceb_spec|].
  split; [|split; [reflexivity|split; reflexivity]].
  rw hb. cbn. eexists. split; [|apply template_cumul_elaborate_expansion].
  eapply direct_cast_view_adaptation; eauto using direct_instanceb_spec.
Qed.

Definition direct_inductive_correct {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (check_ind : direct_inductive_worker) : Prop :=
  forall (Σ : global_env_ext) decls,
    wf Σ -> trans_global_decls Σ.1.(declarations) = Some decls ->
    forall kn raw, raw.(Ast.Env.ind_universes) = Σ.2 ->
    exists result, check_ind (fenv_of decls) (direct_raw_ext Σ decls) kn raw ↦ result /\
      match result with
      | None => True
      | Some checked => ∥ ∑ m,
          on_inductive (lift_typing typing) Σ kn m *
          (trans_minductive_body kn m = Some checked) * (m.(ind_universes) = Σ.2) *
          mutual_inductive_adaptation template_adaptation raw checked * inductive_surface m ∥
      end.

Record direct_environment_resources {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    (guard : direct_environment_guard) (check_ind : direct_inductive_worker) : Prop := {
  direct_env_injectivity : forall (Σ : global_env_ext), wf Σ -> ∥ DeepTypeCtorInjStatement Σ ∥;
  direct_env_normalization : forall (Σ : global_env_ext), wf Σ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥;
  direct_env_comparison : forall (Σ : global_env_ext), wf Σ -> ∥ DeclarativeComparisonInjectivity Σ ∥;
  direct_env_guard : forall (Σ : global_env_ext) decls, wf Σ ->
    trans_global_decls Σ.1.(declarations) = Some decls ->
    direct_recursive_guard_spec (Σ := Σ) (guard (fenv_of decls) (direct_raw_ext Σ decls));
  direct_env_inductive : direct_inductive_correct check_ind
}.

Arguments direct_env_injectivity {cf gc pc pst guard check_ind} _.


Arguments direct_env_normalization {cf gc pc pst guard check_ind} _.

Arguments direct_env_comparison {cf gc pc pst guard check_ind} _.

Arguments direct_env_guard {cf gc pc pst guard check_ind} _.

Arguments direct_env_inductive {cf gc pc pst guard check_ind} _.

Lemma trans_global_declarations_cons kn d ds rd rds :
  trans_global_decl kn d = Some rd -> trans_global_decls ds = Some rds ->
  trans_global_decls ((kn, d) :: ds) = Some ((kn, rd) :: rds).
Proof.
  intros head tail. unfold trans_global_decls in *. cbn [map map_option_out fst snd].
  now rw head tail.
Qed.

Lemma surface_inductives_cons univs retro ds kn d :
  surface_inductives (mk_global_env univs ds retro) ->
  (forall m, d = InductiveDecl m -> inductive_surface m) ->
  surface_inductives (mk_global_env univs ((kn, d) :: ds) retro).
Proof.
  intros h hd kn' m. unfold PCUICEnvironment.lookup_env. cbn.
  destruct (kn' == kn); [intros [= ->]; now apply hd|exact (h kn' m)].
Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (guard : direct_environment_guard) (check_ind : direct_inductive_worker)
  (resources : direct_environment_resources guard check_ind)
  (univs : ContextSet.t) (retro : MetaRocq.Common.Environment.Retroknowledge.t) (hunivs : on_global_univs univs).

Lemma direct_global_declaration_correct ds decls
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls)
    (hretro : retroknowledge_wellformed_env (mk_global_env univs ds retro))
    (surface : surface_inductives (mk_global_env univs ds retro)) kn raw :
  exists result, direct_global_declaration use_sprop guard check_ind univs retro (fenv_of decls) kn raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ d,
        on_global_decls_data (lift_typing typing) univs retro ds kn d *
        (trans_global_decl kn d = Some checked) *
        direct_decl_adaptation raw checked *
        retroknowledge_wellformed_env (mk_global_env univs ((kn, d) :: ds) retro) *
        surface_inductives (mk_global_env univs ((kn, d) :: ds) retro) ∥
    end.
Proof using resources hunivs.
Admitted. (* PROTO-ADMIT: S2.  Needs [natlit_decl_wellformed] of the checked head (shape spec, op-type soundness); was [retroknowledge_wellformed_cons_staged]. *)

Theorem direct_global_declarations_correct raws :
  exists result, direct_global_declarations use_sprop guard check_ind univs retro raws ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ ds,
        on_global_decls (lift_typing typing) univs retro ds * (trans_global_decls ds = Some checked) *
        direct_declarations_adaptation raws checked *
        retroknowledge_wellformed_env (mk_global_env univs ds retro) *
        surface_inductives (mk_global_env univs ds retro) ∥
    end.
Proof.
  induction raws as [|[kn raw] rest ih].
  - exists (Some []). split; [now apply direct_global_declarations_nil|]. apply sq. exists [].
    split; [split; [split; [split; [constructor|reflexivity]|constructor]|now apply retroknowledge_wellformed_nil]|].
    intros kn' m. discriminate.
  - destruct ih as [[decls|] [computed sound]].
    2: { exists None. split; [apply direct_global_declarations_cons; now apply direct_bind_none|exact I]. }
    destruct sound as [[ds [[[[wfds translated] adapted_tail] hretro] surface]]].
    destruct (direct_global_declaration_correct ds decls wfds translated hretro surface kn raw)
      as [[checked|] [accepted sound]].
    + exists (Some ((kn, checked) :: decls)). split.
      * apply direct_global_declarations_cons.
        try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated); try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_nat_ops_translated _ _ translated). eapply direct_bind_some; [exact computed|].
        eapply direct_bind_some; [exact accepted|apply hasdef_ret].
      * destruct sound as [[d [[[[typed erased] adapted_head] hretro'] surface']]]. apply sq. exists ((kn, d) :: ds).
        split; [|exact surface']. split; [|exact hretro']. split.
        2: { constructor; [split; [reflexivity|exact adapted_head]|exact adapted_tail]. }
        split.
        -- constructor; assumption.
        -- now apply trans_global_declarations_cons.
    + exists None. split; [|exact I]. apply direct_global_declarations_cons.
      eapply direct_bind_some; [exact computed|]. now apply direct_bind_none.
Qed.
End Correctness.

Definition direct_global_environment sprop guard check_ind (raw : Ast.Env.global_env) :
    partial (option Ast.Env.global_env) :=
  if on_global_univs_dec raw.(Ast.Env.universes) then
    direct_bind (direct_global_declarations sprop guard check_ind raw.(Ast.Env.universes)
      raw.(Ast.Env.retroknowledge) raw.(Ast.Env.declarations))
      (fun ds => p_ret (Some (direct_prefix raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge) ds)))
  else p_ret None.

Theorem direct_global_environment_correct {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard check_ind
    (resources : direct_environment_resources guard check_ind) raw :
  exists result, direct_global_environment use_sprop guard check_ind raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ Σ, wf Σ * (trans_global_env Σ = Some checked) *
        direct_environment_adaptation raw checked * retroknowledge_wellformed_env Σ ∥
    end.
Proof.
  unfold direct_global_environment.
  destruct (on_global_univs_dec raw.(Ast.Env.universes)) as [univs|invalid].
  2: { exists None. split; [apply hasdef_ret|exact I]. }
  destruct (direct_global_declarations_correct guard check_ind resources raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge) univs raw.(Ast.Env.declarations))
    as [[ds|] [computed sound]].
  - eexists. split; [eapply direct_bind_some; [exact computed|apply hasdef_ret]|].
    destruct sound as [[decls [[[[wfdecls translated] adapted] hretro] _]]]. apply sq.
    exists (mk_global_env raw.(Ast.Env.universes) decls raw.(Ast.Env.retroknowledge)). split; [|exact hretro]. split.
    2: { split; [split; reflexivity|exact adapted]. }
    split.
    + exact (box univs, wfdecls).
    + unfold trans_global_env. cbn [declarations universes retroknowledge]. now rw translated.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Inductive direct_environment_certificate {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} sprop guard check_ind : Prop :=
| certify_direct_environment {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} :
    sprop = use_sprop -> direct_environment_resources guard check_ind ->
    direct_environment_certificate sprop guard check_ind.

Definition direct_global_environment_domain {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} sprop guard check_ind raw
    (certificate : direct_environment_certificate sprop guard check_ind) :
    defined (direct_global_environment sprop guard check_ind raw).
Proof.
  destruct certificate as [cf gcc -> resources].
  destruct (direct_global_environment_correct guard check_ind resources raw) as [r [[domain computed] sound]].
  exact domain.
Qed.

Definition check_template_direct_environment {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} sprop guard check_ind raw
    (certificate : direct_environment_certificate sprop guard check_ind) : option Ast.Env.global_env :=
  value (direct_global_environment sprop guard check_ind raw)
    (direct_global_environment_domain sprop guard check_ind raw certificate).

Theorem check_template_direct_environment_sound {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} sprop guard check_ind raw certificate checked :
  check_template_direct_environment sprop guard check_ind raw certificate = Some checked ->
  ∥ ∑ (cf : checker_flags) Σ, @wf _ cf gc Σ * (trans_global_env Σ = Some checked) *
    direct_environment_adaptation raw checked ∥.
Proof.
  intro accepted. pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted).
  destruct certificate as [cf gcc -> resources].
  destruct (direct_global_environment_correct guard check_ind resources raw) as [result [actual sound]].
  pose proof (same := direct_hasdef_unique _ _ _ actual computed). subst result.
  destruct sound as [[Σ sound]]. apply sq. exists cf, Σ. exact (fst sound).
Qed.


(** A concrete, conservative worker for clients checking constant-only
    environments. It rejects every inductive block; it is not a replacement
    for the direct constructor and positivity checker. *)
Definition direct_reject_inductive : direct_inductive_worker := fun _ _ _ _ => p_ret None.

Lemma direct_reject_inductive_correct {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} :
  @direct_inductive_correct cf gc pc pst direct_reject_inductive.
Proof.
  intros Σ decls wfΣ translated kn raw universes.
  exists None. split; [apply hasdef_ret|exact I].
Qed.
