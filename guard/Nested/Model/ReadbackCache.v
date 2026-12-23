(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICCtxInst PCUICAnnotatedTypingBoundary PCUICLiftSubst PCUICSize PCUICReflect PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICTelescopeWf
  PCUICTelescopeType PCUICPrimitiveFree PCUICWfUniverses PCUICGuard.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateVariance PCUICToTemplateRecArgs.
From MetaRocq.SafeChecker Require Import TemplateDirectConstructorCheck TemplateDirectInductive
  TemplateDirectDeclarationCheck TemplateKernelViewErase TemplateRecursiveInstances
  TemplatePositivitySpecification TemplateDirectInductiveCorrectness.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateStructuralGuard.
From MetaRocq.SetModel Require Import ReplayObligations ReplayCases NestedReadback.
From MetaRocq.PCUIC.Conversion Require Import PCUICErasureNormalDeterminism.
From Partial Require Import Util Partial.
Set Default Goal Selector "!".

(** Reconstruct a candidate before any later declaration can depend on
    it. Recheck even its arities, since erased types can hide lifts. *)
Module ReadbackCache.
Module E := Ast.Env.

Definition read Σ Γ t :=
  NestedReadback.read Σ (size (template_guard_skeleton t)) Γ t None.

Fixpoint telescope Σ Γ (ds : E.context) : context :=
  match ds with
  | [] => []
  | d :: rest =>
    let Δ := telescope Σ Γ rest in
    match read Σ (Γ ,,, Δ) d.(TemplateBasicAst.decl_type) with
    | Some (a,T) => vass d.(TemplateBasicAst.decl_name) (NestedReadback.level T) a :: Δ
    | None => []
    end
  end.

Definition fields Σ := telescope Σ [].

Definition constructor Σ kn md i s (c : E.constructor_body) :=
  let ps := md.(ind_params) in
  let u := abstract_ind_instance md in
  let named := direct_name_constructor kn #|md.(ind_bodies)| #|ps| u c in
  let args := telescope Σ ps named.(E.cstr_args) in
  let xs := map (fun t => match read Σ (ps ,,, args) t with
    | Some (x,_) => x | _ => tRel 0 end) named.(E.cstr_indices) in
  let result := tInd (mkInd kn i) u (to_extended_list_k ps #|args| ++ xs) in
  {| cstr_name := c.(E.cstr_name); cstr_arity := c.(E.cstr_arity);
     cstr_type := it_mkProd_or_LetIn ps (it_sort_of_prod args s)
       (it_mkProd_or_LetIn args s result);
     cstr_args := args; cstr_indices := xs |}.

Definition body Σ ps (b : E.one_inductive_body) cs projs :=
  let indices := telescope Σ ps b.(E.ind_indices) in
  let s := b.(E.ind_sort) in
  {| ind_name := b.(E.ind_name); ind_indices := indices; ind_sort := s;
     ind_type := ind_arity ps indices s; ind_type_sort := ind_arity_sort ps indices s;
     ind_kelim := Some b.(E.ind_kelim); ind_ctors := cs; ind_projs := projs;
     ind_relevance := b.(E.ind_relevance) |}.

Definition block (m : E.mutual_inductive_body) ps bs :=
  {| ind_finite := m.(E.ind_finite); ind_npars := m.(E.ind_npars);
     ind_npars_rec := m.(E.ind_npars_rec); ind_params := ps; ind_bodies := bs;
     ind_universes := m.(E.ind_universes); ind_variance := m.(E.ind_variance) |}.

Definition propose (cache : global_env) kn (m : E.mutual_inductive_body) :=
  let Σ := (cache,m.(E.ind_universes)) in
  let ps := fields Σ m.(E.ind_params) in
  let sig := block m ps (map (fun b => body Σ ps b [] []) m.(E.ind_bodies)) in
  let A := arities_env Σ kn sig in
  block m ps (mapi (fun i b =>
    let cs := map (constructor A kn sig i b.(E.ind_sort)) b.(E.ind_ctors) in
    body Σ ps b cs (direct_source_projections sig kn i cs b.(E.ind_projs))) m.(E.ind_bodies)).

Definition matches_body kn n p u (b : one_inductive_body) (raw : E.one_inductive_body) :=
  kernel_ctx_eqb (trans_local b.(ind_indices)) raw.(E.ind_indices) &&
  (trans b.(ind_type) == raw.(E.ind_type)) &&
  forallb2 kernel_ctor_eqb (map (trans_constructor_body kn n p u) b.(ind_ctors)) raw.(E.ind_ctors) &&
  forallb2 kernel_projection_eqb (map trans_projection_body b.(ind_projs)) raw.(E.ind_projs).

Definition matches kn (a : mutual_inductive_body) (m : E.mutual_inductive_body) :=
  kernel_ctx_eqb (trans_local a.(ind_params)) m.(E.ind_params) &&
  forallb2 (matches_body kn #|a.(ind_bodies)| #|a.(ind_params)| (abstract_ind_instance a))
    a.(ind_bodies) m.(E.ind_bodies).

Local Lemma agree_bodies Σ ps kn raw count p u i
    (cs : nat -> E.one_inductive_body -> list constructor_body)
    (pr : nat -> E.one_inductive_body -> list projection_body) :
  let out := mapi_rec (fun j b => body Σ ps b (cs j b) (pr j b)) raw i in
  forallb2 (matches_body kn count p u) out raw = true ->
  map_option_out (map (trans_one_ind_body kn count p u) out) = Some raw.
Proof.
  induction raw as [|b rest ih] in i |- *; [reflexivity|].
  cbn [mapi_rec forallb2 map map_option_out].
  intros [first others]%andb_prop.
  unfold matches_body in first.
  apply andb_prop in first as [first proj].
  match goal with h : _ && _ = true |- _ =>
    apply andb_prop in h as [[idx ty]%andb_prop ctors] end.
  apply kernel_ctx_eqb_eq in idx. apply eqb_eq in ty. apply kernel_forallb2_ctor_eq in ctors.
  match goal with h : forallb2 kernel_projection_eqb _ _ = true |- _ =>
    apply kernel_projections_eqb_eq in h; rename h into projs end.
  rewrite (ih _ others). unfold trans_one_ind_body at 1.
  destruct b. cbn [body ind_kelim ind_type ind_indices ind_ctors ind_projs option_map
    E.ind_indices E.ind_type E.ind_ctors E.ind_projs] in *.
  rewrite idx, ty, ctors, projs. reflexivity.
Qed.

Lemma matches_spec kn raw cache :
  let a := propose cache kn raw in
  matches kn a raw = true -> trans_minductive_body kn a = Some raw.
Proof.
  unfold matches. intros [params bodies]%andb_prop.
  apply kernel_ctx_eqb_eq in params.
  pose proof (agree_bodies _ _ kn _ _ _ _ 0 _ _ bodies) as erased.
  unfold trans_minductive_body. rewrite params.
  unfold propose,block,mapi in *. cbn [ind_bodies ind_finite ind_npars ind_npars_rec
    ind_params ind_universes ind_variance] in *.
  match goal with |- option_map ?f ?y = _ =>
    match type of erased with ?x = _ => change (option_map f x = Some raw) end end.
  rewrite erased. destruct raw. reflexivity.
Qed.

Section Sound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}.

Definition plain (d : context_decl) :=
  match d.(decl_type) with tUp _ _ _ | tUpA _ _ _ => false | _ => true end.

Definition check_arity A ps b :=
  let indices := b.(ind_indices) in
  let s := b.(ind_sort) in
  (b.(ind_type) == ind_arity ps indices s) &&
  (b.(ind_type_sort) == ind_arity_sort ps indices s) &&
  (relevance_of_sort s == b.(ind_relevance)) &&
  forallb plain (ps ,,, indices) &&
  ReplayObligations.exactb A [] b.(ind_type) (tSort b.(ind_type_sort)).

Definition check_arities (A : global_env_ext) md :=
  ReplayCases.extend A [] md.(ind_params) &&
  (context_assumptions md.(ind_params) == md.(ind_npars)) &&
  (md.(ind_npars_rec) <=? md.(ind_npars)) &&
  ind_sorts_uniform md &&
  forallb (check_arity A md.(ind_params)) md.(ind_bodies).

Lemma transfer (A Σ : global_env_ext) Γ t T :
  lookup_agree A.1 Σ.1 -> A.2 = Σ.2 ->
  A ⨾ Γ ⊢ t : T -> Σ ⨾ Γ ⊢ t : T.
Proof.
  destruct A as [env φ], Σ as [env' φ']. intros agree decl ty.
  cbn in decl. subst φ'. exact (weakening_env_typing_lookup _ _ _ _ ty _ agree).
Qed.

Lemma transfer_local (A Σ : global_env_ext) Γ :
  lookup_agree A.1 Σ.1 -> A.2 = Σ.2 -> wf_local A Γ -> wf_local Σ Γ.
Proof.
  destruct A as [env φ], Σ as [env' φ']. intros agree decl local.
  cbn in decl. subst φ'. eapply All_local_env_impl; [exact local|].
  intros Δ d ty. exact (weakening_env_lift_typing_lookup _ _ _ ty _ agree).
Qed.

Lemma arities_sound (A Σ : global_env_ext) kn md :
  lookup_agree A.1 Σ.1 -> A.2 = Σ.2 ->
  pcuic_inductive_variance_ok kn md = true ->
  check_arities A md = true ->
  on_inductive (lift_typing typing) Σ kn (arities_decl md).
Proof.
  intros agree decl variance [[[[params count]%andb_prop recs]%andb_prop
    uniform]%andb_prop checked]%andb_prop.
  apply eqb_eq in count. apply Nat.leb_le in recs.
  constructor.
  - apply forall_nth_error_Alli. intros i b sel.
    cbn [arities_decl ind_bodies] in sel. rewrite nth_error_map in sel.
    destruct (nth_error md.(ind_bodies) i) as [id|] eqn:found; [|discriminate].
    injection sel as <-.
    apply forallb_forall with (x:=id) in checked; [|eapply nth_error_In; eassumption].
    unfold check_arity in checked.
    apply andb_prop in checked as [test typed].
    apply andb_prop in test as [[[ty sorteq]%andb_prop rel]%andb_prop _].
    apply eqb_eq in ty, sorteq, rel.
    refine {| ind_cunivs := [] |}.
    + exact ty.
    + exact sorteq.
    + split; [exact tt|]. exists id.(ind_type_sort). split.
      * exact (transfer A Σ _ _ _ agree decl
          (ReplayObligations.exactb_sound _ _ _ _ ltac:(constructor) typed)).
      * constructor; split; [exact I|]. rewrite sorteq.
        unfold ind_arity_sort. now rewrite !relevance_it_sort_of_prod, relevance_super.
    + constructor.
    + exact tt.
    + apply check_ind_sorts_none.
    + exact rel.
  - pose proof (ReplayCases.extend_sound A [] _ ltac:(constructor) params) as local.
    rewrite app_context_nil_l in local. exact (transfer_local A Σ _ agree decl local).
  - exact count.
  - exact (pcuic_inductive_variance_ok_arities_decl _ _ variance).
  - exact recs.
  - now rewrite ind_sorts_uniform_arities_decl.
  - apply ind_rec_args_independent_arities_decl.
  - left. apply arities_decl_idempotent.
  - apply arities_decl_recursive_instances.
Qed.
Definition check_ctor (A : global_env_ext) kn md i b c :=
  let args := c.(cstr_args) in
  let ps := md.(ind_params) in
  let s := b.(ind_sort) in
  let r := it_sort_of_prod args s in
  let Σ := arities_env A kn md in
  (context_assumptions args == c.(cstr_arity)) &&
  (c.(cstr_type) == it_mkProd_or_LetIn ps r (it_mkProd_or_LetIn args s (cstr_concl kn md i c))) &&
  ReplayObligations.exactb Σ [] c.(cstr_type) (tSort (it_sort_of_prod ps r)) &&
  ReplayCases.extend Σ [] (ps ,,, args) &&
  ReplayObligations.actuals (ReplayObligations.exactb Σ (ps ,,, args)) c.(cstr_indices)
    (List.rev (lift_context #|args| 0 b.(ind_indices))).

Definition levels (cs : list constructor_body) :=
  map (fun c => assumption_sorts c.(cstr_args)) cs.

Definition check_body (A : global_env_ext) kn md i b :=
  let ps := md.(ind_params) in
  let cs := map direct_named_constructor_erasure b.(ind_ctors) in
  let projs := map trans_projection_body b.(ind_projs) in
  forallb (check_ctor A kn md i b) b.(ind_ctors) &&
  direct_inductive_sorts A b.(ind_kelim) cs (levels b.(ind_ctors)) md.(ind_finite) b.(ind_sort) &&
  (b.(ind_projs) == direct_source_projections md kn i b.(ind_ctors) projs) &&
  direct_projections kn i md.(ind_npars) (trans_local ps) (trans_local b.(ind_indices))
    b.(ind_kelim) md.(ind_finite) cs projs.

Definition check (A : global_env_ext) kn md :=
  check_arities A md && forallb id (mapi (check_body A kn md) md.(ind_bodies)).

Local Lemma constructors_sound (A Σ : global_env_ext) kn md i b cs :
  lookup_agree A.1 Σ.1 -> A.2 = Σ.2 ->
  wf (arities_env Σ kn md) ->
  isSortRel b.(ind_sort) b.(ind_relevance) ->
  forallb (check_ctor A kn md i b) cs = true ->
  on_constructors (lift_typing typing) Σ kn md i b b.(ind_indices) cs (levels cs).
Proof.
  intros agree decl well rel.
  induction cs as [|c cs ih]; [constructor|].
  cbn [forallb]. intros [ok rest]%andb_prop. constructor; [|exact (ih rest)].
  unfold check_ctor in ok.
  apply andb_prop in ok as [[[[arity shape]%andb_prop typed]%andb_prop local]%andb_prop inds].
  apply eqb_eq in arity, shape.
  pose proof (ReplayObligations.exactb_sound _ _ _ _ ltac:(constructor) typed) as t.
  pose proof (lookup_agree_arities A Σ kn md agree) as extended.
  pose proof (transfer _ (arities_env Σ kn md) _ _ _ extended decl t) as lifted.
  pose proof (ReplayCases.extend_sound _ [] _ ltac:(constructor) local) as ctx.
  rewrite app_context_nil_l in ctx.
  refine {| cstr_args_length := arity; cstr_eq := shape; on_ctype := _;
    on_cargs := _; on_cindices := _; on_lets_in_type := I |}.
  - split; [exact tt|]. eexists. split; [exact lifted|]. constructor; split; [exact I|].
    now rewrite !relevance_it_sort_of_prod.
  - apply sorts_local_ctx_of_wf_local. exact (transfer_local _ _ _ extended decl ctx).
  - pose proof (ReplayObligations.actuals_sound _ _ _ _ _
      (fun x T => ReplayObligations.exactb_sound _ _ x T ctx) inds) as inst.
    eapply ctx_inst_impl; [exact inst|]. intros x T h.
    pose proof (transfer _ (arities_env Σ kn md) _ _ _ extended decl h) as termTyped.
    split; [exact termTyped|].
    destruct (annotated_typing_boundary (wfΣ := well) termTyped) as [s sorted].
    exists s. split; [exact sorted|]. constructor; split; exact I.
Qed.

Local Lemma bodies_sound (A Σ : global_env_ext) kn md i bs :
  lookup_agree A.1 Σ.1 -> A.2 = Σ.2 -> A.1.(universes) = Σ.1.(universes) ->
  wf (arities_env Σ kn md) ->
  Alli (on_ind_body (lift_typing typing) Σ kn (arities_decl md)) i (map arities_body bs) ->
  forallb id (mapi_rec (check_body A kn md) bs i) = true ->
  ∥ Alli (on_ind_body (lift_typing typing) Σ kn md) i bs ∥.
Proof.
  intros agree decl univs well. induction bs as [|b bs ih] in i |- *.
  - intros. constructor. constructor.
  - intros ar. inversion ar as [|? ? head tail]; subst.
    cbn [mapi_rec forallb id]. intros [ok rest]%andb_prop.
    destruct (ih _ tail rest) as [more]. unfold id, check_body in ok.
    apply andb_prop in ok as [[[valid sizes]%andb_prop gen]%andb_prop checked].
    apply eqb_eq in gen.
    destruct (direct_projections_sound md b kn i _ _ gen checked) as [[projected _]].
    apply direct_inductive_sorts_spec in sizes as [sorts].
    constructor. constructor; [|exact more].
    refine {| ind_arity_eq := _; ind_type_sort_eq := _;
      onArity := _; ind_cunivs := levels b.(ind_ctors);
      onConstructors := _; onProjections := _; ind_sorts := _;
      ind_relevance_compat := _ |}.
    + exact head.(ind_arity_eq).
    + exact head.(ind_type_sort_eq).
    + exact head.(onArity).
    + exact (constructors_sound A Σ kn md i b _ agree decl well
        head.(ind_relevance_compat) valid).
    + exact projected.
    + destruct A as [[u ds r] φ], Σ as [[u' ds' r'] φ'].
      cbn in decl, univs. subst u' φ'. exact sorts.
    + exact head.(ind_relevance_compat).
Qed.


Definition select (cache : global_env) kn raw :=
  let md := propose cache kn raw in
  if matches kn md raw && check (cache,md.(ind_universes)) kn md
  then Some md else None.

Lemma select_sound (cache : global_env) (Σ : global_env_ext) kn old raw a
    positivity (psound : template_positivity_sound positivity)
    (kernel : direct_kernel_assumptions) decls :
  lookup_agree cache Σ.1 -> cache.(universes) = Σ.1.(universes) ->
  wf Σ -> RetroknowledgeWellformed Σ ->
  trans_global_decls Σ.1.(declarations) = Some decls ->
  lookup_env Σ kn = None -> old.(ind_universes) = Σ.2 ->
  on_udecl Σ.1.(universes) Σ.2 ->
  trans_minductive_body kn old = Some raw ->
  template_inductive_formation_okb kn raw = true ->
  positivity decls (template_positivity_environment_of Σ.1) kn raw ↦ true ->
  select cache kn raw = Some a ->
  ∥ on_inductive (lift_typing typing) Σ kn a *
    (trans_minductive_body kn a = Some raw) * (a.(ind_universes) = Σ.2) *
    inductive_surface a ∥.
Proof.
  intros agree univs well retro tr fresh own allowed erased formation positive.
  unfold select. set (md := propose cache kn raw).
  destruct (matches _ _ _ && _) eqn:ok; [|discriminate]. intros [= <-].
  apply andb_prop in ok as [matched valid].
  pose proof (matches_spec kn raw cache matched) as back. fold md in back.
  assert (universe : md.(ind_universes) = Σ.2).
  { unfold trans_minductive_body in erased. destruct (map_option_out _); [|discriminate].
    injection erased as <-. exact own. }
  apply andb_prop in formation as [tests recs]. apply andb_prop in tests as [variance independent].
  apply andb_prop in valid as [arities valid].
  rewrite (template_variance_okb_trans _ _ _ back) in variance.
  pose proof (arities_sound (cache,md.(ind_universes)) Σ kn md agree universe variance arities) as ar.
  assert (wfAr : wf (arities_env Σ kn md)).
  { split; [exact (fst well)|]. constructor; [exact (snd well)|].
    constructor.
    - apply fresh_global_iff_lookup_global_None. exact fresh.
    - change (on_udecl Σ.1.(universes) md.(ind_universes)). now rewrite universe.
    - destruct Σ as [[u ds r] φ]. change (ind_universes md = φ) in universe.
      change (on_inductive (lift_typing typing) (mk_global_env u ds r,md.(ind_universes)) kn (arities_decl md)).
      rewrite universe. exact ar. }
  destruct (bodies_sound (cache,md.(ind_universes)) Σ kn md 0 _ agree universe univs
    wfAr ar.(onInductives) valid) as [formed].
  destruct (psound Σ kn md decls raw well retro kernel fresh universe wfAr formed
    tr back positive) as [pos].
  constructor. refine (((_,back),universe),_).
  - constructor.
    + exact formed.
    + exact ar.(onParams).
    + exact ar.(onNpars).
    + exact variance.
    + exact ar.(onNparsRec).
    + exact (eq_trans (eq_sym (ind_sorts_uniform_arities_decl _)) ar.(onSortsUniform)).
    + now rewrite <- (template_rec_args_independentb_trans _ _ _ back).
    + exact (inr pos).
    + exact (fst (template_block_recursive_instances_trans _ _ _ back) recs).
  - intros b member.
    split.
    + apply andb_prop in arities as [_ checked].
      apply forallb_forall with (x:=b) in checked; [|exact member].
      apply andb_prop in checked as [[_ surface]%andb_prop _].
      apply Forall_forall. intros d mem.
      apply forallb_forall with (x:=d) in surface; [|exact mem].
      unfold plain in surface. unfold not_up. destruct d.(decl_type); try discriminate; exact I.
    + destruct (kernel_normalization kernel _ wfAr) as [norm].
      destruct (kernel_injectivity kernel _ wfAr) as [inj].
      destruct (In_nth_error _ _ member) as [i sel].
      exact (on_ind_body_constructor_surface Σ kn md wfAr norm inj _ _
        (Alli_nth_error _ _ _ _ _ _ formed sel)).
Qed.

End Sound.
End ReadbackCache.
