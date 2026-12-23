(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICSize PCUICReflect PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICTelescopeWf
  PCUICTelescopeType PCUICPrimitiveFree PCUICWfUniverses PCUICGuard.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateVariance PCUICToTemplateRecArgs.
From MetaRocq.SafeChecker Require Import TemplateDirectConstructorCheck TemplateDirectInductive
  TemplateDirectDeclarationCheck TemplateKernelViewErase TemplateRecursiveInstances
  TemplatePositivitySpecification TemplateDirectInductiveCorrectness.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateStructuralGuard.
From MetaRocq.SetModel Require Import ReplayObligations NestedReadback.
From Partial Require Import Util Partial.
Set Default Goal Selector "!".

(** A sparse environment for [NestedReadback]. Erasure does not determine
    constructor fields. Choose a new witness at declaration time, before
    anything can depend on the old one. Only the arities must coincide. *)
Module ReadbackCache.
Module E := Ast.Env.

Fixpoint fields (Σ : global_env_ext) (ds : E.context) : context :=
  match ds with
  | [] => []
  | d :: rest =>
    let Γ := fields Σ rest in
    let A := d.(TemplateBasicAst.decl_type) in
    match NestedReadback.read Σ (size (template_guard_skeleton A)) Γ A None with
    | Some (a,T) => vass d.(TemplateBasicAst.decl_name) (NestedReadback.level T) a :: Γ
    | None => []
    end
  end.

Definition constructor Σ kn n u i s (c : E.constructor_body) :=
  let args := fields Σ (direct_name_constructor kn n 0 u c).(E.cstr_args) in
  {| cstr_name := c.(E.cstr_name); cstr_arity := c.(E.cstr_arity);
     cstr_type := it_mkProd_or_LetIn args s (tInd (mkInd kn i) u []);
     cstr_args := args; cstr_indices := [] |}.

Definition body (b : E.one_inductive_body) cs :=
  {| ind_name := b.(E.ind_name); ind_indices := []; ind_sort := b.(E.ind_sort);
     ind_type := tSort b.(E.ind_sort); ind_type_sort := Sort.super b.(E.ind_sort);
     ind_kelim := Some b.(E.ind_kelim); ind_ctors := cs; ind_projs := [];
     ind_relevance := b.(E.ind_relevance) |}.

Definition block (m : E.mutual_inductive_body) bs :=
  {| ind_finite := m.(E.ind_finite); ind_npars := m.(E.ind_npars);
     ind_npars_rec := m.(E.ind_npars_rec); ind_params := []; ind_bodies := bs;
     ind_universes := m.(E.ind_universes); ind_variance := m.(E.ind_variance) |}.

Definition propose (cache : global_env) kn (m : E.mutual_inductive_body) :=
  let sig := block m (map (fun b => body b []) m.(E.ind_bodies)) in
  let Σ := arities_env (cache,m.(E.ind_universes)) kn sig in
  block m (mapi (fun i b => body b
    (map (constructor Σ kn #|m.(E.ind_bodies)| (abstract_ind_instance sig) i b.(E.ind_sort))
      b.(E.ind_ctors))) m.(E.ind_bodies)).

Definition matches_body kn n u (b : one_inductive_body) (raw : E.one_inductive_body) :=
  match raw.(E.ind_indices),raw.(E.ind_projs) with
  | [],[] => forallb2 kernel_ctor_eqb (map (trans_constructor_body kn n 0 u) b.(ind_ctors))
               raw.(E.ind_ctors)
  | _,_ => false end.

Definition matches kn (a : mutual_inductive_body) (m : E.mutual_inductive_body) :=
  match m.(E.ind_params) with
  | [] => forallb2 (matches_body kn #|a.(ind_bodies)| (abstract_ind_instance a))
      a.(ind_bodies) m.(E.ind_bodies)
  | _ => false end.

Section Sound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}.

Local Lemma agree_bodies Σ kn md bs raw count n u u' i
    (cs : nat -> E.one_inductive_body -> list constructor_body) :
  md.(ind_params) = [] ->
  Alli (on_ind_body (lift_typing typing) Σ kn md) i bs ->
  map_option_out (map (trans_one_ind_body kn count 0 u) bs) = Some raw ->
  let out := mapi_rec (fun j b => body b (cs j b)) raw i in
  forallb2 (matches_body kn n u') out raw = true ->
  map arities_body out = map arities_body bs /\
  map_option_out (map (trans_one_ind_body kn n 0 u') out) = Some raw.
Proof.
  intros params checks. induction checks as [i|i d rest checked more ih] in raw |- *;
    cbn [map map_option_out].
  - intros [= <-]. split; reflexivity.
  - unfold trans_one_ind_body at 1.
    destruct d.(ind_kelim) as [kel|] eqn:el; [|discriminate].
    destruct (map_option_out _) as [tail|] eqn:tl; [|discriminate].
    intros [= <-]. cbn [option_map mapi_rec forallb2].
    intros [first others]%andb_prop.
    destruct (ih _ eq_refl others) as [same erased].
    unfold matches_body in first. cbn [E.ind_indices E.ind_projs E.ind_ctors] in first.
    destruct d.(ind_indices) eqn:indices; [|discriminate].
    destruct d.(ind_projs) eqn:proj; [|discriminate].
    apply kernel_forallb2_ctor_eq in first.
    pose proof checked.(ind_arity_eq) as ty. pose proof checked.(ind_type_sort_eq) as sorteq.
    rewrite params, indices in ty, sorteq.
    cbn [map map_option_out]. rewrite same, erased.
    split.
    + unfold arities_body. rewrite ty, sorteq, indices. reflexivity.
    + unfold trans_one_ind_body at 1. cbn [map] in first. rewrite first, ty. reflexivity.
Qed.

Lemma matches_spec Σ kn md raw cache :
  on_inductive (lift_typing typing) Σ kn md ->
  trans_minductive_body kn md = Some raw ->
  let a := propose cache kn raw in
  matches kn a raw = true ->
  arities_decl a = arities_decl md /\
  trans_minductive_body kn a = Some raw /\ a.(ind_universes) = md.(ind_universes).
Proof.
  intros ok tr. unfold trans_minductive_body in tr.
  destruct (map_option_out _) as [bs|] eqn:trans; [|discriminate].
  injection tr as <-. unfold matches.
  cbn [E.ind_params]. destruct md.(ind_params) as [|p ps] eqn:params; [|discriminate].
  unfold propose,block. cbn [E.ind_bodies E.ind_finite E.ind_npars E.ind_npars_rec
    E.ind_universes E.ind_variance ind_bodies ind_universes].
  unfold trans_minductive_body. cbn [ind_params ind_bodies ind_finite ind_npars ind_npars_rec
    ind_universes ind_variance].
  intro good.
  destruct (agree_bodies Σ kn md _ bs _ _ _ _ 0 _ params ok.(onInductives) trans good)
    as [same erased].
  unfold arities_decl. cbn [ind_params ind_bodies ind_finite ind_npars ind_npars_rec ind_universes].
  unfold mapi in *. rewrite same, params. split; [reflexivity|]. split; [|reflexivity].
  match goal with |- option_map ?f ?y = _ =>
    match type of erased with ?x = _ => change (option_map f x = Some (f bs)) end end.
  rewrite erased. reflexivity.
Qed.

Context {pst : PositivityStable} {gcc : GuardCheckerCorrect}.

Definition check_ctor (A : global_env_ext) kn md i b c :=
  let args := c.(cstr_args) in
  let s := b.(ind_sort) in
  match c.(cstr_indices) with
  | [] => (context_assumptions args == c.(cstr_arity)) &&
    (c.(cstr_type) == it_mkProd_or_LetIn args s (cstr_concl kn md i c)) &&
    ReplayObligations.exactb (arities_env A kn md) [] c.(cstr_type)
      (tSort (it_sort_of_prod args s))
  | _ => false end.

Definition levels (cs : list constructor_body) :=
  map (fun c => assumption_sorts c.(cstr_args)) cs.

Definition check_body (A : global_env_ext) kn md i b :=
  match b.(ind_indices), b.(ind_projs) with
  | [], [] => forallb (check_ctor A kn md i b) b.(ind_ctors) &&
    direct_inductive_sorts A b.(ind_kelim) (map direct_named_constructor_erasure b.(ind_ctors))
      (levels b.(ind_ctors)) md.(ind_finite) b.(ind_sort)
  | _, _ => false end.

Definition check (A : global_env_ext) kn md :=
  match md.(ind_params) with
  | [] => forallb id (mapi (check_body A kn md) md.(ind_bodies))
  | _ => false end.

Local Lemma constructors_sound (A Σ : global_env_ext) kn md i b cs :
  lookup_agree A.1 Σ.1 -> A.2 = Σ.2 ->
  wf (arities_env Σ kn md) ->
  md.(ind_params) = [] -> isSortRel b.(ind_sort) b.(ind_relevance) ->
  forallb (check_ctor A kn md i b) cs = true ->
  on_constructors (lift_typing typing) Σ kn md i b [] cs (levels cs).
Proof.
  intros agree decl well params rel.
  induction cs as [|c cs ih]; [constructor|].
  cbn [forallb]. intros [ok rest]%andb_prop. constructor; [|exact (ih rest)].
  unfold check_ctor in ok.
  destruct c.(cstr_indices) eqn:inds; [|discriminate].
  apply andb_prop in ok as [ok typed]. apply andb_prop in ok as [arity shape].
  apply eqb_eq in arity. apply eqb_eq in shape.
  pose proof (ReplayObligations.exactb_sound _ _ _ _ ltac:(constructor) typed) as t.
  assert (lifted : arities_env Σ kn md ⨾ [] ⊢ c.(cstr_type) :
    tSort (it_sort_of_prod c.(cstr_args) b.(ind_sort))).
  { destruct A as [env φ], Σ as [env' φ']. cbn in decl. subst φ'.
    exact (weakening_env_typing_lookup _ _ _ _ t _
      (lookup_agree_arities (env,φ) (env',φ) kn md agree)). }
  refine {| cstr_args_length := arity; cstr_eq := _; on_ctype := _;
    on_cargs := _; on_cindices := _; on_lets_in_type := I |}.
  - rewrite params. exact shape.
  - split; [exact tt|]. eexists. split; [exact lifted|]. constructor; split; [exact I|].
    now rewrite relevance_it_sort_of_prod.
  - rewrite params. apply sorts_local_ctx_of_wf_local. rewrite shape in lifted.
    eapply it_mkProd_or_LetIn_wf_local; eassumption.
  - rewrite inds. constructor.
Qed.

Local Lemma bodies_sound (A Σ : global_env_ext) kn md i bs :
  lookup_agree A.1 Σ.1 -> A.2 = Σ.2 -> A.1.(universes) = Σ.1.(universes) ->
  wf (arities_env Σ kn md) ->
  md.(ind_params) = [] ->
  Alli (on_ind_body (lift_typing typing) Σ kn (arities_decl md)) i (map arities_body bs) ->
  forallb id (mapi_rec (check_body A kn md) bs i) = true ->
  ∥ Alli (on_ind_body (lift_typing typing) Σ kn md) i bs ∥.
Proof.
  intros agree decl univs well params. induction bs as [|b bs ih] in i |- *.
  - intros. constructor. constructor.
  - intros ar. inversion ar as [|? ? head tail]; subst.
    cbn [mapi_rec forallb id]. intros [ok rest]%andb_prop.
    destruct (ih _ tail rest) as [more]. unfold id, check_body in ok.
    destruct b.(ind_indices) eqn:idx; [|discriminate].
    destruct b.(ind_projs) eqn:proj; [|discriminate].
    apply andb_prop in ok as [valid sizes].
    apply direct_inductive_sorts_spec in sizes as [sorts].
    constructor. constructor; [|exact more].
    refine {| ind_arity_eq := _; ind_type_sort_eq := _;
      onArity := _; ind_cunivs := levels b.(ind_ctors);
      onConstructors := _; onProjections := _; ind_sorts := _;
      ind_relevance_compat := _ |}.
    + exact head.(ind_arity_eq).
    + exact head.(ind_type_sort_eq).
    + exact head.(onArity).
    + rewrite idx. exact (constructors_sound A Σ kn md i b _ agree decl well params
        head.(ind_relevance_compat) valid).
    + rewrite proj. exact tt.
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
  wf (arities_env Σ kn old) ->
  on_inductive (lift_typing typing) Σ kn old ->
  trans_minductive_body kn old = Some raw ->
  template_inductive_formation_okb kn raw = true ->
  positivity decls (template_positivity_environment_of Σ.1) kn raw ↦ true ->
  select cache kn raw = Some a ->
  ∥ on_inductive (lift_typing typing) Σ kn a *
    (trans_minductive_body kn a = Some raw) * (a.(ind_universes) = Σ.2) *
    inductive_surface a ∥.
Proof.
  intros agree univs well retro tr fresh own oldAr oldOk erased formation positive.
  unfold select. set (md := propose cache kn raw).
  destruct (matches _ _ _ && _) eqn:ok; [|discriminate]. intros [= <-].
  apply andb_prop in ok as [matched valid].
  destruct (matches_spec _ _ _ _ cache oldOk erased matched) as [same [back universe]].
  fold md in same, back, universe. rewrite own in universe.
  assert (ar : on_inductive (lift_typing typing) Σ kn (arities_decl md)).
  { rewrite same. exact (on_inductive_arities oldOk). }
  assert (wfAr : wf (arities_env Σ kn md)).
  { unfold arities_env. rewrite same. exact oldAr. }
  assert (params : md.(ind_params) = []) by reflexivity.
  unfold check in valid. rewrite params in valid.
  destruct (bodies_sound (cache,md.(ind_universes)) Σ kn md 0 _ agree universe univs
    wfAr params ar.(onInductives) valid) as [formed].
  destruct (psound Σ kn md decls raw well retro kernel fresh universe wfAr formed
    tr back positive) as [pos].
  apply andb_prop in formation as [tests recs]. apply andb_prop in tests as [variance independent].
  constructor. refine (((_,back),universe),_).
  - constructor.
    + exact formed.
    + exact ar.(onParams).
    + exact ar.(onNpars).
    + now rewrite <- (template_variance_okb_trans _ _ _ back).
    + exact ar.(onNparsRec).
    + exact (eq_trans (eq_sym (ind_sorts_uniform_arities_decl _)) ar.(onSortsUniform)).
    + now rewrite <- (template_rec_args_independentb_trans _ _ _ back).
    + exact (inr pos).
    + exact (fst (template_block_recursive_instances_trans _ _ _ back) recs).
  - intros b member.
    assert (idx : b.(ind_indices) = []).
    { unfold mapi in valid.
      clear -member valid. revert valid. generalize 0.
      generalize dependent (ind_bodies md). intros bs mem.
      induction bs as [|c bs ih]; [contradiction|].
      intros j [first rest]%andb_prop. destruct mem as [<-|mem].
      - unfold id,check_body in first. destruct c.(ind_indices); [reflexivity|discriminate].
      - exact (ih mem _ rest). }
    rewrite params, idx. split; [constructor|]. intros. discriminate.
Qed.

End Sound.
End ReadbackCache.
