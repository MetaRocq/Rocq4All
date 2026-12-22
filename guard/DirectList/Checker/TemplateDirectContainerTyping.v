(* Distributed under the terms of the MIT license. *)
(** Bodies of nested container recursors at the structural PCUIC boundary. *)
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICFixObligation PCUICAnnotationSkeleton PCUICNamelessDef
  PCUICLiftSubst PCUICCases PCUICSubslet PCUICSubstitution.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard
  PCUICGuardCorrectProofs PCUICFixShapeSubst PCUICFixShapeSkeletonCheck
  PCUICStructuralGuardCorrect
  TemplateStructuralGuard.
Import TemplateConversionContexts FixShape.
Local Existing Instances structural_guard_checker structural_guard_checker_correct.
Set Default Goal Selector "!".

Module DirectContainer.

(** Read only the case at the end of the outer lambda spine. In particular,
    cases nested in a branch need not be on this same inductive block. *)
Fixpoint case_mind (t : term) : option kername :=
  match t with
  | tLambda _ _ _ _ _ b => case_mind b
  | tCase ci _ _ _ => Some ci.(ci_ind).(inductive_mind)
  | _ => None
  end.

Local Lemma strip_case n t b :
  strip_lambdas n t = Some b -> case_mind t = case_mind b.
Proof.
  induction n in t |- *; [now injection 1 as ->|].
  destruct t; try discriminate. apply (IHn t3).
Qed.

Local Lemma peel_case t n b :
  peel_lambdas t = (n, b) -> case_mind t = case_mind b.
Proof.
  induction t in n, b |- *; cbn [peel_lambdas];
    try solve [injection 1 as _ <-; reflexivity].
  destruct (peel_lambdas t3) as [k r] eqn:E.
  injection 1 as _ <-. now apply (IHt3 k r).
Qed.

Local Lemma def_case lk d sh :
  def_shape_lk lk d = Some sh ->
  case_mind d.(dbody) = Some sh.(fs_ind).(inductive_mind).
Proof.
  unfold def_shape_lk, obind. intro h.
  repeat (match type of h with context [match ?x with _ => _ end] =>
    destruct x eqn:? end; try discriminate h).
  injection h as <-.
  match goal with
    s : strip_lambdas _ _ = Some _, p : peel_lambdas _ = _,
    e : (_ && (ci_ind _ == _)) = true |- _ =>
      apply Bool.andb_true_iff in e as [_ e];
      rewrite (strip_case _ _ _ s), (peel_case _ _ _ p);
      cbn [case_mind fs_ind]; now rewrite (eqb_eq _ _ e)
  end.
Qed.

Local Lemma all_cases lk defs obs :
  fix_obligations_lk lk defs = Some obs ->
  exists kn, forall d, In d defs -> case_mind d.(dbody) = Some kn.
Proof.
  intro H. destruct (fix_obligations_lk_block _ _ _ H)
    as (kn & md & id & _ & _ & _ & names & _).
  exists kn. intros d member.
  destruct (def_shape_lk lk d) as [sh|] eqn:shape.
  - rewrite (def_case _ _ _ shape), <- (def_shape_lk_kn _ _ _ shape).
    now apply names.
  - unfold fix_obligations_lk in H.
    rewrite (map_option_out_none _ _ _ member shape) in H. discriminate.
Qed.

Fixpoint template_case_mind (t : Ast.term) : option kername :=
  match t with
  | Ast.tLambda _ _ b | Ast.tCast b _ _ | Ast.tApp b [] => template_case_mind b
  | Ast.tCase ci _ _ _ => Some ci.(ci_ind).(inductive_mind)
  | _ => None
  end.

Local Lemma trans_case t :
  template_case_mind (trans t) = case_mind (nl (annotation_skeleton t)).
Proof.
  induction t; cbn [trans annotation_skeleton nl case_mind template_case_mind];
    try reflexivity; try assumption.
  all: try solve [destruct args; reflexivity].
  all: try solve [destruct (trans t3); try reflexivity;
    match goal with l : list Ast.term |- _ => destruct l; reflexivity end].
  all: try solve [destruct prim as [tag model]; destruct model; reflexivity].
Qed.

(** A necessary condition on Template syntax, independent of all recovered
    annotations, the selected member and the typing environment. *)
Definition common_case (defs : B.mfixpoint Ast.term) :=
  exists kn, forall d, In d defs -> template_case_mind d.(B.dbody) = Some kn.

Local Lemma skeleton_common_case Σ defs :
  skeleton_accepted Σ defs = true ->
  common_case (map template_erased_definition defs).
Proof.
  unfold skeleton_accepted. intro H.
  destruct (fix_obligations_lk _ _) eqn:E; [|discriminate].
  destruct (all_cases _ _ _ E) as [kn all].
  exists kn. intros d member.
  apply in_map_iff in member as [x [<- member]].
  cbn [template_erased_definition B.dbody].
  rewrite trans_case. apply (all (guard_skeleton_def x)). now apply in_map.
Qed.

Lemma guard_common_case Σ Γ defs :
  fix_guard Σ Γ defs -> common_case (map template_erased_definition defs).
Proof.
  intro H. apply structural_guard_spec in H. exact (skeleton_common_case _ _ H).
Qed.

Local Lemma typing_obligation_success {cf : checker_flags}
    (Σ : global_env_ext) Γ defs n A :
  Σ ⨾ Γ ⊢ tFix defs n : A -> exists obs, fix_obligations Σ.1 defs = Some obs.
Proof.
  intro h. depind h; [|eauto..].
  match goal with
    obs : All _ (guard_obligations _ ?ds) |- _ =>
      destruct (typed_obligations_real Σ Γ ds (fun ob h => fst h) obs) as [l E];
      now exists l
  end.
Qed.

Lemma typing_common_case {cf : checker_flags} (Σ : global_env_ext) Γ defs n A :
  Σ ⨾ Γ ⊢ tFix defs n : A -> common_case (map template_erased_definition defs).
Proof.
  intro h. destruct (typing_obligation_success Σ Γ defs n A h) as [obs E].
  exact (skeleton_common_case _ _ (fix_obligations_skeleton _ _ _ E)).
Qed.

Lemma obligations_common_case Σ defs obs :
  fix_obligations Σ defs = Some obs -> common_case (map template_erased_definition defs).
Proof.
  intro h. exact (skeleton_common_case _ _ (fix_obligations_skeleton _ _ _ h)).
Qed.

(** The Template fast path tests this condition too. Casts and empty
    applications are administrative nodes in [template_guard_skeleton]. *)
Local Definition skeleton_app (f a : term) :=
  tApp {| binder_name := nAnon; binder_relevance := Relevant |}
    Sort.type0 Sort.type0 (tSort Sort.type0) (tSort Sort.type0) f a.

Local Lemma app_case f a args :
  case_mind (fold_left skeleton_app args (skeleton_app f a)) = None.
Proof.
  induction args in f, a |- *; [reflexivity|].
  cbn [fold_left]. apply IHargs.
Qed.

Local Lemma skeleton_case t :
  template_case_mind t = case_mind (template_guard_skeleton t).
Proof.
  induction t; cbn [template_case_mind template_guard_skeleton case_mind];
    try reflexivity; try assumption.
  destruct args as [|a args].
  - destruct t; try reflexivity; exact IHt.
  - destruct t; try reflexivity; symmetry; apply app_case.
Qed.

Lemma template_common_case ds defs :
  template_structural_fix_guard ds defs = true -> common_case defs.
Proof.
  unfold template_structural_fix_guard.
  destruct (fix_obligations_lk _ _) eqn:E; [|discriminate].
  destruct (all_cases _ _ _ E) as [kn all].
  intros _. exists kn. intros d member.
  rewrite skeleton_case. apply (all (template_guard_definition d)). now apply in_map.
Qed.

(** A block failing [common_case] cannot be rescued by choosing a
    different annotation, context, result type, environment, or member. *)
Theorem obstruction {cf : checker_flags} (Σ : global_env_ext) Γ defs n A ds :
  ~ common_case (map template_erased_definition defs) ->
  template_structural_fix_guard ds (map template_erased_definition defs) = false /\
  ~ fix_guard Σ Γ defs /\
  fix_obligations Σ.1 defs = None /\
  (Σ ⨾ Γ ⊢ tFix defs n : A -> False).
Proof.
  intro bad. repeat split.
  - destruct (template_structural_fix_guard _ _) eqn:E; [|reflexivity].
    exact (False_rect _ (bad (template_common_case _ _ E))).
  - intro h. exact (bad (guard_common_case _ _ _ h)).
  - destruct (fix_obligations _ _) eqn:E; [|reflexivity].
    exact (False_rect _ (bad (obligations_common_case _ _ _ E))).
  - intro h. exact (bad (typing_common_case Σ Γ defs n A h)).
Qed.

(** [on_major] permits this second alternative alongside the case. Its
    callback, list declaration and descent certificates are immaterial
    to the obstruction, so no such premise is needed here. *)
Fixpoint major_fold (i : nat) (t : Ast.term) : bool :=
  match i, t with
  | S j, Ast.tLambda _ _ b => major_fold j b
  | 0, Ast.tLambda _ _ (Ast.tApp (Ast.tConst _ _) [_; _; _; _; Ast.tRel 0]) =>
      true
  | _, _ => false
  end.

Local Lemma fold_case i t :
  major_fold i t = true -> template_case_mind t = None.
Proof.
  induction i in t |- *; destruct t; try discriminate.
  - cbn [major_fold]. destruct t2; try discriminate.
    destruct t2; try discriminate. destruct args; [discriminate|intros; reflexivity].
  - apply (IHi t2).
Qed.

Definition has_major_fold (defs : B.mfixpoint Ast.term) : bool :=
  existsb (fun d => major_fold d.(B.rarg) d.(B.dbody)) defs.

Lemma major_fold_obstruction defs :
  has_major_fold defs = true -> ~ common_case defs.
Proof.
  unfold has_major_fold. rewrite existsb_exists. intros (d & hd & h) [kn all].
  specialize (all d hd). rewrite (fold_case _ _ h) in all. discriminate.
Qed.

Corollary major_fold_untypable {cf : checker_flags} (Σ : global_env_ext) Γ defs n A :
  has_major_fold (map template_erased_definition defs) = true ->
  Σ ⨾ Γ ⊢ tFix defs n : A -> False.
Proof.
  intros h t. exact (major_fold_obstruction _ h (typing_common_case Σ Γ defs n A t)).
Qed.

(** For example, an auxiliary case on Option or Except cannot be a
    separate member of a block whose main case is on another inductive
    family. Indices within one mutual family may still differ. *)
Lemma mixed_cases_obstruction defs d e kn kn' :
  In d defs -> In e defs ->
  template_case_mind d.(B.dbody) = Some kn ->
  template_case_mind e.(B.dbody) = Some kn' ->
  kn <> kn' -> ~ common_case defs.
Proof.
  intros hd he hd' he' ne [k all].
  specialize (all d hd) as dcase. specialize (all e he). congruence.
Qed.

(** Constructive alternative for acyclic wrappers. In dependency order,
    each body can use the earlier helpers, never itself or a later helper.
    For example a body may already use the list recursor's IH and case
    analysis on Option or Except, without naming the recursive block.
    [inline] yields terms in substitution order (most recent first).
    [simultaneous] restores all the de Bruijn slots of the original
    simultaneous block, even those unused by a particular helper. *)
Import TemplateConversionTranslation.

Definition inline (defs : mfixpoint) : list term :=
  fold_left (fun σ d => subst0 σ d.(dbody) :: σ) defs [].

Definition inline_template (defs : B.mfixpoint Ast.term) : list Ast.term :=
  fold_left (fun σ d => Ast.subst σ 0 d.(B.dbody) :: σ) defs [].

Definition simultaneous (defs : mfixpoint) : mfixpoint :=
  fold_left (fun prefix d => map (map_def id (lift0 1)) (prefix ++ [d])) defs [].

Local Lemma inline_snoc ds d :
  inline (ds ++ [d]) = subst0 (inline ds) d.(dbody) :: inline ds.
Proof. unfold inline. now rewrite fold_left_app. Qed.

Local Lemma simultaneous_snoc ds d :
  simultaneous (ds ++ [d]) = map (map_def id (lift0 1)) (simultaneous ds ++ [d]).
Proof. unfold simultaneous. now rewrite fold_left_app. Qed.

Lemma trans_inline ds :
  map trans (inline ds) = inline_template (map template_erased_definition ds).
Proof.
  induction ds using rev_ind; [reflexivity|].
  rewrite inline_snoc, map_app.
  unfold inline_template in *. rewrite fold_left_app.
  cbn [map fold_left template_erased_definition B.dbody].
  now rewrite trans_subst, IHds.
Qed.

Local Lemma skip_new t x σ :
  subst0 (x :: σ) (lift0 1 t) = subst0 σ t.
Proof.
  change (x :: σ) with ([x] ++ σ).
  rewrite subst_app_decomp. now rewrite simpl_subst_k.
Qed.

Lemma solution_equations ds :
  map (fun d => subst0 (inline ds) d.(dbody)) (List.rev (simultaneous ds)) = inline ds.
Proof.
  induction ds using rev_ind; [reflexivity|].
  rewrite inline_snoc, simultaneous_snoc, <- map_rev, rev_app_distr, map_map.
  cbn [map List.rev app map_def dbody].
  rewrite skip_new. f_equal.
  etransitivity; [|exact IHds]. apply map_ext. intro d. apply skip_new.
Qed.

Section Inlining.
Context {cf : checker_flags} {pc : PositivityCriterion} {pst : PositivityStable}
  {Σ : global_env_ext} {wfΣ : wf Σ} (Γ : context).

Inductive sequential : mfixpoint -> Type :=
| sequential_nil : sequential []
| sequential_snoc ds d :
    sequential ds ->
    Σ ⨾ Γ ,,, fix_context ds ⊢ d.(dbody) : lift0 #|ds| d.(dtype) ->
    sequential (ds ++ [d]).

Local Lemma context_snoc ds d :
  fix_context (ds ++ [d]) =
  fix_context ds ,, vass d.(dname) d.(dsort) (lift0 #|ds| d.(dtype)).
Proof.
  unfold fix_context. rewrite mapi_app, rev_app_distr.
  cbn [mapi mapi_rec rev app]. now rewrite Nat.add_0_r.
Qed.

Lemma inline_subslet ds :
  sequential ds -> subslet Σ Γ (inline ds) (fix_context ds).
Proof using wfΣ pst.
  induction 1 as [|ds d seq IH ty]; [constructor|].
  rewrite inline_snoc, context_snoc.
  constructor; [exact IH|]. exact (substitution (Δ := []) IH ty).
Qed.

Local Lemma simultaneous_context ds :
  fix_context (simultaneous ds) = fix_context ds.
Proof.
  induction ds using rev_ind; [reflexivity|].
  rewrite simultaneous_snoc. unfold fix_context at 1.
  rewrite mapi_map.
  change (fix_context (simultaneous l ++ [x]) = fix_context (l ++ [x])).
  rewrite !context_snoc, IHds.
  pose proof (f_equal (@List.length _) IHds) as len.
  now rewrite !fix_context_length in len; rewrite len.
Qed.

(** Any consumer checked with the original helper declarations in scope can
    be closed by substituting the resulting non-recursive implementations. *)
Theorem inline_consumer ds t T :
  sequential ds ->
  Σ ⨾ Γ ,,, fix_context (simultaneous ds) ⊢ t : lift0 #|ds| T ->
  Σ ⨾ Γ ⊢ subst0 (inline ds) t : T.
Proof using wfΣ pst.
  rewrite simultaneous_context. intros seq ty.
  pose proof (inline_subslet _ seq) as sub.
  pose proof (substitution (Δ := []) sub ty) as h.
  pose proof (subslet_length sub) as len. rewrite fix_context_length in len.
  cbn [List.length] in h. now rewrite simpl_subst_k in h.
Qed.

Theorem typed_solutions ds :
  sequential ds ->
  All (fun d => Σ ⨾ Γ ⊢ subst0 (inline ds) d.(dbody) : d.(dtype))
    (simultaneous ds).
Proof using wfΣ pst.
  induction 1 as [|ds d seq IH ty]; [constructor|].
  rewrite simultaneous_snoc, inline_snoc.
  apply All_map, All_app_inv.
  - eapply All_impl; [exact IH|]. intros e h.
    cbn [map_def dtype dbody id]. now rewrite skip_new.
  - constructor; [|constructor]. cbn [map_def dtype dbody id]. rewrite skip_new.
    apply inline_consumer; [exact seq|]. now rewrite simultaneous_context.
Qed.

Theorem inline_member ds n d :
  sequential ds ->
  nth_error (simultaneous ds) n = Some d ->
  ∑ t, (Σ ⨾ Γ ⊢ t : d.(dtype)) ×
    (trans t = Ast.subst (inline_template (map template_erased_definition ds))
      0 (trans d.(dbody))).
Proof using wfΣ pst.
  intros seq hn. exists (subst0 (inline ds) d.(dbody)). split.
  - exact (All_nth_error _ _ _ _ _ (typed_solutions ds seq) hn).
  - now rewrite trans_subst, trans_inline.
Qed.
End Inlining.

(** A fresh binder inside an outer constructor branch cannot supply the
    major of a unary recursive call. In particular this covers the head
    binder under the three lambdas of a List.rec callback, and payloads
    bound by a nested case on Option or Except. *)
Section Callback.
Variables nloc nfix nB nfixed nrest nidx : nat.
Variables (nidxs : list nat) (ihs : list ih_entry).
Local Definition cb := branch_call nB nfixed nrest nidx nidxs ihs.
Local Definition check := abstract nloc nfix #|ihs| cb.

Local Lemma callback_call k i j na sA sB A B :
  j < k -> cb k i [mk_app_annot na sA sB A B (tRel j)] = None.
Proof.
  intro lt. unfold cb, branch_call.
  destruct (nfixed + nth i nidxs 0) as [|p]; [|reflexivity].
  destruct (negb _); [reflexivity|].
  cbn. replace (k + #|ihs| <=? j) with false by (symmetry; apply Nat.leb_gt; lia).
  reflexivity.
Qed.

Local Lemma abstract_local k j :
  j < k -> check k [] (tRel j) = Some (tRel j).
Proof.
  intro lt. unfold check. cbn [abstract]. unfold abstract_var.
  replace (k + nloc <=? j) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (j <? k) with true by (symmetry; apply Nat.ltb_lt; lia). reflexivity.
Qed.

(** [local_call] witnesses one offending occurrence. The application
    rules distinguish arguments, checked with an empty stack, from the
    function position which receives further arguments. *)
Inductive local_call : bool -> nat -> term -> Prop :=
| local_call_arg extra k na sa sb A B u v :
    local_call false k v -> local_call extra k (tApp na sa sb A B u v)
| local_call_fun extra k na sa sb A B u v :
    local_call true k u -> local_call extra k (tApp na sa sb A B u v)
| local_call_lam extra k na sa sb A B u :
    local_call false (S k) u -> local_call extra k (tLambda na sa sb A B u)
| local_call_let extra k na sb b B u T :
    local_call false (S k) u -> local_call extra k (tLetIn na sb b B u T)
| local_call_case extra k ci p c brs br :
    In br brs -> local_call false (#|br.(bcontext)| + k) br.(bbody) ->
    local_call extra k (tCase ci p c brs)
| local_call_rel k i j na sa sb A B :
    k + nloc <= i < k + nloc + nfix -> j < k ->
    local_call false k (tApp na sa sb A B (tRel i) (tRel j)).

Lemma abstract_local_call extra k t :
  local_call extra k t -> forall stk, (extra = false -> stk = []) -> check k stk t = None.
Proof.
  induction 1; intros stk stack; unfold check; cbn [abstract].
  all: repeat match goal with
    | |- obind ?x _ = None =>
      destruct x eqn:?; [cbn [obind]|reflexivity]
    end.

  1,3,4: specialize (IHlocal_call [] (fun _ => eq_refl)); unfold check in IHlocal_call;
    congruence.
  - apply IHlocal_call. discriminate.
  - specialize (IHlocal_call [] (fun _ => eq_refl)). unfold check in IHlocal_call.
    match goal with
    | e : map_option_out (map ?f brs) = Some _ |- _ =>
      assert (bad : f br = None) by (cbn beta; now rewrite IHlocal_call);
      rewrite (map_option_out_none _ _ _ H bad) in e; discriminate
    end.
  - rewrite (stack eq_refl).
    replace (k + nloc <=? i) with true by (symmetry; apply Nat.leb_le; lia).
    replace (i <? k + nloc + nfix) with true by (symmetry; apply Nat.ltb_lt; lia).
    pose proof (abstract_local k j H0) as E. unfold check in E. cbn [abstract] in E.
    assert (t1 = tRel j) by congruence. subst t1. now apply callback_call.
Qed.
End Callback.

Lemma nested_callback_branch kn md id nfix shapes sh p c cd br :
  local_call (#|br.(bcontext)| + (#|sh.(fs_rest)| + #|sh.(fs_tele)|))
    nfix false 0 br.(bbody) ->
  branch_obligation kn md id nfix shapes sh p c cd br = None.
Proof.
  intro bad. unfold branch_obligation.
  destruct (case_branch_type _ _ _ _ _ _ _ _).
  destruct (_ =? _) eqn:len; [|reflexivity]. apply Nat.eqb_eq in len. rewrite len in bad.
  destruct (ih_entries _ _ _ _ _ _ _) as [ihs|]; [|reflexivity]. cbn [obind].
  pose proof (abstract_local_call _ _ #|cd.(cstr_args)| sh.(fs_nfixed) #|sh.(fs_rest)|
    sh.(fs_nidx) (map fs_nidx shapes) ihs _ _ _ bad [] (fun _ => eq_refl)) as E.
  unfold check, cb in E. now rewrite E.
Qed.

Local Lemma mapi_total {A B C : Type} {P : A -> B -> Prop}
    (f : nat -> A * B -> option C) xs ys zs y :
  Forall2 P xs ys ->
  map_option_out (mapi f (combine xs ys)) = Some zs ->
  In y ys -> exists n x z, f n (x,y) = Some z.
Proof.
  unfold mapi. generalize 0 as n. intros n ok.
  induction ok in n, zs |- *; [inversion 2|].
  cbn [combine mapi_rec map_option_out In].
  destruct (f n (x,y0)) as [z|] eqn:E; [|discriminate].
  destruct (map_option_out _) as [zs'|] eqn:F; [|discriminate].
  intros _ [->|mem]; [eauto|]. eapply IHok; eauto.
Qed.

Definition branch_local nfix sh br :=
  local_call (#|br.(bcontext)| + (#|sh.(fs_rest)| + #|sh.(fs_tele)|))
    nfix false 0 br.(bbody).

Lemma nested_callback_definition kn md nfix shapes sh br :
  In br sh.(fs_brs) -> branch_local nfix sh br ->
  def_obligations kn md nfix shapes sh = None.
Proof.
  intros mem bad. unfold def_obligations.
  destruct (nth_error _ _) as [id|]; [|reflexivity]. cbn [obind].
  destruct (wf_branchesP id sh.(fs_brs)) as [wfbr|]; [|now rewrite Bool.andb_false_r].
  destruct (_ && _ && true); [|reflexivity].
  do 2 (destruct (map_option_out _); [cbn [obind]|reflexivity]).
  destruct (_ && _); [|reflexivity].
  destruct (_ == fs_idxs sh); [|reflexivity].
  destruct (map_option_out _) as [zs|] eqn:ok; [|reflexivity].
  destruct (mapi_total _ _ _ _ _ wfbr ok mem) as (n & cd & z & E).
  rewrite (nested_callback_branch _ _ _ _ _ _ _ _ _ _ bad) in E. discriminate.
Qed.

Local Lemma map_success_in {A B} (f : A -> option B) xs ys x y :
  map_option_out (map f xs) = Some ys -> In x xs -> f x = Some y -> In y ys.
Proof.
  intro h. apply map_option_out_map_Some in h.
  induction h; [inversion 1|]. intros [<-|mem] E.
  - left. congruence.
  - right. eauto.
Qed.

Lemma nested_callback_obligations lk defs d sh br :
  In d defs -> def_shape_lk lk d = Some sh ->
  In br sh.(fs_brs) -> branch_local #|defs| sh br ->
  fix_obligations_lk lk defs = None.
Proof.
  intros mem shape bmem bad. unfold fix_obligations_lk.
  destruct (map_option_out _) as [shapes|] eqn:E; [|reflexivity].
  pose proof (map_success_in _ _ _ _ _ E mem shape) as hin.
  destruct shapes as [|s ss]; [reflexivity|]. cbn [obind].
  destruct (forallb _ _); [|reflexivity].
  destruct (uniform_block s ss); [|reflexivity].
  destruct (lk _) as [md|]; [|reflexivity].
  destruct (recargs_prefix_ok _ _ _); [|reflexivity].
  now rewrite (map_option_out_none _ _ _ hin
    (nested_callback_definition s.(fs_ind).(inductive_mind) md _ (s :: ss) _ _ bmem bad)).
Qed.

Theorem nested_callback_untypable {cf : checker_flags} (Σ : global_env_ext) Γ defs n A d sh br :
  In d defs -> def_shape_lk (lookup_ind Σ.1) d = Some sh ->
  In br sh.(fs_brs) -> branch_local #|defs| sh br ->
  Σ ⨾ Γ ⊢ tFix defs n : A -> False.
Proof.
  intros mem shape bmem bad ty.
  destruct (typing_obligation_success Σ Γ defs n A ty) as [l E].
  unfold fix_obligations in E.
  rewrite (nested_callback_obligations _ _ _ _ _ mem shape bmem bad) in E. discriminate.
Qed.

(** A first-order fold with callback [fun head tail ih => rec head].
    [f] is the eliminator applied to its initial arguments. [r] is the
    callee's slot in substitution order. We use uniform annotations for
    this example only. [local_call] allows each one to differ. *)
Example list_head_callback nloc nfix k r f xs na sa sb A B :
  r < nfix ->
  let app := tApp na sa sb A B in
  let lam := tLambda na sa sb A B in
  let step := lam (lam (lam (app (tRel (3 + k + nloc + r)) (tRel 2)))) in
  local_call nloc nfix false k (app (app f step) xs).
Proof.
  intros lt app lam step. apply local_call_fun, local_call_arg.
  do 3 apply local_call_lam. apply local_call_rel; lia.
Qed.

(** A nested match with a branch [some x => rec x] or [ok x => rec x].
    The called definition can be any member of the block. *)
Example payload_callback nloc nfix k r ci p c brs br na sa sb A B :
  r < nfix -> In br brs -> #|br.(bcontext)| = 1 ->
  br.(bbody) = tApp na sa sb A B (tRel (1 + k + nloc + r)) (tRel 0) ->
  local_call nloc nfix false k (tCase ci p c brs).
Proof.
  intros lt mem len body. eapply local_call_case; [exact mem|].
  rewrite len, body. apply local_call_rel; lia.
Qed.

(** Even for a block with a rejected major fold, acyclic sequential
    checking yields a typed term for each member's unfolded equation. *)
Corollary major_fold_alternative {cf : checker_flags}
    {pc : PositivityCriterion} {pst : PositivityStable}
    {Σ : global_env_ext} {wfΣ : wf Σ} Γ ds n d :
  has_major_fold (map template_erased_definition (simultaneous ds)) = true ->
  sequential (Σ := Σ) Γ ds ->
  nth_error (simultaneous ds) n = Some d ->
  (forall A, Σ ⨾ Γ ⊢ tFix (simultaneous ds) n : A -> False) ×
  (∑ t, (Σ ⨾ Γ ⊢ t : d.(dtype)) ×
    (trans t = Ast.subst (inline_template (map template_erased_definition ds))
      0 (trans d.(dbody)))).
Proof.
  intros fold seq hn. split.
  - intro A. now apply major_fold_untypable.
  - exact (inline_member Γ ds n d seq hn).
Qed.
End DirectContainer.
