(* Distributed under the terms of the MIT license. *)
(** Shared guard decisions on the PCUIC erasure. The PCUIC typing rule
    checks annotation-specific obligations separately. *)
From Stdlib Require Import List Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGuard PCUICTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification
  TemplateConversionFoundations.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateLeanGuard
  TemplateDirectListGuard TemplateNestedStructuralGuard TemplateStructuralGuard
  PCUICGuardCorrectProofs PCUICFixShape.
Import TemplateConversionContexts ListNotations.
Set Default Goal Selector "!".

Module GuardStage.

(** Pending declarations must mask older declarations of the same name.
    In particular, a pending arity must not disable unrelated lookups. *)
Definition entry kn d :=
  match trans_global_decl kn d with
  | Some raw => template_completed raw
  | None =>
    match d with
    | InductiveDecl m => template_pending (trans_mutual_signature m)
    | ConstantDecl c => template_completed (Ast.Env.ConstantDecl (trans_constant_body c))
    end
  end.

Fixpoint stage (decls : global_declarations) :=
  match decls with
  | [] => stage_completed []
  | (kn,d) :: rest => staged_push kn (entry kn d) (stage rest)
  end.

(** An empty inductive block has no component to inspect. Its arities
    and completed views can translate the very same PCUIC declaration. *)
Definition observable (d : option Ast.Env.global_decl) :=
  match d with
  | Some (Ast.Env.InductiveDecl m) =>
    match m.(Ast.Env.ind_bodies) with [] => None | _ => d end
  | _ => d
  end.

Definition agree ds ds' :=
  forall k, observable (staged_completed_lookup ds k) =
            observable (staged_completed_lookup ds' k).

Lemma stage_agrees decls ds :
  staged_declarations_translation decls ds -> agree ds (stage decls).
Proof.
  intros tr k. unfold staged_completed_lookup.
  rewrite !staged_lookup_exact. unfold staged_declarations_translation in tr.
  revert tr; generalize (staged_entries ds). clear ds.
  intros entries tr. induction tr as [|[kn d] [kn' raw] l r [[same head]] tail ih].
  - reflexivity.
  - cbn in same. subst kn'. cbn [stage staged_entries staged_lookup_entries fst snd] in *.
    destruct (eqb k kn); [|exact ih]. destruct head as [d raw translated|m].
    + unfold entry. now rewrite translated.
    + destruct m as [fin n r' pars bodies u v]. destruct bodies; reflexivity.
Qed.

Definition respects_stage (tgc : TemplateGuardChecker) :=
  forall univs decl retro ds ds' co Γ defs, agree ds ds' ->
    @template_guard tgc univs decl retro ds co Γ defs =
    @template_guard tgc univs decl retro ds' co Γ defs.

Definition decision (tgc : TemplateGuardChecker) (b : FixCoFix) (Σ : global_env_ext)
    (Γ : context) (mf : mfixpoint) :=
  @template_guard tgc Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    (stage Σ.1.(declarations)) (match b with Fix => false | CoFix => true end)
    (trans_local Γ) (map template_erased_definition mf).

Definition checker (tgc : TemplateGuardChecker) obs : GuardChecker :=
  {| guard := fun b Σ Γ mf => decision tgc b Σ Γ mf = true;
     guard_obligations := obs;
     guard_depth := fun _ d => PCUICGuardDepth.def_depth d |}.

Theorem coincidence {cf : checker_flags} tgc obs
    {pc : PositivityCriterion} {pst : PositivityStable}
    (stable : respects_stage tgc) :
    @TemplateGuardCoincide cf (checker tgc obs) pc pst tgc.
Proof.
  constructor; constructor; intros Σ ds Γ mf tr;
    rewrite (stable _ _ _ _ _ _ _ _ (stage_agrees _ _ tr)); reflexivity.
Qed.
End GuardStage.

From MetaRocq.Template Require Import Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
Module LeanStage.
Import GuardStage DirectList.
Section Transfer.
Context (ds ds' : template_staged_declarations) (same : agree ds ds').

Local Lemma constant k :
  (match staged_completed_lookup ds k with Some (Env.ConstantDecl c) => Some c | _ => None end) =
  (match staged_completed_lookup ds' k with Some (Env.ConstantDecl c) => Some c | _ => None end).
Proof.
  specialize (same k). destruct (staged_completed_lookup ds k) as [[c|m]|],
    (staged_completed_lookup ds' k) as [[c'|m']|]; try reflexivity;
    unfold observable in same; try destruct (Env.ind_bodies m);
    try destruct (Env.ind_bodies m'); congruence.
Qed.

Local Lemma known i : known_inductive ds i = known_inductive ds' i.
Proof.
  unfold known_inductive. specialize (same (inductive_mind i)).
  destruct (staged_completed_lookup ds _) as [[c|m]|],
    (staged_completed_lookup ds' _) as [[c'|m']|]; try reflexivity;
    unfold observable in same;
    try destruct (Env.ind_bodies m) eqn:em;
    try destruct (Env.ind_bodies m') eqn:em'; try discriminate;
    try (destruct (Env.ind_finite m); destruct (inductive_ind i); reflexivity);
    try (destruct (Env.ind_finite m'); destruct (inductive_ind i); reflexivity).
  all: try (destruct (Env.ind_finite m), (Env.ind_finite m'), (inductive_ind i); reflexivity).
  injection same as same. subst m'. rewrite em in em'. now rewrite em'.
Qed.
Local Lemma unit_view t : unit_type ds t = unit_type ds' t.
Proof.
  assert (domain : forall i, unit_domain ds i = unit_domain ds' i)
    by (intro i; unfold unit_domain; now rewrite known).
  destruct t; try reflexivity; [|apply domain].
  cbn [unit_type]. pose proof (constant c) as eq.
  destruct (staged_completed_lookup ds c) as [[a|]|],
    (staged_completed_lookup ds' c) as [[b|]|]; try reflexivity; try discriminate.
  injection eq as ->. destruct (Env.cst_opaque b), (Env.cst_quot b), (Env.cst_body b) as [t|];
    try reflexivity. destruct t; try reflexivity. apply domain.
Qed.

Local Lemma thunk p : thunk_field ds p = thunk_field ds' p.
Proof.
  unfold thunk_field. rewrite known.
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x; try reflexivity end.
  all: apply unit_view.
Qed.

Local Lemma seen t ctx : observe ds ctx t = observe ds' ctx t.
Proof.
  revert ctx. induction t using term_forall_list_rect; intro ctx; try reflexivity.
  - cbn [observe]. apply IHt1.
  - cbn [observe]. now rewrite IHt1, IHt3.
  - cbn [observe]. rewrite IHt. unfold projected_thunk. destruct t; try reflexivity. now rewrite thunk.
  - cbn [observe]. unfold known_field. now rewrite known, IHt.
Qed.

Local Lemma fold_view ctx f t : list_fold_head ds ctx f t = list_fold_head ds' ctx f t.
Proof.
  destruct f; try reflexivity. cbn [list_fold_head]. pose proof (constant c) as eq.
  destruct (staged_completed_lookup ds c) as [[a|]|],
    (staged_completed_lookup ds' c) as [[b|]|]; try reflexivity; try discriminate.
  injection eq as ->. destruct (Env.cst_opaque b), (Env.cst_quot b), (Env.cst_body b) as [body|];
    try reflexivity. destruct (list_fold_case body) as [[ind br]|]; try reflexivity.
  unfold branch_slots. now rewrite known, seen.
Qed.

Local Lemma guarded d : guarded_definition ds d = guarded_definition ds' d.
Proof.
  unfold guarded_definition. f_equal.
  generalize (B.rarg d), (B.dtype d). intros i t. revert t.
  induction i; intros t; destruct t; try reflexivity; cbn [recursive_domain].
  - destruct (template_guard_skeleton t1); try reflexivity. now rewrite known.
  - apply IHi.
Qed.

Local Lemma major i t : on_major ds i t = on_major ds' i t.
Proof.
  revert t. induction i; intros t; destruct t; try reflexivity.
  - destruct t2; try reflexivity. cbn [on_major].
    destruct t2; try reflexivity.
    match goal with a : list term |- _ => destruct a as [|a [|b [|d [|s [|x [|y l]]]]]] end; try reflexivity.
    destruct x; try reflexivity. destruct n; try reflexivity. now rewrite fold_view.
  - apply IHi.
Qed.

Local Lemma access_view t : access ds t = access ds' t.
Proof.
  induction t using term_forall_list_rect; try reflexivity.
  - destruct t; try reflexivity. destruct l as [|a [|b rest]]; try reflexivity.
    destruct a; try reflexivity. cbn [access] in *. now rewrite thunk, IHt.
  - exact IHt.
Qed.

Local Lemma calls n ar ctx i args :
  call_ok n ds ar ctx i args = call_ok n ds' ar ctx i args.
Proof.
  unfold call_ok, accessible. destruct (Nat.ltb _ _); [reflexivity|].
  destruct (nth_error ar _) as [j|]; [|reflexivity].
  destruct (nth_error args j); [now rewrite access_view, seen|reflexivity].
Qed.

Local Lemma scan_view t : forall outer ar heads ctx pending,
  scan outer ds ar heads ctx pending t = scan outer ds' ar heads ctx pending t.
Proof.
  induction t using term_forall_list_rect;
    intros outer ar heads ctx [|mark marks]; cbn [scan]; try reflexivity.
  - now rewrite IHt2.
  - now rewrite IHt2.
  - destruct (independent_application outer #|ctx| #|ar| (tApp t l)); [reflexivity|].
    assert (args : forallb (accessible ds #|ctx|) l = forallb (accessible ds' #|ctx|) l).
    { apply forallb_ext. intro a. unfold accessible. now rewrite access_view. }
    assert (obs : map (observe ds ctx) l = map (observe ds' ctx) l).
    { apply map_ext. intro a. apply seen. }
    assert (checked : forallb (actual outer #|ctx| #|ar| (scan outer ds ar heads ctx [])) l =
                      forallb (actual outer #|ctx| #|ar| (scan outer ds' ar heads ctx [])) l).
    { clear args obs. induction X; [reflexivity|]. cbn [forallb]. unfold actual at 1 3. now rewrite p, IHX. }
    destruct (ordinary_head #|ctx| #|ar| t l); [now rewrite checked|].
    destruct t; try reflexivity.
    + now rewrite calls, checked.
    + rewrite checked, IHt. f_equal.
      assert (marks : map (lambda_mark ds ctx) l = map (lambda_mark ds' ctx) l).
      { apply map_ext. intro a. unfold lambda_mark, accessible. now rewrite access_view, seen. }
      now rewrite marks.
    + destruct l as [|a [|q [|b [|s [|xs [|extra rest]]]]]]; try reflexivity.
      assert (ins : In s [a;q;b;s;xs]) by (cbn; tauto). destruct (All_In _ _ _ ins X) as [ih].
      unfold accessible. now rewrite access_view, fold_view, ih.
    + now rewrite checked, args, obs, IHt.
  - unfold accessible. rewrite access_view. f_equal.
    unfold tCaseBrsType in X0. generalize 0. induction X0 as [|br bs ih tail step]; intro i.
    + reflexivity.
    + cbn -[branch_slots observe scan]. f_equal; [|apply step].
      unfold actual, branch_slots. now rewrite known, seen, ih.
  - destruct m as [|d [|d' rest]]; try reflexivity. destruct n; [|reflexivity].
    unfold tFixType in X. inversion X as [|? ? [ty body] rest eq]; subst.
    now rewrite guarded, major, !body.
Qed.

Lemma descent n defs : DirectList.guard n ds defs = DirectList.guard n ds' defs.
Proof.
  unfold DirectList.guard. f_equal. apply forallb_ext. intro d.
  unfold check_body. now rewrite guarded, major, scan_view.
Qed.
End Transfer.

Lemma structural_kept ds ds' defs : agree ds ds' ->
  template_structural_fix_guard ds defs = true ->
  template_structural_fix_guard ds' defs = true.
Proof.
  intros same. unfold template_structural_fix_guard.
  destruct (FixShape.fix_obligations_lk (template_guard_lookup ds) _) as [obs|] eqn:ok;
    [intros _|discriminate].
  destruct (fix_obligations_lk_block _ _ _ ok) as (k & m & i & found & member & _ & _ & keep).
  rewrite (keep (template_guard_lookup ds')); [reflexivity|].
  specialize (same k). unfold template_guard_lookup in *.
  destruct (staged_completed_lookup ds k) as [[|a]|]; try discriminate.
  injection found as <-. cbn [template_guard_inductive PCUICEnvironment.ind_bodies] in member.
  unfold observable in same. destruct (Env.ind_bodies a); [inversion member|].
  destruct (staged_completed_lookup ds' k) as [[|b]|]; try discriminate.
  destruct (Env.ind_bodies b); [discriminate|]. now injection same as ->.
Qed.

Theorem list_stage : respects_stage list_template_guard.
Proof.
  intros univs decl retro ds ds' co Γ defs same.
  assert (eq : template_structural_fix_guard ds defs = template_structural_fix_guard ds' defs).
  { apply eq_true_iff_eq. split; apply structural_kept; [exact same|intro k; symmetry; apply same]. }
  cbn [template_guard list_template_guard]. unfold list_guard_route.
  rewrite eq, (descent _ _ same).
  destruct (negb co && _), (template_structural_fix_guard ds' defs),
    (DirectList.guard #|Γ| ds' defs); try reflexivity.
  now destruct (cases_only #|Γ| ds defs), (cases_only #|Γ| ds' defs).
Qed.

Theorem lean_stage : respects_stage lean_template_guard.
Proof.
  intros univs decl retro ds ds' co Γ defs same.
  exact (list_stage univs decl retro _ _ co Γ (LeanGuard.block defs) same).
Qed.
End LeanStage.


(** This result concerns decisions only. The caller must separately justify
    the obligations chosen for the annotated declarations. *)
#[global] Instance lean_guard_coincidence {cf : checker_flags} obs
    {pc : PositivityCriterion} {pst : PositivityStable} :
    @TemplateGuardCoincide cf (GuardStage.checker lean_template_guard obs) pc pst lean_template_guard :=
  GuardStage.coincidence _ obs LeanStage.lean_stage.

Theorem lean_guard_correspondence {cf : checker_flags} obs
    {pc : PositivityCriterion} {pst : PositivityStable} :
    @TemplateGuardCorrespondence cf (GuardStage.checker lean_template_guard obs) pc pst lean_template_guard.
Proof. exact template_guard_correspondence_of_coincidence. Qed.
