(* Distributed under the terms of the MIT license. *)
(** Reconstruct a cyclic PCUIC tree traversal from its annotated block.
    The parser leaves the recursive argument to the executable guard.
    Rebuilding and comparing the whole block checks the fold interface,
    closure and annotations of the surrounding term. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICUnivSubst PCUICFixObligation PCUICUnivSubstitutionConv PCUICReflect.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory SetLogic ScopedFold NestedFiniteTarget NestedGenericHeadCapturesTests
   NestedMutualSyntaxTests.
Import MetaRocq.SetModel.Legacy.NestedGenericHeadCapturesTests.NestedFiniteTargetTests MetaRocq.SetModel.Legacy.NestedGenericHeadCapturesTests.NestedPolynomialOpeningTests.

Module ListWalk.
Definition tree := tInd (mkInd nm_target 0) [] [].
Definition trees := tInd npo_ind [] [tree].
Definition arrow := tProd nm_name Sort.type0 Sort.type0.
Definition abs := tLambda nm_name Sort.type0 Sort.type0.
Definition ap := tApp nm_name Sort.type0 Sort.type0.
(** A monomorphic, nondependent list eliminator with the five arguments
    and recursive tail call inspected by [list_fold_case]. *)
Definition seq_ty X := tInd npo_ind [] [X].
Definition step_ty X Y :=
  arrow X (arrow (seq_ty (lift0 1 X)) (arrow (lift0 2 Y) (lift0 3 Y))).
Definition result_at X Y :=
  arrow Y (arrow (step_ty (lift0 1 X) (lift0 1 Y))
                 (arrow (seq_ty (lift0 2 X)) (lift0 3 Y))).
Definition family X := tProd nm_name Sort.type1 Sort.type0 (tSort Sort.type0)
  (result_at (lift0 1 X) (tRel 0)).
Definition fold_type := tProd nm_name Sort.type1 Sort.type1 (tSort Sort.type0) (family (tRel 0)).
Definition specialize f X Y :=
  tApp nm_name Sort.type1 Sort.type0 (tSort Sort.type0) (result_at (lift0 1 X) (tRel 0))
    (tApp nm_name Sort.type1 Sort.type1 (tSort Sort.type0) (family (tRel 0)) f X) Y.

Definition tail_call :=
  ap (seq_ty (tRel 6)) (tRel 6)
    (ap (step_ty (tRel 6) (tRel 5)) (arrow (seq_ty (tRel 7)) (tRel 7))
      (ap (tRel 5) (arrow (step_ty (tRel 7) (tRel 6)) (arrow (seq_ty (tRel 8)) (tRel 8)))
        (specialize (tRel 7) (tRel 6) (tRel 5)) (tRel 4))
      (tRel 3)) (tRel 0).
Definition cons_body :=
  ap (tRel 5) (tRel 6)
    (ap (seq_ty (tRel 6)) (arrow (tRel 6) (tRel 7))
      (ap (tRel 6) (arrow (seq_ty (tRel 7)) (arrow (tRel 7) (tRel 8))) (tRel 3) (tRel 1))
      (tRel 0)) tail_call.
Definition fold_case :=
  tCase (mk_case_info npo_ind 1 Relevant)
    {| pparams := [tRel 4]; pindices := []; psort := Sort.type0; puinst := [];
       pcontext := [vass nm_name Sort.type0 (seq_ty (tRel 4))]; preturn := tRel 4 |}
    (tRel 0)
    [{| bcontext := []; bbody := tRel 2 |};
     {| bcontext := [vass nm_name Sort.type0 (seq_ty (tRel 5)); vass nm_name Sort.type0 (tRel 4)];
        bbody := cons_body |}].
Definition fold_def :=
  {| dname := nm_name; dtype := fold_type; rarg := 4; dsort := Sort.type1;
     dbody := tLambda nm_name Sort.type1 Sort.type1 (tSort Sort.type0) (family (tRel 0))
       (tLambda nm_name Sort.type1 Sort.type0 (tSort Sort.type0) (result_at (tRel 1) (tRel 0))
         (abs (tRel 0) (arrow (step_ty (tRel 2) (tRel 1)) (arrow (seq_ty (tRel 3)) (tRel 3)))
           (abs (step_ty (tRel 2) (tRel 1)) (arrow (seq_ty (tRel 3)) (tRel 3))
             (abs (seq_ty (tRel 3)) (tRel 3) fold_case)))) |}.
Definition fold_decl : constant_body :=
  {| cst_type := fold_type; cst_body := Some (tFix [fold_def] 0);
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None;
     cst_height := 0; cst_abbrev := false; cst_opaque := false |}.

(** Code for the body under the three callback binders. [Read n]
    retains the proposed recursive argument until the guard validates
    it. [Accum] is the induction hypothesis of the list fold. *)
Inductive program : Set :=
| Read (n : nat)
| Accum
| Seed
| Join (x y : program).

Fixpoint canonical p :=
  match p with
  | Read _ => Read 2
  | Join x y => Join (canonical x) (canonical y)
  | other => other
  end.

Fixpoint recursive p :=
  match p with
  | Read _ => true
  | Join x y => recursive x || recursive y
  | _ => false
  end.

Definition ordinary := Join (Read 2) Accum.
Fixpoint emit (out zero : kername) (p : program) :=
  let B := tConst out [] in
  match p with
  | Read n => ap tree B (tRel 5) (tRel n)
  | Accum => tRel 0
  | Seed => tConst zero []
  | Join x y => ap B B (ap B (arrow B B) (tRel 6) (emit out zero x)) (emit out zero y)
  end.

Section Walk.
Context (out zero recursor : kername).
Let B := tConst out [].
Let T := arrow tree B.
Let callback_ty := arrow tree (arrow trees (arrow B B)).
Let specialized := specialize (tConst recursor []) tree B.
Context (p : program).
Definition make_callback :=
  abs tree (arrow trees (arrow B B))
    (abs trees (arrow B B) (abs B B
      (emit out zero p))).
Definition inner_body :=
  tCase (mk_case_info (mkInd nm_target 0) 0 Relevant)
    {| pparams := []; pindices := []; psort := Sort.type0; puinst := [];
       pcontext := [vass nm_name Sort.type0 tree]; preturn := B |}
    (tRel 0) [{| bcontext := [vass nm_name Sort.type0 (tInd (mkInd nm_target 1) [] [])];
      bbody := ap trees B
        (ap callback_ty (arrow trees B)
          (ap B (arrow callback_ty (arrow trees B)) specialized (tConst zero []))
          make_callback) (tRel 0) |}].
Definition walk_ctx := [vass nm_name Sort.type0 (arrow B (arrow B B))].
Definition member :=
  {| dname := nm_name; dtype := T; dbody := abs tree B inner_body;
     rarg := 0; dsort := Sort.type0 |}.
Definition block : mfixpoint := [member].
End Walk.

Definition walk_member out zero recursor := member out zero recursor ordinary.
Definition walk out zero recursor := block out zero recursor ordinary.

(** A read must target one of the three callback binders. The guard
    determines which of those binders is actually a smaller tree. *)
Fixpoint parse (t : term) : option program :=
  match t with
  | tRel 0 => Some Accum
  | tConst _ _ => Some Seed
  | tApp _ _ _ _ _ (tRel 5) (tRel n) =>
      if Nat.ltb n 3 then Some (Read n) else None
  | tApp _ _ _ _ _ (tApp _ _ _ _ _ (tRel 6) x) y =>
      match parse x, parse y with
      | Some a, Some b => Some (Join a b)
      | _, _ => None
      end
  | _ => None
  end.

Definition candidate (defs : mfixpoint) :=
  match defs with
  | [d] =>
    match d.(dbody) with
    | tLambda _ _ _ _ _ (tCase _ _ _ [b]) =>
      match b.(bbody) with
      | tApp _ _ _ _ _ (tApp _ _ _ _ _
           _ (tLambda _ _ _ _ _ (tLambda _ _ _ _ _ (tLambda _ _ _ _ _ body)))) _ =>
        parse body
      | _ => None
      end
    | _ => None
    end
  | _ => None
  end.

(** Rechecking the entire block compares annotations, binder positions,
    parameters, constants, universes and recursive argument as well. *)
Definition recognize out zero recursor defs :=
  match candidate defs with
  | Some p => if defs == block out zero recursor p then Some p else None
  | None => None
  end.

Lemma recognized out zero recursor defs p :
  recognize out zero recursor defs = Some p ->
  defs = block out zero recursor p.
Proof.
  unfold recognize. destruct (candidate defs) as [q|]; [|discriminate].
  destruct (defs == block _ _ _ _) eqn:same; [|discriminate].
  intros e. injection e as <-. now apply eqb_eq.
Qed.

(** Replace every recursive read with the same head hypothesis. The
    tail hypothesis is the fold accumulator. Neither the function being
    defined nor the original list is in scope in this obligation. *)
Fixpoint minor_term (out zero : kername) (p : program) :=
  let B := tConst out [] in
  match p with
  | Read _ => tRel 1
  | Accum => tRel 0
  | Seed => tConst zero []
  | Join u w => ap B B (ap B (arrow B B) (tRel 2) (minor_term out zero u))
                         (minor_term out zero w)
  end.

Definition minor out zero p :=
  let B := tConst out [] in
  let ih := vass nm_name Sort.type0 B in
  mk_fix_obligation [ih;ih] (minor_term out zero p) B Sort.type0.

Definition callback_obligations out zero recursor defs :=
  match recognize out zero recursor defs with
  | Some p => Some [minor out zero p]
  | None => None
  end.

(** Close the local typing judgments for a minor with an assumption
    telescope. This uses only the ordinary lambda and product rules and
    works with any guard. *)
Lemma close_minor {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ Δ :
  All (fun d : context_decl => d.(decl_body) = None) Δ ->
  wf_local Σ (Γ ,,, Δ) ->
  forall t A s, Σ ⨾ Γ ,,, Δ ⊢ t : A -> Σ ⨾ Γ ,,, Δ ⊢ A : tSort s ->
  on_obligation (typing Σ) Γ (mk_fix_obligation Δ t A s).
Proof.
  induction Δ as [|[na [b|] B sb] Δ ih]; intros ass hw t A s ht hA.
  - exact (ht,hA).
  - have bad := All_nth_error _ _ _ 0 _ ass eq_refl. discriminate bad.
  - destruct (All_local_env_tip hw) as [wf binder].
    refine (ih _ wf _ _ _ (type_Lambda Σ _ na B t A sb s binder hA ht)
      (type_Prod Σ _ na B A sb s binder hA)).
    now inversion ass.
Qed.

Section MinorTyping.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
  (out zero : kername) (out_decl zero_decl : constant_body)
  (out_found : declared_constant Σ out out_decl)
  (out_mono : out_decl.(cst_universes) = Monomorphic_ctx)
  (out_type : out_decl.(cst_type) = tSort Sort.type0)
  (zero_found : declared_constant Σ zero zero_decl)
  (zero_mono : zero_decl.(cst_universes) = Monomorphic_ctx)
  (zero_type : zero_decl.(cst_type) = tConst out []).
Let B := tConst out [].
Let ih := vass nm_name Sort.type0 B.
Let Γ := walk_ctx out.

Lemma result_sort Δ : wf_local Σ Δ -> Σ ⨾ Δ ⊢ B : tSort Sort.type0.
Proof.
  intro hw.
  have h := type_Const Σ Δ out [] out_decl hw out_found ltac:(rw out_mono; reflexivity).
  rw out_type (closedu_subst_instance [] (tSort Sort.type0) eq_refl) in h. exact h.
Qed.

Lemma result_binder Δ : wf_local Σ Δ ->
  lift_typing typing Σ Δ (j_vass_s nm_name B Sort.type0).
Proof.
  intro hw. split; [exact tt|]. exists Sort.type0.
  split; [exact (result_sort Δ hw)|constructor; split; reflexivity].
Qed.

Lemma extend_result Δ : wf_local Σ Δ -> wf_local Σ (ih :: Δ).
Proof. intro hw. apply localenv_cons_abs; [exact hw|exact (result_binder Δ hw)]. Qed.

Lemma arrow_sort Δ : wf_local Σ Δ -> Σ ⨾ Δ ⊢ arrow B B : tSort Sort.type0.
Proof.
  intro hw.
  have h := type_Prod Σ Δ nm_name B B Sort.type0 Sort.type0
    (result_binder Δ hw) (result_sort _ (extend_result _ hw)).
  now rw sort_of_product_idem in h.
Qed.

Lemma capture_wf : wf_local Σ Γ.
Proof.
  apply localenv_cons_abs; [constructor|]. split; [exact tt|]. exists Sort.type0.
  split; [|constructor; split; reflexivity].
  have h := type_Prod Σ [] nm_name B (arrow B B) Sort.type0 Sort.type0
    (result_binder _ localenv_nil) (arrow_sort _ (extend_result _ localenv_nil)).
  now rw sort_of_product_idem in h.
Qed.

Lemma minor_term_typed p : Σ ⨾ (ih :: ih :: Γ) ⊢ minor_term out zero p : B.
Proof.
  pose (Δ := ih :: ih :: Γ).
  have hw : wf_local Σ Δ := extend_result _ (extend_result _ capture_wf).
  induction p as [n| | |u hu w hw'].
  - exact (type_Rel Σ Δ 1 ih hw eq_refl).
  - exact (type_Rel Σ Δ 0 ih hw eq_refl).
  - have h := type_Const Σ Δ zero [] zero_decl hw zero_found ltac:(rw zero_mono; reflexivity).
    rw zero_type (closedu_subst_instance [] (tConst out []) eq_refl) in h. exact h.
  - have op := type_Rel Σ Δ 2 (vass nm_name Sort.type0 (arrow B (arrow B B))) hw eq_refl.
    have first := type_App Σ Δ _ nm_name B (arrow B B) Sort.type0 Sort.type0 _
      (result_binder _ hw) (arrow_sort _ (extend_result _ hw)) op hu.
    exact (type_App Σ Δ _ nm_name B B Sort.type0 Sort.type0 _
      (result_binder _ hw) (result_sort _ (extend_result _ hw)) first hw').
Qed.

Theorem minor_typed p : on_obligation (typing Σ) Γ (minor out zero p).
Proof.
  have one := extend_result _ capture_wf.
  have two := extend_result _ one.
  exact (close_minor Σ Γ [ih;ih] ltac:(repeat constructor) two _ _ _
    (minor_term_typed p) (result_sort _ two)).
Qed.

Theorem callback_obligations_typed recursor defs obs :
  callback_obligations out zero recursor defs = Some obs ->
  All (on_obligation (typing Σ) Γ) obs.
Proof.
  unfold callback_obligations. destruct (recognize _ _ _ _) as [p|]; [|discriminate].
  injection 1 as <-. constructor; [exact (minor_typed p)|constructor].
Qed.
End MinorTyping.
End ListWalk.

(** The two annotated calling conventions used by the semantic fold
    lemma. The local helper captures the callback and base in that order. *)
Module FoldExamples (Import Z : IZFU) (D : ScopedFold.FoldBase Z).
Module F := ScopedFold.ScopedFold Z D.
Import ListWalk.
Example global_layout γ A Q b c :
  F.fold_body npo_ind fold_def γ [A;Q;b;c] b c.
Proof.
  unfold F.fold_body. eexists _, _, _, _, _, _, (F.var 2), F.cons_body.
  repeat split; try reflexivity; [repeat constructor|repeat constructor|constructor].
Qed.

Definition local_body :=
  let step := ap tree tree (ap trees (arrow tree tree)
    (ap tree (arrow trees (arrow tree tree)) (tRel 4) (tRel 1)) (tRel 0))
    (ap trees tree (tRel 3) (tRel 0)) in
  tCase (mk_case_info npo_ind 1 Relevant)
    {| pparams := [tree]; pindices := []; psort := Sort.type0; puinst := [];
       pcontext := [vass nm_name Sort.type0 trees]; preturn := tree |}
    (tRel 0)
    [{| bcontext := []; bbody := tRel 3 |};
     {| bcontext := [vass nm_name Sort.type0 trees; vass nm_name Sort.type0 tree];
        bbody := step |}].
Definition local_def :=
  {| dname := nm_name; dtype := arrow trees tree; rarg := 0; dsort := Sort.type0;
     dbody := abs trees tree local_body |}.

Example local_layout γ :
  F.fold_body npo_ind local_def γ [] (γ 1) (γ 0).
Proof.
  unfold F.fold_body. eexists _, _, _, _, _, _, (F.var 3), F.local_step.
  repeat split; try reflexivity; [repeat constructor|repeat constructor|constructor; reflexivity].
Qed.
End FoldExamples.

From MetaRocq.SafeChecker Require Import TemplateStaged TemplateConversionFoundations.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateNestedStructuralGuard
  TemplateDirectListGuard TemplateDirectListGuardSoundness TemplateThunkSoundness
  PCUICFixShape TemplateStructuralGuard PCUICGuardCorrectProofs TemplateDirectContainerTyping.
Module CallbackGuard.
Import ListWalk DirectList.
Set Default Goal Selector "!".

Fixpoint admissible p :=
  match p with
  | Read n => negb (Nat.eqb n 3)
  | Join x y => admissible x && admissible y
  | _ => true
  end.

Fixpoint local_reads p :=
  match p with
  | Read n => Nat.ltb n 3
  | Join x y => local_reads x && local_reads y
  | _ => true
  end.

Lemma local_admissible p : local_reads p = true -> admissible p = true.
Proof.
  induction p as [n| | |x ix y iy]; try reflexivity.
  - cbn [local_reads admissible]. intro h. apply Nat.ltb_lt in h.
    apply negb_true_iff, Nat.eqb_neq. lia.
  - intro h. apply andb_true_iff in h as [l r]. exact (proj2 (andb_true_iff _ _) (conj (ix l) (iy r))).
Qed.

Lemma parse_local_reads t p : parse t = Some p -> local_reads p = true.
Proof.
  revert t p. fix ih 1. intros t p. destruct t; cbn [parse]; try discriminate.
  all: repeat lazymatch goal with
    | |- context [match ?x with _ => _ end = Some _ -> _] =>
      first [is_var x; destruct x | destruct x eqn:?]; try discriminate
    end.
  all: intros e; injection e as <-; try reflexivity.
  - cbn [local_reads]. match goal with H : Nat.ltb _ 3 = true |- _ => rw H end. reflexivity.
  - cbn [local_reads]. apply andb_true_iff. split; eapply ih; eassumption.
Qed.

Lemma candidate_local_reads defs p : candidate defs = Some p -> local_reads p = true.
Proof.
  unfold candidate.
  repeat lazymatch goal with
  | |- match ?x with _ => _ end = Some _ -> _ => destruct x; try discriminate
  end.
  apply parse_local_reads.
Qed.

Local Definition trans := PCUICToTemplate.trans.
Definition scope mark h := [Unknown; Unknown; h; mark; Subterm [0] []].
Definition checked outer ds mark h out zero p :=
  scan outer ds [0] true (scope mark h) [] (trans (emit out zero p)).

Lemma independent_canonical out zero p :
  Ast.noccur_between 5 1 (trans (emit out zero p)) = true -> p = canonical p.
Proof.
  induction p as [n| | |x ix y iy]; try reflexivity.
  - discriminate.
  - change (Ast.noccur_between 5 1 (trans (emit out zero x)) &&
      (Ast.noccur_between 5 1 (trans (emit out zero y)) && true) = true -> Join x y = canonical (Join x y)).
    intros [cx [cy _]%andb_true_iff]%andb_true_iff.
    cbn [canonical]. now rw - (ix cx) - (iy cy).
Qed.

Local Lemma emitted_actual outer ds mark h out zero p :
  actual outer 5 1 (scan outer ds [0] true (scope mark h) []) (trans (emit out zero p)) =
  checked outer ds mark h out zero p.
Proof.
  unfold actual, checked. destruct outer; destruct p; try reflexivity;
    cbn [emit ap trans PCUICToTemplate.trans Ast.mkApps scan scope length];
    match goal with |- context [if ?c then _ else _] =>
      destruct c; [reflexivity|now rw orb_false_r] end.
Qed.

Lemma checked_join outer ds mark h out zero x y :
  checked (S outer) ds mark h out zero (Join x y) =
  if independent_application (S outer) 5 1 (trans (emit out zero (Join x y))) then true
  else checked (S outer) ds mark h out zero x && (checked (S outer) ds mark h out zero y && true).
Proof.
  rw - (emitted_actual (S outer) ds mark h out zero x) - (emitted_actual (S outer) ds mark h out zero y).
  reflexivity.
Qed.

Lemma scan_canonical outer ds mark h out zero p :
  admissible p = true -> checked outer ds mark h out zero p = true -> p = canonical p.
Proof.
  induction p as [n| | |x ix y iy]; try reflexivity.
  - destruct outer; destruct n as [|[|[|[|[|n]]]]]; try (intros; discriminate); reflexivity.
  - destruct outer.
    { unfold checked. cbn [emit ap trans PCUICToTemplate.trans Ast.mkApps scan scope length].
      match goal with |- context [if ?c then _ else _] => destruct c eqn:free; [|intros; discriminate] end.
      apply andb_true_iff in free as [free _]. intros _ _. exact (independent_canonical out zero (Join x y) free). }
    rw checked_join. destruct (independent_application _ _ _ _) eqn:free.
    { apply andb_true_iff in free as [free _]. intros _ _. exact (independent_canonical _ _ _ free). }
    intros good ok. apply andb_true_iff in good as [gx gy].
    apply andb_true_iff in ok as [cx rest]. apply andb_true_iff in rest as [cy _].
    cbn [canonical]. now rw - (ix gx cx) - (iy gy cy).
Qed.

Lemma closed_canonical out zero p :
  Ast.closedn 5 (trans (emit out zero p)) = true -> p = canonical p.
Proof.
  induction p as [n| | |x ix y iy]; try reflexivity.
  - discriminate.
  - discriminate.
Qed.

Local Definition folded out zero recursor p :=
  Ast.tApp (Ast.tConst recursor [])
    [trans tree; Ast.tConst out []; Ast.tConst zero [];
     trans (make_callback out zero p); Ast.tRel 0].

(** A recursive callback must take the eliminator route. *)
Local Lemma scan_fold outer ds mark out zero recursor p :
  Ast.noccur_between 5 1 (trans (emit out zero p)) = false ->
  let ctx := [mark; Subterm [0] []] in
  let h := list_fold_head ds ctx (Ast.tConst recursor []) (Ast.tRel 0) in
  scan outer ds [0] true ctx [] (folded out zero recursor p) =
  (Ast.closedn 5 (trans (emit out zero p)) && true ||
   descends 0 h && checked outer ds mark h out zero p).
Proof.
  intros absent ctx h.
  have free : independent_application outer 2 1 (folded out zero recursor p) = false.
  { unfold independent_application. apply andb_false_iff. left.
    change (Ast.noccur_between 5 1 (trans (emit out zero p)) && (true && true) = false).
    now rw absent. }
  unfold folded in *. cbn [scan].
  match goal with |- context [ordinary_head ?k ?n ?f ?args] =>
    assert (step : ordinary_head k n f args = false) by exact absent;
    rw step free end.
  reflexivity.
Qed.

Lemma guarded_canonical outer ds out zero recursor p :
  admissible p = true ->
  guard outer ds (map template_erased_definition (block out zero recursor p)) = true ->
  p = canonical p.
Proof.
  intros good g. unfold guard in g.
  apply andb_true_iff in g as [_ g]. cbn [map forallb] in g.
  apply andb_true_iff in g as [g _]. apply andb_true_iff in g as [_ g].
  pose (arm := match trans (inner_body out zero recursor p) with
    | Ast.tCase _ _ _ [b] => b
    | _ => {| Ast.bcontext := []; Ast.bbody := Ast.tRel 0 |}
    end).
  pose (fields := branch_slots ds (mkInd nm_target 0) 0 arm (Subterm [0] [])).
  change (actual outer (length (fields ++ [Subterm [0] []])) 1
      (scan outer ds [0] true (fields ++ [Subterm [0] []]) []) arm.(Ast.bbody)
    && true = true) in g.
  assert (len : #|fields| = 1).
  { unfold fields, branch_slots.
    destruct (known_inductive ds _) as [[m d]|]; [|reflexivity].
    destruct (nth_error _ _) as [c|]; [|reflexivity].
    destruct (Nat.eqb _ _) eqn:h; [rw length_map; now apply Nat.eqb_eq|reflexivity]. }
  destruct fields as [|mark [|]]; try discriminate. apply andb_true_iff in g as [g _].
  apply orb_true_iff in g as [g|free].
  2: { apply andb_true_iff in free as [absent _].
       change (Ast.noccur_between 5 1 (trans (emit out zero p)) && (true && true) = true) in absent.
       apply andb_true_iff in absent as [absent _]. exact (independent_canonical _ _ _ absent). }
  pose (h := list_fold_head ds [mark; Subterm [0] []]
    (Ast.tConst recursor []) (Ast.tRel 0)).
  destruct (Ast.noccur_between 5 1 (trans (emit out zero p))) eqn:absent.
  { exact (independent_canonical _ _ _ absent). }
  change (scan outer ds [0] true [mark; Subterm [0] []] []
    (folded out zero recursor p) = true) in g.
  rw (scan_fold _ _ _ _ _ _ _ absent) in g.
  apply orb_true_iff in g as [a|a]; apply andb_true_iff in a as [l r].
  - exact (closed_canonical _ _ _ l).
  - exact (scan_canonical _ _ _ _ _ _ _ good r).
Qed.

Lemma recognized_local out zero recursor defs p :
  recognize out zero recursor defs = Some p -> local_reads p = true.
Proof.
  unfold recognize. destruct (candidate defs) as [q|] eqn:c; [|discriminate].
  destruct (_ == _); [|discriminate]. intros e. injection e as <-.
  exact (candidate_local_reads _ _ c).
Qed.

Theorem checked_block outer ds out zero recursor defs p :
  recognize out zero recursor defs = Some p ->
  guard outer ds (map template_erased_definition defs) = true ->
  defs = block out zero recursor (canonical p).
Proof.
  intros read g.
  have ok := recognized _ _ _ _ _ read.
  have good := local_admissible p (recognized_local _ _ _ _ _ read).
  subst defs. exact (f_equal (block out zero recursor) (guarded_canonical _ _ _ _ _ _ good g)).
Qed.

Lemma read_path out zero p h tail ih fields major :
  recursive p = true ->
  DirectListSoundness.invokes ThunkSoundness.force [0] h
    [ih; tail; h; fields; major] [] (trans (emit out zero (canonical p))).
Proof.
  induction p as [n| | |x ix y iy]; try discriminate.
  - intros _. eapply DirectListSoundness.here with (i := 0) (x := Ast.tRel 2).
    + constructor.
    + reflexivity.
    + reflexivity.
    + apply DirectListSoundness.reference. reflexivity.
  - intro e. apply orb_true_iff in e as [a|a].
    + eapply DirectListSoundness.argument with (x := trans (emit out zero (canonical x))).
      * now left.
      * exact (ix a).
    + eapply DirectListSoundness.argument with (x := trans (emit out zero (canonical y))).
      * now right; left.
      * exact (iy a).
Qed.

Example repeated_reads out zero rec :
  let p := Join (Read 2) (Join Seed (Join Accum (Read 2))) in
  recognize out zero rec (block out zero rec p) = Some p.
Proof.
  intro p. unfold recognize.
  change ((if block out zero rec p == block out zero rec p then Some p else None) = Some p).
  now rw eqb_refl.
Qed.
Lemma parse_emit out zero p :
  parse (emit out zero (canonical p)) = Some (canonical p).
Proof.
  induction p as [n| | |x ix y iy]; try reflexivity.
  cbn [canonical emit ap parse]. now rw ix iy.
Qed.

Theorem recognize_generated out zero recursor p :
  recognize out zero recursor (block out zero recursor (canonical p)) = Some (canonical p).
Proof.
  unfold recognize.
  have e : candidate (block out zero recursor (canonical p)) = Some (canonical p) :=
    parse_emit out zero p.
  now rw e eqb_refl.
Qed.

Lemma checked_generated ds out zero p :
  checked 1 ds (Subterm [] [0]) (Subterm [] [0]) out zero (canonical p) = true.
Proof.
  induction p as [n| | |x ix y iy]; try reflexivity.
  cbn [canonical]. rw checked_join. destruct (independent_application _ _ _ _); [reflexivity|].
  now rw ix iy.
Qed.

Section Declarations.
Context (ds : template_staged_declarations)
  (target : staged_completed_lookup ds nm_target =
    PCUICToTemplate.trans_global_decl nm_target (InductiveDecl (finite_target nm_target nft_list_families)))
  (source : staged_completed_lookup ds npo_name =
    PCUICToTemplate.trans_global_decl npo_name (InductiveDecl npo_block))
  (recursor : kername)
  (declared : staged_completed_lookup ds recursor =
    PCUICToTemplate.trans_global_decl recursor (ConstantDecl fold_decl)).

Local Lemma generated_scope out zero p :
  Ast.closedn 7 (trans (emit out zero (canonical p))) = true.
Proof.
  induction p as [n| | |x ix y iy]; try reflexivity.
  change (Ast.closedn 7 (trans (emit out zero (canonical x))) &&
      (Ast.closedn 7 (trans (emit out zero (canonical y))) && true) = true).
  now rw ix iy.
Qed.

Theorem guard_generated out zero p :
  guard 1 ds (map template_erased_definition (block out zero recursor (canonical p))) = true.
Proof.
  unfold guard. apply andb_true_iff. split; [reflexivity|].
  cbn [map forallb]. apply andb_true_iff. split; [|reflexivity].
  apply andb_true_iff. split.
  - lazy -[known_inductive nm_target]. unfold known_inductive.
    cbn [inductive_mind]. rw target. reflexivity.
  - pose (arm := match trans (inner_body out zero recursor (canonical p)) with
      | Ast.tCase _ _ _ [b] => b
      | _ => {| Ast.bcontext := []; Ast.bbody := Ast.tRel 0 |}
      end).
    pose (fields := branch_slots ds (mkInd nm_target 0) 0 arm (Subterm [0] [])).
    change (actual 1 (length (fields ++ [Subterm [0] []])) 1
      (scan 1 ds [0] true (fields ++ [Subterm [0] []]) []) arm.(Ast.bbody)
      && true = true).
    assert (field : fields = [Subterm [] [0]]).
    { unfold fields, branch_slots, known_inductive. cbn [inductive_mind]. rw target. reflexivity. }
    rw field. apply andb_true_iff. split; [|reflexivity]. apply orb_true_iff. left.
    pose (h := list_fold_head ds [Subterm [] [0]; Subterm [0] []]
      (Ast.tConst recursor []) (Ast.tRel 0)).
    change (scan 1 ds [0] true [Subterm [] [0]; Subterm [0] []] []
      (folded out zero recursor (canonical p)) = true).
    destruct (Ast.noccur_between 5 1 (trans (emit out zero (canonical p)))) eqn:absent.
    { have free : independent_application 1 2 1 (folded out zero recursor (canonical p)) = true.
      { change ((Ast.noccur_between 5 1 (trans (emit out zero (canonical p))) && (true && true)) &&
                (Ast.closedn 7 (trans (emit out zero (canonical p))) && (true && true)) = true).
        now rw absent generated_scope. }
      unfold folded in *. cbn [scan]. now rw free. }
    rw (scan_fold 1 _ (Subterm [] [0]) _ _ _ _ absent).
    fold h.
    apply orb_true_iff. right.
    assert (head : h = Subterm [] [0]).
    { unfold h, list_fold_head. rw declared. lazy -[known_inductive branch_slots].
      unfold branch_slots, known_inductive. cbn [inductive_mind]. rw source. reflexivity. }
    rw head. exact (checked_generated _ _ _ _).
Qed.

Example reject_wrong_reads out zero :
  let bad i := guard 1 ds (map template_erased_definition
    (block out zero recursor (Join (Read 2) (Read i)))) in
  bad 0 = false /\ bad 1 = false /\ bad 4 = false.
Proof.
  intro bad. repeat split;
    match goal with |- bad ?i = false =>
      destruct (bad i) eqn:e; [|reflexivity];
      have c := guarded_canonical 1 ds out zero recursor (Join (Read 2) (Read i))
        eq_refl e; discriminate
    end.
Qed.
End Declarations.

Example reject_list_field out zero recursor :
  recognize out zero recursor (block out zero recursor (Read 3)) = None.
Proof. reflexivity. Qed.

Example reject_changed_major out zero recursor :
  let d := member out zero recursor ordinary in
  recognize out zero recursor
    [{| dname := d.(dname); dtype := d.(dtype); dbody := d.(dbody);
        rarg := 1; dsort := d.(dsort) |}] = None.
Proof.
  intro d. destruct (recognize _ _ _ _) as [p|] eqn:e; [|reflexivity].
  apply recognized in e. discriminate.
Qed.
Import DirectContainer.

Lemma recursive_local out zero p :
  local_reads p = true -> recursive p = true ->
  local_call 2 1 false 3 (template_guard_skeleton (trans (emit out zero p))).
Proof.
  induction p as [n| | |x ix y iy]; try discriminate.
  - intros smaller _. apply local_call_rel; [lia|now apply Nat.ltb_lt].
  - intros valid r. apply andb_true_iff in valid as [vx vy].
    apply orb_true_iff in r as [rx|ry].
    + apply local_call_fun, local_call_arg, ix; assumption.
    + apply local_call_arg, iy; assumption.
Qed.

Lemma recursive_direct_fails ds out zero recursor p :
  staged_completed_lookup ds nm_target =
    PCUICToTemplate.trans_global_decl nm_target (InductiveDecl (finite_target nm_target nft_list_families)) ->
  local_reads p = true -> recursive p = true ->
  template_structural_fix_guard ds (map template_erased_definition (block out zero recursor p)) = false.
Proof.
  intros target valid reads. unfold template_structural_fix_guard.
  destruct (FixShape.fix_obligations_lk _ _) as [obs|] eqn:run; [|reflexivity].
  destruct (fix_obligations_lk_block _ _ _ run)
    as (kn & md & body & found & mem & elim & same & transfer).
  specialize (same _ (or_introl eq_refl)).
  change (Some nm_target = Some kn) in same. injection same as eq. subst kn.
  specialize (transfer (fun _ => template_guard_lookup ds nm_target) eq_refl).
  unfold template_guard_lookup in transfer. rw target in transfer.
  match type of transfer with
  | FixShape.fix_obligations_lk ?lk ?defs = _ =>
    assert (reject : FixShape.fix_obligations_lk lk defs = None)
  end.
  - eapply nested_callback_obligations with (d := template_guard_definition
        (template_erased_definition (member out zero recursor p))).
    + now left.
    + reflexivity.
    + left. reflexivity.
    + unfold branch_local. apply local_call_fun, local_call_arg.
      apply local_call_lam, local_call_lam, local_call_lam.
      exact (recursive_local out zero p valid reads).
  - rw reject in transfer. discriminate.
Qed.

Lemma no_read_canonical p : recursive p = false -> p = canonical p.
Proof.
  induction p as [n| | |x ix y iy]; try discriminate; try reflexivity.
  intro h. apply orb_false_iff in h as [l r]. cbn [canonical]. now rw - (ix l) - (iy r).
Qed.
End CallbackGuard.

From MetaRocq.PCUIC Require Import PCUICCumulativitySpec.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICNestedListGuard PCUICNestedStructuralCorrect.
From MetaRocq.SetModel Require Import ScopedFoldInversion ScopedDescent ScopedCover ScopedTransport ScopedIteration.
Module ScopedExamples (Import Z : IZFU) (D : ScopedFold.FoldBase Z).
Module I := ScopedFoldInversion.ScopedFoldInversion Z D.
Module Iter := ScopedIteration.ScopedIteration Z D.
Module T := Iter.T.
Module C := Iter.C.
Import ListWalk CallbackGuard D D.L.

Definition erased_block out zero recursor p :=
  map template_erased_definition (block out zero recursor p).

Lemma scanned_layout {depth} ds out zero recursor p :
  admissible p = true ->
  ScopedDescent.certificate depth ds (ScopedDescent.view (erased_block out zero recursor p)) ->
  p = canonical p.
Proof.
  intros ok cert. apply (guarded_canonical depth ds out zero recursor p ok).
  exact (ScopedDescent.scanned _ _ _ cert).
Qed.

Fixpoint meaning (g : genv) (v : valuation) (zero : kername) (p : program)
  (op head tail : ZFSet) :=
  match p with
  | Read _ => head
  | Accum => tail
  | Seed => g.(g_const) zero [] v
  | Join x y => app (app op (meaning g v zero x op head tail)) (meaning g v zero y op head tail)
  end.

Lemma callback_code g v out zero p :
  I.body_code g v Sort.type0 (emit out zero (canonical p)) (meaning g v zero p).
Proof.
  induction p; cbn [emit canonical meaning]; constructor; auto.
Qed.

Lemma certified_read {depth} ds out zero recursor p heads child last :
  admissible p = true ->
  ScopedDescent.certificate depth ds (ScopedDescent.view (erased_block out zero recursor p)) ->
  recursive p = true -> In child heads ->
  let xs := I.cells npo_ind [] (PCUICToTemplate.trans tree) last heads in
  let major := Ast.tApp (Ast.tConstruct (mkInd nm_target 0) 0 []) [xs] in
  DirectListSoundness.block_call ThunkSoundness.force
    (ScopedDescent.view (erased_block out zero recursor p)) child major.
Proof.
  intros valid cert read inside xs major.
  rw (scanned_layout _ _ _ _ _ valid cert).
  destruct (I.visit_member npo_ind [] (PCUICToTemplate.trans tree) last heads child inside)
    as [tail visited].
  exists (template_erased_definition (member out zero recursor (canonical p))), [].
  split; [now left|]. split; [reflexivity|].
  apply DirectListSoundness.under.
  eapply DirectListSoundness.branch_call with (fields:=[xs]) (i:=0) (u:=[]) (args:=[xs]).
  - reflexivity.
  - apply DirectListSoundness.reference. reflexivity.
  - reflexivity.
  - intros z hz. exact hz.
  - eapply DirectListSoundness.step with (v:=xs) (h:=child) (t:=tail) (ih:=last) (li:=npo_ind).
    + apply DirectListSoundness.reference. reflexivity.
    + exact visited.
    + apply DirectListSoundness.under. apply DirectListSoundness.under.
      apply DirectListSoundness.under. exact (read_path _ _ _ _ _ _ _ _ read).
Qed.

Definition uses_join p := match p with Join _ _ => true | _ => false end.

Section Head.
Context (g : genv) (v : valuation) (out zero recursor : kername)
    (op : ZFSet) (p : program).
Let Y := g.(g_const) out [] v.
Let X := interp g v junk tree.
Let L := interp g v junk trees.
Context (initial : g.(g_const) zero [] v ∈ Y)
    (join : uses_join p = true -> op ∈ InformativeProducts.setPi Y
      (fun _ => InformativeProducts.setPi Y (fun _ => Y))).

Lemma meaning_typed z y : z ∈ Y -> y ∈ Y -> meaning g v zero p op z y ∈ Y.
Proof.
  intros hz hy. induction p as [n| | |a ia b ib]; cbn [meaning]; [exact hz|exact hy|exact initial|].
  exact (app_in_pi _ _ _ _ (app_in_pi _ _ _ _ (join eq_refl) (ia (fun _ => join eq_refl))) (ib (fun _ => join eq_refl))).
Qed.

Context (step_ok : forall x xs, x ∈ X -> xs ∈ L ->
  forall z y, z ∈ Y -> y ∈ Y -> meaning g v zero p op z y ∈ Y).

Context {N J : Set} (render : J -> Ast.term) (nodes : N -> SProp) (rep : N -> J -> SProp)
  (ρ : (N -> ZFSet) -> nat -> ZFSet) (call : ZFSet -> N).
Let answers := fun _ : N => Y.
Let callback r := interp g v (ρ r) (make_callback out zero p).
Let minor := fun x (_ y : ZFSet) (r : N -> ZFSet) => meaning g v zero p op (r (call x)) y.

Lemma unused_head z z' y : recursive p = false ->
    meaning g v zero p op z y ≡ meaning g v zero p op z' y.
Proof.
  clear join step_ok. induction p as [n| | |x ix t it]; try reflexivity; [discriminate|].
  cbn [recursive meaning]. intro no. apply orb_false_iff in no as [l r].
  exact (fequal2 app (fequal (app op) (ix l)) (it r)).
Qed.

Theorem certified_branch {depth} ds heads child last x xs (major : J) :
  admissible p = true ->
  ScopedDescent.certificate depth ds (ScopedDescent.view (erased_block out zero recursor p)) ->
  In (render child) heads ->
  nodes (call x) -> rep (call x) child -> x ∈ X -> xs ∈ L ->
  (forall r, I.Trace.M.typed_table nodes answers r ->
      ρ r 3 ≡ op ∧ app (ρ r 2) x ≡ r (call x)) ->
  let fields := I.cells npo_ind [] (PCUICToTemplate.trans tree) last heads in
  render major = Ast.tApp (Ast.tConstruct (mkInd nm_target 0) 0 []) [fields] ->
  I.Trace.branch render nodes answers rep
    (ScopedDescent.view (erased_block out zero recursor p)) major callback
    (fun _ => Y) minor x xs.
Proof.
  intros valid cert inside node repr hx hxs frame fields e.
  assert (apply_code : forall r y, I.Trace.M.typed_table nodes answers r -> y ∈ Y ->
    meaning g v zero p op (r (call x)) y ≡ I.F.apply_step (callback r) x xs y).
  { intros r y good hy. destruct (frame r good) as [hop hcall].
    unfold callback, make_callback, abs.
    pose proof (callback_code g v out zero p) as code.
    rw -(scanned_layout _ _ _ _ _ valid cert) in code.
    apply sym.
    refine (trans (I.apply_callback g v Sort.type0 eq_refl _ _ code (ρ r)
      nm_name Sort.type0 tree _ nm_name Sort.type0 trees _ nm_name Sort.type0
      (tConst out []) _ x xs y hx hxs hy) _).
    exact (fequal2 (fun u z => meaning g v zero p u z y) hop hcall). }
  destruct (recursive p) eqn:read.
  - refine (I.Trace.head_branch render nodes answers rep _ major callback
      (fun _ => Y) minor x xs (call x) child (meaning g v zero p op)
      node repr ltac:(rw e; exact (certified_read _ _ _ _ _ _ _ _ valid cert read inside))
      (fun _ _ => eqS_refl _) (step_ok x xs hx hxs) apply_code).
  - intros y hy.
    refine (I.Trace.M.trace_eq render nodes answers rep _ major _ _ _ _ _
      (I.Trace.M.returns render nodes answers rep _ major _ _ (step_ok x xs hx hxs _ _ initial hy))
      (fun r => unused_head _ _ _ read) _).
    intros r good. exact (trans (unused_head _ _ _ read) (apply_code r y good hy)).
Qed.
Import I.F.Ls.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (env : guard_environment (cf:=cf) Σ g)
  (md : mutual_inductive_body)
  (checked : NestedListGuard.list_shapedb Σ.1 npo_ind = true)
  (lookup : lookup_env Σ.1 npo_ind.(inductive_mind) = Some (InductiveDecl md))
  (finite : check_recursivity_kind (lookup_env Σ.1) npo_ind.(inductive_mind) Finite)
  (size : 0 = #|abstract_instance md.(ind_universes)|)
  (sat : satisfies v (global_ext_constraints Σ))
  (hdepth : forall (Σ' : global_env_ext) d', PCUICGuardDepth.def_depth d' <= guard_depth Σ' d').
Let fixed r := [X;Y;g.(g_const) zero [] v;callback r].
Let fold := g.(g_const) recursor [] v.
Let run l := I.Trace.traverse (g.(g_const) zero [] v) minor l.

Inductive Listed (j : J) (js : list J) : SProp :=
| listed : In j js -> Listed j js.

(** The fixed prefix is well typed before any recursive answer has
    been computed. This works even when an answer is the empty set. *)
Lemma callback_member r :
  p = canonical p ->
  ρ r 3 ≡ op ->
  (forall x, x ∈ X -> app (ρ r 2) x ∈ Y) ->
  callback r ∈ InformativeProducts.setPi X (fun _ =>
    InformativeProducts.setPi L (fun _ => InformativeProducts.setPi Y (fun _ => Y))).
Proof.
  intros can hop rec.
  unfold callback, make_callback, abs.
  apply InformativeProducts.lam_in_pi. intros x hx.
  apply InformativeProducts.lam_in_pi. intros xs hxs.
  apply InformativeProducts.lam_in_pi. intros y hy.
  pose proof (callback_code g v out zero p) as code. rw -can in code.
  refine (transpS (fun z => z ∈ Y) _ (step_ok x xs hx hxs _ _ (rec x hx) hy)).
  apply sym. refine (trans (I.code_eval g v Sort.type0 eq_refl _ _ code (scons y (scons xs (scons x (ρ r))))) _).
  exact (fequal (fun u => meaning g v zero p u (app (ρ r 2) x) y) hop).
Qed.

Lemma fixed_valid r :
  declared_constant Σ recursor fold_decl ->
  X ∈ interp_sort v Sort.type0 -> Y ∈ interp_sort v Sort.type0 ->
  p = canonical p -> ρ r 3 ≡ op ->
  (forall x, x ∈ X -> app (ρ r 2) x ∈ Y) ->
  I.F.valid_call g npo_ind [] v X (ρ r) fold_def (fixed r) fold.
Proof.
  intros decl hX hY can hop rec.
  destruct (I.F.declared_fold Σ g env v (ρ r) recursor fold_decl [] (tFix [fold_def] 0) fold_def
    decl eq_refl ltac:(apply eqb_eq; vm_compute; reflexivity)
    ltac:(apply eqb_eq; vm_compute; reflexivity) eq_refl sat hdepth) as [eq [ty [hok hdom]]].
  refine (I.F.valid_prefix Σ g npo_ind md [] v X size (ρ r) fold_def (fixed r) fold
      nm_name Sort.type0 Sort.type0 (seq_ty (tRel 3)) (tRel 3)
      eq _ _ eq_refl eq_refl _ hok hdom).
  - exact (transpS (fun z => z ∈ _) (sym eq) ty).
  - unfold fixed. cbn [tup length fold_def dtype fold_type family result_at arrow].
    repeat (eapply pair_in_dsetn; [reflexivity| |]); try assumption.
    all: first [exact initial | exact (callback_member r can hop rec) | exact empty_in_oneS].
  - refine (trans (interp_ext _ _ _ _ _ (tenvn_tup (fixed r) (ρ r))) _). reflexivity.
Qed.

Theorem certified_traversal {depth} ds last (major : J) (js : list J) l d :
  admissible p = true ->
  ScopedDescent.certificate depth ds (ScopedDescent.view (erased_block out zero recursor p)) ->
  spine l ∈ L ->
  (forall x, x ∈ X -> nodes (call x)) ->
  (forall x, In x l -> exS J (fun j => rep (call x) j ∧ Listed j js)) ->
  (forall r, I.Trace.M.typed_table nodes answers r ->
      ρ r 3 ≡ op ∧ forall x, x ∈ X -> app (ρ r 2) x ≡ r (call x)) ->
  (forall r, I.F.fold_body npo_ind d (ρ r) (fixed r) (g.(g_const) zero [] v) (callback r)) ->
  (forall r, I.Trace.M.typed_table nodes answers r ->
      I.F.valid_call g npo_ind [] v X (ρ r) d (fixed r) fold) ->
  let fields := I.cells npo_ind [] (PCUICToTemplate.trans tree) last (map render js) in
  render major = Ast.tApp (Ast.tConstruct (mkInd nm_target 0) 0 []) [fields] ->
  I.Trace.M.trace render nodes answers rep (ScopedDescent.view (erased_block out zero recursor p))
    major Y (run l) (fun r => apps fold (fixed r ++ [spine l])).
Proof.
  intros valid cert inside domain represented frame syntax typed fields e.
  refine (I.Trace.fold_trace render nodes answers rep _ major Σ g env npo_ind md [] v X
    checked lookup finite size sat ρ d fixed _ callback (fun _ => fold)
    syntax typed (fun _ => Y) initial minor l inside _).
  assert (go : forall xs, incl xs l -> spine xs ∈ L ->
     I.Trace.branches render nodes answers rep (ScopedDescent.view (erased_block out zero recursor p))
       major callback (fun _ => Y) minor xs).
  { induction xs as [|x xs ih]; intros sub member; [exact ttS|].
    destruct (I.F.list_in_guard Σ g env npo_ind md [] v X _ checked lookup finite size sat member)
      as [[ys [eq ok]] tails].
    pose proof (transpS (all_in (fun a => a ∈ X)) (sym (spine_inj (x::xs) ys eq)) ok) as all.
    destruct all as [hx _]. destruct (represented x (sub x (or_introl eq_refl))) as [j [repr [mem]]].
    pose proof (tails x (spine xs) (eqS_refl _)) as rest.
    split.
    - refine (certified_branch ds _ j last x (spine xs) major valid cert _
        (domain x hx) repr hx rest _ e).
      + apply in_map. exact mem.
      + intros r hr. destruct (frame r hr) as [a b]. exact (mkAndS a (b x hx)).
    - apply ih; [intros y hy; apply sub; now right|exact rest]. }
  exact (go l (fun _ h => h) inside).
Qed.
(** The concrete traversal derives the complete application domain
    by typing the callback over the recursive table. The original source certificate
    supplies all the callback edges through [certified_traversal]. *)
Theorem declared_traversal {depth} ds last (major : J) (js : list J) l :
  declared_constant Σ recursor fold_decl ->
  admissible p = true ->
  ScopedDescent.certificate depth ds (ScopedDescent.view (erased_block out zero recursor p)) ->
  spine l ∈ L ->
  (forall x, x ∈ X -> nodes (call x)) ->
  (forall x, In x l -> exS J (fun j => rep (call x) j ∧ Listed j js)) ->
  (forall r, I.Trace.M.typed_table nodes answers r ->
      ρ r 3 ≡ op ∧ forall x, x ∈ X -> app (ρ r 2) x ≡ r (call x)) ->
  X ∈ interp_sort v Sort.type0 -> Y ∈ interp_sort v Sort.type0 ->
  let fields := I.cells npo_ind [] (PCUICToTemplate.trans tree) last (map render js) in
  render major = Ast.tApp (Ast.tConstruct (mkInd nm_target 0) 0 []) [fields] ->
  I.Trace.M.trace render nodes answers rep (ScopedDescent.view (erased_block out zero recursor p))
    major Y (run l) (fun r => apps fold (fixed r ++ [spine l])).
Proof.
  intros decl valid cert inside domain represented frame hX hY fields e.
  refine (certified_traversal ds last major js l fold_def valid cert inside
    domain represented frame _ _ e).
  - intro r. unfold I.F.fold_body.
    eexists _, _, _, _, _, _, (I.F.var 2), I.F.cons_body.
    repeat split; try reflexivity; [repeat constructor|repeat constructor|constructor].
  - intros r good. destruct (frame r good) as [hop hcall].
    refine (fixed_valid r decl hX hY (scanned_layout _ _ _ _ _ valid cert) hop _).
    intros x hx. exact (transpS (fun z => z ∈ Y) (sym (hcall x hx))
      (good (call x) (domain x hx))).
Qed.
End Head.

Section Nodes.
Context (g : genv) (v : valuation) (γ : nat -> ZFSet)
   (out zero recursor : kername) (p : program).
Let mf := block out zero recursor p.
Let ar := fun _ : nat => 1.
Let X := interp g v junk tree.
Let Y := g.(g_const) out [] v.
Let L := interp g v junk trees.
Let nodes := fnodes g v γ mf ar.
Let call x : fnode := (0, tup [x]).
Let answers := fun _ : fnode => Y.
Let table r := ctx_env 1 (List.rev (fvals g v γ mf ar r)) γ.
Let scope xs x r := ctx_env 1 [xs] (scons x (table r)).
Let fixed xs x r := [X;Y;g.(g_const) zero [] v;
  interp g v (scope xs x r) (make_callback out zero p)].

Lemma child_node x : x ∈ X -> nodes (call x).
Proof.
  intro hx. apply fnodes_intro; [exact (le_n _)|].
  exact (pair_in_dsetn g v 0 nm_name Sort.type0 Sort.type0 tree (tConst out []) γ x ∅
     eq_refl hx empty_in_oneS).
Qed.

Lemma recursive_frame xs x r :
  scope xs x r 3 ≡ γ 0 ∧ forall a, a ∈ X -> app (scope xs x r 2) a ≡ r (call a).
Proof.
  split; [reflexivity|]. intros a ha.
  change (app (nth 0 (fvals g v γ mf ar r) ∅) a ≡ r (call a)).
  rw nth_fvals; [exact (le_n _)|].
  exact (app_lam X (fun x => r (call x)) a ha).
Qed.

Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (env : guard_environment (cf:=cf) Σ g)
  (sat : satisfies v (global_ext_constraints Σ))
  (hdepth : forall (Σ' : global_env_ext) d', PCUICGuardDepth.def_depth d' <= guard_depth Σ' d').
Import I.F.Ls.

(** The constructor supplies precisely the list stored at index zero
    in the callback scope. *)
Lemma node_equation block0 id c field xs x r :
  declared_inductive Σ (mkInd nm_target 0) block0 id ->
  Sort.is_propositional id.(ind_sort) = false ->
  nth_error id.(ind_ctors) 0 = Some c ->
  c.(cstr_args) = [field] -> field.(decl_body) = None ->
  x ≡ ctor_val id 0 [xs] ->
  interp g v (scons x (table r)) (inner_body out zero recursor p) ≡
    apps (g.(g_const) recursor [] v) (fixed xs x r ++ [xs]).
Proof.
  intros decl sort ctor fields arg eq.
  assert (values : g.(g_branch) (mkInd nm_target 0) 0 [] v [] [] x ≡ [xs]).
  { refine (trans (ge_branch Σ g env _ 0 block0 id [] v [] [] x decl c ctor) _).
    unfold branch_sem. rw ctor (branch_fields_rel _ _ _ _ sort) fields.
    have count : context_assumptions [field] = 1 by cbn; rw arg.
    rw count.
    refine (trans (fequal (fun bs => map (tenv g _ (ctel c) _ bs) (seq 0 1))
      (trans (fequal (branch_bs id 1) eq) (dec_ctor_val id 0 [xs] sort))) _).
    unfold ctel. rw fields. cbn. now rw arg. }
  unfold inner_body. cbn [interp mapi mapi_rec].
  cbn [Sort.is_propositional Sort.type0 scons psort].
  match goal with |- case_sel _ ?vs ≡ _ =>
    refine (trans (fequal (fun z => case_sel z vs) eq) _) end.
  unfold ctor_val. rw sort.
  match goal with |- case_sel _ ?vs ≡ _ =>
    refine (trans (case_sel_ctor 0 _ vs (le_n _)) _) end.
  cbn [nth]. cbn [ci_ind puinst pparams pindices scons map] in *. destruct (sym values). reflexivity.
Qed.

Lemma change_answers {J : Set} (render : J -> Ast.term) (rep : fnode -> J -> SProp)
    defs j T f a :
    I.Trace.M.trace render nodes answers rep defs j T f a ->
    I.Trace.M.trace render nodes (fconcl g v γ mf ar) rep defs j T f a.
Proof.
  assert (same : forall t, nodes t -> fconcl g v γ mf ar t = answers t).
  { intros [k e] node. destruct (fnodes_inv _ _ _ _ _ _ node) as [bound _].
    destruct k; [reflexivity|cbn in bound; lia]. }
  intros trace P ret ask bind conv. refine (trace P ret _ bind _).
  - intros t w dt h e. rw -(same _ dt). exact (ask t w dt h e).
  - intros A u b u' b' h eu eb. apply (conv _ _ _ _ _ h eu).
    intros r ok. apply eb. intros t dt. rw -(same _ dt). exact (ok t dt).
Qed.

Let partial l := I.Trace.traverse (g.(g_const) zero [] v)
  (fun a _ y r => meaning g v zero p (γ 0) (r (call a)) y) l.
Let step (t : fnode) r := read_value (fun result =>
  exS (list ZFSet) (fun l => dnth 0 (psnd (pfst t.2)) ≡ spine l ∧ partial l r ≡ result)).

(** Finite syntax witnesses for semantic values. They are constructed
    under induction, with no global choice of a representation. *)
Inductive rose : Set := node (children : list rose).
Let last := Ast.tApp (Ast.tConstruct npo_ind 0 []) [PCUICToTemplate.trans tree].
Fixpoint render (j : rose) : Ast.term :=
  match j with node js =>
    Ast.tApp (Ast.tConstruct (mkInd nm_target 0) 0 [])
      [I.cells npo_ind [] (PCUICToTemplate.trans tree) last (map render js)]
  end.

Inductive shows_tree : ZFSet -> rose -> SProp :=
| shows_node x l js :
    x ≡ ⟨ tag 0 ; enc [spine l] ⟩ ->
    spine l ∈ L -> shows_list l js -> shows_tree x (node js)
with shows_list : list ZFSet -> list rose -> SProp :=
| shows_nil : shows_list [] []
| shows_cons x j l js :
    shows_tree x j -> shows_list l js -> shows_list (x::l) (j::js).

Let represented (t : fnode) j := shows_tree (pfst t.2) j.

Lemma child_witness l js : shows_list l js ->
  forall x, In x l -> exS rose (fun j => represented (call x) j ∧ Listed j js).
Proof.
  intro h. induction h as [|a j l js head tail ih]; intros x inside.
  - contradiction.
  - destruct inside as [<-|inside].
    + exists j. split; [|constructor; now left].
      exact (transpS (fun z => shows_tree z j) (sym (pfst_pair _ _)) head).
    + destruct (ih x inside) as [k [hx [mem]]].
      exists k. split; [exact hx|constructor; now right].
Qed.

Lemma layer x j : shows_tree x j ->
   exS (list ZFSet) (fun l => exS (list rose) (fun js =>
      x ≡ ⟨ tag 0 ; enc [spine l] ⟩ ∧ spine l ∈ L ∧ shows_list l js ∧ j ≡ node js)).
Proof. intros h. destruct h as [x l js eq mem sub]. exists l, js. now repeat split. Qed.

Lemma node_inside t : nodes t -> pfst t.2 ∈ X.
Proof.
  intros node_ok. destruct (fnodes_inv _ _ _ _ _ _ node_ok) as [bound [mem]].
  destruct t as [[|k] e]; [|cbn in bound; lia].
  destruct (fstS (in_dsetn_prod g v 0 nm_name Sort.type0 Sort.type0 tree
    (tConst out []) γ e eq_refl) mem) as [x [h [rest [_ pair]]]].
  exact (transpS (fun z => z ∈ X) (sym (trans (fequal pfst pair) (pfst_pair _ _))) h).
Qed.

Let actual := fstep g v γ mf ar (fun _ => inner_body out zero recursor p).
Let conclusions := fconcl g v γ mf ar.

(** Typed traces suffice to type the entire body, independently of
    whether the two list declarations are convertible in PCUIC. *)
Lemma traced_body defs
    (cover : forall t, nodes t -> exS rose (represented t))
    (trace : forall t j, nodes t -> represented t j ->
      I.Trace.M.trace render nodes conclusions represented defs j (conclusions t) (step t) (actual t)) :
  forall l, #|l| = #|mf| ->
    (forall k, k < #|mf| -> nth k l ∅ ∈ interp g v γ (fdty mf k)) ->
    forall k, k < #|mf| ->
    interp g v (ctx_env #|mf| (List.rev l) γ) (fdbody mf k) ∈ interp g v γ (fdty mf k).
Proof.
  intros [|f [|]] len typed [|k] hk; try discriminate; try solve [cbn in hk; lia].
  have hf := typed 0 (le_n _).
  pose (r := fun t : fnode => app f (pfst t.2)).
  assert (good : I.Trace.M.typed_table nodes conclusions r).
  { intros [i e] dt. destruct (fnodes_inv _ _ _ _ _ _ dt) as [bound _].
    destruct i; [|cbn in bound; lia].
    exact (InformativeProducts.app_in_pi X (fun _ => Y) f _ hf (node_inside _ dt)). }
  assert (eta : fvals g v γ mf ar r ≡ [f]).
  { refine (fequal (fun h => [h]) (trans _ (InformativeProducts.lam_app_eta X (fun _ => Y) f hf))).
    refine (lam_ext X X (fun x => app f (pfst ⟨ x ; ∅ ⟩)) (app f) (eqS_refl _) _).
    intros x _. exact (fequal (app f) (pfst_pair _ _)). }
  apply InformativeProducts.lam_in_pi. intros x hx.
  destruct (cover _ (child_node x hx)) as [j hj].
  destruct (I.Trace.M.trace_total _ _ _ _ _ _ _ _ _ (trace _ j (child_node x hx) hj) r good)
    as [inside eq].
  refine (transpS (fun z => z ∈ Y) (trans eq _) inside).
  refine (trans (fequal (fun l => finner g v γ mf ar (fun _ => inner_body out zero recursor p) l (call x)) eta) _).
  exact (fequal (fun a => interp g v (scons a (ctx_env 1 [f] γ)) (inner_body out zero recursor p))
    (pfst_pair x ∅)).
Qed.

Let target_block := finite_target nm_target nft_list_families.
Let w := subst_instance_valuation [] v.

Section Representation.
Context (target_lookup : lookup_env Σ.1 nm_target = Some (InductiveDecl target_block))
  (source_lookup : lookup_env Σ.1 npo_name = Some (InductiveDecl npo_block))
  (hx : X ∈ interp_sort v Sort.type0).

(** The mutual list and the parameterized list have different names.
    Build the latter by constructor introduction at the same values. *)
Lemma list_intro k bs :
  ctor_fits g w npo_block npo_body [X] [] k bs ->
  ⟨ tag k ; enc bs ⟩ ∈ L.
Proof.
  intro fit.
  assert (decl : declared_inductive Σ npo_ind npo_block npo_body).
  { split; [exact (lookup_global_Some_if_In _ _ _ source_lookup)|reflexivity]. }
  assert (info : ind_informative npo_body).
  { left. intro e. apply (f_equal (@length _)) in e. change (2 = 0) in e. discriminate. }
  assert (params : pars_fit g npo_block w [X]).
  { split; [exact ttS|]. exact (mkAndS hx ttS). }
  have eq := ge_ind Σ g env npo_ind npo_block npo_body [] v [X] decl
    info ltac:(reflexivity) sat params.
  exact (transpS (fun z => ⟨ tag k ; enc bs ⟩ ∈ z) (sym eq)
    (ind_sem_intro g npo_block npo_body k [] v [X] [] bs eq_refl fit)).
Qed.

Lemma list_cons a l : a ∈ X -> spine l ∈ L -> spine (a::l) ∈ L.
Proof.
  intros ha hl. apply (list_intro 1 [a;spine l]).
  refine (mkAndS (eqS_refl _) (mkAndS (mkAndS ha (mkAndS _ ttS)) (eqS_refl _))).
  exact (transpS (fun z => spine l ∈ z)
    (sym (g_ind_abstract g (ge_ok _ _ env) npo_block [] v npo_ind [X] eq_refl)) hl).
Qed.

Let represented_family (i : nat) (_ : list ZFSet) x :=
  match i with
  | 0 => exS rose (shows_tree x)
  | S _ => exS (list ZFSet) (fun l => exS (list rose) (fun js =>
      x ≡ spine l ∧ spine l ∈ L ∧ shows_list l js))
  end.

Let field i := vass nm_name Sort.type0 (tInd (mkInd nm_target i) [] []).
Lemma field_member i x : x ∈ g.(g_ind) (mkInd nm_target i) [] w [] ->
  x ∈ g.(g_ind) (mkInd nm_target i) [] v [].
Proof.
  exact (transpS (fun z => x ∈ z)
    (g_ind_abstract g (ge_ok _ _ env) target_block [] v (mkInd nm_target i) [] eq_refl)).
Qed.

Lemma tree_representation x : x ∈ X -> exS rose (shows_tree x).
Proof.
  intro member.
  assert (complete : check_recursivity_kind (lookup_env Σ.1) nm_target Finite).
  { unfold check_recursivity_kind. rw target_lookup. reflexivity. }
  refine (ge_rec Σ g env nm_target target_block [] v represented_family
    (lookup_global_Some_if_In _ _ _ target_lookup) complete sat eq_refl _ 0 [] x member).
  intros i b k c pv iv bs hb hc _ _ fit ih.
  unfold ctor_fits in fit. rw hc in fit. destruct fit as [len [fields _]].
  destruct i as [|[|i]]; [| |destruct i; discriminate].
  - injection hb as <-. destruct k as [|[|k]]; try discriminate. injection hc as <-.
    change (#|bs| ≡ 1) in len.
    eapply eqS_nat_elim; [exact len|]. destruct bs as [|xs [|]]; try discriminate. intros _.
    destruct fields as [hxs _].
    destruct (ih 0 (field 1) [] (mkInd nm_target 1) [] [] sProp
      eq_refl eq_refl eq_refl eq_refl ∅ empty_in_oneS (field_member 1 xs hxs))
      as [l [js [eq [inside sub]]]].
    exists (node js). refine (shows_node _ l js _ inside sub).
    exact (fequal (fun z => ⟨ tag 0 ; enc [z] ⟩) eq).
  - injection hb as <-. destruct k as [|[|[|k]]]; try discriminate; injection hc as <-.
    + change (#|bs| ≡ 0) in len.
      eapply eqS_nat_elim; [exact len|]. destruct bs; try discriminate. intros _.
      exists [], []. split; [reflexivity|]. split; [|constructor].
      apply (list_intro 0 []). exact (mkAndS (eqS_refl _) (mkAndS ttS (eqS_refl _))).
    + change (#|bs| ≡ 2) in len.
      eapply eqS_nat_elim; [exact len|]. destruct bs as [|a [|xs [|]]]; try discriminate. intros _.
      destruct fields as [ha [hxs _]].
      have head := field_member 0 a ha.
      destruct (ih 1 (field 0) [] (mkInd nm_target 0) [] [] sProp
        eq_refl eq_refl eq_refl eq_refl ∅ empty_in_oneS head) as [j hj].
      destruct (ih 0 (field 1) [] (mkInd nm_target 1) [] [] sProp
        eq_refl eq_refl eq_refl eq_refl ∅ empty_in_oneS (field_member 1 xs hxs))
        as [l [js [eq [inside sub]]]].
      exists (a::l), (j::js). split; [exact (fequal (cons_value a) eq)|].
      exact (mkAndS (list_cons a l head inside) (shows_cons a j l js hj sub)).
Qed.
End Representation.

Let tree_body := nth 0 target_block.(ind_bodies) npo_body.
Let node_ctor := nth 0 tree_body.(ind_ctors)
  {| cstr_name := "node"; cstr_args := []; cstr_indices := []; cstr_type := tree; cstr_arity := 0 |}.

(** A nonempty output forces the actual fold application into its
    callback domain. Evaluate the body at a constant recursive table
    to select an arbitrary head answer. *)
Lemma inferred_step
    (target : lookup_env Σ.1 nm_target = Some (InductiveDecl target_block))
    (source : lookup_env Σ.1 npo_name = Some (InductiveDecl npo_block))
    (fold : declared_constant Σ recursor fold_decl)
    (can : p = canonical p)
    (seed : g.(g_const) zero [] v ∈ Y)
    (hx : X ∈ interp_sort v Sort.type0) (hy : Y ∈ interp_sort v Sort.type0)
    (visible : forall a, a ∈ Y -> exS ZFSet (fun z => z ∈ a))
    (body : T.maps (T.equations g v γ mf)) :
  forall x xs, x ∈ X -> xs ∈ L ->
  forall z y, z ∈ Y -> y ∈ Y -> meaning g v zero p (γ 0) z y ∈ Y.
Proof.
  intros x xs inside list_ok z y hz hy'.
  pose (r := fun _ : fnode => z).
  pose (f := lam X (fun _ => z)).
  assert (hf : f ∈ InformativeProducts.setPi X (fun _ => Y)).
  { apply InformativeProducts.lam_in_pi. exact (fun _ _ => hz). }
  assert (typed : forall k, k < 1 -> nth k [f] ∅ ∈ nth k (fix_tys g v γ mf) ∅).
  { intros [|k] hk; [exact hf|lia]. }
  have whole := body [f] eq_refl typed 0 (le_n _).
  assert (inner : interp g v (scons x (table r)) (inner_body out zero recursor p) ∈ Y).
  { refine (transpS (fun a => a ∈ Y) _ (InformativeProducts.app_in_pi X (fun _ => Y)
      (interp g v (ctx_env 1 [f] γ) (fdbody mf 0)) x whole inside)).
    apply app_lam. exact inside. }
  destruct (tree_representation target source hx x inside) as [j repr].
  destruct (layer x j repr) as [l [js [value _]]].
  assert (decl : declared_inductive Σ (mkInd nm_target 0) target_block tree_body).
  { split; [exact (lookup_global_Some_if_In _ _ _ target)|reflexivity]. }
  have eq := node_equation target_block tree_body node_ctor
    (vass nm_name Sort.type0 (tInd (mkInd nm_target 1) [] []))
    (spine l) x r decl eq_refl eq_refl eq_refl eq_refl value.
  destruct (visible _ (transpS (fun a => a ∈ Y) eq inner)) as [u hu].
  pose (E := scope (spine l) x r).
  pose (cb := interp g v E (make_callback out zero p)).
  pose (F := apps (g.(g_const) recursor [] v) [X;Y;g.(g_const) zero [] v]).
  change (u ∈ app (app F cb) (spine l)) in hu.
  destruct (app_elem _ _ _ hu) as [w0 seen].
  pose (C0 := InformativeProducts.setPi X (fun _ =>
    InformativeProducts.setPi L (fun _ => InformativeProducts.setPi Y (fun _ => Y)))).
  pose (R0 := fun _ : ZFSet => InformativeProducts.setPi L (fun _ => Y)).
  assert (ty : F ∈ InformativeProducts.setPi C0 R0).
  { have rec := ci_const Σ g (ge_constants _ _ env) recursor fold_decl [] v junk
        fold ltac:(reflexivity) sat.
    change (g.(g_const) recursor [] v ∈ interp g v junk (subst_instance [] fold_type)) in rec.
    rw (closedu_subst_instance [] fold_type eq_refl) in rec.
    have a := InformativeProducts.app_in_pi _ _ _ _ rec hx.
    have b := InformativeProducts.app_in_pi _ _ _ _ a hy.
    exact (InformativeProducts.app_in_pi _ _ _ _ b seed). }
  assert (hcb : cb ∈ C0).
  { refine (app_lam_dom C0 (app F) cb w0 _).
    exact (transpS (fun k => w0 ∈ app k cb) (sym (InformativeProducts.lam_app_eta _ _ _ ty)) seen). }
  have h := InformativeProducts.app_in_pi _ _ _ _ (InformativeProducts.app_in_pi _ _ _ _
    (InformativeProducts.app_in_pi _ _ _ _ hcb inside) list_ok) hy'.
  pose proof (callback_code g v out zero p) as code. rw -can in code.
  refine (transpS (fun a => a ∈ Y) _ h).
  refine (trans (I.apply_callback g v Sort.type0 eq_refl _ _ code E
    nm_name Sort.type0 tree _ nm_name Sort.type0 trees _ nm_name Sort.type0
    (tConst out []) _ x xs y inside list_ok hy') _).
  exact (fequal (fun a => meaning g v zero p (γ 0) a y) (app_lam X (fun _ => z) x inside)).
Qed.

(** Each represented input has its own bound. Above it the result
    is independent of the initial typed answers, including for programs
    with repeated reads and for programs with no recursive calls. *)
Definition tree_stable :=
  forall n m t j, nodes t -> represented t j ->
    ThunkSoundness.mass (render j) < n -> ThunkSoundness.mass (render j) < m ->
    forall r s, Iter.total_table nodes conclusions r -> Iter.total_table nodes conclusions s ->
      Iter.run actual n r t ≡ Iter.run actual m s t.

Theorem tree_solution_stable depth ds :
  NoDup (map fst Σ.1.(declarations)) ->
  lookup_env Σ.1 nm_target = Some (InductiveDecl target_block) ->
  lookup_env Σ.1 npo_name = Some (InductiveDecl npo_block) ->
  declared_constant Σ recursor fold_decl ->
  admissible p = true ->
  ScopedDescent.certificate depth ds (ScopedDescent.view (erased_block out zero recursor p)) ->
  g.(g_const) zero [] v ∈ Y ->
  (forall x xs, x ∈ X -> xs ∈ L -> forall z y, z ∈ Y -> y ∈ Y -> meaning g v zero p (γ 0) z y ∈ Y) ->
  X ∈ interp_sort v Sort.type0 -> Y ∈ interp_sort v Sort.type0 ->
  tree_stable ∧ exS (list ZFSet) (uniqueS (fix_sol 1 (fix_tys g v γ mf) (fix_bods g v γ mf))).
Proof.
  intros fresh target_lookup source_lookup fold valid cert seed step_ok hx hy.
  have layers := tree_representation target_lookup source_lookup hx.
  assert (cover : forall t, nodes t -> exS rose (represented t)).
  { intros t ht. exact (layers _ (node_inside _ ht)). }
  assert (decl : declared_inductive Σ (mkInd nm_target 0) target_block tree_body).
  { split; [exact (lookup_global_Some_if_In _ _ _ target_lookup)|reflexivity]. }
  assert (shape : NestedListGuard.list_shapedb Σ.1 npo_ind = true).
  { unfold NestedListGuard.list_shapedb. cbn [npo_ind inductive_mind].
    rw source_lookup. unfold NestedListGuard.plain_blockb.
    cbn [npo_ind inductive_mind]. rw source_lookup (NestedLookup.unique_lookup _ _ _ fresh source_lookup). reflexivity. }
  assert (complete : check_recursivity_kind (lookup_env Σ.1) npo_name Finite).
  { unfold check_recursivity_kind. rw source_lookup. reflexivity. }
  pose (defs := ScopedDescent.view (erased_block out zero recursor p)).
  assert (trace : forall t j, nodes t -> represented t j ->
      I.Trace.M.trace render nodes conclusions represented defs j (conclusions t) (step t) (actual t)).
  { intros [k e] j dt repr. destruct (fnodes_inv _ _ _ _ _ _ dt) as [bound _].
    destruct k; [|cbn in bound; lia].
    destruct (layer (pfst e) j repr) as [l [js [value [list_ok [sub code]]]]].
    destruct (sym code).
    refine (I.Trace.M.trace_eq render nodes (fconcl g v γ mf ar) represented _ _ Y _ _ _ _
      (change_answers render represented _ _ _ _ _
        (@declared_traversal g v out zero recursor (γ 0) p seed step_ok
          fnode rose render nodes represented (scope (spine l) (pfst e)) call
          cf _ Σ env npo_block shape source_lookup complete eq_refl sat hdepth depth ds last (node js) js l
          fold valid cert list_ok child_node (child_witness _ _ sub)
          (fun r _ => recursive_frame _ _ r) hx hy eq_refl)) _ _).
    + intro r. apply sym. apply read_value_eq.
      assert (field_eq : dnth 0 (psnd (pfst e)) ≡ spine l).
      {
        refine (trans (fequal (fun z => dnth 0 (psnd z)) value) _).
        refine (trans (fequal (dnth 0) (psnd_pair _ _)) _).
        apply pfst_pair. }
      split.
      * exists l. split; [exact field_eq|reflexivity].
      * intros y [l' [eq output]].
        exact (trans (fequal (fun s => partial s r) (spine_inj l l' (trans (sym field_eq) eq))) output).
    + intros r _. apply sym. exact (node_equation target_block tree_body node_ctor
        (vass nm_name Sort.type0 (tInd (mkInd nm_target 1) [] []))
        (spine l) (pfst e) r decl eq_refl eq_refl eq_refl eq_refl value). }
  split.
  { exact (Iter.trace_stable nodes conclusions render represented depth ds defs cert
      step actual cover trace). }
  assert (body : T.maps (T.equations g v γ mf)).
  { intros l len mem k hk. cbn [T.equations T.bodies T.types].
    rw (nth_bods g v γ mf k _ hk) (nth_tys g v γ mf k hk).
    refine (traced_body defs cover trace l len _ k hk).
    intros i hi. rw -(nth_tys g v γ mf i hi). exact (mem _ hi). }
  refine (Iter.from_trace g v γ mf ar _ _ body render represented depth ds defs cert
    _ (T.identical _) step cover _).
  - intros [|k] hk; [reflexivity|cbn in hk; lia].
  - intros [|k] hk; [|cbn in hk; lia].
    exact (mkAndS ttS (fun _ _ => mkAndS hy ttS)).
  - intros t j ht hj.
    refine (I.Trace.M.trace_eq _ _ _ _ _ _ _ _ _ _ _ (trace _ _ ht hj)
      (fun r => eqS_refl _) _).
    intros r _. destruct (fnodes_inv _ _ _ _ _ _ ht) as [hk _].
    destruct t as [[|k] e]; [|cbn in hk; lia].
    exact (sym (app_lam X (fun x => interp g v (scons x (table r))
      (inner_body out zero recursor p)) _ (node_inside _ ht))).
Qed.

Theorem tree_solution depth ds :
  NoDup (map fst Σ.1.(declarations)) ->
  lookup_env Σ.1 nm_target = Some (InductiveDecl target_block) ->
  lookup_env Σ.1 npo_name = Some (InductiveDecl npo_block) ->
  declared_constant Σ recursor fold_decl ->
  admissible p = true ->
  ScopedDescent.certificate depth ds (ScopedDescent.view (erased_block out zero recursor p)) ->
  g.(g_const) zero [] v ∈ Y ->
  (forall x xs, x ∈ X -> xs ∈ L -> forall z y, z ∈ Y -> y ∈ Y -> meaning g v zero p (γ 0) z y ∈ Y) ->
  X ∈ interp_sort v Sort.type0 -> Y ∈ interp_sort v Sort.type0 ->
  exS (list ZFSet) (uniqueS (fix_sol 1 (fix_tys g v γ mf) (fix_bods g v γ mf))).
Proof.
  intros fresh target source fold valid cert seed step_ok hx hy.
  exact (sndS (tree_solution_stable depth ds fresh target source fold valid cert seed step_ok hx hy)).
Qed.

(** Use the source evidence carried by the executable policy. The
    parser identifies the family and leaves the read indices unchecked.
    [tree_solution] recovers their meaning from the scan. *)
Theorem recognized_solution prefix ds defs :
  recognize out zero recursor defs = Some p ->
  ScopedDescent.evidence PCUICGuard.Fix prefix ds defs ->
  NoDup (map fst Σ.1.(declarations)) ->
  lookup_env Σ.1 nm_target = Some (InductiveDecl target_block) ->
  lookup_env Σ.1 npo_name = Some (InductiveDecl npo_block) ->
  declared_constant Σ recursor fold_decl ->
  g.(g_const) zero [] v ∈ Y ->
  (uses_join p = true -> γ 0 ∈ InformativeProducts.setPi Y (fun _ => InformativeProducts.setPi Y (fun _ => Y))) ->
  X ∈ interp_sort v Sort.type0 -> Y ∈ interp_sort v Sort.type0 ->
  exS (list ZFSet) (uniqueS (fix_sol #|defs| (fix_tys g v γ defs) (fix_bods g v γ defs))).
Proof.
  intros parsed [depth [_ [_ cert]]] fresh target source decl.
  have ok := local_admissible p (recognized_local _ _ _ _ _ parsed).
  have eq := recognized _ _ _ _ _ parsed. subst defs.
  intros seed join hx hy. refine (tree_solution depth ds fresh target source decl ok cert seed _ hx hy).
  intros x xs _ _. exact (meaning_typed g v out zero (γ 0) p seed join).
Qed.

End Nodes.

Lemma closed_universes out zero recursor p u :
  let mf := block out zero recursor p in
  PCUICGuardCorrectSpec.subst_instance_mfix mf u = mf.
Proof.
  intro mf. assert (code : closedu 0 (emit out zero p) = true).
  { induction p as [n| | |x ix y iy]; try reflexivity.
    cbn. now rw ix iy. }
  assert (cl : closedu 0 (tFix mf 0) = true) by (cbn; now rw code).
  have e := closedu_subst_instance u _ cl.
  change (tFix (PCUICGuardCorrectSpec.subst_instance_mfix mf u) 0 = tFix mf 0) in e.
  now injection e.
Qed.

(** Use the declarations to type the carrier, result and seed. The only
    open term in the callback is the binary operation. Track its image
    through the very same substitutions as the recursive block. *)
Section Transported.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
    (g : genv) (env : guard_environment (cf:=cf) Σ g)
    (v : valuation) (sat : satisfies v (global_ext_constraints Σ))
    (hdepth : forall (Σ' : global_env_ext) d', PCUICGuardDepth.def_depth d' <= guard_depth Σ' d').
Let target_block := finite_target nm_target nft_list_families.
Context (target : lookup_env Σ.1 nm_target = Some (InductiveDecl target_block)).
Lemma carrier_sort : interp g v junk tree ∈ interp_sort v Sort.type0.
Proof.
  pose (id := nth 0 target_block.(ind_bodies) npo_body).
  assert (decl : declared_inductive Σ (mkInd nm_target 0) target_block id).
  { split; [exact (lookup_global_Some_if_In _ _ _ target)|reflexivity]. }
  assert (info : ind_informative id).
  { left. intro e. apply (f_equal (@length _)) in e. change (1 = 0) in e. discriminate. }
  assert (params : pars_fit g target_block (subst_instance_valuation [] v) []).
  { exact (mkAndS ttS ttS). }
  have eq := ge_ind Σ g env _ _ _ [] v [] decl info ltac:(reflexivity) sat params.
  have ty := ind_sem_sorted Σ g (ge_closed _ _ env) (ge_small _ _ env)
    _ _ _ [] v [] [] decl ltac:(reflexivity) sat eq_refl ttS.
  exact (transpS (fun z => z ∈ interp_sort v Sort.type0) (sym eq) ty).
Qed.

Context (out zero recursor : kername) (out_decl zero_decl : constant_body)
  (out_found : declared_constant Σ out out_decl)
  (out_mono : out_decl.(cst_universes) = Monomorphic_ctx)
  (out_type : out_decl.(cst_type) = tSort Sort.type0)
  (zero_found : declared_constant Σ zero zero_decl)
  (zero_mono : zero_decl.(cst_universes) = Monomorphic_ctx)
  (zero_type : zero_decl.(cst_type) = tConst out []).
Let Y := g.(g_const) out [] v.
Let op := InformativeProducts.setPi Y (fun _ => InformativeProducts.setPi Y (fun _ => Y)).

Lemma output_types : g.(g_const) zero [] v ∈ Y ∧ Y ∈ interp_sort v Sort.type0.
Proof.
  have seed := ci_const Σ g (ge_constants _ _ env) zero zero_decl [] v junk
    zero_found ltac:(rw zero_mono; reflexivity) sat.
  rw zero_type (closedu_subst_instance [] (tConst out []) eq_refl) in seed.
  have hy := ci_const Σ g (ge_constants _ _ env) out out_decl [] v junk
    out_found ltac:(rw out_mono; reflexivity) sat.
  rw out_type (closedu_subst_instance [] (tSort Sort.type0) eq_refl) in hy.
  exact (mkAndS seed hy).
Qed.

Theorem transported_solution γ prefix ds defs p final :
  recognize out zero recursor defs = Some p ->
  ScopedDescent.evidence PCUICGuard.Fix prefix ds defs ->
  ScopedDescent.family PCUICGuard.Fix prefix defs Σ.1 final ->
  (uses_join p = true -> exists a, T.carries defs (tRel 0) final a /\ ModelSets.Box (interp g v γ a ∈ op)) ->
  NoDup (map fst Σ.1.(declarations)) ->
  lookup_env Σ.1 npo_name = Some (InductiveDecl npo_block) ->
  declared_constant Σ recursor fold_decl ->
  exS (list ZFSet) (uniqueS (fix_sol #|final| (fix_tys g v γ final) (fix_bods g v γ final))).
Proof.
  intros parsed evidence path join fresh source decl.
  have e := recognized _ _ _ _ _ parsed. subst defs.
  assert (captured : exists a, T.carries (block out zero recursor p) (tRel 0) final a /\
      (uses_join p = true -> ModelSets.Box (interp g v γ a ∈ op))).
  { destruct (uses_join p) eqn:uses.
    - destruct (join eq_refl) as [a [ha ty]]. exists a. now split.
    - destruct (T.family_carries _ _ _ _ (tRel 0) path) as [a ha].
      exists a. split; [exact ha|discriminate]. }
  destruct captured as [a [ha typed]].
  destruct (T.monomorphic_capture g _ _ _ _ v γ (ge_ok _ _ env) ha
    (closed_universes out zero recursor p)) as [δ [cap same]].
  refine (T.transfer _ _ same _).
  destruct output_types as [seed hy].
  refine (@recognized_solution g v δ out zero recursor p cf _ Σ env sat hdepth prefix ds _ parsed evidence
    fresh target source decl seed _ carrier_sort hy).
  intro uses. destruct (typed uses) as [valid]. exact (transpS (fun z => z ∈ op) cap valid).
Qed.

(** In the original context the operation is exactly its first entry.
    No separate membership hypothesis is needed, even for nested joins. *)
Theorem source_solution {pc : PositivityCriterion}
    (well : @wf pc cf ScopedDescent.policy Σ.1) γ ds defs p :
  recognize out zero recursor defs = Some p ->
  ScopedDescent.evidence PCUICGuard.Fix Σ.1 ds defs ->
  sat_ctx g v γ (walk_ctx out) ->
  lookup_env Σ.1 npo_name = Some (InductiveDecl npo_block) ->
  declared_constant Σ recursor fold_decl ->
  exS (list ZFSet) (uniqueS (fix_sol #|defs| (fix_tys g v γ defs) (fix_bods g v γ defs))).
Proof.
  intros parsed evidence ctx source decl.
  refine (transported_solution γ Σ.1 ds defs p defs parsed evidence
    (ScopedDescent.source _ _ _) _
    (NoDup_on_global_decls _ _ _ _ well.2) source decl).
  intros _. exists (tRel 0). split; [constructor|].
  constructor. exact (fstS (sndS ctx)).
Qed.

(** When the output unfolds to computational inductive data, the tag
    witnesses an element of every answer. The final block's ordinary
    body judgment then suffices for arbitrary captured operations. *)
Lemma tagged_output i md id u args b :
  out_decl.(cst_body) = Some b ->
  subst_instance [] b = tInd i u args ->
  declared_inductive Σ i md id -> ind_informative id ->
  Sort.is_propositional id.(ind_sort) = false ->
  forall a, a ∈ Y -> exS ZFSet (fun z => z ∈ a).
Proof.
  intros def alias decl info comp a ha.
  have e := ci_delta _ _ (ge_constants _ _ env) out out_decl b [] v junk out_found def.
  rw alias in e.
  destruct (ge_ind_sub Σ g env i md id u v (map (interp g v junk) args) a decl info sat
    (transpS (fun X => a ∈ X) e ha)) as [_ [member _]].
  unfold ind_sem in member. apply ZFincomp in member.
  destruct member as [_ [k [bs [eq _]]]]. unfold ctor_val in eq. rw comp in eq.
  exists (setSingl (tag k)). refine (transpS (fun X => setSingl (tag k) ∈ X) (sym eq) _).
  apply ZFinpairing. now left.
Qed.

Theorem data_solution {pc : PositivityCriterion} (well : @wf pc cf ScopedDescent.policy Σ.1)
    Γ final (hp : @fix_prems cf ScopedDescent.policy Σ g Γ final) γ
    prefix ds defs p i md id u args b :
  sat_ctx g v γ Γ ->
  recognize out zero recursor defs = Some p ->
  ScopedDescent.evidence PCUICGuard.Fix prefix ds defs ->
  ScopedDescent.family PCUICGuard.Fix prefix defs Σ.1 final ->
  lookup_env Σ.1 npo_name = Some (InductiveDecl npo_block) ->
  declared_constant Σ recursor fold_decl ->
  out_decl.(cst_body) = Some b -> subst_instance [] b = tInd i u args ->
  declared_inductive Σ i md id -> ind_informative id ->
  Sort.is_propositional id.(ind_sort) = false ->
  exS (list ZFSet) (uniqueS (fix_sol #|final| (fix_tys g v γ final) (fix_bods g v γ final))).
Proof.
  intros ctx parsed [depth [_ [_ cert]]] path source fold def alias decl info comp.
  have valid := local_admissible p (recognized_local _ _ _ _ _ parsed).
  have e := recognized _ _ _ _ _ parsed. subst defs.
  destruct (T.family_carries _ _ _ _ (tRel 0) path) as [a ha].
  destruct (T.monomorphic_capture g _ _ _ _ v γ (ge_ok _ _ env) ha
    (closed_universes out zero recursor p)) as [δ [_ same]].
  refine (T.transfer _ _ same _).
  destruct output_types as [seed hy].
  refine (@tree_solution g v δ out zero recursor p cf _ Σ env sat hdepth depth ds
    (NoDup_on_global_decls _ _ _ _ well.2) target source fold valid cert seed _ carrier_sort hy).
  exact (@inferred_step g v δ out zero recursor p cf _ Σ env sat target source fold
    (scanned_layout ds out zero recursor p valid cert) seed carrier_sort hy
    (tagged_output _ _ _ _ _ _ def alias decl info comp)
    (T.pull_maps _ _ same (T.ordinary_maps g _ _ _ hp v γ sat ctx))).
Qed.
End Transported.

End ScopedExamples.
