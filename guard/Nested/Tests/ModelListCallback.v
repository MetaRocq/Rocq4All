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
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFiniteTarget NestedGenericHeadCapturesTests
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
Definition scope h := [Unknown; Unknown; h; Subterm [] [0]; Subterm [0] []].
Definition checked ds h out zero p :=
  scan 1 ds [0] true (scope h) [] (trans (emit out zero p)).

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

Local Lemma emitted_actual ds h out zero p :
  actual 1 5 1 (scan 1 ds [0] true (scope h) []) (trans (emit out zero p)) =
  checked ds h out zero p.
Proof.
  unfold actual, checked. destruct p; try reflexivity;
    cbn [emit ap trans PCUICToTemplate.trans Ast.mkApps scan scope length];
    match goal with |- context [if ?c then _ else _] =>
      destruct c; [reflexivity|now rw orb_false_r] end.
Qed.

Lemma checked_join ds h out zero x y :
  checked ds h out zero (Join x y) =
  if independent_application 1 5 1 (trans (emit out zero (Join x y))) then true
  else checked ds h out zero x && (checked ds h out zero y && true).
Proof.
  rw - (emitted_actual ds h out zero x) - (emitted_actual ds h out zero y).
  reflexivity.
Qed.

Lemma scan_canonical ds h out zero p :
  admissible p = true -> checked ds h out zero p = true -> p = canonical p.
Proof.
  induction p as [n| | |x ix y iy]; try reflexivity.
  - destruct n as [|[|[|[|[|n]]]]]; try (intros; discriminate); reflexivity.
  - rw checked_join. destruct (independent_application _ _ _ _) eqn:free.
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
Local Lemma scan_fold ds out zero recursor p :
  Ast.noccur_between 5 1 (trans (emit out zero p)) = false ->
  let ctx := [Subterm [] [0]; Subterm [0] []] in
  let h := list_fold_head ds ctx (Ast.tConst recursor []) (Ast.tRel 0) in
  scan 1 ds [0] true ctx [] (folded out zero recursor p) =
  (Ast.closedn 5 (trans (emit out zero p)) && true ||
   descends 0 h && checked ds h out zero p).
Proof.
  intros absent ctx h.
  have free : independent_application 1 2 1 (folded out zero recursor p) = false.
  { unfold independent_application. apply andb_false_iff. left.
    change (Ast.noccur_between 5 1 (trans (emit out zero p)) && (true && true) = false).
    now rw absent. }
  unfold folded in *. cbn [scan].
  match goal with |- context [ordinary_head ?k ?n ?f ?args] =>
    assert (step : ordinary_head k n f args = false) by exact absent;
    rw step free end.
  reflexivity.
Qed.

Lemma guarded_canonical ds out zero recursor p :
  staged_completed_lookup ds nm_target =
    PCUICToTemplate.trans_global_decl nm_target (InductiveDecl (finite_target nm_target nft_list_families)) ->
  admissible p = true ->
  guard 1 ds (map template_erased_definition (block out zero recursor p)) = true ->
  p = canonical p.
Proof.
  intros target good g. unfold guard in g.
  apply andb_true_iff in g as [_ g]. cbn [map forallb] in g.
  apply andb_true_iff in g as [g _]. apply andb_true_iff in g as [_ g].
  pose (arm := match trans (inner_body out zero recursor p) with
    | Ast.tCase _ _ _ [b] => b
    | _ => {| Ast.bcontext := []; Ast.bbody := Ast.tRel 0 |}
    end).
  pose (fields := branch_slots ds (mkInd nm_target 0) 0 arm (Subterm [0] [])).
  change (actual 1 (length (fields ++ [Subterm [0] []])) 1
      (scan 1 ds [0] true (fields ++ [Subterm [0] []]) []) arm.(Ast.bbody)
    && true = true) in g.
  assert (field : fields = [Subterm [] [0]]).
  { unfold fields, branch_slots, known_inductive. cbn [inductive_mind]. rw target. reflexivity. }
  rw field in g. apply andb_true_iff in g as [g _].
  apply orb_true_iff in g as [g|free].
  2: { apply andb_true_iff in free as [absent _].
       change (Ast.noccur_between 5 1 (trans (emit out zero p)) && (true && true) = true) in absent.
       apply andb_true_iff in absent as [absent _]. exact (independent_canonical _ _ _ absent). }
  pose (h := list_fold_head ds [Subterm [] [0]; Subterm [0] []]
    (Ast.tConst recursor []) (Ast.tRel 0)).
  destruct (Ast.noccur_between 5 1 (trans (emit out zero p))) eqn:absent.
  { exact (independent_canonical _ _ _ absent). }
  change (scan 1 ds [0] true [Subterm [] [0]; Subterm [0] []] []
    (folded out zero recursor p) = true) in g.
  rw (scan_fold _ _ _ _ _ absent) in g.
  apply orb_true_iff in g as [a|a]; apply andb_true_iff in a as [l r].
  - exact (closed_canonical _ _ _ l).
  - exact (scan_canonical _ _ _ _ _ good r).
Qed.

Lemma recognized_local out zero recursor defs p :
  recognize out zero recursor defs = Some p -> local_reads p = true.
Proof.
  unfold recognize. destruct (candidate defs) as [q|] eqn:c; [|discriminate].
  destruct (_ == _); [|discriminate]. intros e. injection e as <-.
  exact (candidate_local_reads _ _ c).
Qed.

Theorem checked_block ds out zero recursor defs p :
  staged_completed_lookup ds nm_target =
    PCUICToTemplate.trans_global_decl nm_target (InductiveDecl (finite_target nm_target nft_list_families)) ->
  recognize out zero recursor defs = Some p ->
  guard 1 ds (map template_erased_definition defs) = true ->
  defs = block out zero recursor (canonical p).
Proof.
  intros target read g.
  have ok := recognized _ _ _ _ _ read.
  have good := local_admissible p (recognized_local _ _ _ _ _ read).
  subst defs. exact (f_equal (block out zero recursor) (guarded_canonical _ _ _ _ _ target good g)).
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
  checked ds (Subterm [] [0]) out zero (canonical p) = true.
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
    rw (scan_fold _ _ _ _ _ absent).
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
      have c := guarded_canonical ds out zero recursor (Join (Read 2) (Read i))
        target eq_refl e; discriminate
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
