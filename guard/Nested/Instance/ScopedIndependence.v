(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool Lia Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICAstUtils PCUICInduction
  PCUICGuard PCUICGuardSpecification PCUICNamelessDef PCUICAnnotationSkeleton PCUICGuardObligations.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape
  PCUICFixShapeSkeleton PCUICFixShapeAlpha TemplateMethodSubstitution.
From MetaRocq.SetModel Require Import ScopedDescent Nonrecursive RecursorView.
Import TemplateConversionContexts.
Set Default Goal Selector "!".

(** The independence test runs after erasure and exposure of partial
    applications. Reflect it back to every member of the annotated block,
    including instances obtained by transport. *)
Module ScopedIndependence.
Lemma free_template t : forall k n,
  Ast.noccur_between k n t = template_noccur_plain_idx k n t.
Proof.
  induction t using TemplateSyntaxEquality.term_forall_list_rect; intros k width;
    cbn [Ast.noccur_between template_noccur_plain_idx]; try reflexivity;
    try rw ?IHt ?IHt1 ?IHt2 ?IHt3; try reflexivity.
  all: try solve [repeat match goal with |- (_ && _) = (_ && _) => f_equal end; eapply All_forallb_eq_forallb; [eassumption|];
    cbn; intros ? ih; now apply ih].
  all: try solve [eapply All_forallb_eq_forallb; [eassumption|];
    cbn; intros d [ty body]; unfold TemplateBasicAst.test_def; now rw ty body].
  unfold Ast.test_predicate, Ast.test_branch. cbn [andb].
  destruct X as [a [b c]].
  have swap x y z : x && y && z = x && z && y by rw -!Bool.andb_assoc (Bool.andb_comm y).
  rw b (swap _ (template_noccur_plain_idx _ _ (Ast.preturn p0)) _).
  repeat match goal with |- (_ && _) = (_ && _) => f_equal end.
  - eapply All_forallb_eq_forallb; [exact a|]. cbn; intros ? ih; now apply ih.
  - destruct (Ast.pinvert p0); [|reflexivity]. cbn in c |- *.
    eapply All_forallb_eq_forallb; [exact c|]. cbn; intros ? ih; now apply ih.
  - eapply All_forallb_eq_forallb; [eassumption|]. cbn; intros ? ih; now apply ih.
Qed.
Section Exposure.
Import Ast.
Local Ltac syntax_parts :=
  unfold test_predicate, map_predicate, map_branch, test_branch,
    TemplateBasicAst.map_def, TemplateBasicAst.test_def in *;
  unfold tCasePredProp, tCaseBrsType, tFixType in *; cbn in *;
  try (match goal with |- context [pinvert ?p] =>
    let o := fresh in set (o := pinvert p) in *; clearbody o; destruct o; cbn in * end);
  autorewrite with map in *;
  repeat match goal with
  | H : (_ * _)%type |- _ => destruct H
  | H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?]
  | |- _ && _ = true => apply andb_true_iff; split
  | X : All _ ?xs |- forallb _ ?xs = true =>
      let a := fresh in let h := fresh in
      apply forallb_forall; intros a h;
      destruct (All_In _ _ _ h X) as [?];
      repeat match goal with cl : forallb _ xs = true |- _ =>
        apply forallb_forall with (x:=a) in cl; [|exact h] end;
      cbn in *
  end; try reflexivity.


Lemma inserted_call i args start width (lo : start <= i) (hi : i < start + width) :
  forall t k, noccur_between (k + start) width (subst [tApp (tRel i) args] k t) = true ->
    noccur_between k 1 t = true.
Proof.
  induction t using term_forall_list_rect; intros k ok; cbn [subst] in ok.
  1: { cbn [noccur_between]. apply Bool.orb_true_iff.
       destruct (Nat.eq_dec n k) as [->|ne].
       - rw Nat.leb_refl Nat.sub_diag in ok. cbn in ok.
         move/andP: ok => [/orP [/Nat.ltb_lt h|/Nat.leb_le h] _]; lia.
       - destruct (Nat.lt_ge_cases n k); [left; now apply Nat.ltb_lt|right; apply Nat.leb_le; lia]. }
  all: try rw MethodSubstitution.absent_apps in ok; cbn [noccur_between] in *; try reflexivity.
  all: syntax_parts;
    match goal with
    | IH : forall j, _ -> noccur_between j _ ?x = true |- noccur_between ?d _ ?x = true =>
      apply (IH d); first [assumption | rw -Nat.add_assoc; assumption]
    end.
Qed.

(** Exposing a used partial application cannot hide a recursive call.
    Every occurrence of the let-bound variable receives the same
    recursive head, lifted by the surrounding telescope. *)
Lemma expose_free arities t k :
    noccur_between k #|arities| (ScopedDescent.expose arities k t) = true ->
    noccur_between k #|arities| t = true.
Proof.
  induction t in k |- *; try exact (fun h => h).
  - cbn [ScopedDescent.expose noccur_between]. move/andP => [a b].
    now apply/andP; split; [|apply IHt2].
  - cbn [ScopedDescent.expose]. destruct (_ && _) eqn:e; [|trivial].
    move/andP: e => [call /negbTE used]. intro free. exfalso.
    destruct t1; try discriminate. destruct t1; try discriminate.
    cbn [ScopedDescent.partial_call] in call.
    destruct (nth_error arities (n - k)) eqn:idx; [|discriminate].
    move/andP: call => [/andP [/andP [/Nat.leb_le lo _] _] _].
    apply nth_error_Some_length in idx.
    have bad := inserted_call n _ k #|arities| lo ltac:(lia) t3 0 free.
    congruence.
Qed.
End Exposure.
Import PCUICAst.

Lemma source_free mf :
  ScopedDescent.independent (ScopedDescent.view (map template_erased_definition mf)) = true ->
  Nonrecursive.free mf = true.
Proof.
  unfold ScopedDescent.independent, ScopedDescent.view, Nonrecursive.free.
  rw !forallb_map !length_map. move/forallb_forall => ok.
  apply forallb_forall. intros d hd. specialize (ok d hd).
  set (arities := rev (map (@TemplateBasicAst.rarg Ast.term) (map template_erased_definition mf))).
  have len : #|arities| = #|mf| by unfold arities; rw length_rev !length_map.
  rw -len in ok. have h := expose_free arities (trans d.(dbody)) 0 ok.
  now rw free_template noccur_plain_idx_trans len in h.
Qed.

Lemma free_skeleton t k n :
    noccur_plain_idx k n (annotation_skeleton t) = noccur_plain_idx k n t.
Proof.
  induction t using term_forall_list_ind in k |- *; cbn in *;
    autorewrite with map; try reflexivity.
  all: unfold test_def, map_def_su, erased_context in *; cbn in *; autorewrite with map;
    solve_all; try easy; repeat progress (f_equal; solve_all).
Qed.

Lemma free_iff mf : Nonrecursive.independent mf = Nonrecursive.free mf.
Proof.
  unfold Nonrecursive.independent, Nonrecursive.free. rw length_map forallb_map.
  apply forallb_ext. intro d.
  unfold FixShape.guard_skeleton_def, skeleton_def, map_def_anon, map_def_su.
  cbn. rw RecursorView.free_nl. apply free_skeleton.
Qed.

(** Contraction substitutes a local variable, so occurrences of the
    recursive block survive at exactly the shifted indices. *)
Lemma local_subst t k n i (local : i < k) : forall h,
    noccur_plain_idx (h+k) n (subst [tRel i] h t) =
    noccur_plain_idx (h+S k) n t.
Proof.
  induction t using term_forall_list_ind; intros h; cbn in *;
    autorewrite with map; try reflexivity.
  1: { destruct (Nat.leb_spec h n0).
       - destruct (n0 - h) eqn:idx; cbn.
         + rw (proj2 (Nat.ltb_lt (h+i) (h+k)) ltac:(lia)) (proj2 (Nat.ltb_lt n0 (h+S k)) ltac:(lia)). reflexivity.
         + have nil_at : nth_error (@nil term) n1 = None by now destruct n1. rw nil_at. cbn. destruct (Nat.ltb_spec (n0 - 1) (h + k)); destruct (Nat.ltb_spec n0 (h + S k));
             lia.
       - cbn. rw (proj2 (Nat.ltb_lt n0 (h+k)) ltac:(lia)) (proj2 (Nat.ltb_lt n0 (h+S k)) ltac:(lia)). reflexivity. }
  all: unfold test_def, map_def, map_def_su in *; cbn in *; autorewrite with map;
    rw ?Nat.add_assoc; solve_all; try easy;
    repeat progress (f_equal; solve_all; try solve [rw !Nat.add_assoc; auto]).
Qed.

Lemma apply_free k n na s r A B f x :
  noccur_plain_idx k n (RecursorView.apply_rule k n na s r A B f x) =
  noccur_plain_idx k n f && noccur_plain_idx k n x.
Proof.
  unfold RecursorView.apply_rule. destruct (_ && _) eqn:enabled; [|reflexivity].
  destruct f; try reflexivity. destruct (noccur_plain_idx k n f1) eqn:domain; [|reflexivity].
  apply andb_true_iff in enabled as [local _]. destruct x; try discriminate.
  cbn [RecursorView.local] in local. cbn [noccur_plain_idx]. rw domain local andb_true_r.
  exact (local_subst _ k n _ (proj1 (Nat.ltb_lt _ _) local) 0).
Qed.

Lemma rule_free k n t :
    noccur_plain_idx k n (RecursorView.rule k n t) = noccur_plain_idx k n t.
Proof.
  induction t; rw RecursorView.rule_eq;
    match goal with |- context [if ?c then _ else _] => destruct c eqn:e end;
    rw -e;
    try reflexivity. now rw apply_free IHt3.
Qed.

Lemma view_free k n t :
    noccur_plain_idx k n (RecursorView.view k n t) = noccur_plain_idx k n t.
Proof.
  induction t in k |- *; rw RecursorView.view_eq;
    match goal with |- context [if ?c then _ else _] => destruct c eqn:e end;
    rw -e;
    try reflexivity.
  - cbn [noccur_plain_idx]. now rw IHt3.
  - cbn [noccur_plain_idx]. rw forallb_map. f_equal.
    apply forallb_ext. intro b. apply rule_free.
Qed.

Theorem recursor_free mf :
    Nonrecursive.independent (RecursorView.block mf) = Nonrecursive.independent mf.
Proof.
  rw !free_iff. unfold Nonrecursive.free, RecursorView.block.
  rw length_map forallb_map. apply forallb_ext. intro d. apply view_free.
Qed.

Lemma transport_free Σ mf Σ' mf' :
    ScopedDescent.transport Fix Σ mf Σ' mf' ->
    Nonrecursive.independent mf' = Nonrecursive.independent mf.
Proof.
  intros change. destruct change as [Σ Σ' mf agree|Σ kn md mf decl|Σ mf mf' raised|
    Σ mf mf' k same|Σ mf u|Σ mf σ]; try reflexivity.
  - unfold Nonrecursive.independent. now rw !map_guard_skeleton (raised_mfix_skeleton _ _ raised).
  - unfold Nonrecursive.independent. now rw (guard_skeleton_upto_names _ _ k same).
  - apply Nonrecursive.independent_su.
  - apply Nonrecursive.independent_inst.
Qed.

Theorem family_free Σ mf Σ' mf' :
    ScopedDescent.family Fix Σ mf Σ' mf' ->
    ScopedDescent.independent (ScopedDescent.view (map template_erased_definition mf)) = true ->
    Nonrecursive.free mf' = true.
Proof.
  induction 1 as [|Σ1 mf1 Σ2 mf2 prev ih change].
  - exact (source_free _).
  - rw -free_iff (transport_free _ _ _ _ change) free_iff. exact ih.
Qed.

End ScopedIndependence.
