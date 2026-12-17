(* Distributed under the terms of the MIT license. *)
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateListGuardSoundness.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelFixOk ModelFixNested ModelNestedGuard.

(** * List callbacks in nested recursion

    The syntactic [ListGuard.reaches] trace gives a succession of concrete
    cons cells. A reading of cons must identify the head as an occurrence
    and the tail as an inner recursive position. These are local equations
    for one cell, independent of the recursive function being checked. *)
Module ModelNestedListF (Import Z : IZFU) (Import M : FixOkT Z).
Include ModelNestedGuardF Z M.
Import L.
Set Default Goal Selector "!".

Section List.
Context (n : nat) (Θ : (ZFSet -> ZFSet) -> (ZFSet -> ZFSet) -> ZFSet -> ZFSet)
  (AX AY : ZFSet) (hAX : AX ∈ 𝕍 n) (hAY : AY ∈ 𝕍 n)
  (BX BY : ZFSet -> ZFSet -> ZFSet) (gX gY : ZFSet -> ZFSet -> ZFSet -> ZFSet)
  (hmaps : AC.JMaps n Θ) (hacc : AC.JAcc n Θ AX AY BX BY gX gY).
Local Abbreviation visit := (AC.nested_visit BX BY gX gY).

Section Trace.
Context (ind : Kernames.inductive) (idx : ZFSet) (value code : Ast.term -> ZFSet).

Definition cons_reading : SProp :=
  forall u A h t, let y := value (ListGuard.cell ind u A h t) in
    exS ZFSet (fun a => a ∈ BX idx y ∧ gX idx y a ≡ code h) ∧
    exS ZFSet (fun b => b ∈ BY idx y ∧ gY idx y b ≡ ⟨ idx ; value t ⟩).

Lemma visits_field (read : cons_reading) xs h t :
  ListGuard.visits ind xs h t -> visit idx (value xs) (code h).
Proof.
  intro trace. induction trace as [u A h t|u A x xs h t _ ih].
  - destruct (fstS (read u A h t)) as [a [ha e]].
    exact (transpS (visit idx _) e (AC.visit_field BX BY gX gY _ _ a ha)).
  - destruct (sndS (read u A x xs)) as [b [hb e]].
    refine (AC.visit_deeper BX BY gX gY _ _ b _ hb _).
    refine (transpS (fun i => visit i _ _) (sym (AC.pfst_eq _ _ _ e)) _).
    exact (transpS (fun y => visit idx y _) (sym (AC.psnd_eq _ _ _ e)) ih).
Qed.

(** The callback has an outer IH at its head, even after repeated tail
    steps. It needs no assumption about the computed accumulator. *)
Theorem callback_ih (read : cons_reading) (ix : (nat -> ZFSet) -> ZFSet) inner small E X P
    fn A Q base step xs h t :
  AC.TSp n X ->
  let no := compose_occ n (container_occ n Θ AX AY hAX hAY BX BY gX gY hmaps hacc ix)
    inner small in
  value xs ∈ na_F no E X ->
  ix E ≡ idx -> ListGuard.reaches ind fn A Q base step xs h t ->
  field_ih n P no E (value xs) ->
  AC.psnd (code h) ∈ na_F inner E X ∧ field_ih n P inner E (AC.psnd (code h)).
Proof.
  intros hX no hy ei trace ih.
  assert (v : ListGuard.visits ind xs h t).
  { clear - trace. induction trace; [constructor|now apply ListGuard.later]. }
  pose proof (transpS (fun i => visit i _ _) (sym ei) (visits_field read xs h t v)) as path.
  split.
  - exact (compose_typed n Θ AX AY hAX hAY BX BY gX gY hmaps hacc
      ix inner small E (value xs) X (code h) hX hy path).
  - exact (compose_visit n Θ AX AY hAX hAY BX BY gX gY hmaps hacc
      ix inner small E (value xs) (fun _ => na_F inner E X) P (code h)
      (fun _ => small E X hX) hy path ih).
Qed.
End Trace.

(** Interpret the entire fold. A single step gets each exposed head
    together with its outer IH, and each inner recursive result at its
    dependent type. [branch_bind] lets a step consume the latter without
    making it an eligible recursive argument. *)
Theorem fold_branch (ix : (nat -> ZFSet) -> ZFSet) inner small E X P D T xs
    (F : ZFSet -> ZFSet -> (fnode -> ZFSet) -> ZFSet) C :
  AC.TSp n X ->
  let Y := fun _ : ZFSet => na_F inner E X in
  xs ∈ AC.Nest n Θ Y (ix E) ->
  field_ih n P (compose_occ n (container_occ n Θ AX AY hAX hAY BX BY gX gY hmaps hacc ix)
    inner small) E xs ->
  (forall i y, y ∈ Θ Y (AC.Nest n Θ Y) i ->
    (forall a, a ∈ BX i y ->
       let x := AC.psnd (gX i y a) in x ∈ na_F inner E X ∧ field_ih n P inner E x) ->
    (forall b, b ∈ BY i y ->
       let r := AC.pfst (gY i y b) in let z := AC.psnd (gY i y b) in
       branch_ih D T (F r z) (C r z)) ->
    branch_ih D T (F i y) (C i y)) ->
  branch_ih D T (F (ix E) xs) (C (ix E) xs).
Proof.
  intros hX Y hy ih step.
  assert (hY : AC.TSp n Y) by exact (fun _ => small E X hX).
  refine (container_ind n Θ AX AY hAY BX BY gX gY hmaps hacc Y hY
    (fun o => AC.psnd o ∈ na_F inner E X ∧ field_ih n P inner E (AC.psnd o))
    (fun i y => branch_ih D T (F i y) (C i y)) step _ _ hy _).
  intros o path. split.
  - exact (compose_typed n Θ AX AY hAX hAY BX BY gX gY hmaps hacc
      ix inner small E xs X o hX hy path).
  - exact (compose_visit n Θ AX AY hAX hAY BX BY gX gY hmaps hacc
      ix inner small E xs Y P o hY hy path ih).
Qed.
End List.
End ModelNestedListF.

Module ModelNestedList (Import Z : IZFU).
Include ModelFixOk.ModelFixOk Z.
Include ModelNestedListF Z.
End ModelNestedList.
