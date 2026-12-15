(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint ModelFix ModelInterp.

(** A semantic criterion for nested recursion. A step may use different
    sets of recursive arguments in different constructor presentations.
    We never have to select a presentation, decide membership in its set
    of children, or supply an inhabitant of every return type in advance. *)
Module ModelNestedFix (Import Z : IZFU).
Include ModelFix.ModelFix Z.
Import L.
Set Default Goal Selector "!".

(** A partial description may have no output off its domain. *)
Definition read_value (P : ZFSet -> SProp) :=
  ⋃ (ZFreplacement oneS (fun _ y => P y)).

Lemma read_value_eq P y : uniqueS P y -> read_value P ≡ y.
Proof.
  intros [hy hu]. unfold read_value.
  assert (h : ∀ x ∈ oneS, exU ZFSet P).
  { intros _ _. exists y. now split. }
  refine (trans (fequal ⋃ _) (union_singl y)).
  apply ZFext.
  - intros z hz. apply (ZFinreplacement _ _ _ h) in hz.
    destruct hz as [x [_ hp]]. apply inSetSingl. exact (sym (hu _ hp)).
  - intros z hz. apply inSetSingl in hz. apply (ZFinreplacement _ _ _ h).
    exists ∅. split; [exact empty_in_oneS|exact (transpS P (sym hz) hy)].
Qed.

Section Local.
Context {I : Set} (D : nested_pred I) (B : I -> ZFSet)
  (H : I -> (I -> ZFSet) -> ZFSet).

Definition determined (X : nested_pred I) (t : I) : SProp :=
  D t ∧ forall r s : I -> ZFSet,
    (forall c, X c -> r c ∈ B c ∧ r c ≡ s c) ->
    H t r ∈ B t ∧ H t r ≡ H t s.

Lemma determined_mono : nested_mono determined.
Proof.
  intros X Y incl t [dt step]. split; [exact dt|].
  intros r s e. apply step. intros c hc. exact (e _ (incl _ hc)).
Qed.

Definition closed_answers (Q : I -> ZFSet -> SProp) : SProp :=
  forall X t r, determined X t -> (forall c, X c -> Q c (r c)) -> Q t (H t r).
Definition answer t y : SProp :=
  forall Q, closed_answers Q -> Q t y.

Lemma answer_step X t r :
  determined X t -> (forall c, X c -> answer c (r c)) -> answer t (H t r).
Proof. intros h a Q q. apply (q X); [exact h|]. intros c hc. exact (a c hc Q q). Qed.

Lemma answer_typed t y : answer t y -> y ∈ B t.
Proof.
  intro a. apply (a (fun t y => y ∈ B t)).
  intros X x r [_ step] h. refine (fstS (step r r _)).
  intros c hc. split; [exact (h c hc)|reflexivity].
Qed.

Lemma answer_cases t y (K : SProp) :
  answer t y ->
  (forall X r, determined X t -> (forall c, X c -> answer c (r c)) ->
    y ≡ H t r -> K) -> K.
Proof.
  intros a k.
  pose (Q := fun t y => answer t y ∧
    forall P : SProp, (forall X r, determined X t ->
      (forall c, X c -> answer c (r c)) -> y ≡ H t r -> P) -> P).
  assert (q : closed_answers Q).
  { intros X u r d h.
    have b : forall c, X c -> answer c (r c) := fun c hc => fstS (h c hc).
    split; [exact (answer_step X u r d b)|].
    intros P p. exact (p X r d b (eqS_refl _)). }
  exact (sndS (a Q q) K k).
Qed.

(** The two derivations may inspect incomparable sets of children.
    Their partial tables agree on the overlap by induction. Read their
    union by unique description wherever either table has an entry. *)
Lemma answer_unique t y : answer t y -> uniqueS (answer t) y.
Proof.
  intro a. apply (a (fun t y => uniqueS (answer t) y)).
  intros X u r d ih.
  have ar : forall c, X c -> answer c (r c) := fun c hc => fstS (ih c hc).
  split; [exact (answer_step X u r d ar)|].
  intros z az. apply (answer_cases u z _ az). intros Y s e as' eq.
  pose (both := fun c v => (X c ∧ r c ≡ v) ∨ (Y c ∧ s c ≡ v)).
  pose (w := fun c => read_value (both c)).
  assert (ex : forall c, X c -> r c ∈ B c ∧ r c ≡ w c).
  { intros c x. split; [apply answer_typed, ar, x|]. apply sym, read_value_eq.
    split; [left; now split|]. intros v [[_ h]|[y' h]]; [exact h|].
    exact (trans (sndS (ih c x) _ (as' c y')) h). }
  assert (ey : forall c, Y c -> s c ∈ B c ∧ s c ≡ w c).
  { intros c y'. split; [apply answer_typed, as', y'|]. apply sym, read_value_eq.
    split; [right; now split|]. intros v [[x h]|[_ h]]; [|exact h].
    exact (trans (sym (sndS (ih c x) _ (as' c y'))) h). }
  exact (trans (sndS (sndS d r w ex)) (sym (trans eq (sndS (sndS e s w ey))))).
Qed.

Definition solution t := read_value (answer t).
Lemma solution_eq t y : answer t y -> solution t ≡ y.
Proof. intro a. apply read_value_eq, answer_unique, a. Qed.

Lemma solution_answer t : nested_lfp determined t -> answer t (solution t).
Proof.
  intro ht. apply (ht (fun t => answer t (solution t))).
  intros u h.
  have a := answer_step _ u solution h (fun _ x => x).
  exact (transpS (answer u) (sym (solution_eq u _ a)) a).
Qed.

Lemma solution_step t : nested_lfp determined t ->
  solution t ∈ B t ∧ solution t ≡ H t solution.
Proof.
  intro ht. split; [apply answer_typed, solution_answer, ht|].
  apply solution_eq. apply (answer_step (nested_lfp determined)).
  - exact (nested_lfp_unfold _ determined_mono t ht).
  - exact solution_answer.
Qed.

Lemma solution_unique F (eq : forall t, D t -> F t ≡ H t F) t :
  nested_lfp determined t -> F t ≡ solution t.
Proof.
  intro ht.
  refine (nested_lfp_ind _ determined_mono (fun u => F u ≡ solution u) _ t ht).
  intros u h. destruct h as [du step].
  assert (a : answer u (H u solution)).
  { refine (answer_step (fun c => nested_lfp determined c ∧ F c ≡ solution c) u solution (mkAndS du step) _).
    intros c hc. apply solution_answer. exact (fstS hc). }
  refine (trans (eq u du) (sym (trans (solution_eq _ _ a) _))).
  refine (sndS (step solution F _)). intros c [hc e].
  split; [exact (fstS (solution_step _ hc))|exact (sym e)].
Qed.
End Local.

(** The interpretation of a fixpoint is the union of a separation
    indexed by unique solutions. A graph entry therefore witnesses a
    solution. The inhabited-domain premise is essential here. *)
Lemma typed_singleton_unfold g v γ d n X Y a :
  let f := interp g v γ (tFix [d] 0) in
  f ∈ setPi n X Y -> a ∈ X ->
  f ≡ interp g v (ctx_env 1 [f] γ) d.(dbody).
Proof.
  intros f typed ha. apply ZFincomp in typed.
  destruct typed as [arrow _].
  have entry := setAppArr_inRel arrow ha.
  unfold graphToRel, f in entry. rw interp_tFix in entry.
  unfold fix_val in entry. apply ZFinunion in entry.
  destruct entry as [y [mem _]]. apply ZFincomp in mem.
  destruct mem as [_ [l [sol _]]].
  assert (e : f ≡ nth 0 l ∅).
  { exact (fix_val_eq _ _ _ 0 _ sol ltac:(constructor)). }
  destruct (fstS sol) as [len components].
  destruct (components 0 ltac:(constructor)) as [_ eq].
  destruct l as [|h [|u l]].
  - exact (match (transpS (fun k => match k with O => TrueS | S _ => FalseS end) len ttS) with end).
  - exact (trans e (trans eq (fequal (fun h => interp g v (ctx_env 1 [h] γ) d.(dbody)) (sym e)))).
  - exact (match (transpS (fun k => match k with S (S _) => TrueS | _ => FalseS end) len ttS) with end).
Qed.

Section Blocks.
Context (g : genv) (v : valuation) (γ : nat -> ZFSet) (defs : mfixpoint)
  (m : nat -> nat).

(** The ordinary body premise, with the recursive variables interpreted
    by a total, typed assignment. *)
Context (body : forall l, #|l| = #|defs| ->
   (forall k, k < #|defs| -> nth k l ∅ ∈ interp g v γ (fdty defs k)) ->
   forall k, k < #|defs| ->
   interp g v (ctx_env #|defs| (List.rev l) γ) (fdbody defs k) ∈ interp g v γ (fdty defs k)).

Let D := fnodes g v γ defs m.
Let B := fconcl g v γ defs m.

(** [H] can execute a list fold directly, even where an incompletely
    defined callback would be outside the domain of the model's graph
    for List.rec. Agreement with the body is needed only for total,
    typed callbacks, both for existence and for uniqueness. *)
Theorem fix_sol_nested inner H
    (rel : forall k, k < #|defs| -> relprods (m k) (fdty defs k))
    (strip : forall k, k < #|defs| ->
       FixShape.strip_lambdas (m k) (fdbody defs k) = Some (inner k))
    (ok : forall k, k < #|defs| -> headok g v γ (fdty defs k))
    (cover : nested_le D (nested_lfp (determined D B H)))
    (agree : forall r, (forall t, D t -> r t ∈ B t) ->
       forall t, D t -> H t r ≡ fstep g v γ defs m inner t r) :
  exS (list ZFSet) (uniqueS (fix_sol #|defs| (fix_tys g v γ defs) (fix_bods g v γ defs))).
Proof.
  pose (V := solution D B H).
  have typed : forall t, D t -> V t ∈ B t :=
    fun t ht => fstS (solution_step D B H t (cover t ht)).
  refine (fix_sol_of_nodes g v γ defs m inner rel strip ok body V _ typed _).
  - intros t ht. exact (trans (sndS (solution_step D B H t (cover t ht))) (agree V typed t ht)).
  - intros F typedF eq t ht.
    refine (solution_unique D B H F _ t (cover t ht)).
    intros c hc. exact (trans (eq c hc) (sym (agree F typedF c hc))).
Qed.

(** Erased products need only inhabitedness. Their domains use [dsetp],
    including arguments that are themselves proofs. *)
Definition proof_node (t : fnode) : SProp :=
  if t.1 <? #|defs| then t.2 ∈ dsetp g v (m t.1) (fdty defs t.1) γ else FalseS.

Theorem fix_sol_nested_prop (pr : forall k, k < #|defs| ->
    0 < m k /\ proprods (m k) (fdty defs k))
    (cover : nested_le proof_node
       (nested_lfp (determined proof_node B (fun _ _ => ∅)))) :
  exS (list ZFSet) (uniqueS (fix_sol #|defs| (fix_tys g v γ defs) (fix_bods g v γ defs))).
Proof.
  refine (fix_sol_prop g v γ defs _ _ body).
  - intros k hk. apply (proprods_sub _ _ (m k)); apply (pr k hk).
  - intros k hk. apply (empty_in_prods _ _ (m k)); [exact (proj2 (pr k hk))|].
    intros e he.
    assert (ht : proof_node (k,e)).
    { unfold proof_node. cbn [fst snd]. now rw (proj2 (Nat.ltb_lt _ _) hk). }
    destruct (solution_step _ _ _ _ (cover _ ht)) as [inside erase].
    exact (transpS (fun x => x ∈ B (k,e)) erase inside).
Qed.
End Blocks.
End ModelNestedFix.
