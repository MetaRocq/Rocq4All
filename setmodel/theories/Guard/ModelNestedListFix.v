(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint
  ModelFix ModelInterp ModelNestedFix.

(** Nested list recursion in the set model. The step used to construct
    the solution reads the callback only at payloads of this list. *)
Module ModelNestedListFix (Import Z : IZFU).
Include ModelNestedFix.ModelNestedFix Z.
Import L.
Set Default Goal Selector "!".

Definition nil_value := ⟨tag 0;enc []⟩.
Definition cons_value a xs := ⟨tag 1;enc [a;xs]⟩.
Fixpoint spine (l : list ZFSet) :=
  match l with [] => nil_value | a::l => cons_value a (spine l) end.

Lemma spine_inj l l' : spine l ≡ spine l' -> l ≡ l'.
Proof.
  induction l as [|a l ih] in l' |- *; destruct l' as [|b r]; intro h; [reflexivity| | |].
  - destruct (pair_not_empty _ _ (sym (sndS (pair_inj _ _ _ _ h)))).
  - destruct (pair_not_empty _ _ (sndS (pair_inj _ _ _ _ h))).
  - destruct (pair_inj _ _ _ _ (sndS (pair_inj _ _ _ _ h))) as [ab tails].
    exact (fequal2 (@cons ZFSet) ab (ih _ (fstS (pair_inj _ _ _ _ tails)))).
Qed.

Section Fold.
Context {I : Set} (call : ZFSet -> I)
  (base : ZFSet) (step : ZFSet -> ZFSet -> ZFSet -> ZFSet -> ZFSet).

Fixpoint run (r : I -> ZFSet) l :=
  match l with
  | [] => base
  | a::l => step a (spine l) (r (call a)) (run r l)
  end.

Definition fold r xs := read_value (fun y =>
  exS (list ZFSet) (fun l => xs ≡ spine l ∧ run r l ≡ y)).

Lemma fold_spine r l : fold r (spine l) ≡ run r l.
Proof.
  apply read_value_eq. split.
  - exists l. now split.
  - intros y [l' [e h]]. exact (trans (fequal (run r) (spine_inj _ _ e)) h).
Qed.

Context (A : ZFSet) (B : I -> ZFSet) (Q : ZFSet -> ZFSet).
Context (nil_ok : base ∈ Q nil_value)
  (cons_ok : forall a l x y, a ∈ A -> all_in (fun b => b ∈ A) l ->
     x ∈ B (call a) -> y ∈ Q (spine l) -> step a (spine l) x y ∈ Q (cons_value a (spine l))).

Lemma run_local r s l :
  all_in (fun a => a ∈ A ∧ r (call a) ∈ B (call a) ∧ r (call a) ≡ s (call a)) l ->
  all_in (fun a => a ∈ A) l ∧ run r l ∈ Q (spine l) ∧ run r l ≡ run s l.
Proof.
  induction l as [|a l ih].
  - intros _. exact (mkAndS ttS (mkAndS nil_ok (eqS_refl _))).
  - intros [[ha [hin eq]] rest]. destruct (ih rest) as [members [tail et]].
    split; [exact (mkAndS ha members)|]. split; [exact (cons_ok _ _ _ _ ha members hin tail)|].
    exact (fequal2 (step a (spine l)) eq et).
Qed.

(** The graph [elim] need satisfy the two usual equations only on
    lists in its domain. *)
Lemma run_agrees r (elim : ZFSet -> ZFSet)
   (nil_eq : elim nil_value ≡ base)
   (cons_eq : forall a l, a ∈ A -> all_in (fun b => b ∈ A) l ->
     elim (cons_value a (spine l)) ≡ step a (spine l) (r (call a)) (elim (spine l))) l :
  all_in (fun a => a ∈ A) l -> fold r (spine l) ≡ elim (spine l).
Proof.
  intro hl. refine (trans (fold_spine _ _) _).
  induction l as [|a l ih]; [exact (sym nil_eq)|].
  destruct hl as [ha tail]. refine (trans _ (sym (cons_eq _ _ ha tail))).
  exact (fequal (step a (spine l) (r (call a))) (ih tail)).
Qed.

End Fold.

(** Each [x] is a node of the nested family. [call x] includes its
    definition index and full argument tuple. [children] projects the
    list field from that tuple. *)
Definition list_induction (A : ZFSet) (node : ZFSet -> ZFSet) : SProp :=
  forall P : ZFSet -> SProp,
    (forall l, all_in (fun a => a ∈ A ∧ P a) l -> node (spine l) ∈ A -> P (node (spine l))) ->
    forall x, x ∈ A -> P x.

Section Tree.
Context {I : Set} (D : nested_pred I) (B : I -> ZFSet)
   (A : ZFSet) (node : ZFSet -> ZFSet) (call : ZFSet -> I)
   (children : I -> ZFSet)
   (ind : list_induction A node)
   (inside : forall x, x ∈ A -> D (call x))
   (outside : forall t, D t -> exS ZFSet (fun x => x ∈ A ∧ t ≡ call x))
   (project : forall xs, children (call (node xs)) ≡ xs).
Context (Q : ZFSet -> ZFSet) (base : ZFSet)
   (step : ZFSet -> ZFSet -> ZFSet -> ZFSet -> ZFSet)
   (finish : ZFSet -> ZFSet -> ZFSet)
   (nil_ok : base ∈ Q nil_value)
   (cons_ok : forall a l x y, a ∈ A -> all_in (fun b => b ∈ A) l ->
     x ∈ B (call a) -> y ∈ Q (spine l) -> step a (spine l) x y ∈ Q (cons_value a (spine l)))
   (node_ok : forall l y, all_in (fun a => a ∈ A) l -> node (spine l) ∈ A ->
     y ∈ Q (spine l) -> finish (spine l) y ∈ B (call (node (spine l)))).

Definition list_step t r := finish (children t) (fold call base step r (children t)).

Lemma list_cover : nested_le D (nested_lfp (determined D B list_step)).
Proof.
  pose (X := nested_lfp (determined D B list_step)).
  intros t ht. destruct (outside t ht) as [x [hx eq]].
  refine (transpS X (sym eq) _).
  refine (ind (fun a => X (call a)) _ x hx).
  intros l payloads member.
  apply (nested_lfp_closed _ (determined_mono D B list_step)).
  split; [exact (inside _ member)|]. intros r s local.
  assert (hl : all_in (fun a => a ∈ A ∧ r (call a) ∈ B (call a) ∧ r (call a) ≡ s (call a)) l).
  { clear member. induction l as [|a l ih]; [exact ttS|].
    destruct payloads as [[ha xa] rest]. exact (mkAndS (mkAndS ha (local _ xa)) (ih rest)). }
  destruct (run_local call base step A B Q nil_ok cons_ok r s l hl) as [members [typed same]].
  unfold list_step.
  refine (transpS (fun z => finish z (fold call base step r z) ∈ B (call (node (spine l))) ∧
    finish z (fold call base step r z) ≡ finish z (fold call base step s z)) (sym (project _)) _).
  split.
  - apply node_ok; [exact members|exact member|].
    exact (transpS (fun y => y ∈ Q (spine l)) (sym (fold_spine _ _ _ r l)) typed).
  - apply (fequal (finish _)).
    exact (trans (fold_spine _ _ _ r l) (trans same (sym (fold_spine _ _ _ s l)))).
Qed.

(** The actual body uses the pre-existing eliminator, here [elim].
    Its constructor equations are required on total typed assignments only. *)
Lemma list_agrees (actual : I -> (I -> ZFSet) -> ZFSet) r
    (elim : ZFSet -> ZFSet)
    (nil_eq : elim nil_value ≡ base)
    (cons_eq : forall a l, a ∈ A -> all_in (fun b => b ∈ A) l ->
       elim (cons_value a (spine l)) ≡ step a (spine l) (r (call a)) (elim (spine l)))
    (node_eq : forall l, all_in (fun a => a ∈ A) l -> node (spine l) ∈ A ->
       actual (call (node (spine l))) r ≡ finish (spine l) (elim (spine l))) t :
   D t -> list_step t r ≡ actual t r.
Proof.
  intro ht. destruct (outside t ht) as [x [hx eq]].
  refine (transpS (fun t => list_step t r ≡ actual t r) (sym eq) _).
  refine (ind (fun x => list_step (call x) r ≡ actual (call x) r) _ x hx).
  intros l payloads member.
  assert (hl : all_in (fun a => a ∈ A) l).
  { clear member. induction l as [|a l ih]; [exact ttS|].
    exact (mkAndS (fstS (fstS payloads)) (ih (sndS payloads))). }
  refine (trans _ (sym (node_eq l hl member))). unfold list_step.
  refine (trans (fequal (fun z => finish z (fold call base step r z)) (project _)) _).
  exact (fequal (finish _) (run_agrees call base step A r elim nil_eq cons_eq l hl)).
Qed.
End Tree.

(** ** Recursion along the list spine (run 294, layer N2)

    The equation [s ≡ lam Lset (E s)] of a list fixpoint whose body [E]
    computes [base] on [nil] and [step a xs (app s xs)] on [cons a xs]
    has, over a set [Lset] of spines of elements of [T], exactly one
    solution: [lam Lset lfold], the fold of the spine. *)
Section ListRec.
Context (Lset T : ZFSet) (base : ZFSet) (step : ZFSet -> ZFSet -> ZFSet -> ZFSet).

Fixpoint lrun (l : list ZFSet) : ZFSet :=
  match l with [] => base | a :: l => step a (spine l) (lrun l) end.

Definition lfold xs := read_value (fun y =>
  exS (list ZFSet) (fun l => xs ≡ spine l ∧ lrun l ≡ y)).

Lemma lfold_spine l : lfold (spine l) ≡ lrun l.
Proof.
  apply read_value_eq. split.
  - exists l. now split.
  - intros y [l' [e h]]. exact (trans (fequal lrun (spine_inj _ _ e)) h).
Qed.

Context (E : ZFSet -> ZFSet -> ZFSet)
  (hspine : forall l, all_in (fun a => a ∈ T) l -> spine l ∈ Lset)
  (hnil : forall s, E s nil_value ≡ base)
  (hcons : forall s a l, a ∈ T -> all_in (fun b => b ∈ T) l ->
     E s (cons_value a (spine l)) ≡ step a (spine l) (app s (spine l))).

Lemma list_rec_unique s : s ≡ lam Lset (E s) ->
  forall l, all_in (fun a => a ∈ T) l -> app s (spine l) ≡ lrun l.
Proof.
  intros hs l. induction l as [|a l ih]; intros hl.
  - refine (trans (fequal2 app hs (eqS_refl _)) _).
    refine (trans (app_lam _ _ _ (hspine [] hl)) _). exact (hnil s).
  - refine (trans (fequal2 app hs (eqS_refl _)) _).
    refine (trans (app_lam _ _ _ (hspine (a :: l) hl)) _).
    destruct hl as [ha hl]. cbn [spine lrun].
    refine (trans (hcons s a l ha hl) _).
    exact (fequal (step a (spine l)) (ih hl)).
Qed.

Context (hL : forall x, x ∈ Lset ->
  exS (list ZFSet) (fun l => x ≡ spine l ∧ all_in (fun a => a ∈ T) l)).

Lemma list_rec_exists : lam Lset lfold ≡ lam Lset (E (lam Lset lfold)).
Proof.
  apply lam_ext; [reflexivity|]. intros x hx.
  destruct (hL x hx) as [l [e hl]]. destruct (sym e).
  refine (trans (lfold_spine l) _). destruct l as [|a l]; cbn [spine lrun].
  - exact (sym (hnil _)).
  - destruct hl as [ha hl]. refine (sym (trans (hcons _ a l ha hl) _)).
    refine (fequal (step a (spine l)) _).
    refine (trans (app_lam _ _ _ (hspine l hl)) _). exact (lfold_spine l).
Qed.

Lemma list_rec_eq s : s ≡ lam Lset (E s) -> s ≡ lam Lset lfold.
Proof.
  intros hs. refine (trans hs _). apply lam_ext; [reflexivity|]. intros x hx.
  destruct (hL x hx) as [l [e hl]]. destruct (sym e).
  refine (trans _ (sym (lfold_spine l))).
  refine (trans (sym (app_lam _ _ _ (hspine l hl))) _).
  refine (trans (fequal2 app (sym hs) (eqS_refl _)) _). exact (list_rec_unique s hs l hl).
Qed.

Context (Q : ZFSet -> ZFSet) (nil_ok : base ∈ Q nil_value)
  (cons_ok : forall a l y, a ∈ T -> all_in (fun b => b ∈ T) l -> y ∈ Q (spine l) ->
     step a (spine l) y ∈ Q (cons_value a (spine l))).

Lemma lrun_in l : all_in (fun a => a ∈ T) l -> lrun l ∈ Q (spine l).
Proof.
  induction l as [|a l ih]; intros hl; [exact nil_ok|].
  destruct hl as [ha hl]. exact (cons_ok a l _ ha hl (ih hl)).
Qed.

Lemma lfold_in x : x ∈ Lset -> lfold x ∈ Q x.
Proof.
  intros hx. destruct (hL x hx) as [l [e hl]]. destruct (sym e).
  have h := lrun_in l hl. revert h. destruct (sym (lfold_spine l)). exact (fun h => h).
Qed.
End ListRec.

End ModelNestedListFix.
