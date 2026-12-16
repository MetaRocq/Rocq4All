(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets.

(** * List spines and recursion along them (moved here in run 295)

    [read_value], the spines [nil_value]/[cons_value]/[spine] and Section
    [ListRec] (run 294, layer N2) are used both by the Guard theory
    ([ModelNestedFix], [ModelNestedListFix]) and by the direct route
    ([NestedListSem]); [ModelSpineF] is included in both chains. *)
Module Type SetsT (Z : IZFU). Include ModelSets.ModelSets Z. End SetsT.

Module ModelSpineF (Import Z : IZFU) (Import M : SetsT Z).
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

End ModelSpineF.
