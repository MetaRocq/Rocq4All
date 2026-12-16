(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config UnivConstraintType Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICUnivSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ZFLibrary ModelSets ModelContAuto ModelNestedAuto ModelContRedex ModelTupleField ModelNestJoin ModelVirtualMember ModelVirtualNest.

(** * Registration of a nested block through its virtual member (run 288)

    The pieces of the [heq] argument of [vnest_ccomp_of] for a
    single-body block used as a container at its family parameter [p1]:
    the typed-parameter guards [vGp] of the block and of its virtual
    member agree up to [setq] ([vGp_setq], [vGp_setq_inv]). *)

Module ModelVirtualReg (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelVirtualNest.ModelVirtualNest Z C.
Import AC.L.

Lemma vptyq kn p1 md b q : ind_bodies md = [b] -> ptyq kn (vmd kn p1 md) q = ptyq kn md q.
Proof. destruct md as [? ? ? ? bodies ? ?]. cbn. intros ->. destruct b. reflexivity. Qed.

Lemma vpl_shift (l : list ZFSet) γ i : pushl l γ (#|l| + i) = γ i.
Proof. induction l as [|a l IH] in γ, i |- *; [reflexivity|]. cbn [pushl length]. replace (S #|l| + i) with (#|l| + S i) by lia. exact (IH _ _). Qed.

Lemma vpl_lt (l : list ZFSet) γ i : i < #|l| -> pushl l γ i = nth (#|l| - S i) l ∅.
Proof.
  induction l as [|a l IH] in γ, i |- *; cbn [length]; [lia|]. intros h. cbn [pushl].
  destruct (Nat.eq_dec i #|l|) as [->|hn].
  - have e := vpl_shift l (scons a γ) 0. rewrite Nat.add_0_r in e. rewrite e Nat.sub_diag. reflexivity.
  - rewrite (IH _ i ltac:(lia)). replace (S #|l| - S i) with (S (#|l| - S i)) by lia. reflexivity.
Qed.

Lemma pushl_setq p1 D pv q : p1 < #|pv| ->
  pushl (setq p1 D pv) junk q = if q =? #|pv| - S p1 then D else pushl pv junk q.
Proof.
  intros hp. destruct (Nat.ltb_spec q #|pv|) as [hq|hq].
  - rewrite (vpl_lt (setq p1 D pv)); [rewrite setq_len; lia|]. rewrite setq_len (vpl_lt _ _ _ hq).
    unfold setq, mapi. rewrite (vnth_setq_rec p1 D pv 0 (#|pv| - S q)); [lia|]. cbn.
    destruct (Nat.eqb_spec q (#|pv| - S p1)) as [e|e]; destruct (eqb_spec (#|pv| - S q) p1) as [e'|e']; try reflexivity; lia.
  - have e1 := vpl_shift (setq p1 D pv) junk (q - #|pv|). have e2 := vpl_shift pv junk (q - #|pv|).
    rewrite setq_len in e1. replace (#|pv| + (q - #|pv|)) with q in e1, e2 by lia.
    rewrite e1 e2. destruct (Nat.eqb_spec q (#|pv| - S p1)); [lia|reflexivity].
Qed.

Lemma nth_setq p1 D pv i : nth i (setq p1 D pv) ∅ = if i =? p1 then (if i <? #|pv| then D else ∅) else nth i pv ∅.
Proof.
  destruct (Nat.ltb_spec i #|pv|) as [hi|hi].
  - unfold setq, mapi. rewrite (vnth_setq_rec p1 D pv 0 i hi). cbn.
    destruct (eqb_spec i p1); destruct (Nat.eqb_spec i p1); try reflexivity; congruence.
  - rewrite !nth_overflow; [rewrite setq_len; lia|lia|]. now destruct (i =? p1).
Qed.

Section VGp.
Context (g0 : genv) (kn : kername) (md : mutual_inductive_body) (b : one_inductive_body)
  (hb : ind_bodies md = [b]) (s0 : sort) (p1 : nat) (w : valuation) (D : ZFSet) (pv : list ZFSet)
  (hl : #|pv| = ind_npars md) (hp1 : p1 < ind_npars md).

Lemma vGp_setq (hD : D ∈ 𝕍 (lvl w s0))
  (hDT : forall T γ', ptyq kn md (ind_npars md - S p1) = Some T -> D ∈ interp g0 w γ' T) :
  vGp g0 kn md s0 w pv -> vGp g0 kn (vmd kn p1 md) s0 w (setq p1 D pv).
Proof.
  intros [hq ht]. split.
  - intros i. rewrite nth_setq. destruct (i =? p1); [|exact (hq i)]. destruct (i <? #|pv|); [exact hD|]. have h0 := hq #|pv|. rewrite nth_overflow in h0; [lia|exact h0].
  - intros q T hT γ'. rewrite (vptyq kn p1 md b q hb) in hT. rewrite pushl_setq; [lia|].
    destruct (Nat.eqb_spec q (#|pv| - S p1)) as [e|e]; [|exact (ht q T hT γ')].
    rewrite hl in e. subst q. exact (hDT T γ' hT).
Qed.

Lemma vGp_setq_inv (hF : nth p1 pv ∅ ∈ 𝕍 (lvl w s0))
  (hFT : forall T γ', ptyq kn md (ind_npars md - S p1) = Some T -> nth p1 pv ∅ ∈ interp g0 w γ' T) :
  vGp g0 kn (vmd kn p1 md) s0 w (setq p1 D pv) -> vGp g0 kn md s0 w pv.
Proof.
  intros [hq ht]. split.
  - intros i. destruct (Nat.eqb_spec i p1) as [e|e]; [subst i; exact hF|].
    have h := hq i. rewrite nth_setq in h. now rewrite (proj2 (Nat.eqb_neq _ _) e) in h.
  - intros q T hT γ'. have h := ht q T. rewrite (vptyq kn p1 md b q hb) in h. specialize (h hT γ').
    rewrite pushl_setq in h; [lia|].
    destruct (Nat.eqb_spec q (#|pv| - S p1)) as [e|e]; [|exact h].
    rewrite hl in e. subst q. rewrite (vpl_lt pv junk (ind_npars md - S p1) ltac:(lia)).
    replace (#|pv| - S (ind_npars md - S p1)) with p1 by lia. exact (hFT T γ' hT).
Qed.
End VGp.

(** Run 288: the container of a nested block read through its virtual
    member, from the equation of its fibres with the least tuple [N]. *)
Definition vnest_ccomp_reg g0 kn p1 md b (hb : md.(ind_bodies) = [b]) (hp1 : p1 < md.(ind_npars)) w n
  (Ds : list ZFSet) (D : ZFSet) (Gp Gp' : valuation -> list ZFSet -> SProp) A B g
  (hacc : AC.AccC n (QΦ g0 kn (vmd kn p1 md) Gp' w) A B g) (hA : A ∈ 𝕍 n)
  (hm : AC.Maps n (QΦ g0 kn (vmd kn p1 md) Gp' w))
  (hΦm : AC.Maps n (QΦ g0 kn md Gp w)) (hΦo : AC.Mono n (QΦ g0 kn md Gp w))
  (hΦs : AC.TSp n (AC.mu n (QΦ g0 kn md Gp w)))
  (hDl : #|Ds| = #|vdoms (vptype p1 md)|)
  (hFb : forall F, AC.TSp n F -> forall l, #|l| = #|vdoms (vptype p1 md)| ->
     appN (lamN Ds (fun l => F (enc l))) l ⊂ bbnd (vmd kn p1 md) (subst_instance_valuation (abstract_ind_instance md) w) 1)
  (hcl : forall X' A γ1 γ2, In A (map (fun '(_, _, A) => A) (vdoms (vptype p1 md))) ->
     interp (gV g0 kn (vmd kn p1 md) (RX X')) w γ1 A ≡ interp (gV g0 kn (vmd kn p1 md) (RX X')) w γ2 A)
  (hns : Sort.is_propositional (vsort md) = false)
  (hDs : forall X' γ', map (fun '(_, _, A) => interp (gV g0 kn (vmd kn p1 md) (RX X')) w γ' A) (vdoms (vptype p1 md)) ≡ Ds)
  (hGp1 : forall F, AC.TSp n F -> forall pv, #|pv| = ind_npars md -> nth p1 pv ∅ ≡ lamN Ds (fun l => F (enc l)) ->
     Gp w pv -> Gp' w (setq p1 D pv))
  (hGp2 : forall F, AC.TSp n F -> forall pv, #|pv| = ind_npars md -> nth p1 pv ∅ ≡ lamN Ds (fun l => F (enc l)) ->
     Gp' w (setq p1 D pv) -> Gp w pv)
  (ni : nat)
  (hct : forall cdecl, In cdecl b.(ind_ctors) -> vctor_ok kn p1 md cdecl /\ #|cdecl.(cstr_indices)| = ni)
  (C : list ZFSet -> ZFSet) (mk : (ZFSet -> ZFSet) -> list ZFSet -> list ZFSet)
  (hC : forall F idx, AC.TSp n F ->
     C (mk F idx) ≡ AC.mu n (QΦ g0 kn md Gp w) (AC.fcode 0 (insF p1 (lamN Ds (fun l => F (enc l))) idx))) :
  ccomp n C mk :=
  vnest_ccomp_of n (QΦ g0 kn (vmd kn p1 md) Gp' w) (vDom Ds) A B g hacc hA hm C mk
    (fun idx => AC.fcode 0 (setq p1 D (insF p1 ∅ idx)))
    (fun F idx hF =>
      trans (hC F idx hF) (sym (vnest_heq g0 kn p1 md b hb hp1 w n F Ds D Gp Gp'
        (fstS (vnest_inner n _ (vDom Ds) A B g F hacc hA hm hF))
        (fstS (sndS (vnest_inner n _ (vDom Ds) A B g F hacc hA hm hF)))
        (sndS (sndS (vnest_inner n _ (vDom Ds) A B g F hacc hA hm hF)))
        hΦm hΦo hΦs hDl (hFb F hF) hcl hns hDs (hGp1 F hF) (hGp2 F hF) ni hct idx))).

End ModelVirtualReg.
