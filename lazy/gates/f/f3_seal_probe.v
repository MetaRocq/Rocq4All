(** F3 seal probe: the driver block's rows do not compute.  For an abstract
    engine [L] and guard [G], each row at fuel [S n] / [0] equals its old
    clause only through the [_S] / [_0] equations: [reflexivity], [exact eq_refl], [cbn],
    [simpl] and [unfold] + [cbn] all fail, because the rows are
    [Definition]s over the sealed [DrFuel.dr_fuel] ([Module DrFuel : DRFUEL]).
    Compile: from lazy/, [rocq compile $(grep -E '^-' _RocqProject | tr '\n' ' ') gates/f/f3_seal_probe.v]
    (flags without [-arg]); it must compile (every [Fail] holds). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.SafeChecker Require Import TemplateConversion.
From MetaRocq.Lazy Require Import ValueSpec ValueDriverBlock.

Module Probe (L : VALUE_OPS with Definition value := ILLazyMachine.tvalue) (G : VGUARD L).
Include ValueDriverBlock L G.

Section S.
Context (U : template_universe_comparison)
  (o : kername + nat -> kername + nat -> bool) (P : L.prog)
  (n m j : nat) (Γv xs ys : list L.value) (A B v1 v2 w1 w2 : L.value) (s : sort) (rec delta : bool) (hK1 hK2 : vview)
  (tel : Ast.Env.context) (inj : nat -> nat -> list L.value -> option L.value) (K1 K2 : list (vframe L.value))
  (mb1 mb2 : list (aname * L.value * nat * L.value)).

Goal True.  (* vtypes_0 *)
Proof. pose proof (@vtypes_0 U o P Γv A B) as E. match type of E with ?l = ?r => assert (l = r) end.
  Fail reflexivity. Fail exact eq_refl. Fail (cbn; reflexivity). Fail (simpl; reflexivity).
  Fail (unfold vreduce, vquot, vqnode, vsingleton, vcompare, vtypes, vtelescope, veqappr, veqwhnf, vrigid, vneutral, vblock, vframes, vargs; cbn; reflexivity).
  exact E. exact I. Qed.

Goal True.  (* vtypes_S *)
Proof. pose proof (@vtypes_S U o P n Γv A B) as E. match type of E with ?l = ?r => assert (l = r) end.
  Fail reflexivity. Fail exact eq_refl. Fail (cbn; reflexivity). Fail (simpl; reflexivity).
  Fail (unfold vreduce, vquot, vqnode, vsingleton, vcompare, vtypes, vtelescope, veqappr, veqwhnf, vrigid, vneutral, vblock, vframes, vargs; cbn; reflexivity).
  exact E. exact I. Qed.

Goal True.  (* vcompare_S *)
Proof. pose proof (@vcompare_S U o P n Γv A s v1 v2) as E. match type of E with ?l = ?r => assert (l = r) end.
  Fail reflexivity. Fail exact eq_refl. Fail (cbn; reflexivity). Fail (simpl; reflexivity).
  Fail (unfold vreduce, vquot, vqnode, vsingleton, vcompare, vtypes, vtelescope, veqappr, veqwhnf, vrigid, vneutral, vblock, vframes, vargs; cbn; reflexivity).
  exact E. exact I. Qed.

Goal True.  (* veqappr_S *)
Proof. pose proof (@veqappr_S U o P n rec Γv v1 v2) as E. match type of E with ?l = ?r => assert (l = r) end.
  Fail reflexivity. Fail exact eq_refl. Fail (cbn; reflexivity). Fail (simpl; reflexivity).
  Fail (unfold vreduce, vquot, vqnode, vsingleton, vcompare, vtypes, vtelescope, veqappr, veqwhnf, vrigid, vneutral, vblock, vframes, vargs; cbn; reflexivity).
  exact E. exact I. Qed.

Goal True.  (* veqwhnf_S *)
Proof. pose proof (@veqwhnf_S U o P n rec Γv w1 w2 hK1 hK2) as E. match type of E with ?l = ?r => assert (l = r) end.
  Fail reflexivity. Fail exact eq_refl. Fail (cbn; reflexivity). Fail (simpl; reflexivity).
  Fail (unfold vreduce, vquot, vqnode, vsingleton, vcompare, vtypes, vtelescope, veqappr, veqwhnf, vrigid, vneutral, vblock, vframes, vargs; cbn; reflexivity).
  exact E. exact I. Qed.

Goal True.  (* vrigid_S *)
Proof. pose proof (@vrigid_S U o P n rec Γv w1 w2 hK1 hK2) as E. match type of E with ?l = ?r => assert (l = r) end.
  Fail reflexivity. Fail exact eq_refl. Fail (cbn; reflexivity). Fail (simpl; reflexivity).
  Fail (unfold vreduce, vquot, vqnode, vsingleton, vcompare, vtypes, vtelescope, veqappr, veqwhnf, vrigid, vneutral, vblock, vframes, vargs; cbn; reflexivity).
  exact E. exact I. Qed.

Goal True.  (* vneutral_S *)
Proof. pose proof (@vneutral_S U o P n Γv w1 w2 hK1 hK2) as E. match type of E with ?l = ?r => assert (l = r) end.
  Fail reflexivity. Fail exact eq_refl. Fail (cbn; reflexivity). Fail (simpl; reflexivity).
  Fail (unfold vreduce, vquot, vqnode, vsingleton, vcompare, vtypes, vtelescope, veqappr, veqwhnf, vrigid, vneutral, vblock, vframes, vargs; cbn; reflexivity).
  exact E. exact I. Qed.

Goal True.  (* vreduce_S *)
Proof. pose proof (@vreduce_S U o P n Γv delta v1) as E. match type of E with ?l = ?r => assert (l = r) end.
  Fail reflexivity. Fail exact eq_refl. Fail (cbn; reflexivity). Fail (simpl; reflexivity).
  Fail (unfold vreduce, vquot, vqnode, vsingleton, vcompare, vtypes, vtelescope, veqappr, veqwhnf, vrigid, vneutral, vblock, vframes, vargs; cbn; reflexivity).
  exact E. exact I. Qed.

Goal True.  (* vquot_S *)
Proof. pose proof (@vquot_S U o P n Γv w1 hK1) as E. match type of E with ?l = ?r => assert (l = r) end.
  Fail reflexivity. Fail exact eq_refl. Fail (cbn; reflexivity). Fail (simpl; reflexivity).
  Fail (unfold vreduce, vquot, vqnode, vsingleton, vcompare, vtypes, vtelescope, veqappr, veqwhnf, vrigid, vneutral, vblock, vframes, vargs; cbn; reflexivity).
  exact E. exact I. Qed.

Goal True.  (* vqnode_S *)
Proof. pose proof (@vqnode_S U o P n Γv v1) as E. match type of E with ?l = ?r => assert (l = r) end.
  Fail reflexivity. Fail exact eq_refl. Fail (cbn; reflexivity). Fail (simpl; reflexivity).
  Fail (unfold vreduce, vquot, vqnode, vsingleton, vcompare, vtypes, vtelescope, veqappr, veqwhnf, vrigid, vneutral, vblock, vframes, vargs; cbn; reflexivity).
  exact E. exact I. Qed.

Goal True.  (* vsingleton_S *)
Proof. pose proof (@vsingleton_S U o P n Γv delta w1 hK1) as E. match type of E with ?l = ?r => assert (l = r) end.
  Fail reflexivity. Fail exact eq_refl. Fail (cbn; reflexivity). Fail (simpl; reflexivity).
  Fail (unfold vreduce, vquot, vqnode, vsingleton, vcompare, vtypes, vtelescope, veqappr, veqwhnf, vrigid, vneutral, vblock, vframes, vargs; cbn; reflexivity).
  exact E. exact I. Qed.

Goal True.  (* vblock_S *)
Proof. pose proof (@vblock_S U o P n Γv mb1 mb2) as E. match type of E with ?l = ?r => assert (l = r) end.
  Fail reflexivity. Fail exact eq_refl. Fail (cbn; reflexivity). Fail (simpl; reflexivity).
  Fail (unfold vreduce, vquot, vqnode, vsingleton, vcompare, vtypes, vtelescope, veqappr, veqwhnf, vrigid, vneutral, vblock, vframes, vargs; cbn; reflexivity).
  exact E. exact I. Qed.

Goal True.  (* vargs_S *)
Proof. pose proof (@vargs_S U o P n Γv A B xs ys) as E. match type of E with ?l = ?r => assert (l = r) end.
  Fail reflexivity. Fail exact eq_refl. Fail (cbn; reflexivity). Fail (simpl; reflexivity).
  Fail (unfold vreduce, vquot, vqnode, vsingleton, vcompare, vtypes, vtelescope, veqappr, veqwhnf, vrigid, vneutral, vblock, vframes, vargs; cbn; reflexivity).
  exact E. exact I. Qed.

Goal True.  (* vtelescope_S *)
Proof. pose proof (@vtelescope_S U o P n Γv xs tel inj j xs ys) as E. match type of E with ?l = ?r => assert (l = r) end.
  Fail reflexivity. Fail exact eq_refl. Fail (cbn; reflexivity). Fail (simpl; reflexivity).
  Fail (unfold vreduce, vquot, vqnode, vsingleton, vcompare, vtypes, vtelescope, veqappr, veqwhnf, vrigid, vneutral, vblock, vframes, vargs; cbn; reflexivity).
  exact E. exact I. Qed.

Goal True.  (* vtelescope_0 *)
Proof. pose proof (@vtelescope_0 U o P Γv xs tel inj j xs ys) as E. match type of E with ?l = ?r => assert (l = r) end.
  Fail reflexivity. Fail exact eq_refl. Fail (cbn; reflexivity). Fail (simpl; reflexivity).
  Fail (unfold vreduce, vquot, vqnode, vsingleton, vcompare, vtypes, vtelescope, veqappr, veqwhnf, vrigid, vneutral, vblock, vframes, vargs; cbn; reflexivity).
  exact E. exact I. Qed.

Goal True.  (* vframes_S *)
Proof. pose proof (@vframes_S U o P n Γv m w1 K1 K2 A B K1 K2) as E. match type of E with ?l = ?r => assert (l = r) end.
  Fail reflexivity. Fail exact eq_refl. Fail (cbn; reflexivity). Fail (simpl; reflexivity).
  Fail (unfold vreduce, vquot, vqnode, vsingleton, vcompare, vtypes, vtelescope, veqappr, veqwhnf, vrigid, vneutral, vblock, vframes, vargs; cbn; reflexivity).
  exact E. exact I. Qed.

End S.

(** Control: [Fail] catches a computing equation. *)
Goal Nat.add 1 1 = 2. Proof. Fail Fail reflexivity. Fail Fail (cbn; reflexivity). reflexivity. Qed.
End Probe.
