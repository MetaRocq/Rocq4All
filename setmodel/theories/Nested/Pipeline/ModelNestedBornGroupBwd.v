(* Distributed under the terms of the MIT license. *)
(** * The born group on the model side, part 2 (run 237)

    Continues [ModelNestedBornJoint.v] (run 236):
    - G2 ([born_orig_cstep], [born_group_orig_step]): the original-node
      bridge.  A member of the born inductive of a group is, after one
      τ step of the original body, a constructor of the born declaration
      read as a container, whose recursive fields are again members and
      whose born-linked fields carry their τ point ([jlinks]).
    - G1 ([group_kcont_agree], [group_real_T]): a later step whose key
      containers are those of a group (same names and instances, parameters
      equal to the group's at a parameter map [β], captures through [σ])
      reads the group's realization.
    - The four-case link [blink_rg] (the ranked link [blink_r] plus a
      group link between keys of one strongly connected set [inS]) and the
      group version of the backward realization [born_copy_bwd_rg].

    Nothing here is used by a gate.  No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelWfRec ModelGlobal ModelInductive.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelNestedNewInd
  ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedBornTau ModelNestedBornReal ModelNestedBornRealBwd
  ModelNestedBornCorrR ModelNestedBornJoint.

Module ModelNestedBornGroupBwd (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornJoint.ModelNestedBornJoint Z C.
Import L.
Import Tau.
Import TauCopy.
Import BornReal.
Import TauGenv.
Set Default Goal Selector "!".

(** * G2: the original-node bridge.

    The born declaration [cmd] (name [kn], all bodies selected) is read as
    a container whose "copies" are the original bodies of the translated
    block [mt] ([seq 0 nb]: body [b] is its own copy, no capture).  The
    τ relation is the one of the frozen snapshot [gt]; one τ step is moved
    to the current genv [g] by [tstep] (the snapshot and [g] agree on the
    fixed fields and parameters of [mt]: a hypothesis, discharged where the
    agreement of the two genvs is known).  The field correspondence
    [corr] (born declaration vs original bodies, links [frec]) is the
    per-step certificate, taken as a hypothesis. *)
Section OrigBridge.
Context {cf : checker_flags} (g gt : genv) (kn : kername) (cmd : mutual_inductive_body)
 (shc : iblock_shape cmd xpredT)
 (tg : kername) (mt : mutual_inductive_body) (sht : iblock_shape mt xpredT)
 (caps : nat -> nat) (nb : nat) (caps0 : forall j, j < nb -> caps j = 0)
 (u : Instance.t) (v : valuation) (Ks Bs : list ZFSet)
 (frec : nat -> list ZFSet -> ZFSet -> SProp).
Let trelt := tau_rel gt tg mt xpredT caps u v Bs.

Context
 (tstep : forall P p, tau_operator gt tg mt xpredT caps u v Bs P p -> tau_operator g tg mt xpredT caps u v Bs P p)
 (hfrec : forall j Is a a' X, frec j Is X -> trelt (j,(Is,(a,a'))) -> a' ∈ X)
 (corr : TauCopy.bblocks_corr g kn cmd xpredT tg mt xpredT v u u (seq 0 nb) 0 Ks Bs [] frec).

Lemma seq0_nth b j : nth_error (seq 0 nb) b = Some j -> j = b /\ b < nb.
Proof.
 intro e. have lt : b < #|seq 0 nb| by (apply nth_error_Some; rw e; discriminate).
 rw length_seq in lt. rw nth_error_seq in e. destruct (Nat.ltb_spec b nb) as [l|l]; [|lia].
 injection e as <-. split; [lia|exact l].
Qed.

(** The τ point of a linked node. *)
Definition orig_qn (j : nat) (Is : list ZFSet) (a' : ZFSet) : SProp := exS ZFSet (fun x => trelt (j,(Is,(x,a')))).

(** One τ step of an original node, read as a step of the born
    declaration ([joint_cstep]: the container decomposition; recursive
    fields satisfy any [Pc] that holds at the τ points of the original
    bodies; born-linked fields at their τ point). *)
Theorem born_orig_cstep (Pc : nested_pred (nat * (list ZFSet * ZFSet))) :
 (forall b Is a a', b < nb -> trelt (b,(Is,(a,a'))) -> Pc (b,(Is,a'))) ->
 forall b Is x y, b < nb -> trelt (b,(Is,(x,y))) ->
 joint_cstep g kn cmd xpredT tg mt xpredT v u 0 Ks frec Pc orig_qn b b Is y.
Proof.
 intros hpc b Is x y lt r.
 have st := tstep _ _ (nested_lfp_unfold _ (tau_operator_mono gt tg mt xpredT caps u v Bs) _ r).
 refine (bkey_joint_step g kn cmd xpredT shc tg mt xpredT sht v u u caps (seq 0 nb) 0 Ks Bs [] _ eq_refl frec
   trelt Pc orig_qn _ hfrec _ corr b Is x y b Is st _ (eqS_refl _)).
 - intros b0 j0 e. destruct (seq0_nth b0 j0 e) as [-> l]. exact (caps0 b0 l).
 - intros j0 Is0 a a' h b0 Is1 e eI. destruct (seq0_nth b0 j0 e) as [-> l].
   exact (hpc b0 Is1 a a' l (transpS (fun l => trelt (b0,(l,(a,a')))) eI h)).
 - intros j0 Is0 a a' h. exists a. exact h.
 - rw nth_error_seq. destruct (Nat.ltb_spec b nb) as [_|l]; [reflexivity|lia].
Qed.

(** Membership form (G2), through the alias of the born name
    ([born_group_field] part 1) and the introduction rule [tintro] of the
    τ-image of the snapshot. *)
Context (alias : forall j u' v' a, j < nb -> g.(g_ind) (mkInd kn j) u' v' a ≡ tau_ind gt tg mt caps j u' v' a)
 (Bs_length : #|Bs| = mt.(ind_npars))
 (tintro : forall j I x y, trelt (j,(I,(x,y))) -> y ∈ tau_img gt tg mt xpredT caps u v Bs j I).

Lemma orig_ind_img j Is : j < nb -> g.(g_ind) (mkInd kn j) u v (Bs ++ Is) ≡ tau_img gt tg mt xpredT caps u v Bs j Is.
Proof.
 intro lt. refine (trans (alias j u v _ lt) _). unfold tau_ind. rw -Bs_length firstn_app_len skipn_app_len. reflexivity.
Qed.

Definition orig_mem (p : nat * (list ZFSet * ZFSet)) : SProp :=
 p.2.2 ∈ g.(g_ind) (mkInd kn p.1) u v (Bs ++ p.2.1).

Theorem born_orig_step b Is y : b < nb -> y ∈ g.(g_ind) (mkInd kn b) u v (Bs ++ Is) ->
 joint_cstep g kn cmd xpredT tg mt xpredT v u 0 Ks frec orig_mem orig_qn b b Is y.
Proof.
 intros lt h. have h' := transpS (fun X => y ∈ X) (orig_ind_img b Is lt) h.
 destruct (timg_elim_sep gt tg mt xpredT caps u v Bs b Is y h') as [x r].
 refine (born_orig_cstep orig_mem _ b Is x y lt r).
 intros b0 Is0 a a' l r0. unfold orig_mem; cbn.
 exact (transpS (fun X => a' ∈ X) (sym (orig_ind_img b0 Is0 l)) (tintro _ _ _ _ r0)).
Qed.

Corollary born_orig_iblock b Is y : b < nb -> y ∈ g.(g_ind) (mkInd kn b) u v (Bs ++ Is) ->
 iblock_operator g kn cmd xpredT u v Ks orig_mem (b,(Is,y)).
Proof.
 intros lt h. exact (joint_cstep_iblock g kn cmd xpredT tg mt xpredT v u 0 Ks frec orig_mem orig_qn b b Is y
   (born_orig_step b Is y lt h)).
Qed.
End OrigBridge.

(** G2 for a born group of the fold: the alias is the group's field. The
    born declaration [cmd] of [bgr_kn G] (not stored in the record), its
    shape, the step transport [tstep], the original field correspondence
    [corr] and [tintro] are per-use-site hypotheses. *)
Theorem born_group_orig_step {cf : checker_flags} (P : kername -> bool) (g : genv) (G : born_group P g)
 (cmd : mutual_inductive_body) (shc : iblock_shape cmd xpredT) (sht : iblock_shape (bgr_mt G) xpredT)
 (caps0 : forall j, j < bgr_nb G -> bgr_caps G j = 0)
 (u : Instance.t) (v : valuation) (Ks Bs : list ZFSet) (frec : nat -> list ZFSet -> ZFSet -> SProp)
 (tstep : forall P p, tau_operator (bgr_gt G) (bgr_tg G) (bgr_mt G) xpredT (bgr_caps G) u v Bs P p ->
    tau_operator g (bgr_tg G) (bgr_mt G) xpredT (bgr_caps G) u v Bs P p)
 (hfrec : forall j Is a a' X, frec j Is X ->
    tau_rel (bgr_gt G) (bgr_tg G) (bgr_mt G) xpredT (bgr_caps G) u v Bs (j,(Is,(a,a'))) -> a' ∈ X)
 (corr : TauCopy.bblocks_corr g (bgr_kn G) cmd xpredT (bgr_tg G) (bgr_mt G) xpredT v u u (seq 0 (bgr_nb G)) 0 Ks Bs [] frec)
 (Bs_length : #|Bs| = (bgr_mt G).(ind_npars))
 (tintro : forall j I x y, tau_rel (bgr_gt G) (bgr_tg G) (bgr_mt G) xpredT (bgr_caps G) u v Bs (j,(I,(x,y))) ->
    y ∈ tau_img (bgr_gt G) (bgr_tg G) (bgr_mt G) xpredT (bgr_caps G) u v Bs j I)
 (b : nat) (Is : list ZFSet) (y : ZFSet) :
 b < bgr_nb G -> y ∈ g.(g_ind) (mkInd (bgr_kn G) b) u v (Bs ++ Is) ->
 iblock_operator g (bgr_kn G) cmd xpredT u v Ks (orig_mem g (bgr_kn G) u v Bs) (b,(Is,y)).
Proof.
 intros lt h. destruct (bgr_field P g G) as [al _].
 exact (born_orig_iblock g (bgr_gt G) (bgr_kn G) cmd shc (bgr_tg G) (bgr_mt G) sht (bgr_caps G) (bgr_nb G) caps0
   u v Ks Bs frec tstep hfrec corr al Bs_length tintro b Is y lt h).
Qed.

End ModelNestedBornGroupBwd.
