(* Distributed under the terms of the MIT license. *)
(** Lift canonical child correspondence to equality of least fixed points.
    The family code keeps the argument count, hence cannot confuse
    different constructor indices. Values are passed through unchanged.
    The complete constructor-operator equation remains a premise: the local
    reconstruction equation alone does not exclude extra target indices. *)
From Stdlib Require Import ssreflect.
From MetaRocq.SetModel Require Import SetLogic SetTheory NestedFixedPoint
 NestedFixedPointEncoding ModelNestedFamilies ModelRecursive.
Module ModelNestedFamilyEncoding (Import Z : IZFU).
Include ModelRecursive.ModelRecursive Z.
Import L.
Module Families := ModelNestedFamilies.ModelNestedFamilies Z.
Set Default Goal Selector "!".
Definition nested_family_code (i : Families.nested_family_index) : ZFSet * ZFSet :=
 match i with (j,args,x) => (Families.nested_family_index_code j args,x) end.
Lemma nested_family_code_injective i i' : nested_family_code i ≡ nested_family_code i' -> i ≡ i'.
Proof.
 destruct i as [[j args] x], i' as [[k args'] y]. intro same.
 destruct (Families.nested_family_index_code_inj j k args args' (fequal (@fst _ _) same)) as [family arguments].
 exact (fequal2 (fun p v => (p,v)) (fequal2 (fun n vs => (n,vs)) family arguments)
   (fequal (@snd _ _) same)).
Qed.
Definition nested_encode_family (R : fam) : nested_pred (ZFSet * ZFSet) :=
 nested_push nested_family_code (Families.nested_pack_family R).
Lemma nested_encode_family_at R j args x :
 nested_encode_family R (Families.nested_family_index_code j args,x) ↔ R j args x.
Proof. exact (nested_pull_push nested_family_code (Families.nested_pack_family R)
 nested_family_code_injective (j,args,x)). Qed.

Lemma nested_encode_unpack (P : nested_pred Families.nested_family_index) ix :
 nested_encode_family (Families.nested_unpack_family P) ix ↔ nested_push nested_family_code P ix.
Proof.
 split; intros [[[j args] x] [index member]];
 exists (j,args,x); split; assumption.
Qed.
Lemma nested_family_operator_encoding (F : fam -> fam)
 (G : nested_pred (ZFSet * ZFSet) -> nested_pred (ZFSet * ZFSet))
 (Gmono : nested_mono G)
 (step : forall R ix, G (nested_encode_family R) ix ↔ nested_encode_family (F R) ix)
 P ix : G (nested_push nested_family_code P) ix ↔
 nested_push nested_family_code (Families.nested_family_operator F P) ix.
Proof.
 split.
 - intro member. apply (fstS (step (Families.nested_unpack_family P) ix)).
   refine (Gmono _ _ _ ix member). intros i h. exact (sndS (nested_encode_unpack P i) h).
 - intro member. refine (Gmono _ _ _ ix (sndS (step (Families.nested_unpack_family P) ix) member)).
   intros i h. exact (fstS (nested_encode_unpack P i) h).
Qed.

Theorem nested_family_fixedpoint_encoding (F : fam -> fam)
 (G : nested_pred (ZFSet * ZFSet) -> nested_pred (ZFSet * ZFSet))
 (Fmono : forall R R', fam_le R R' -> fam_le (F R) (F R'))
 (Gmono : nested_mono G)
 (step : forall R ix, G (nested_encode_family R) ix ↔ nested_encode_family (F R) ix)
 j args x : lfp_fam F j args x ↔ nested_lfp G (Families.nested_family_index_code j args,x).
Proof.
 have encoded := nested_encoding_lfp nested_family_code (Families.nested_family_operator F) G
   (Families.nested_existing_family_mono F Fmono) Gmono
   (nested_family_operator_encoding F G Gmono step)
   nested_family_code_injective (j,args,x).
 have source := Families.nested_existing_family_lfp F j args x.
 split.
 - intro member. exact (fstS encoded (fstS source member)).
 - intro member. exact (sndS source (sndS encoded member)).
Qed.

(** An existing small target interpretation supplies source fibres without
    recoding their inhabitants or increasing their universe. *)
Theorem nested_family_encoded_sets (F : fam -> fam)
 (G : nested_pred (ZFSet * ZFSet) -> nested_pred (ZFSet * ZFSet))
 (Fmono : forall R R', fam_le R R' -> fam_le (F R) (F R'))
 (Gmono : nested_mono G)
 (step : forall R ix, G (nested_encode_family R) ix ↔ nested_encode_family (F R) ix)
 (sets : ZFSet -> ZFSet)
 (members : forall i x, x ∈ sets i ↔ nested_lfp G (i,x))
 (levels : nat -> list ZFSet -> nat)
 (small : forall j args, sets (Families.nested_family_index_code j args) ∈ 𝕍 (levels j args)) :
 forall j args, sets (Families.nested_family_index_code j args) ∈ 𝕍 (levels j args) ∧
   (forall x, x ∈ sets (Families.nested_family_index_code j args) ↔ lfp_fam F j args x).
Proof.
 intros j args. split; [exact (small j args)|]. intro x.
 have equation := nested_family_fixedpoint_encoding F G Fmono Gmono step j args x.
 split.
 - intro member. exact (sndS equation (fstS (members _ _) member)).
 - intro member. exact (sndS (members _ _) (fstS equation member)).
Qed.
Definition nested_canonical_family_operator (F : fam -> fam) :=
 nested_encoded_operator nested_family_code (Families.nested_family_operator F).
Theorem nested_canonical_family_lfp (F : fam -> fam)
 (mono : forall R R', fam_le R R' -> fam_le (F R) (F R')) j args x :
 lfp_fam F j args x ↔ nested_lfp (nested_canonical_family_operator F)
   (Families.nested_family_index_code j args,x).
Proof.
 have source := Families.nested_existing_family_lfp F j args x.
 have encoded := nested_canonical_encoding_lfp nested_family_code nested_family_code_injective
   (Families.nested_family_operator F) (Families.nested_existing_family_mono F mono) (j,args,x).
 split.
 - intro member. exact (fstS encoded (fstS source member)).
 - intro member. exact (sndS source (sndS encoded member)).
Qed.
(** Local source/selected constructor equations now suffice. The target
    operator is built from G alone, and retains constructor values verbatim. *)
Definition nested_family_selected_operator
 (G : nested_pred (ZFSet * ZFSet) -> nested_pred (ZFSet * ZFSet)) :=
 nested_selected_encoding nested_family_code G.
Lemma nested_family_local_step (F : fam -> fam)
 (G : nested_pred (ZFSet * ZFSet) -> nested_pred (ZFSet * ZFSet))
 (mono : nested_mono G)
 (step : forall R j args x, F R j args x ↔
   G (nested_encode_family R) (Families.nested_family_index_code j args,x))
 P i : Families.nested_family_operator F P i ↔
 G (nested_push nested_family_code P) (nested_family_code i).
Proof.
 destruct i as [[j args] x]. split.
 - intro member. refine (mono _ _ _ _ (fstS (step (Families.nested_unpack_family P) j args x) member)).
   intros k hk. exact (fstS (nested_encode_unpack P k) hk).
 - intro member. apply (sndS (step (Families.nested_unpack_family P) j args x)).
   refine (mono _ _ _ _ member). intros k hk. exact (sndS (nested_encode_unpack P k) hk).
Qed.
Theorem nested_family_local_fixedpoint (F : fam -> fam)
 (G : nested_pred (ZFSet * ZFSet) -> nested_pred (ZFSet * ZFSet))
 (mono : nested_mono G)
 (step : forall R j args x, F R j args x ↔
   G (nested_encode_family R) (Families.nested_family_index_code j args,x))
 j args x : lfp_fam F j args x ↔ nested_lfp (nested_family_selected_operator G)
   (Families.nested_family_index_code j args,x).
Proof.
 have source := Families.nested_existing_family_lfp F j args x.
 have encoded := nested_local_encoding_lfp nested_family_code nested_family_code_injective G mono
   (Families.nested_family_operator F) (nested_family_local_step F G mono step) (j,args,x).
 split.
 - intro member. exact (fstS encoded (fstS source member)).
 - intro member. exact (sndS source (sndS encoded member)).
Qed.
Corollary nested_family_local_monotonicity (F : fam -> fam)
 (G : nested_pred (ZFSet * ZFSet) -> nested_pred (ZFSet * ZFSet))
 (mono : nested_mono G)
 (step : forall R j args x, F R j args x ↔
   G (nested_encode_family R) (Families.nested_family_index_code j args,x)) :
 forall R R', fam_le R R' -> fam_le (F R) (F R').
Proof.
 intros R R' included j args x member. apply (sndS (step R' j args x)).
 refine (mono _ _ _ _ (fstS (step R j args x) member)).
 apply nested_push_mono. intros [[k vs] a] ha. exact (included k vs a ha).
Qed.
Theorem nested_family_local_sets (F : fam -> fam)
 (G : nested_pred (ZFSet * ZFSet) -> nested_pred (ZFSet * ZFSet))
 (mono : nested_mono G)
 (step : forall R j args x, F R j args x ↔
   G (nested_encode_family R) (Families.nested_family_index_code j args,x))
 (sets : ZFSet -> ZFSet)
 (members : forall i x, x ∈ sets i ↔ nested_lfp (nested_family_selected_operator G) (i,x))
 (levels : nat -> list ZFSet -> nat)
 (small : forall j args, sets (Families.nested_family_index_code j args) ∈ 𝕍 (levels j args)) :
 forall j args, sets (Families.nested_family_index_code j args) ∈ 𝕍 (levels j args) ∧
 (forall x, x ∈ sets (Families.nested_family_index_code j args) ↔ lfp_fam F j args x).
Proof.
 intros j args. split; [exact (small j args)|]. intro x.
 have equation := nested_family_local_fixedpoint F G mono step j args x.
 split.
 - intro member. exact (sndS equation (fstS (members _ _) member)).
 - intro member. exact (sndS (members _ _) (fstS equation member)).
Qed.
(** A closed small signature bound suffices to construct the source sets;
    no target fixed-point membership equation or source monotonicity is assumed. *)
Theorem nested_family_local_model (F : fam -> fam)
 (G : nested_pred (ZFSet * ZFSet) -> nested_pred (ZFSet * ZFSet))
 (mono : nested_mono G)
 (step : forall R j args x, F R j args x ↔
   G (nested_encode_family R) (Families.nested_family_index_code j args,x))
 (bound : ZFSet -> ZFSet)
 (closed : forall i x, G (fun ix => snd ix ∈ bound (fst ix)) (i,x) -> x ∈ bound i)
 (levels : nat -> list ZFSet -> nat)
 (small : forall j args, bound (Families.nested_family_index_code j args) ∈ 𝕍 (levels j args)) :
 exS (nat -> list ZFSet -> ZFSet) (fun source => forall j args,
 source j args ∈ 𝕍 (levels j args) ∧ (forall x, x ∈ source j args ↔ lfp_fam F j args x)).
Proof.
 exists (fun j args => ZFcomp (bound (Families.nested_family_index_code j args)) (lfp_fam F j args)).
 intros j args. split.
 - apply setComp_sorting, small.
 - intro x. split.
   + intro member. exact (sndS (fstS (ZFincomp _ _ _) member)).
   + intro member. apply ZFincomp. split; [|exact member].
     refine (nested_selected_encoding_bounded nested_family_code G mono
       (fun ix => snd ix ∈ bound (fst ix)) _ (Families.nested_family_index_code j args,x) _).
     * intros [i a] ha. exact (closed i a ha).
     * exact (fstS (nested_family_local_fixedpoint F G mono step j args x) member).
Qed.
Section LocalModelLaws.
Context (F : fam -> fam)
 (G : nested_pred (ZFSet * ZFSet) -> nested_pred (ZFSet * ZFSet))
 (mono : nested_mono G)
 (step : forall R j args x, F R j args x ↔
   G (nested_encode_family R) (Families.nested_family_index_code j args,x))
 (source : nat -> list ZFSet -> ZFSet)
 (members : forall j args x, x ∈ source j args ↔ lfp_fam F j args x).
Let source_mono := nested_family_local_monotonicity F G mono step.
Theorem nested_family_local_unfold j args x :
 x ∈ source j args ↔ F (fun k vs a => a ∈ source k vs) j args x.
Proof.
 split.
 - intro member. refine (source_mono _ _ _ j args x
     (lfp_unfold F source_mono j args x (fstS (members j args x) member))).
   intros k vs a ha. exact (sndS (members k vs a) ha).
 - intro member. apply (sndS (members j args x)), (lfp_closed F source_mono).
   refine (source_mono _ _ _ j args x member).
   intros k vs a ha. exact (fstS (members k vs a) ha).
Qed.
Theorem nested_family_local_induction (P : fam) :
 fam_le (F (fun j args x => x ∈ source j args ∧ P j args x)) P ->
 fam_le (fun j args x => x ∈ source j args) P.
Proof.
 intros closed j args x member.
 refine (lfp_ind F source_mono P _ j args x (fstS (members j args x) member)).
 intros k vs a ha. apply closed.
 refine (source_mono _ _ _ k vs a ha). intros l ws b [hb pb].
 split; [exact (sndS (members l ws b) hb)|exact pb].
Qed.
End LocalModelLaws.
End ModelNestedFamilyEncoding.
