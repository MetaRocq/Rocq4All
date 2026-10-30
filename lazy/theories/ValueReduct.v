(* Distributed under the terms of the MIT license. *)
(** * ValueReduct.v — the reduct-form clauses of both engines (WP-U7f3a)

    [VGReduct]/[VGReductPlug]'s clauses read on the two engines' modules:
    [LazyValueReduct] over [ValueLazy.LazyValueM] (the lazy engine, δ off,
    [unfold1] = [VGUnfold1.vunfold1]; plus the diagonal
    [VGTree.vunfold1_d] that the fuel-free tree computes), and
    [EagerValueReduct] over [ValueEager.EagerValueM] (an eager program is a
    [VGInstance] program at δ on, [ValueTree.to_vg]; its [unfold1] never
    answers).  The witness of a value is [VGReduct.rwit] (at [to_vg P] for
    the eager engine); [rred] is [red1a*], [rred1] is [red1a+], both
    squashed.

    The fuel-free tree's op bodies are ONE text for both engines
    ([VGTree], dispatching on [pp_delta]); a measure over the tree can use
    [VGReduct]'s lemmas directly on [VGInstance.vprog] (generic in
    [vp_delta]), these modules restate them for consumers of the two
    [VALUE_ENGINE] instances.  Standalone lemmas: [VALUE_ENGINE] is not
    changed. *)

From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.Template Require Ast.
From MetaRocq.Lazy Require Import ValueSpec.
From MetaRocq.Lazy Require EngineSpec ValueRep VGInstance VGView VGPlugHolds VGTree ValueTree ValueInstance ValueWhnf
  ValueLazy ValueEager VGReduct VGReductPlug.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Module LazyValueReduct.
Module L := ValueLazy.LazyValueM.

Section S.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Hypothesis hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ.
Local Abbreviation spec_env := (L.spec_env (Σ := Σ) (declarations := declarations)).
Local Abbreviation holds := (@L.holds cf gc Σ declarations).

(** The witness of a value, and the order. *)
Definition wit (P : L.prog) (Γ : context) (v : L.value) (r : term) : Prop :=
  VGReduct.rwit (Σ := Σ) (declarations := declarations) P Γ v r.
Definition rred (Γ : context) (r r' : term) : Prop := VGReduct.rred (Σ := Σ) Γ r r'.
Definition rred1 (Γ : context) (r r' : term) : Prop := VGReduct.rred1 (Σ := Σ) Γ r r'.

Theorem wit_of_holds : spec_env -> forall P Γ v t, holds P Γ v t ->
  exists r, wit P Γ v r /\ ∥ ∑ B, cumulSpec0 typing Σ Γ Conv r t B ∥.
Proof. intros HS P Γ v t. rewrite L.holds_def. exact (VGReduct.rwit_of_holds HS). Qed.

Theorem wit_typed : forall P Γ v r, wit P Γ v r -> ∥ ∑ B, typing Σ Γ r B ∥.
Proof. intros P Γ v r. exact VGReduct.rwit_typed. Qed.

(** [whnf]: the forcing and every cofixpoint step. *)
Theorem whnf_red : spec_env -> forall n P Γ v r v',
  wit P Γ v r -> L.whnf n P v = Some v' -> exists r', wit P Γ v' r' /\ rred Γ r r'.
Proof. intros HS n P Γ v r v'. exact (VGReduct.whnf_red HS n P Γ v r v'). Qed.

(** [apply]: a reduct of the application of the witnesses. *)
Theorem apply_red : spec_env -> forall n P Γ f args A v vs v',
  typing Σ Γ (mkApps f args) A -> wit P Γ v f ->
  Forall2 (fun v a => wit P Γ v a) vs (map aa_arg args) ->
  L.apply n P v vs = Some v' -> exists r', wit P Γ v' r' /\ rred Γ (mkApps f args) r'.
Proof. intros HS. exact (VGReduct.apply_red HS hNorm). Qed.

(** [unfold1] ([VGUnfold1.vunfold1]): a reduct; strict on a flex view
    (the only place [veqwhnf] calls it); its answer is settled. *)
Theorem unfold1_red : spec_env -> forall n P Γ v r v',
  wit P Γ v r -> L.unfold1 n P v = Some (Some v') -> exists r', wit P Γ v' r' /\ rred Γ r r'.
Proof. intros HS n P Γ v r v'. exact (VGReduct.vunfold1_red HS n P Γ v r v'). Qed.

Theorem unfold1_red_flex : spec_env -> forall n P Γ v r v',
  wit P Γ v r -> VGReduct.flex_vhead (fst (L.view P v)) = true ->
  L.unfold1 n P v = Some (Some v') -> exists r', wit P Γ v' r' /\ rred1 Γ r r'.
Proof.
  intros HS n P Γ v r v' Hr Hf. exact (VGReduct.vunfold1_red1 HS n P Γ v r v' Hr (VGReduct.upath_vview P v Hf)).
Qed.

Theorem unfold1_settled : forall n P v v', L.unfold1 n P v = Some (Some v') -> forall m, L.unfold1 m P v' = Some None.
Proof. exact VGReduct.vunfold1_settled. Qed.

(** The diagonal [unfold1] of the fuel-free tree ([VGTree.vunfold1_d],
    U7c's [unfold1_fuel_lazy], U7d's [TLD]). *)
Theorem unfold1_d_red : spec_env -> forall n P Γ v r v',
  wit P Γ v r -> VGTree.vunfold1_d n P v = Some (Some v') -> exists r', wit P Γ v' r' /\ rred Γ r r'.
Proof. intros HS n P Γ v r v'. exact (VGReduct.vunfold1_d_red HS n P Γ v r v'). Qed.

Theorem unfold1_d_red_flex : spec_env -> forall n P Γ v r v',
  wit P Γ v r -> VGReduct.flex_vhead (fst (L.view P v)) = true ->
  VGTree.vunfold1_d n P v = Some (Some v') -> exists r', wit P Γ v' r' /\ rred1 Γ r r'.
Proof.
  intros HS n P Γ v r v' Hr Hf. exact (VGReduct.vunfold1_d_red1 HS n P Γ v r v' Hr (VGReduct.upath_vview P v Hf)).
Qed.

Theorem unfold1_d_settled : forall n P v v', VGTree.vunfold1_d n P v = Some (Some v') ->
  forall m, VGTree.vunfold1_d (S m) P v' = Some None.
Proof. exact VGReduct.vunfold1_d_settled. Qed.

(** [plug]: a reduct of the frames around the witness (frames read on
    witnesses, [VGReductPlug.rframes_of]; every frame of a held weak
    head's view is good, [view_frames_ok]). *)
Theorem view_frames_ok : spec_env -> forall n P Γ v t h K,
  holds P Γ v t -> L.whnf n P v = Some v -> L.view P v = (h, K) ->
  Forall (VGPlugHolds.vframe_ok (declarations := declarations) P Γ) K.
Proof. intros HS n P Γ v t h K. rewrite L.holds_def. exact (VGPlugHolds.view_frames_ok HS n P Γ v t h K). Qed.

Theorem plug_red : spec_env -> forall n P Γ K x t (D : VGReductPlug.rframes_of (Σ := Σ) (declarations := declarations) P Γ x K t) A h v',
  Forall (VGPlugHolds.vframe_ok (declarations := declarations) P Γ) K -> typing Σ Γ t A ->
  wit P Γ h x -> L.plug n P K h = Some v' -> exists r', wit P Γ v' r' /\ rred Γ t r'.
Proof. intros HS n P Γ. exact (VGReductPlug.plug_red HS hNorm n P Γ). Qed.

End S.
End LazyValueReduct.

Module EagerValueReduct.
Module E := ValueEager.EagerValueM.

Section S.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.
Hypothesis hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ.
Local Abbreviation spec_env := (E.spec_env (Σ := Σ) (declarations := declarations)).
Local Abbreviation holds := (@E.holds cf gc Σ declarations).

(** The witness of an eager value: at the program read as a [VGInstance]
    program at δ on. *)
Definition wit (P : E.prog) (Γ : context) (v : E.value) (r : term) : Prop :=
  VGReduct.rwit (Σ := Σ) (declarations := declarations) (ValueTree.to_vg P) Γ v r.
Definition rred (Γ : context) (r r' : term) : Prop := VGReduct.rred (Σ := Σ) Γ r r'.
Definition rred1 (Γ : context) (r r' : term) : Prop := VGReduct.rred1 (Σ := Σ) Γ r r'.

Lemma holds_vg P Γ v t : holds P Γ v t -> VGInstance.vholds Σ declarations (ValueTree.to_vg P) Γ v t.
Proof. rewrite E.holds_def. exact id. Qed.

Theorem wit_of_holds : spec_env -> forall P Γ v t, holds P Γ v t ->
  exists r, wit P Γ v r /\ ∥ ∑ B, cumulSpec0 typing Σ Γ Conv r t B ∥.
Proof. intros HS P Γ v t Hh. exact (VGReduct.rwit_of_holds HS (holds_vg P Γ v t Hh)). Qed.

Theorem wit_typed : forall P Γ v r, wit P Γ v r -> ∥ ∑ B, typing Σ Γ r B ∥.
Proof. intros P Γ v r. exact VGReduct.rwit_typed. Qed.

Theorem whnf_red : spec_env -> forall n P Γ v r v',
  wit P Γ v r -> E.whnf n P v = Some v' -> exists r', wit P Γ v' r' /\ rred Γ r r'.
Proof.
  intros HS n P Γ v r v' Hr Ew. unfold E.whnf in Ew. rewrite ValueTree.vwhnfc_to_vg in Ew.
  exact (VGReduct.whnf_red HS n _ Γ v r v' Hr Ew).
Qed.

Theorem apply_red : spec_env -> forall n P Γ f args A v vs v',
  typing Σ Γ (mkApps f args) A -> wit P Γ v f ->
  Forall2 (fun v a => wit P Γ v a) vs (map aa_arg args) ->
  E.apply n P v vs = Some v' -> exists r', wit P Γ v' r' /\ rred Γ (mkApps f args) r'.
Proof.
  intros HS n P Γ f args A v vs v' ht Hv Hvs Ea. unfold E.apply in Ea. rewrite ValueTree.vapply_to_vg in Ea.
  exact (VGReduct.apply_red HS hNorm n _ Γ f args A v vs v' ht Hv Hvs Ea).
Qed.

(** The eager [unfold1] never answers a value (δ is on: nothing to
    unfold), so it needs no reduct clause. *)
Theorem unfold1_none : forall n P v v', E.unfold1 n P v <> Some (Some v').
Proof. intros n P v v'. discriminate. Qed.

Theorem view_frames_ok : spec_env -> forall n P Γ v t h K,
  holds P Γ v t -> E.whnf n P v = Some v -> E.view P v = (h, K) ->
  Forall (VGPlugHolds.vframe_ok (declarations := declarations) (ValueTree.to_vg P) Γ) K.
Proof.
  intros HS n P Γ v t h K Hh Ew Hv. unfold E.whnf in Ew. rewrite ValueTree.vwhnfc_to_vg in Ew.
  exact (VGPlugHolds.view_frames_ok HS n _ Γ v t h K (holds_vg P Γ v t Hh) Ew Hv).
Qed.

Theorem plug_red : spec_env -> forall n P Γ K x t
  (D : VGReductPlug.rframes_of (Σ := Σ) (declarations := declarations) (ValueTree.to_vg P) Γ x K t) A h v',
  Forall (VGPlugHolds.vframe_ok (declarations := declarations) (ValueTree.to_vg P) Γ) K -> typing Σ Γ t A ->
  wit P Γ h x -> E.plug n P K h = Some v' -> exists r', wit P Γ v' r' /\ rred Γ t r'.
Proof.
  intros HS n P Γ K x t D A h v' Hok ht Hh Ep. unfold E.plug in Ep. rewrite ValueTree.vplug_to_vg in Ep.
  exact (VGReductPlug.plug_red HS hNorm n _ Γ K x t D A h v' Hok ht Hh Ep).
Qed.

End S.
End EagerValueReduct.
