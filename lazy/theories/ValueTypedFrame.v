(* Distributed under the terms of the MIT license. *)
(** * ValueTypedFrame.v — [rredc] under the eliminator frames (packet W3rc)

    [ValueTypedChain.rredc] carries a [reds_a] chain and, at every type of the source, the target's
    typing and the conversion.  The chain half is closed under any red1a congruence; the conversion
    half is not, by itself: the type of a frame may depend on its hole (the case's motive, the
    projection's type, an application's codomain).  Here it is closed under the four frames of a
    view's eliminator spine ([ValueTreeDomain.xframes_of]: application head, application argument,
    projection, case scrutinee), by typing the frame with a hole.

    - [conv_hole]: a term [H] typed under a hole of type [A], and [y ⇝ z] at [A], gives
      [H{y} ≡ H{z}] at any type of [H{y}] — [PCUICSubstCongr.typing_subst_congr_list] (the
      one-hole substitution congruence, as [conv_subst0]) and type uniqueness
      ([PCUICNormalSound.conversion_retype]);
    - [rredc_hole]: hence [rredc] is closed under a frame with a typed hole;
    - [rredc_app_l], [rredc_mkApps_l], [rredc_app_r], [rredc_proj], [rredc_case]: the four frames,
      the hole typed by inversion ([PCUICNormalSound.inversion_App_parts]) and weakening, and by
      [ValueTypedPlug.type_proj_abstract] / [type_case_abstract] (W3h-0).

    No step is typed along the chain: the target's typing comes from the conversion half of the
    hole's [rredc], so no [GuardRed1Stable] (the [Red1aKTyping.red1a_k_cumul] path this replaces in
    [ValueTreeDomain]). *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICLiftSubst
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp PCUICSubstCongr.
From MetaRocq.PCUIC.Conversion Require PCUICNormalSound.
From MetaRocq.Lazy Require Import LazyGuard Red1aNb ValueTyped ValueTypedChain ValueTypedPlug.
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Frame.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Local Notation conv Γ t u A := (cumulSpec0 typing Σ Γ Conv t u A).
Local Abbreviation rredc := (rredc (Σ := Σ)).

Lemma subst_lift1 z k t : subst [z] k (lift 1 k t) = t.
Proof. exact (simpl_subst_k [z] t k 1 eq_refl). Qed.

Lemma subst_rel0 z : (tRel 0) {0 := z} = z.
Proof. unfold subst1. cbn [subst Nat.leb Nat.sub nth_error]. apply lift0_id. Qed.

(** A hole binder at the hole type's own sort. *)
Definition hole_name (s : sort) : aname := mkBindAnn nAnon (relevance_of_sort s).

(** The one-hole substitution congruence, read at any type of the source. *)
Lemma conv_hole {Γ na sA A H B y z T} :
  Σ ;;; Γ ,, vass na sA A |- H : B -> Σ ;;; Γ |- y : A -> rredc Γ y z ->
  Σ ;;; Γ |- H {0 := y} : T -> ∥ (Σ ;;; Γ |- H {0 := z} : T) × conv Γ (H {0 := y}) (H {0 := z}) T ∥.
Proof.
  intros hH hy rr hT. destruct (rredc_conv rr hy) as [[hz c]].
  pose proof (wfΓ := fst (All_local_env_tip (typing_wf_local hH))).
  assert (hsl : conv_subslet (Σ := Σ) Γ [y] [z] [vass na sA A]).
  { refine (conv_subslet_ass Γ [] [] [] na sA A y z (conv_subslet_nil Γ) _ _ _); rewrite !subst_empty; assumption. }
  pose proof (k := PCUICNormalSound.conversion_retype wfΣ (typing_subst_congr_list wfΓ hsl hH) hT).
  constructor. exact ((cumul_typing wfΣ _ _ _ _ _ k).2, k).
Qed.

(** A frame [F] whose every typing types it with a hole at the source [y]. *)
Definition hole_typed Γ (F : term -> term) (y : term) : Prop :=
  forall T, Σ ;;; Γ |- F y : T ->
    ∥ ∑ na sA A H B, (Σ ;;; Γ ,, vass na sA A |- H : B) × (Σ ;;; Γ |- y : A) × (forall x, H {0 := x} = F x) ∥.

Lemma rredc_hole {Γ y z} (F : term -> term) :
  (forall a b, EngineSpec.red1a Σ Γ a b -> EngineSpec.red1a Σ Γ (F a) (F b)) ->
  hole_typed Γ F y -> rredc Γ y z -> rredc Γ (F y) (F z).
Proof.
  intros hF ht rr. split.
  - destruct (proj1 rr) as [c]. clear ht rr. constructor.
    induction c as [t|t u w r _ IH]; [apply rs_refl|exact (rs_step _ _ _ (hF _ _ r) IH)].
  - intros T hT. destruct (ht T hT) as [(na & sA & A & H & B & hH & hy & e)].
    rewrite <- (e y) in hT. rewrite <- (e y), <- (e z). exact (conv_hole hH hy rr hT).
Qed.

(** The application head. *)
Lemma rredc_app_l {Γ na sA sB A B y z a} : rredc Γ y z ->
  rredc Γ (tApp na sA sB A B y a) (tApp na sA sB A B z a).
Proof.
  apply (rredc_hole (fun x => tApp na sA sB A B x a)); [intros ? ? r; exact (EngineSpec.ra_app_l _ _ _ _ _ _ _ _ _ _ r)|].
  intros T hT. pose proof (PCUICNormalSound.inversion_App_parts hT) as (_ & _ & hy & _).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hy) as [s hP].
  pose proof (wfΓ' := wf_local_hole (na := hole_name s) hP eq_refl).
  pose proof (lifted := weakening Σ Γ [vass (hole_name s) s (tProd na sA sB A B)] _ _ wfΣ wfΓ' hT).
  cbn [lift length] in lifted.
  pose proof (PCUICNormalSound.inversion_App_parts lifted) as (lt & hB & _ & ha).
  pose proof (r0 := type_Rel Σ _ 0 _ wfΓ' eq_refl). unfold vass in r0. cbn [decl_type lift] in r0.
  constructor. exists (hole_name s), s, (tProd na sA sB A B).
  exists (tApp na sA sB (lift 1 0 A) (lift 1 1 B) (tRel 0) (lift 1 0 a)). eexists.
  split; [exact (type_App _ _ _ _ _ _ _ _ _ lt hB r0 ha)|]. split; [exact hy|].
  intros x. unfold subst1. cbn [subst]. rewrite !subst_lift1. f_equal. exact (subst_rel0 x).
Qed.

Lemma rredc_mkApps_l {Γ} args {y z} : rredc Γ y z -> rredc Γ (mkApps y args) (mkApps z args).
Proof.
  induction args as [|a args IH] in y, z |- *; intros rr; [exact rr|]. cbn [mkApps].
  apply IH. unfold mkApp. exact (rredc_app_l rr).
Qed.

(** The application argument (a fixpoint frame). *)
Lemma rredc_app_r {Γ na sA sB A B f y z} : rredc Γ y z ->
  rredc Γ (tApp na sA sB A B f y) (tApp na sA sB A B f z).
Proof.
  apply (rredc_hole (fun x => tApp na sA sB A B f x)); [intros ? ? r; exact (EngineSpec.ra_app_r _ _ _ _ _ _ _ _ _ _ r)|].
  intros T hT. pose proof (PCUICNormalSound.inversion_App_parts hT) as (_ & _ & _ & hy).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hy) as [s hA].
  pose proof (wfΓ' := wf_local_hole (na := hole_name s) hA eq_refl).
  pose proof (lifted := weakening Σ Γ [vass (hole_name s) s A] _ _ wfΣ wfΓ' hT).
  cbn [lift length] in lifted.
  pose proof (PCUICNormalSound.inversion_App_parts lifted) as (lt & hB & hf & _).
  pose proof (r0 := type_Rel Σ _ 0 _ wfΓ' eq_refl). unfold vass in r0. cbn [decl_type] in r0.
  constructor. exists (hole_name s), s, A.
  exists (tApp na sA sB (lift 1 0 A) (lift 1 1 B) (lift 1 0 f) (tRel 0)). eexists.
  split; [exact (type_App _ _ _ _ _ _ _ _ _ lt hB hf r0)|]. split; [exact hy|].
  intros x. unfold subst1. cbn [subst]. rewrite !subst_lift1. f_equal. exact (subst_rel0 x).
Qed.

(** The projection. *)
Lemma rredc_proj {Γ p u pars s y z} : rredc Γ y z -> rredc Γ (tProj p u pars s y) (tProj p u pars s z).
Proof.
  apply (rredc_hole (fun x => tProj p u pars s x)); [intros ? ? r; exact (EngineSpec.ra_proj_c _ _ _ _ _ _ _ _ r)|].
  intros T hT. destruct (type_proj_abstract wfΣ hT) as (sA & hI & hy & ab).
  destruct (ab (hole_name sA) eq_refl) as [B hH].
  constructor. exists (hole_name sA), sA, (tInd p.(proj_ind) u pars), (tProj p u (map (lift0 1) pars) s (tRel 0)), B.
  split; [exact hH|]. split; [exact hy|].
  intros x. unfold subst1. cbn [subst]. rewrite map_map. f_equal; [|exact (subst_rel0 x)].
  rewrite <- (map_id pars) at 2. apply map_ext. intros t. apply subst_lift1.
Qed.

(** The case scrutinee. *)
Lemma rredc_case {Γ ci p brs y z} : rredc Γ y z -> rredc Γ (tCase ci p y brs) (tCase ci p z brs).
Proof.
  apply (rredc_hole (fun x => tCase ci p x brs)); [intros ? ? r; exact (EngineSpec.ra_case_scr _ _ _ _ _ _ _ r)|].
  intros T hT. destruct (type_case_abstract wfΣ hT) as (sA & hI & hy & ab).
  destruct (ab (hole_name sA) eq_refl) as [B hH].
  constructor. exists (hole_name sA), sA, (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))),
    (set_scrut (lift0 1 (tCase ci p y brs)) (tRel 0)), B.
  split; [exact hH|]. split; [exact hy|].
  intros x. pose proof (e := subst_lift1 x 0 (tCase ci p y brs)).
  unfold subst1. cbn [lift subst set_scrut] in e |- *. injection e as ep _ eb.
  rewrite ep, eb. f_equal. exact (subst_rel0 x).
Qed.

End Frame.
