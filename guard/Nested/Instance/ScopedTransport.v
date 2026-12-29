(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuard
  PCUICGuardObligations PCUICGuardCorrectSpec PCUICNamelessDef PCUICInstDef
  PCUICSigmaCalculus PCUICUnivSubst PCUICEquality.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.ElimGuard Require Import PCUICFixElimGuardCorrect.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelPCUICLemmas ModelNameless ScopedDescent ScopedFold.

(** Pull a transformed block's equations back to its certified source.
    Both sides use the final global interpretation. In particular no
    interpretation of temporary arities is needed for the source. *)
Module ScopedTransport (Import Z : IZFU) (Import D : ScopedFold.FoldBase Z).
Module N := ModelNamelessF Z D.
Import L.
Set Default Goal Selector "!".

Section Blocks.
Context (g : genv).
Record system := equations_of {
  count : nat;
  types : list ZFSet;
  bodies : list (list ZFSet -> ZFSet)
}.
Definition equations v γ mf := equations_of #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf).
Definition solves P := fix_sol (count P) (types P) (bodies P).
Definition same P Q :=
  count P ≡ count Q ∧ types P ≡ types Q ∧
  forall k vals, nth k (bodies P) (fun _ => ∅) vals ≡ nth k (bodies Q) (fun _ => ∅) vals.

Lemma identical P : same P P.
Proof. repeat split; intros; reflexivity. Qed.

Lemma reverse P Q : same P Q -> same Q P.
Proof. intros [n [ty bd]]. exact (mkAndS (sym n) (mkAndS (sym ty) (fun k l => sym (bd k l)))). Qed.

Lemma compose P Q R : same P Q -> same Q R -> same P R.
Proof.
  intros [n [ty bd]] [m [ty' bd']].
  exact (mkAndS (trans n m) (mkAndS (trans ty ty') (fun k l => trans (bd k l) (bd' k l)))).
Qed.

Lemma mapped v γ w δ mf (f : def sort term -> def sort term) :
  (forall d, interp g v γ (dtype (f d)) ≡ interp g w δ (dtype d)) ->
  (forall d vals, interp g v (ctx_env #|mf| vals γ) (dbody (f d)) ≡
                  interp g w (ctx_env #|mf| vals δ) (dbody d)) ->
  same (equations v γ (map f mf)) (equations w δ mf).
Proof.
  intros tys bods.
  assert (et : fix_tys g v γ (map f mf) ≡ fix_tys g w δ mf).
  { unfold fix_tys. rw map_map. apply map_eqS.
    apply All_refl. intro d. constructor. apply tys. }
  assert (eb : forall k vals,
    nth k (fix_bods g v γ (map f mf)) (fun _ => ∅) vals ≡
    nth k (fix_bods g w δ mf) (fun _ => ∅) vals).
  { unfold fix_bods. rw length_map map_map. apply nth_map_fun_ext.
    apply All_refl. intro d. constructor. apply bods. }
  unfold equations. rw length_map. exact (mkAndS (eqS_refl _) (mkAndS et eb)).
Qed.

Lemma anonymous v γ mf : same (equations v γ (map (map_def_anon nl nl) mf)) (equations v γ mf).
Proof.
  apply mapped.
  - intro d. destruct (N.interp_nl_box g v (dtype d)) as [e]. apply e.
  - intros d vals. destruct (N.interp_nl_box g v (dbody d)) as [e]. apply e.
Qed.

Inductive revalued : valuation -> valuation -> SProp :=
| unchanged v : revalued v v
| specialized v u w : revalued (subst_instance_valuation u v) w -> revalued v w.


(** Track the image of an ambient term along the same substitutions as
    the block. Global extensions and arity completion change neither. *)
Inductive carries (mf : mfixpoint) (t : term) : mfixpoint -> term -> Prop :=
| start : carries mf t mf t
| raise_types m a m' : carries mf t m a -> raised_mfix m m' -> carries mf t m' a
| rename m a m' : carries mf t m a ->
    map (map_def_anon nl nl) m = map (map_def_anon nl nl) m' -> carries mf t m' a
| specialization m a u : carries mf t m a ->
    carries mf t (subst_instance_mfix m u) (subst_instance u a)
| substitution m a σ : carries mf t m a ->
    carries mf t (inst_mfix m σ) (inst σ a).

Lemma family_carries Σ mf Σ' mf' t :
  ScopedDescent.family Fix Σ mf Σ' mf' -> exists a, carries mf t mf' a.
Proof.
  intro path. induction path as [|Σ' m Σ'' m' path [a ih] step].
  - exists t. constructor.
  - destruct step as [Σ' Σ'' m agree|Σ' kn md m decl|Σ' m m' raised|
        Σ' m m' k names|Σ' m u|Σ' m σ].
    + exists a. exact ih.
    + exists a. exact ih.
    + exists a. exact (raise_types _ _ _ _ _ ih raised).
    + have e := nl_upto_names_gen _ _ _ names.
      cbn [PCUICGuardSpecification.tFixCoFix nl] in e. injection e as e.
      exists a. exact (rename _ _ _ _ _ ih e).
    + eexists. exact (specialization _ _ _ _ u ih).
    + eexists. exact (substitution _ _ _ _ σ ih).
Qed.

Theorem pull_capture mf t mf' a :
  genv_ok g -> carries mf t mf' a ->
  forall v γ, exS valuation (fun w => exS (nat -> ZFSet) (fun δ =>
    revalued v w ∧ interp g v γ a ≡ interp g w δ t ∧
    same (equations v γ mf') (equations w δ mf))).
Proof.
  intros ok path. induction path as [|m a m' path ih raised|m a m' path ih names|
    m a u path ih|m a σ path ih]; intros v γ.
  - exists v, γ. split; [constructor|]. split; [reflexivity|]. apply identical.
  - destruct (ih v γ) as [w [δ [vw [e same0]]]].
    exists w, δ. split; [exact vw|]. split; [exact e|].
    refine (compose _ _ _ _ same0). unfold equations, fix_tys, fix_bods.
    have len : #|m| = #|m'| := Forall2_length raised.
    rw len (raised_mfix_map (fun d => interp g v γ (dtype d)) m m' (fun s d => eq_refl) raised)
      (raised_mfix_map (fun d vals => interp g v (ctx_env #|m'| vals γ) (dbody d))
        m m' (fun s d => eq_refl) raised).
    apply identical.
  - destruct (ih v γ) as [w [δ [vw [e same0]]]].
    exists w, δ. split; [exact vw|]. split; [exact e|].
    refine (compose _ _ _ _ same0).
    refine (compose _ _ _ (reverse _ _ (anonymous v γ m')) _). rw -names. apply anonymous.
  - destruct (ih (subst_instance_valuation u v) γ) as [w [δ [vw [e same0]]]].
    exists w, δ. split; [exact (specialized _ _ _ vw)|].
    split; [exact (trans (interp_subst_instance g v u a γ ok) e)|].
    refine (compose _ _ _ _ same0). apply mapped.
    + intro d. apply interp_subst_instance. exact ok.
    + intros d vals. apply interp_subst_instance. exact ok.
  - destruct (ih v (fun i => interp g v γ (σ i))) as [w [δ [vw [e same0]]]].
    exists w, δ. split; [exact vw|]. split; [exact (trans (interp_inst g v σ a γ) e)|].
    refine (compose _ _ _ _ same0). apply mapped.
    + intro d. apply interp_inst.
    + intros d vals. refine (trans (interp_inst g v _ (dbody d) _) _).
      apply interp_ext. intro i. apply interp_up.
Qed.

Theorem pull_family Σ mf Σ' mf' :
  genv_ok g -> ScopedDescent.family Fix Σ mf Σ' mf' ->
  forall v γ, exS valuation (fun w => exS (nat -> ZFSet) (fun δ =>
    revalued v w ∧ same (equations v γ mf') (equations w δ mf))).
Proof.
  intros ok path v γ. destruct (family_carries _ _ _ _ (tRel 0) path) as [a ha].
  destruct (pull_capture _ _ _ _ ok ha v γ) as [w [δ [vw [_ e]]]].
  exists w, δ. exact (mkAndS vw e).
Qed.

Lemma transfer P Q : same P Q ->
  exS (list ZFSet) (uniqueS (solves Q)) -> exS (list ZFSet) (uniqueS (solves P)).
Proof.
  destruct P as [n tys bods], Q as [m tys' bods'].
  intros [size [et eb]] [l [sol uniq]].
  cbn in size. destruct size. exists l. split.
  - exact (fix_sol_ext _ _ _ _ _ _ (sym et) (fun k vals => sym (eb k vals)) sol).
  - intros l' h. exact (uniq l' (fix_sol_ext _ _ _ _ _ _ et eb h)).
Qed.

Theorem family_solution Σ mf Σ' mf' v γ :
  genv_ok g -> ScopedDescent.family Fix Σ mf Σ' mf' ->
  (forall w δ, revalued v w -> same (equations v γ mf') (equations w δ mf) ->
    exS (list ZFSet) (uniqueS (solves (equations w δ mf)))) ->
  exS (list ZFSet) (uniqueS (solves (equations v γ mf'))).
Proof.
  intros ok path solve.
  destruct (pull_family _ _ _ _ ok path v γ) as [w [δ [vw e]]].
  exact (transfer _ _ e (solve w δ vw e)).
Qed.

(** A block without universe variables can be solved at the current
    valuation, even when the path interleaves universe and term
    substitutions. Only the local environment may change. *)
Theorem monomorphic_capture mf mf' i a v γ :
  genv_ok g -> carries mf (tRel i) mf' a ->
  (forall u, subst_instance_mfix mf u = mf) ->
  exS (nat -> ZFSet) (fun δ => interp g v γ a ≡ δ i ∧ same (equations v γ mf') (equations v δ mf)).
Proof.
  intros ok path closed.
  destruct (pull_capture _ _ _ _ ok path v γ) as [w [δ [vw [cap e]]]].
  exists δ. split; [exact cap|]. refine (compose _ _ _ e _).
  clear cap e. induction vw as [v|v u w vw ih].
  - apply identical.
  - refine (compose _ _ _ ih _).
    assert (q : same (equations v δ (subst_instance_mfix mf u))
                  (equations (subst_instance_valuation u v) δ mf)).
    { apply mapped; intros; apply interp_subst_instance; exact ok. }
    rw closed in q. exact (reverse _ _ q).
Qed.

(** Transfer the ordinary semantic body judgment, including when there
    is no known simultaneous assignment. No typing inversion of a
    substituted term and no well-formedness of the source are needed. *)
Definition maps P :=
  forall l, #|l| = count P ->
    (forall k, k < count P -> nth k l ∅ ∈ nth k (types P) ∅) ->
    forall k, k < count P ->
      nth k (bodies P) (fun _ => ∅) (List.rev l) ∈ nth k (types P) ∅.

Lemma pull_maps P Q : same P Q -> maps P -> maps Q.
Proof.
  destruct P as [n tys bods], Q as [m tys' bods'].
  unfold same, maps. cbn. intros [size [et eb]] typed.
  destruct size, et. intros l hl mem k hk.
  exact (transpS (fun z => z ∈ nth k tys ∅) (eb k _) (typed l hl mem k hk)).
Qed.

Lemma body_at v γ mf k vals (hk : k < #|mf|) :
  nth k (fix_bods g v γ mf) (fun _ => ∅) vals =
  interp g v (ctx_env #|mf| vals γ) (fdbody mf k).
Proof.
  unfold fdbody. destruct (nth_error mf k) as [d|] eqn:sel.
  - exact (nth_fix_bods g v γ mf k d vals sel).
  - apply nth_error_None in sel. exact (False_rect _ (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ hk sel))).
Qed.

Lemma ordinary_maps {cf : checker_flags} {gc : GuardChecker} Σ Γ mf
    (hp : @fix_prems cf gc Σ g Γ mf) v γ :
  satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
  maps (equations v γ mf).
Proof.
  intros hv hγ l len mem k hk. cbn [equations count bodies types] in *.
  rw (body_at _ _ _ _ _ hk) (nth_tys g v γ mf k hk).
  refine (ordinary_fix_bodies Σ g (fun Δ b U => @typing cf gc Σ Δ b U)
    Γ mf hp.2.2.2.1 v γ hv hγ l len _ k hk).
  intros i hi. rw -(nth_tys g v γ mf i hi). exact (mem i hi).
Qed.

Theorem certified_source {cf : checker_flags} {gc : GuardChecker} Σ Γ mf
    (hp : @fix_prems cf ScopedDescent.policy Σ g Γ mf)
    (env : guard_environment (cf:=cf) Σ g) v γ :
  satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
  (forall prefix ds original w δ,
    ScopedDescent.evidence Fix prefix ds original ->
    ScopedDescent.family Fix prefix original Σ.1 mf ->
    revalued v w -> same (equations v γ mf) (equations w δ original) ->
    maps (equations w δ original) ->
    exS (list ZFSet) (uniqueS (solves (equations w δ original)))) ->
  exS (list ZFSet) (uniqueS (solves (equations v γ mf))).
Proof.
  intros hv hγ solve. destruct hp.2.1 as [prefix [original [ds [_ [cert path]]]]].
  refine (family_solution _ _ _ _ v γ (ge_ok _ _ env) path _).
  intros w δ vw e. exact (solve _ _ _ _ _ cert path vw e
    (pull_maps _ _ e (ordinary_maps _ _ _ hp _ _ hv hγ))).
Qed.

End Blocks.
End ScopedTransport.
