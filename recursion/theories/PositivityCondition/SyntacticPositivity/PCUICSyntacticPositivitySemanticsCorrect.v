(* Distributed under the terms of the MIT license. *)
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity Require Import
  PCUICSyntacticPositivitySemantics PCUICSyntacticPositivityModelLemmas
  PCUICSyntacticPositivityCorrect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICGlobalEnv PCUICAst PCUICTyping PCUICAstUtils PCUICInduction
  PCUICSigmaCalculus PCUICLiftSubst PCUICCtxInst PCUICWeakeningEnv PCUICWeakeningEnvTyp
  PCUICReflect PCUICAlphaAdmissible PCUICTelescopeWf PCUICComparisonPositivity PCUICClosedTyp.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard PCUICStructuralGuardCorrect PCUICGuardCorrectProofs.
From MetaRocq.Recursion.GuardCondition.StructuralGuard Require Import PCUICStructuralGuardCertificates PCUICStructuralGuardModel.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetTheory ModelFix SetLogic ModelSets ModelInterp
  ModelTelescope ModelInductive ModelCase ModelSound ModelLeastFixedPoint ModelPCUICLemmas
  ModelW ModelRel ModelQuot ModelAxiomDefinitions ModelSemanticAxioms ModelSemanticConsistency.
From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Recursion.Specification Require Import ModelGuardSpecification
  ModelPositivitySpecification.
From MetaRocq.SetModel Require ModelEnvironment ModelSyntax.
From MetaRocq.SafeChecker Require Import PCUICPositivityPreservation PCUICNestedPositivityFreshness.

Import SyntacticModelCertificates.

(** The structural guard supplies solutions independently of how constructor
    positivity was checked. *)
Module SyntacticGuardCertificates (Import Z : IZFU).
Include PCUICStructuralGuardCertificates.StructuralGuardCertificates Z.
Import L.
Class SyntacticGuardSolutions {cf : checker_flags} (gc : GuardChecker)
    (pc : PositivityCriterion) : Type := {
  syntactic_guard_cofix : forall Σ Γ mfix, @cofix_guard gc Σ Γ mfix -> False;
  syntactic_guard_solution : forall (pst : @PositivityStable pc) Σ g Γ mfix,
    guard_environment Σ g -> @fix_prems cf gc Σ g Γ mfix ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v γ mfix) (fix_bods g v γ mfix))))
}.
End SyntacticGuardCertificates.

(** * Recursion correctness *)

Module ModelRecursionDefinitions (Import Z : IZFU).
Include ModelFix.ModelFix Z.
Module Pure := PCUICSyntacticPositivitySemantics.ModelRecursionDefinitions Z.
Import L.

(** ** Induction on the values of a block

    [rec_ih g kn u v w P cdecl E]: [P] holds of the value of each recursive
    argument of the constructor [cdecl] of a block [kn], at every tuple of
    the values of the argument's domains, at the indices of its conclusion,
    where the value there is in the block at the instance [u].  The
    arguments' values are [E]: the [q]-th declaration of [cstr_args] has
    the value [E q], and its type is read at [fun i => E (S q + i)]. *)
Definition rec_ih (g : genv) (kn : kername) (u : Instance.t) (v w : valuation)
    (P : nat -> list ZFSet -> ZFSet -> SProp) (cdecl : constructor_body) (E : nat -> ZFSet) : SProp := Pure.rec_ih g kn u v w P cdecl E.

(** The premise of the induction principle on the values of a block [kn]
    at the instance [u]: [P] holds of a constructor's value whose arguments
    fit, at the parameters and indices it has, as soon as it holds of the
    values of the constructor's recursive arguments. *)
Definition rec_step := Pure.rec_step.

Lemma rec_ih_spine_monotone : constructor_lifting_monotone Pure.rec_ih_spine.
Proof.
  intros g kn u v w P Q ctor E implication hypotheses.
  intros q dd ind' u' args' selected assumption shape block. cbn zeta. intros e domain member.
  apply implication.
  exact (hypotheses q dd ind' u' args' selected assumption shape block e domain member).
Qed.

Lemma products_view_dconcl t s Δ ind u args s' :
  PCUICRecursionSyntax.RecursionSyntax.decompose_prods t s =
    (Δ, tInd ind u args, s') ->
  dconcl t = tInd ind u args.
Proof.
  induction t in s, Δ, s' |- *; cbn; try discriminate.
  - destruct (PCUICRecursionSyntax.RecursionSyntax.decompose_prods t2 sB)
      as [[ctx head] sort] eqn:tail.
    intro view. replace head with (tInd ind u args) in tail by congruence.
    exact (IHt2 _ _ _ tail).
  - intro view. now inversion view.
Qed.

Lemma rec_ih_spine_implies_rec_ih g kn u v w P ctor E :
  Pure.rec_ih_spine g kn u v w P ctor E -> rec_ih g kn u v w P ctor E.
Proof.
  intros hypotheses q dd Δ ind' u' args' s' selected assumption view block e domain member.
  destruct (spine_products_observation g w dd.(decl_type) sProp Δ ind' u' args' s'
    (fun i => E (S q + i)) (E q) e view) as [henv hvalue].
  have head := products_view_dconcl _ _ _ _ _ _ _ view.
  have hdomain := dsetp_spine_products g w dd.(decl_type) sProp Δ ind' u' args' s'
    (fun i => E (S q + i)) view.
  change (P ind'.(inductive_ind)
    (map (interp g w (tenvn #|Δ| (fun i => E (S q + i)) e)) args')
    (uncn #|Δ| dd.(decl_type) (E q) e)).
  rw -henv -hvalue.
  apply (hypotheses q dd ind' u' args' selected assumption head block e).
  - exact (transpS (fun X => e ∈ X) (sym hdomain) domain).
  - change (unc dd.(decl_type) (E q) e ∈
      g.(g_ind) ind' u v (map (interp g w (denv g w dd.(decl_type) (fun i => E (S q + i)) e)) args')).
    now rw henv hvalue.
Qed.

Lemma rec_step_spine_of_rec_step g kn mib u v P :
  rec_step g kn mib u v P -> Pure.rec_step_spine g kn mib u v P.
Proof.
  intros product_step j idecl k ctor pv iv bs component constructor_at params_count params_typed fits ihs.
  apply (product_step j idecl k ctor pv iv bs component constructor_at params_count params_typed fits).
  exact (rec_ih_spine_implies_rec_ih _ _ _ _ _ _ _ _ ihs).
Qed.

End ModelRecursionDefinitions.

(** * Recursive correctness *)

(** * Recursive inductive types in the model

    A block whose constructors mention it denotes the least fixed point of
    the operator that sends an interpretation of the block's types to the
    sets of constructor values their telescopes admit under it.  The fixed
    point is taken impredicatively over predicates on (valuation, body,
    arguments, value), so no set of all arguments is needed; a fibre is cut
    out of a bound by comprehension.  The operator is monotone because the
    block occurs strictly positively in the types of its constructors. *)

Module SyntacticPositivityRecursive (Import Z : IZFU).
Include ModelSound.ModelSound Z.
Include ModelLeastFixedPoint.ModelLeastFixedPoint Z.
Module Pure := PCUICSyntacticPositivitySemantics.PCUICSyntacticPositivitySemantics Z.
Import L.

Set Default Goal Selector "!".

(** ** Structural semantic positivity

    [positive_field_certificate] reads block-free fields and recursive product/let spines.
    The shape restriction excludes general head reduction; harmless lets
    are handled using substitution and the existing semantic let rule. *)

(** ** Positive occurrences are monotone

    The genv a block's constructors are interpreted in, with the block's
    types read off a family [R].  Everything else is the genv [g0]. *)

Section Positive.
  Context (g0 : genv) (kn : kername) (bnd : nat -> ZFSet).

  Definition fib (R : fam) (j : nat) (args : list ZFSet) : ZFSet := Pure.fib bnd R j args.

  Definition gfam (R : fam) : genv := Pure.gfam g0 kn bnd R.

  Lemma fib_mono R R' j args : fam_le R R' -> fib R j args ⊂ fib R' j args.
  Proof.
    intros hR x hx. apply ZFincomp in hx. destruct hx as [hb hx].
    apply ZFincomp. split; [exact hb|exact (hR j args x hx)].
  Qed.

  Lemma gfam_agree R R' : genv_agree (fun c => negb (kn == c)) (gfam R) (gfam R').
  Proof.
    have fr : forall c, negb (kn == c) -> (c == kn) = false.
    { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
    split; [|split; [|split]]; intros *; cbn; try (intros; reflexivity).
    intros h. now rw (fr _ h).
  Qed.

  Lemma interp_gfam_noocc R R' v γ t :
    no_ind_occ kn t -> interp (gfam R) v γ t ≡ interp (gfam R') v γ t.
  Proof.
    intros h. apply (interp_genv_noocc (gfam R) (gfam R') v t γ kn); [|exact (gfam_agree R R')|exact h].
    intros; reflexivity.
  Qed.

  Lemma map_interp_gfam_noocc R R' v γ l :
    All (fun t => no_ind_occ kn t) l -> map (interp (gfam R) v γ) l ≡ map (interp (gfam R') v γ) l.
  Proof.
    induction 1 as [|t l ht _ IH]; [reflexivity|].
    exact (fequal2 (fun x y => x :: y) (interp_gfam_noocc R R' v γ t ht) IH).
  Qed.

  Lemma no_block_occ_noocc Γ t : is_true (no_block_occ kn Γ t) -> no_ind_occ kn t.
  Proof. unfold no_block_occ. intros h. rtoProp. assumption. Qed.

  (** A strictly positive argument type grows with the family. *)
  Lemma pos_arg_mono mdecl Γ t :
    positive_field_certificate kn mdecl Γ t ->
    forall R R', fam_le R R' -> forall v γ, interp (gfam R) v γ t ⊂ interp (gfam R') v γ t.
  Proof.
    induction 1 as [Γ ty hty|Γ l ind idecl hl hall hat|Γ na s b ty ty' T _ IH|Γ na sA sB ty ty' hty _ IH];
      intros R R' hR v γ x hx.
    - refine (transpS (fun X => x ∈ X) (interp_gfam_noocc R R' v γ ty _) hx).
      exact hty.
    - destruct hat as [hkn _]. cbn in hx |- *. rw hkn eqb_refl in hx |- *.
      apply (fib_mono R R' _ _ hR).
      refine (transpS (fun a => x ∈ fib R _ a) (map_interp_gfam_noocc R R' v γ l _) hx).
      eapply All_impl; [exact hall|]. intros t ht. exact ht.
    - cbn in hx |- *.
      refine (transpS (fun X => x ∈ X) (interp_subst0 _ _ _ _ _) _).
      apply (IH R R' hR v γ).
      exact (transpS (fun X => x ∈ X) (sym (interp_subst0 _ _ _ _ _)) hx).
    - have hA := interp_gfam_noocc R R' v γ ty hty.
      cbn in hx |- *. destruct (Sort.is_propositional sB).
      + apply ZFincomp in hx. destruct hx as [h1 h2]. apply ZFincomp. split; [exact h1|].
        intros a ha. apply (IH R R' hR v (scons a γ)).
        exact (h2 a (transpS (fun X => a ∈ X) (sym hA) ha)).
      + apply ZFincomp in hx. destruct hx as [h1 h2]. apply ZFincomp. split.
        * exact (transpS (fun X => x ∈ X ⇒ 𝕍 _) hA h1).
        * intros a ha. have ha' := transpS (fun X => a ∈ X) (sym hA) ha.
          refine (transpS (fun X => setAppArr X (𝕍 _) x a ∈ _) hA _).
          exact (IH R R' hR v (scons a γ) _ (h2 a ha')).
  Qed.
End Positive.

(** ** Positivity of a telescope

    The positivity of a constructor's type, read off as a telescope: every
    assumption's type is strictly positive once the [let]s before it are
    substituted, and so is the conclusion. *)

Section PosSem.
  Context (g0 : genv) (kn : kername) (bnd : nat -> ZFSet).
  Context (mdecl : mutual_inductive_body) (i : nat).

  Lemma subst_env0 g v b E : forall n, subst_env g v [b] 0 E n ≡ scons (interp g v E b) E n.
  Proof.
    intros n. refine (trans (subst_env_single g v b 0 E n) _). refine (trans (ins_0 _ _ n) _).
    apply scons_ext; [|intros; reflexivity]. apply interp_ext. intros m. reflexivity.
  Qed.

  Lemma tsat_subst_tel g v b T E bs :
    tsat g v (subst_telescope [b] 0 T) E bs ↔ tsat g v T (scons (interp g v E b) E) bs.
  Proof.
    have e : subst_telescope [b] 0 T = map_tel (fun j => subst [b] (j + 0)) T by reflexivity.
    rw e. refine (bi_trans (fstS (map_tel_sem g v _ T _ _ bs (sem_shift_subst g v [b] 0 E))) _).
    split; apply tsat_ext; intros n; [|apply sym]; apply subst_env0.
  Qed.

  (** The values of the conclusion's arguments, past the [let]s substituted
      away, are the same as before. *)
  Lemma interp_subst_tel_concl g v b T E bs t :
    interp g v (tenv g v (subst_telescope [b] 0 T) E bs) (subst [b] #|T| t) ≡
    interp g v (tenv g v T (scons (interp g v E b) E) bs) t.
  Proof.
    have e : subst_telescope [b] 0 T = map_tel (fun j => subst [b] (j + 0)) T by reflexivity.
    refine (trans (interp_subst g v _ _ _ _) _). apply interp_ext. intros m.
    unfold subst_env. destruct (Nat.ltb_spec m #|T|) as [hm|hm].
    - rw e. refine (trans (sndS (map_tel_sem g v _ T _ _ bs (sem_shift_subst g v [b] 0 E)) m hm) _).
      apply tenv_ext. apply subst_env0.
    - cbn [length]. destruct (Nat.ltb_spec (m - #|T|) 1) as [h1|h1].
      + replace m with (#|T| + 0) by lia. replace (#|T| + 0 - #|T|) with 0 by lia.
        refine (trans _ (sym (tenv_shift g v T _ bs 0))). cbn.
        apply interp_ext. intros n.
        have hl : #|subst_telescope [b] 0 T| = #|T| by (rw e; unfold map_tel; now rw mapi_length).
        rw -hl. exact (tenv_shift g v _ E bs n).
      + replace m with (#|T| + S (m - #|T| - 1)) by lia.
        refine (trans _ (sym (tenv_shift g v T _ bs _))). cbn.
        replace (#|T| + S (m - #|T| - 1) - 1) with (#|T| + (m - #|T| - 1)) by lia.
        have hl : #|subst_telescope [b] 0 T| = #|T| by (rw e; unfold map_tel; now rw mapi_length).
        rw -{1}hl. exact (tenv_shift g v _ E bs _).
  Qed.

  Lemma constructor_telescope_certificate_mono T t :
    constructor_telescope_certificate kn mdecl i T t -> forall ind u l, t = tInd ind u l ->
    forall R R', fam_le R R' -> forall v γ bs,
      (tsat (gfam g0 kn bnd R) v T γ bs -> tsat (gfam g0 kn bnd R') v T γ bs) ∧
      map (interp (gfam g0 kn bnd R) v (tenv (gfam g0 kn bnd R) v T γ bs)) l ≡
      map (interp (gfam g0 kn bnd R') v (tenv (gfam g0 kn bnd R') v T γ bs)) l.
  Proof.
    induction 1 as [Σ0 Γ t hp|Γ d T t hb ha _ IH|d b T t hb free _ IH];
      intros ind u l -> R R' hR v γ bs.
    - split; [easy|]. cbn.
      have hl := hp ind u l eq_refl.
      apply map_interp_gfam_noocc.
      eapply All_impl; [exact hl|]. intros t ht. exact (no_block_occ_noocc _ _ _ (MRSquash.unbox ht)).
    - cbn. rw hb. destruct (IH ind u l eq_refl R R' hR v (scons (hd ∅ bs) γ) (tl bs)) as [h1 h2].
      split; [|exact h2]. intros [hx hs]. split; [|exact (h1 hs)].
      exact (pos_arg_mono g0 kn bnd mdecl Γ _ ha R R' hR v γ _ hx).
    - cbn. rw hb.
      destruct (IH ind u (map (subst [b] #|T|) l) eq_refl R R' hR v γ bs) as [h1 h2]. split.
      + intros h. apply (tsat_subst_tel _ v b T γ bs).
        apply h1. apply (tsat_subst_tel _ v b T γ bs). exact h.
      + assert (hc : forall g, map (interp g v (tenv g v (subst_telescope [b] 0 T) γ bs))
                                 (map (subst [b] #|T|) l) ≡
                            map (interp g v (tenv g v T (scons (interp g v γ b) γ) bs)) l).
        { intros g. rw map_map. clear h1 h2 IH. induction l as [|t l IHl]; [reflexivity|].
          exact (fequal2 (fun x y => x :: y) (interp_subst_tel_concl _ _ _ _ _ _ _) IHl). }
        exact (trans (sym (hc _)) (trans h2 (hc _))).
  Qed.
End PosSem.

(** ** Two interpretations of a block

    The same reasoning, for two global interpretations that agree on
    everything but the block, where the first's types of the block, at the
    block's own instance, are included in the second's.  This covers both a
    growing family and the comparison of the fixed point with the global
    interpretation it ends up in. *)

Section Pos2.
  Context (kn : kername) (mdecl : mutual_inductive_body) (g1 g2 : genv) (v : valuation).
  Context (hc : forall c u v', g1.(g_const) c u v' ≡ g2.(g_const) c u v').
  Context (ha : genv_agree (fun c => negb (kn == c)) g1 g2).
  Context (hk : forall ind args, ind.(inductive_mind) = kn ->
    g1.(g_ind) ind (abstract_ind_instance mdecl) v args ⊂
    g2.(g_ind) ind (abstract_ind_instance mdecl) v args).

  Lemma noocc_eq2 γ t : no_ind_occ kn t -> interp g1 v γ t ≡ interp g2 v γ t.
  Proof. intros h. exact (interp_genv_noocc g1 g2 v t γ kn hc ha h). Qed.

  Lemma map_noocc_eq2 γ l : All (fun t => no_ind_occ kn t) l ->
    map (interp g1 v γ) l ≡ map (interp g2 v γ) l.
  Proof.
    induction 1 as [|t l ht _ IH]; [reflexivity|].
    exact (fequal2 (fun x y => x :: y) (noocc_eq2 γ t ht) IH).
  Qed.

  Lemma pos_arg_sub2 Γ t :
    positive_field_certificate kn mdecl Γ t -> forall γ, interp g1 v γ t ⊂ interp g2 v γ t.
  Proof.
    induction 1 as [Γ ty hty|Γ l ind idecl hl hall hat|Γ na s b ty ty' T _ IH|Γ na sA sB ty ty' hty _ IH];
      intros γ x hx.
    - exact (transpS (fun X => x ∈ X) (noocc_eq2 γ ty hty) hx).
    - destruct hat as [hkn _]. cbn in hx |- *.
      apply (hk ind _ hkn).
      refine (transpS (fun a => x ∈ g_ind g1 ind _ v a) (map_noocc_eq2 γ l _) hx).
      eapply All_impl; [exact hall|]. intros t ht. exact ht.
    - cbn in hx |- *.
      refine (transpS (fun X => x ∈ X) (interp_subst0 _ _ _ _ _) _).
      apply (IH γ).
      exact (transpS (fun X => x ∈ X) (sym (interp_subst0 _ _ _ _ _)) hx).
    - have hA := noocc_eq2 γ ty hty.
      cbn in hx |- *. destruct (Sort.is_propositional sB).
      + apply ZFincomp in hx. destruct hx as [h1 h2]. apply ZFincomp. split; [exact h1|].
        intros a ha'. apply (IH (scons a γ)).
        exact (h2 a (transpS (fun X => a ∈ X) (sym hA) ha')).
      + apply ZFincomp in hx. destruct hx as [h1 h2]. apply ZFincomp. split.
        * exact (transpS (fun X => x ∈ X ⇒ 𝕍 _) hA h1).
        * intros a ha'. have ha'' := transpS (fun X => a ∈ X) (sym hA) ha'.
          refine (transpS (fun X => setAppArr X (𝕍 _) x a ∈ _) hA _).
          exact (IH (scons a γ) _ (h2 a ha'')).
  Qed.

  Lemma constructor_telescope_certificate_sub2 i T t :
    constructor_telescope_certificate kn mdecl i T t -> forall ind u l, t = tInd ind u l -> forall γ bs,
      (tsat g1 v T γ bs -> tsat g2 v T γ bs) ∧
      map (interp g1 v (tenv g1 v T γ bs)) l ≡ map (interp g2 v (tenv g2 v T γ bs)) l.
  Proof.
    induction 1 as [Σ0 Γ t hp|Γ d T t hb hpa _ IH|d b T t hb free _ IH]; intros ind u l -> γ bs.
    - split; [easy|]. cbn.
      have hl := hp ind u l eq_refl.
      apply map_noocc_eq2.
      eapply All_impl; [exact hl|]. intros t ht. exact (no_block_occ_noocc _ _ _ (MRSquash.unbox ht)).
    - cbn. rw hb. destruct (IH ind u l eq_refl (scons (hd ∅ bs) γ) (tl bs)) as [h1 h2].
      split; [|exact h2]. intros [hx hs]. split; [|exact (h1 hs)].
      exact (pos_arg_sub2 Γ _ hpa γ _ hx).
    - cbn. rw hb.
      destruct (IH ind u (map (subst [b] #|T|) l) eq_refl γ bs) as [h1 h2]. split.
      + intros h. apply (tsat_subst_tel _ v b T γ bs).
        apply h1. apply (tsat_subst_tel _ v b T γ bs). exact h.
      + assert (hcc : forall g, map (interp g v (tenv g v (subst_telescope [b] 0 T) γ bs))
                                 (map (subst [b] #|T|) l) ≡
                            map (interp g v (tenv g v T (scons (interp g v γ b) γ) bs)) l).
        { intros g. rw map_map. clear h1 h2 IH. induction l as [|t l IHl]; [reflexivity|].
          exact (fequal2 (fun x y => x :: y) (interp_subst_tel_concl (fun _ => ∅) _ _ _ _ _ _ _) IHl). }
        exact (trans (sym (hcc _)) (trans h2 (hcc _))).
  Qed.
End Pos2.

(** ** The operator of a block

    A family of the block's types is indexed by the valuation, the body and
    its arguments.  At a valuation, body [j] of the block holds at [args] the
    constructor values its telescopes admit when the block is read off the
    family, provided the parameters among [args] fit the parameters'
    telescope.  The values are cut out of [𝕍 n] for a type in [Type@{n}], and
    out of [oneS] for a proposition.  The least fixed point is taken over the
    families that only depend on the values of the universes, so that the
    global interpretation the block ends up in is instance invariant. *)

Definition vfam : Type := Pure.vfam.

Definition vfam_le (R R' : vfam) : SProp := Pure.vfam_le R R'.

Definition vfam_inv (R : vfam) : SProp := Pure.vfam_inv R.

Section Block.
  Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body).

  Definition bbnd (w : valuation) (j : nat) : ZFSet := Pure.bbnd mdecl w j.

  Definition gV (R : vfam) : genv := Pure.gV g0 kn mdecl R.

  Definition blockΨ (R : vfam) : vfam := Pure.blockΨ g0 kn mdecl R.

  Definition block_lfp : vfam := Pure.block_lfp g0 kn mdecl.

  Lemma block_lfp_least R : vfam_inv R -> vfam_le (blockΨ R) R -> vfam_le block_lfp R.
  Proof. intros hi hR w j args x h. exact (h R hi hR). Qed.

  Lemma block_lfp_inv : vfam_inv block_lfp.
  Proof. intros w w' hw j args x h R hi hR. exact (hi w w' hw j args x (h R hi hR)). Qed.

  Lemma lvl_vagree w w' (s : sort) : vagree w w' -> lvl w s = lvl w' s.
  Proof. intros h. unfold lvl. now rw (to_csort_agree w w' s h). Qed.

  Lemma bbnd_vagree w w' j : vagree w w' -> bbnd w j = bbnd w' j.
  Proof.
    intros h. unfold bbnd, Pure.bbnd. destruct (nth_error (ind_bodies mdecl) j); [|reflexivity].
    destruct Sort.is_propositional; [reflexivity|].
    change (𝕍 (lvl w o.(ind_sort)) = 𝕍 (lvl w' o.(ind_sort))). now rw (lvl_vagree w w' _ h).
  Qed.

  Lemma fib_vagree R w w' j args :
    vfam_inv R -> vagree w w' -> fib (bbnd w) (R w) j args ≡ fib (bbnd w') (R w') j args.
  Proof.
    intros hi hw. unfold fib, Pure.fib. rw (bbnd_vagree w w' j hw).
    apply ZFext; intros x hx; apply ZFincomp in hx; apply ZFincomp; destruct hx as [h1 h2];
      (split; [exact h1|]).
    - exact (hi w w' hw j args x h2).
    - exact (hi w' w (vagree_sym _ _ hw) j args x h2).
  Qed.

  Context (hg0 : genv_ok g0).

  Lemma gV_ok R : vfam_inv R -> genv_ok (gV R).
  Proof.
    intros hi. destruct hg0 as [hc [hind [hk hb]]].
    split; [|split; [|split]]; intros *; cbn; intros h.
    - exact (hc _ _ _ _ _ h).
    - destruct (inductive_mind ind == kn); [|exact (hind _ _ _ _ _ _ h)].
      exact (fib_vagree R _ _ _ _ hi (vagree_inst _ _ _ _ h)).
    - exact (hk _ _ _ _ _ _ _ h).
    - exact (hb _ _ _ _ _ _ _ _ h).
  Qed.

  Lemma blockΨ_inv R : vfam_inv R -> vfam_inv (blockΨ R).
  Proof.
    intros hi w w' hw j args x. unfold blockΨ, Pure.blockΨ.
    destruct (nth_error (ind_bodies mdecl) j) as [idecl|]; [|intros hf; exact hf].
    have ha := ind_agree_vagree (gV R) w w' mdecl idecl (gV_ok R hi) hw.
    intros [hle [hp [hx hpo]]]. split; [exact hle|split; [|split; [|exact hpo]]].
    - exact (tsat_agree _ _ _ _ _ _ _ _ (fstS ha) (fun _ => eqS_refl _) hp).
    - apply in_ind_sem_v in hx. apply in_ind_sem_v.
      exact (is_ctor_val_agree _ _ _ _ _ _ _ _ _ ha hx).
  Qed.

  Context (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params)).
  Context (hpar : forall R R' w, tagree (gV R) w (gV R') w (ptel mdecl)).
  Context (hpos : forall j idecl k cdecl, nth_error mdecl.(ind_bodies) j = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    constructor_telescope_certificate kn mdecl j (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl j cdecl)).

  Lemma gV_agree R R' : genv_agree (fun c => negb (kn == c)) (gV R) (gV R').
  Proof.
    have fr : forall c, negb (kn == c) -> (c == kn) = false.
    { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
    split; [|split; [|split]]; intros *; cbn; try (intros; reflexivity).
    intros h. now rw (fr _ h).
  Qed.

  Lemma gV_sub R R' w : vfam_le R R' -> forall ind args, ind.(inductive_mind) = kn ->
    (gV R).(g_ind) ind (abstract_ind_instance mdecl) w args ⊂
    (gV R').(g_ind) ind (abstract_ind_instance mdecl) w args.
  Proof.
    intros hR ind args hk. cbn. rw hk eqb_refl. apply fib_mono. apply hR.
  Qed.

  Lemma ctor_fits_vmono R R' w j idecl pv iv k bs :
    vfam_le R R' -> nth_error mdecl.(ind_bodies) j = Some idecl ->
    #|pv| = mdecl.(ind_npars) ->
    tsat (gV R) w (ptel mdecl) junk pv ->
    ctor_fits (gV R) w mdecl idecl pv iv k bs -> ctor_fits (gV R') w mdecl idecl pv iv k bs.
  Proof.
    intros hR hj hpv hp hfit. unfold ctor_fits, Pure.ctor_fits in hfit |- *.
    destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|destruct hfit].
    destruct hfit as [hl [hs hi]].
    have hca : context_assumptions (ptel mdecl) = #|pv|
      by (unfold ptel; rw context_assumptions_rev; lia).
    have hskip : skipn (context_assumptions (ptel mdecl)) (pv ++ bs) = bs
      by (rw hca; apply skipn_all_app).
    assert (htot : tsat (gV R) w (ptel mdecl ++ ctel cdecl) junk (pv ++ bs)).
    { apply tsat_app. split.
      - exact (sndS (tsat_args_app_iff _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca)) hp).
      - rw hskip. refine (tsat_ext _ _ _ _ _ _ _ hs). intros n.
        unfold penv. apply sym. exact (tenv_args_app _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca) n). }
    destruct (constructor_telescope_certificate_sub2 kn mdecl (gV R) (gV R') w (fun _ _ _ => eqS_refl _) (gV_agree R R')
                (gV_sub R R' w hR) j _ _ (hpos j idecl k cdecl hj hk) _ _ _ eq_refl junk (pv ++ bs))
      as [hm he].
    pose proof (hm htot) as htot'. apply tsat_app in htot'. destruct htot' as [hp' hs'].
    rw hskip in hs'.
    assert (hpe : forall n, tenv (gV R') w (ptel mdecl) junk (pv ++ bs) n ≡ penv (gV R') w mdecl pv n).
    { intros n. unfold penv. exact (tenv_args_app _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca) n). }
    split; [exact hl|split].
    - exact (tsat_ext _ _ _ _ _ _ hpe hs').
    - refine (trans _ hi). unfold cindices.
      assert (hen : forall g n, tenv g w (ptel mdecl ++ ctel cdecl) junk (pv ++ bs) n ≡
                             tenv g w (ctel cdecl) (penv g w mdecl pv) bs n).
      { intros g n. refine (trans (tenv_app _ _ _ _ _ _ n) _). rw hskip.
        apply tenv_ext. intros m. unfold penv. exact (tenv_args_app _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca) m). }
      unfold cstr_concl in he. rw !map_app in he.
      unshelve epose proof (app_eqS_skip _ _ _ _ _ he) as he'; [now rw !length_map|].
      refine (trans (map_interp_ext _ _ _ _ _ (fun n => sym (hen (gV R') n))) _).
      refine (trans (sym he') _).
      exact (map_interp_ext _ _ _ _ _ (hen (gV R))).
  Qed.

  Lemma blockΨ_mono R R' : vfam_le R R' -> vfam_le (blockΨ R) (blockΨ R').
  Proof.
    intros hR w j args x. unfold blockΨ, Pure.blockΨ.
    destruct (nth_error (ind_bodies mdecl) j) as [idecl|] eqn:hj; [|intros h; exact h].
    intros [hle [hp [hx hpo]]]. split; [exact hle|split; [|split; [|exact hpo]]].
    - exact (tsat_agree _ _ _ _ _ _ _ _ (hpar R R' w) (fun _ => eqS_refl _) hp).
    - apply in_ind_sem_v in hx. apply in_ind_sem_v.
      destruct hx as [k [bs [e hfit]]]. exists k. exists bs. split; [exact e|].
      destruct (Nat.leb_spec mdecl.(ind_npars) #|args|) as [hl|hl]; [|destruct hle].
      apply (ctor_fits_vmono R R' w j idecl _ _ k bs hR hj); [rw length_firstn; lia|exact hp|exact hfit].
  Qed.

  Lemma block_lfp_closed : vfam_le (blockΨ block_lfp) block_lfp.
  Proof.
    intros w j args x h R hi hR. apply hR.
    exact (blockΨ_mono block_lfp R (block_lfp_least R hi hR) w j args x h).
  Qed.

  Lemma block_lfp_unfold : vfam_le block_lfp (blockΨ block_lfp).
  Proof.
    apply block_lfp_least.
    - exact (blockΨ_inv _ block_lfp_inv).
    - apply blockΨ_mono. exact block_lfp_closed.
  Qed.

  (** The fixed point equation: where the parameters fit, the constructor
      values are within the bound and their fields that are proofs hold the
      one proof, a type of the block is the set of the constructor values
      its telescopes admit, read in the block itself. *)
  Lemma fib_lfp w j idecl args :
    nth_error mdecl.(ind_bodies) j = Some idecl -> mdecl.(ind_npars) <= #|args| ->
    tsat (gV block_lfp) w (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ->
    ind_sem_v (gV block_lfp) mdecl idecl w args ⊂ bbnd w j ->
    (forall x, x ∈ ind_sem_v (gV block_lfp) mdecl idecl w args -> projs_ok idecl x) ->
    fib (bbnd w) (block_lfp w) j args ≡ ind_sem_v (gV block_lfp) mdecl idecl w args.
  Proof.
    intros hj hle hp hb hpo. apply ZFext.
    - intros x hx. apply ZFincomp in hx. destruct hx as [_ hx].
      pose proof (block_lfp_unfold w j args x hx) as h.
      unfold blockΨ, Pure.blockΨ in h. rw hj in h. exact (fstS (sndS (sndS h))).
    - intros x hx. apply ZFincomp. split; [exact (hb x hx)|].
      apply block_lfp_closed. unfold blockΨ, Pure.blockΨ. rw hj.
      split; [|split; [exact hp|split; [exact hx|exact (hpo x hx)]]].
      destruct (Nat.leb_spec mdecl.(ind_npars) #|args|); [exact ttS|lia].
  Qed.

  (** A nonempty fibre has parameters that fit. *)
  Lemma fib_lfp_params w j idecl args x :
    nth_error mdecl.(ind_bodies) j = Some idecl ->
    x ∈ fib (bbnd w) (block_lfp w) j args ->
    (if mdecl.(ind_npars) <=? #|args| then TrueS else FalseS) ∧
    tsat (gV block_lfp) w (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ∧
    x ∈ ind_sem_v (gV block_lfp) mdecl idecl w args ∧ projs_ok idecl x.
  Proof.

    intros hj hx. apply ZFincomp in hx. destruct hx as [_ hx].
    pose proof (block_lfp_unfold w j args x hx) as h.
    unfold blockΨ, Pure.blockΨ in h. rw hj in h. exact h.
  Qed.
End Block.

Lemma ind_sem_v_prop_sub g mdecl w j idecl args :
  nth_error mdecl.(ind_bodies) j = Some idecl ->
  Sort.is_propositional idecl.(ind_sort) ->
  ind_sem_v g mdecl idecl w args ⊂ bbnd mdecl w j.
Proof.
  intros hj hprop x hx. unfold bbnd, Pure.bbnd. rw hj hprop.
  apply ZFincomp in hx. destruct hx as [hx _]. unfold ind_carrier in hx. now rw hprop in hx.
Qed.

End SyntacticPositivityRecursive.

(** * WellFounded correctness *)

(** Well-foundedness of the child relation of the current plain inductive
    construction. The shared fixpoint solution lemmas do not depend on it. *)
Module SyntacticPositivityWellFounded (Import Z : IZFU).
Include SyntacticPositivityRecursive Z.
Import L.
Set Default Goal Selector "!".

(** ** Induction on the values of a block

    The children of a value [x] of a block's [j]-th type are the values
    that every family [R] holds of when [x] is built from [R]'s values: the
    values of its recursive arguments, at the tuples of their domains.  On
    the least fixed point, they are well founded. *)

Definition bnode : Set := (nat * list ZFSet * ZFSet)%type.

Section BlockWf.
  Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body).
  Context (hg0 : genv_ok g0).
  Context (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params)).
  Context (hpar : forall R R' w, tagree (gV g0 kn mdecl R) w (gV g0 kn mdecl R') w (ptel mdecl)).
  Context (hpos : forall j idecl k cdecl, nth_error mdecl.(ind_bodies) j = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    constructor_telescope_certificate kn mdecl j (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl j cdecl)).

  Definition bchild (w : valuation) (c t : bnode) : SProp :=
    let '(j', a', x') := c in
    let '(j, a, x) := t in
    match nth_error mdecl.(ind_bodies) j with
    | Some idecl => forall R : vfam, vfam_inv R ->
        x ∈ ind_sem_v (gV g0 kn mdecl R) mdecl idecl w a -> R w j' a' x'
    | None => TrueS
    end.

  Definition bL (w : valuation) (t : bnode) : SProp :=
    let '(j, a, x) := t in block_lfp g0 kn mdecl w j a x.

  Lemma block_wf_ind w (P : bnode -> SProp) :
    (forall t, bL w t -> (forall c, bchild w c t -> P c) -> P t) -> forall t, bL w t -> P t.
  Proof.
    intros hP.
    pose (R := fun w1 j a x => block_lfp g0 kn mdecl w1 j a x ∧ (vagree w1 w -> P (j, a, x))).
    assert (hRi : vfam_inv R).
    { intros w1 w2 h12 j a x [h1 h2]. split; [exact (block_lfp_inv _ _ _ w1 w2 h12 j a x h1)|].
      intros h2w. apply h2. exact (vagree_trans'' _ _ _ h12 h2w). }
    assert (hRl : vfam_le R (block_lfp g0 kn mdecl)) by (intros w1 j a x h; exact (fstS h)).
    assert (hRc : vfam_le (blockΨ g0 kn mdecl R) R).
    { intros w1 j a x h. split.
      - apply (block_lfp_closed g0 kn mdecl hnpars hpar hpos).
        exact (blockΨ_mono g0 kn mdecl hnpars hpar hpos R _ hRl w1 j a x h).
      - intros hw.
        have h1 := blockΨ_inv g0 kn mdecl hg0 R hRi w1 w hw j a x h.
        apply hP.
        + apply (block_lfp_closed g0 kn mdecl hnpars hpar hpos).
          exact (blockΨ_mono g0 kn mdecl hnpars hpar hpos R _ hRl w j a x h1).
        + intros [[j2 a2] x2] hc. cbn in hc. unfold blockΨ, Pure.blockΨ in h1.
          destruct (nth_error (ind_bodies mdecl) j) as [idecl|]; [|destruct h1].
          destruct h1 as [_ [_ [hx _]]].
          exact (sndS (hc R hRi hx) (vagree_refl' w)). }
    intros [[j a] x] hL.
    exact (sndS (block_lfp_least g0 kn mdecl R hRi hRc w j a x hL) (vagree_refl' w)).
  Qed.
End BlockWf.

End SyntacticPositivityWellFounded.

(** * Global correctness *)

(** * The interpretation of a global environment

    A constant denotes its body, interpreted in the environment before it, at
    the valuation its universe instance determines, and an axiom the element
    the choice operator [ChoiceOp] chooses in its type; a block denotes the
    constructions of [ModelInductive], or the least fixed point of
    [ModelRecursive] when it is recursive.  Extending a modelled environment
    by a declaration that provides what [decl_ok] asks keeps it modelled
    ([env_model_cons]), so every typing derivation in it is sound
    ([sound_in]); [ModelBlocks] shows that every supported block provides
    it. *)

Module ModelGlobal (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Recursive := SyntacticPositivityRecursive Z.
Module W := ModelW.ModelW Z.
Export Recursive W.
Module GuardSpec := SyntacticGuardCertificates Z.
Include GuardSpec.
Import SyntacticModelCertificates.
Module Environment := ModelEnvironment.ModelEnvironment Z C.
Module InductiveSpec := PositivityModelSemantics Z C.
Module Syntax := ModelSyntax.ModelSyntax Z.
Module Pure := Recursive.Pure.
Module SpineProof := ModelRecursionDefinitions Z.
Import L.

Set Default Goal Selector "!".

Section Conditions.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}.
Context {pc : PositivityCriterion} {pst : @PositivityStable pc}.
Context {support : kername -> mutual_inductive_body -> Type}.
Context {positivity : @SyntacticPositivityCertificates cf gc pc support}.
Context {guard_model : SyntacticGuardSolutions gc pc}.

(** A constant denotes its body, an axiom the element [ZFchoice] chooses in
    its type: [∅] when the type is a true proposition ([ZFchoice_empty]),
    and in a model of [IZFU_AC] an element of any inhabited type. *)
Definition const_val := Environment.const_val.

Definition const_of := Environment.const_of.

(** Whether a block's constructors mention it nowhere. *)
Definition variant_ctor_b := Pure.variant_ctor_b.

Definition block_noocc := Pure.block_noocc.

Lemma variant_ctor_b_spec kn cdecl : variant_ctor_b kn cdecl -> variant_ctor kn cdecl.
Proof.
  unfold variant_ctor_b, Pure.variant_ctor_b, variant_ctor. intros h. rtoProp. split; [|assumption].
  apply Forall_forall. intros d hd. eapply forallb_forall in H; [|exact hd]. rtoProp. now split.
Qed.

Lemma variant_ctor_b_complete kn cdecl : variant_ctor kn cdecl -> variant_ctor_b kn cdecl.
Proof.
  unfold variant_ctor_b, Pure.variant_ctor_b, variant_ctor. intros [h1 h2]. rtoProp. split; [|exact h2].
  apply forallb_forall. intros d hd. eapply Forall_forall in h1; [|exact hd].
  destruct h1 as [ha hb]. now rw ha hb.
Qed.

Lemma variant_block_noocc kn mdecl : variant_decl kn mdecl -> block_noocc kn mdecl = true.
Proof.
  intros h. unfold block_noocc, Pure.block_noocc. apply forallb_forall. intros idecl hin.
  eapply Forall_forall in h; [|exact hin].
  apply forallb_forall. intros cdecl hc. apply variant_ctor_b_complete.
  eapply Forall_forall in h; [|exact hc]. exact h.
Qed.

Lemma block_noocc_ctors kn mdecl i idecl :
  block_noocc kn mdecl = true -> nth_error mdecl.(ind_bodies) i = Some idecl ->
  Forall (variant_ctor kn) idecl.(ind_ctors).
Proof.
  intros h hn. unfold block_noocc, Pure.block_noocc in h. eapply forallb_forall in h; [|exact (nth_error_In _ _ hn)].
  apply Forall_forall. intros cdecl hc. apply variant_ctor_b_spec.
  eapply forallb_forall in h; [|exact hc]. exact h.
Qed.

(** The declarations before a block, with the block's constructors and
    branches: what its least fixed point is taken over. *)
Definition block_base := Pure.block_base.

(** A block's inductive types: a variant's are the sets of its constructors'
    values, where its parameters fit, whose fields that are proofs hold the
    one proof; a recursive block's are the fibres of its least fixed
    point. *)
Definition current_inductive_carrier := Pure.current_inductive_carrier.

Definition current_inductive_operations := Pure.current_inductive_operations.

Definition ind_of := Pure.ind_of.

Definition genv_of_with := Environment.genv_of_with.

Definition genv_of := genv_of_with current_inductive_operations.

Lemma comp_ext A A' (P P' : ZFSet -> SProp) :
  A ≡ A' -> (forall x, P x -> P' x) -> (forall x, P' x -> P x) -> { x ϵ A ∣ P x } ≡ { x ϵ A' ∣ P' x }.
Proof.
  intros e h1 h2. destruct e. apply ZFext; intros x hx; apply ZFincomp in hx; apply ZFincomp;
    destruct hx as [hx hp]; split; try exact hx; [exact (h1 _ hp)|exact (h2 _ hp)].
Qed.

Lemma comp_true A (P : ZFSet -> SProp) : (∀ x ∈ A, P x) -> { x ϵ A ∣ P x } ≡ A.
Proof.
  intros hp. apply ZFext; intros x hx; [apply ZFincomp in hx; exact (fstS hx)|].
  apply ZFincomp. split; [exact hx|exact (hp x hx)].
Qed.

Lemma comp_sorted v s A (P : ZFSet -> SProp) :
  A ∈ interp_sort v s -> { x ϵ A ∣ P x } ∈ interp_sort v s.
Proof.
  unfold interp_sort. destruct Sort.to_csort.
  1-2: intros h; apply ZFinpower; apply ZFinpower in h; intros x hx; apply ZFincomp in hx; exact (h x (fstS hx)).
  intros h. exact (setComp_sorting _ h).
Qed.

Lemma pars_fit_vagree g mdecl w w' args :
  genv_ok g -> vagree w w' -> pars_fit g mdecl w args -> pars_fit g mdecl w' args.
Proof.
  intros hg hw [h1 h2]. split; [exact h1|].
  exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_vagree _ _ _ _ hg hw) (fun _ => eqS_refl _) h2).
Qed.

Lemma block_base_ok g kn mdecl : genv_ok g -> genv_ok (block_base g kn mdecl).
Proof.
  intros hg. pose proof hg as hg'. destruct hg' as [hc [hi [hk hb]]].
  split; [exact hc|split; [exact hi|split]].
  - intros ind k u1 u2 v1 v2 args [hm hp]. cbn. unfold ctor_of, Pure.ctor_of, Environment.ctor_of.
    destruct (inductive_mind ind == kn); [|now apply hk; split].
    destruct nth_error; reflexivity.
  - intros ind k u1 u2 v1 v2 pv cv [hm hp]. cbn. unfold branch_of, Pure.branch_of, Environment.branch_of.
    destruct (inductive_mind ind == kn); [|now apply hb; split].
    destruct nth_error; [|reflexivity].
    apply branch_sem_agree, ind_agree_vagree; [exact hg|]. split; [exact hm|exact hp].
Qed.

Lemma genv_of_ok decls : genv_ok (genv_of decls).
Proof.
  induction decls as [|[kn [cb|mdecl]] rest IH]; cbn.
  - split; [|split; [|split]]; intros; reflexivity.
  - pose proof IH as IH'. destruct IH' as [hc [hi [hk hb]]].
    split; [|split; [|split]]; [|exact hi|exact hk|exact hb].
    intros c u1 u2 v1 v2 [hm hp]. unfold const_of, const_val, Environment.const_of, Environment.const_val. cbn.
    destruct (c == kn); [|now apply hc; split].
    destruct cst_body; [|destruct cst_quot; [|apply (fequal ZFchoice)]].
    2: { apply (quot_val_ext _ _ _ _ (fun _ _ => true)); [|easy|reflexivity].
         intros k t γ _. apply interp_agree; [exact IH|]; split; [exact hm|exact hp]. }
    all: apply interp_agree; [exact IH|]; split; [exact hm|exact hp].
  - have hbase := block_base_ok _ kn mdecl IH.
    pose proof hbase as hbase'. destruct hbase' as [hc [_ [hk hb]]].
    pose proof IH as IH'. destruct IH' as [_ [hi _]].
    split; [exact hc|split; [|split; [exact hk|exact hb]]].
    intros ind u1 u2 v1 v2 args hu. unfold ind_of, Pure.ind_of, extend_inductive_environment, Environment.extend_inductive_environment. cbn. unfold current_inductive_carrier, Pure.current_inductive_carrier. fold block_noocc.
    destruct (inductive_mind ind == kn); [|now apply hi].
    destruct block_noocc.
    + destruct nth_error; [|reflexivity]. apply comp_ext.
      * apply ind_sem_agree, ind_agree_vagree; [exact IH|]. exact (vagree_inst _ _ _ _ hu).
      * intros x [h1 h2]. split; [exact (pars_fit_vagree _ _ _ _ _ IH (vagree_inst _ _ _ _ hu) h1)|exact h2].
      * intros x [h1 h2]. split; [|exact h2].
        exact (pars_fit_vagree _ _ _ _ _ IH (vagree_sym _ _ (vagree_inst _ _ _ _ hu)) h1).
    + exact (fib_vagree mdecl _ _ _ _ args (block_lfp_inv _ kn mdecl) (vagree_inst _ _ _ _ hu)).
Qed.

(** A recursive block's global interpretation is the one its least fixed
    point is read in. *)
Lemma genv_of_rec kn mdecl rest :
  block_noocc kn mdecl = false ->
  genv_of ((kn, InductiveDecl mdecl) :: rest) =
  gV (block_base (genv_of rest) kn mdecl) kn mdecl (block_lfp (block_base (genv_of rest) kn mdecl) kn mdecl).
Proof. intros h. cbn. unfold ind_of, Pure.ind_of, gV, Pure.gV, block_base, Pure.block_base, extend_inductive_environment, Environment.extend_inductive_environment. cbn. unfold current_inductive_carrier, Pure.current_inductive_carrier. fold block_noocc. now rw h. Qed.
(** ** Telescopes all of whose types satisfy a property *)

Section Tall.
Context (g : genv) (v : valuation).

Fixpoint tall (Q : ZFSet -> SProp) (T : list context_decl) (γ : nat -> ZFSet) : SProp :=
  match T with
  | [] => TrueS
  | d :: T =>
    match d.(decl_body) with
    | Some b => tall Q T (scons (interp g v γ b) γ)
    | None => Q (interp g v γ d.(decl_type)) ∧
              (∀ a ∈ interp g v γ d.(decl_type), tall Q T (scons a γ))
    end
  end.

Lemma tall_app Q T1 T2 γ :
  tall Q T1 γ -> (forall bs, tsat g v T1 γ bs -> tall Q T2 (tenv g v T1 γ bs)) ->
  tall Q (T1 ++ T2) γ.
Proof.
  induction T1 as [|[na [b|] ty s] T1 IH] in γ |- *; cbn.
  - intros _ h. exact (h [] ttS).
  - intros h1 h2. exact (IH _ h1 h2).
  - intros [hq h1] h2. split; [exact hq|]. intros a ha.
    apply (IH _ (h1 a ha)). intros bs hbs. apply (h2 (a :: bs)). cbn.
    split; [exact ha|exact hbs].
Qed.

Lemma tall_tsmall n T γ : tall (fun X => X ∈ 𝕍 n) T γ -> tsmall g v n T γ.
Proof.
  induction T as [|[na [b|] ty s] T IH] in γ |- *; cbn; [intros h; exact h|apply IH|].
  intros [h1 h2]. split; [exact h1|]. intros a ha. exact (IH _ (h2 a ha)).
Qed.

Lemma tall_empty T γ bs :
  tall (fun X => X ∈ 𝒫 oneS) T γ -> tsat g v T γ bs -> #|bs| = context_assumptions T ->
  all_in (fun x => x ≡ ∅) bs.
Proof.
  induction T as [|[na [b|] ty s] T IH] in γ, bs |- *; cbn.
  - intros _ _ hl. destruct bs; [exact ttS|discriminate].
  - exact (IH _ _).
  - intros [hq h] hs hl. destruct bs as [|a bs]; [discriminate|]. cbn in hs, hl.
    destruct hs as [ha hs]. split.
    + exact (in_prop_empty _ _ hq ha).
    + exact (IH _ _ (h a ha) hs ltac:(lia)).
Qed.

End Tall.

Lemma genv_agree_sym P g1 g2 : genv_agree P g1 g2 -> genv_agree P g2 g1.
Proof.
  intros [hc [hi [hk hb]]]. split; [|split; [|split]]; intros; apply sym.
  - now apply hc. - now apply hi. - now apply hk. - now apply hb.
Qed.

Lemma sat_ctx_genv P g1 g2 v γ Γ :
  genv_agree P g1 g2 -> tclosed P 0 (List.rev Γ) -> sat_ctx g1 v γ Γ -> sat_ctx g2 v γ Γ.
Proof.
  intros hg. induction Γ as [|[na [b|] ty s] Γ IH] in γ |- *; cbn; [intros _ h; exact h| |];
    rw tclosed_app List.length_rev Nat.add_0_r; cbn; intros h;
    apply andb_prop in h as [h1 h2]; apply andb_prop in h2 as [h2 _].
  - apply andb_prop in h2 as [hty hb].
    intros [hs [hm hbv]]. split; [exact (IH _ h1 hs)|]. split.
    + exact (transpS (fun X => _ ∈ X) (interp_genv _ _ _ _ _ _ P hty hg) hm).
    + exact (trans hbv (interp_genv _ _ _ _ _ _ P hb hg)).
  - apply andb_prop in h2 as [hty _].
    intros [hs [hm hbv]]. split; [exact (IH _ h1 hs)|]. split; [|exact hbv].
    exact (transpS (fun X => _ ∈ X) (interp_genv _ _ _ _ _ _ P hty hg) hm).
Qed.

Lemma tagree_noocc g1 g2 v kn T :
  (forall c u v, g1.(g_const) c u v ≡ g2.(g_const) c u v) ->
  genv_agree (fun c => negb (kn == c)) g1 g2 ->
  Forall (fun d => no_ind_occ kn d.(decl_type) /\ option_default (no_ind_occ kn) d.(decl_body) true) T ->
  tagree g1 v g2 v T.
Proof.
  intros hc hg. induction 1 as [|[na [b|] ty s] T [hty hb] _ IH]; cbn in *; [exact ttS| |].
  - split; [intros γ; exact (interp_genv_noocc _ _ _ _ γ kn hc hg hty)|].
    split; [intros γ; exact (interp_genv_noocc _ _ _ _ γ kn hc hg hb)|exact IH].
  - split; [intros γ; exact (interp_genv_noocc _ _ _ _ γ kn hc hg hty)|exact IH].
Qed.

Lemma map_interp_noocc g1 g2 v kn γ l :
  (forall c u v, g1.(g_const) c u v ≡ g2.(g_const) c u v) ->
  genv_agree (fun c => negb (kn == c)) g1 g2 ->
  forallb (no_ind_occ kn) l -> map (interp g1 v γ) l ≡ map (interp g2 v γ) l.
Proof.
  intros hc hg. induction l as [|t l IH]; cbn; [reflexivity|].
  intros h. apply andb_prop in h as [h1 h2].
  exact (fequal2 (fun x y => x :: y) (interp_genv_noocc _ _ _ _ γ kn hc hg h1) (IH h2)).
Qed.

Lemma ind_agree_noocc P g1 g2 v kn mdecl idecl :
  genv_agree P g1 g2 -> tclosed P 0 (List.rev mdecl.(ind_params)) ->
  (forall c u v, g1.(g_const) c u v ≡ g2.(g_const) c u v) ->
  genv_agree (fun c => negb (kn == c)) g1 g2 ->
  Forall (variant_ctor kn) idecl.(ind_ctors) ->
  ind_agree g1 v g2 v mdecl idecl.
Proof.
  intros hP hp hc hg hv. split; [exact (tagree_tclosed _ _ _ _ _ _ hP hp)|].
  intros k cdecl hk.
  destruct (proj1 (Forall_forall _ _) hv cdecl (nth_error_In _ _ hk)) as [ha hi].
  split.
  - apply (tagree_noocc _ _ _ kn _ hc hg). unfold ctel. now apply Forall_rev.
  - intros γ. exact (map_interp_noocc _ _ _ _ _ _ hc hg hi).
Qed.

(** The interpretations of two declarations under the same name agree
    elsewhere, and so do the extended and the original environment. *)
Lemma genv_agree_other kn d rest :
  genv_agree (fun c => negb (kn == c)) (genv_of ((kn, d) :: rest)) (genv_of rest).
Proof.
  have fr : forall c, negb (kn == c) -> (c == kn) = false.
  { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
  destruct d as [cb|mdecl]; (split; [|split; [|split]]); cbn; try (intros; reflexivity).
  - intros c u v hc. unfold const_of, Environment.const_of. now rw (fr c hc).
  - intros ind u v args hc. unfold ind_of, Pure.ind_of, extend_inductive_environment, Environment.extend_inductive_environment. cbn. unfold current_inductive_carrier, Pure.current_inductive_carrier. fold block_noocc. now rw (fr _ hc).
  - intros ind k u v args hc. unfold ctor_of, Pure.ctor_of, Environment.ctor_of. now rw (fr _ hc).
  - intros ind k u v pv cv hc. unfold branch_of, Pure.branch_of, Environment.branch_of. now rw (fr _ hc).
Qed.

(** ** Contexts that a declaration's well-formedness types *)

Section SortsCtx.
Context (Σ : global_env_ext) (g : genv).
Context (hsnd : forall Γ t T, Σ ;;; Γ |- t : T -> Pty Σ g Γ t T).

Lemma sorts_ctx_sat Γ Δ us :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us ->
  forall v E, satisfies v (global_ext_constraints Σ) ->
  sat_ctx g v (fun n => E (#|Δ| + n)) Γ -> sat_ass g v E Δ -> sat_ctx g v E (Δ ++ Γ).
Proof.
  induction Δ as [|[na [b|] ty s] Δ IH] in us |- *; cbn.
  - intros _ v E _ h _. exact h.
  - intros [hΔ hj] v E hv hΓ [hs hb].
    have hrest := IH _ hΔ v (fun n => E (S n)) hv hΓ hs.
    split; [exact hrest|].
    destruct (lift_sort hj) as [_ hbt]. destruct (hsnd _ _ _ hbt) as [_ [hm]].
    pose proof (hm v _ hv hrest) as hmv.
    split; [exact (transpS (fun x => x ∈ _) (sym hb) hmv)|exact hb].
  - destruct us as [|u us]; [intros []|].
    intros [hΔ _] v E hv hΓ [hs hm].
    split; [exact (IH _ hΔ v _ hv hΓ hs)|split; [exact hm|exact ttS]].
Qed.

Lemma sorts_ctx_tall Q Γ Δ us :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us ->
  forall v, satisfies v (global_ext_constraints Σ) ->
  (forall s, In s us -> forall X, X ∈ interp_sort v s -> Q X) ->
  forall γ, sat_ctx g v γ Γ -> tall g v Q (List.rev Δ) γ.
Proof.
  induction Δ as [|[na [b|] ty s] Δ IH] in us |- *; cbn [List.rev].
  - intros _ v _ _ γ _. exact ttS.
  - intros [hΔ _] v hv hq γ hγ. apply tall_app; [exact (IH _ hΔ v hv hq γ hγ)|].
    intros bs _. cbn. exact ttS.
  - destruct us as [|u us]; [intros []|].
    intros [hΔ [hj [e]]] v hv hq γ hγ.
    apply tall_app; [exact (IH _ hΔ v hv (fun s hs => hq s (or_intror hs)) γ hγ)|].
    intros bs hbs. cbn. split; [|intros a _; exact ttS].
    set (E := tenv g v (List.rev Δ) γ bs).
    assert (hsh : sat_ctx g v (fun n => E (#|Δ| + n)) Γ).
    { apply (sat_ctx_ext g v Γ γ); [|exact hγ]. intros i. apply sym. unfold E.
      have e' := tenv_shift g v (List.rev Δ) γ bs i. rw List.length_rev in e'. exact e'. }
    have hsat := sorts_ctx_sat Γ Δ us hΔ v E hv hsh (tsat_sat_ass g v Δ γ bs hbs).
    destruct (lift_sort hj) as [hty _]. destruct (hsnd _ _ _ hty) as [_ [hm]].
    pose proof (hm v E hv hsat) as hX. rw interp_tSort in hX.
    exact (hq s (or_introl (eq_sym e)) _ hX).
Qed.

Lemma wfl_tclosed Γ :
  All_local_env (lift_typing typing Σ) Γ -> tclosed (declared_name Σ.1) 0 (List.rev Γ).
Proof.
  exact (Syntax.wfl_tclosed_of_typing_scope Σ (fun Γ t T typed => (hsnd Γ t T typed).1) Γ).
Qed.

Lemma sorts_tclosed Γ Δ us :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us ->
  tclosed (declared_name Σ.1) #|Γ| (List.rev Δ).
Proof.
  exact (Syntax.sorts_tclosed_of_typing_scope Σ (fun Γ t T typed => (hsnd Γ t T typed).1) Γ Δ us).
Qed.

(** The indices of a constructor are in the telescope of the indices of its
    type, at values of its arguments: they are typed against it. *)
Lemma cindices_tsat mdecl indices cdecl cunivs :
  sorts_local_ctx (lift_typing typing) Σ mdecl.(ind_params) cdecl.(cstr_args) cunivs ->
  ctx_inst (fun Γ t T => lift_typing typing Σ Γ (TermTyp t T)) (mdecl.(ind_params) ,,, cdecl.(cstr_args))
    cdecl.(cstr_indices) (List.rev (lift_context #|cdecl.(cstr_args)| 0 indices)) ->
  forall v pv bs, satisfies v (global_ext_constraints Σ) ->
  sat_ctx g v (penv g v mdecl pv) mdecl.(ind_params) ->
  tsat g v (ctel cdecl) (penv g v mdecl pv) bs ->
  tsat g v (List.rev indices) (penv g v mdecl pv) (cindices g v mdecl cdecl pv bs).
Proof.
  intros hargs hidx v pv bs hv hp hbs.
  set (E := tenv g v (ctel cdecl) (penv g v mdecl pv) bs).
  assert (hsh : forall i, E (#|cdecl.(cstr_args)| + i) ≡ penv g v mdecl pv i).
  { intros i. unfold E. have e' := tenv_shift g v (ctel cdecl) (penv g v mdecl pv) bs i.
    unfold ctel in e' |- *. rw List.length_rev in e'. exact e'. }
  assert (hE : sat_ctx g v E (cdecl.(cstr_args) ++ mdecl.(ind_params))).
  { apply (sorts_ctx_sat _ _ _ hargs v E hv).
    - apply (sat_ctx_ext g v _ (penv g v mdecl pv)); [|exact hp]. intros i. exact (sym (hsh i)).
    - exact (tsat_sat_ass g v _ _ _ hbs). }
  assert (hidx' : ctx_inst (fun _ t T => Box (forall γ, sat_ctx g v γ (cdecl.(cstr_args) ++ mdecl.(ind_params)) ->
                                  interp g v γ t ∈ interp g v γ T))
                    (mdecl.(ind_params) ,,, cdecl.(cstr_args)) cdecl.(cstr_indices)
                    (List.rev (lift_context #|cdecl.(cstr_args)| 0 indices))).
  { eapply ctx_inst_impl; [exact hidx|]. intros t U hj. destruct (hsnd _ _ _ hj.1) as [_ [hm]].
    constructor. intros γ hγ. exact (hm v γ hv hγ). }
  have hci := ctx_inst_tsat g v (fun γ => sat_ctx g v γ (cdecl.(cstr_args) ++ mdecl.(ind_params))) _ _ _ hidx' E hE.
  apply (fstS (tsat_lift_context g v _ _ _ _ _)) in hci.
  refine (tsat_ext g v _ _ _ _ _ hci). intros i. cbn. exact (hsh i).
Qed.
End SortsCtx.

(** Singleton elimination: a proposition that eliminates into a non
    propositional sort has at most one constructor, whose arguments are all
    propositions.  For a strict proposition the kernel also allows data
    fields its indices determine; [hsp] excludes those
    ([SupportedSpec.sprop_elim_proofs]). *)
Lemma singleton_elim (Σ : global_env_ext) kelim ctors cunivs fin (sort s : Sort.t) :
  check_ind_sorts Σ kelim ctors cunivs fin sort ->
  #|ctors| = #|cunivs| ->
  (sort = sSProp -> Forall (fun ss => forallb Sort.is_sprop ss) cunivs) ->
  Sort.is_propositional sort -> Sort.is_propositional s = false ->
  is_allowed_ind_elimination kelim s ->
  cunivs = [] \/ exists ss, cunivs = [ss] /\ forallb Sort.is_propositional ss.
Proof.
  intros [_ [hm]] hl hsp hp hs ha.
  destruct kelim as [a|]; [|discriminate ha].
  destruct a; cbn in ha; [destruct s; discriminate|rw hs in ha; discriminate|].
  destruct sort; try discriminate hp; cbn in hm.
  - specialize (hsp eq_refl).
    destruct ctors as [|cd [|? ?]], cunivs as [|ss [|? ?]]; cbn in hl, hm; try discriminate hl;
      try contradiction; [now left|].
    right. exists ss. split; [reflexivity|].
    inversion hsp as [|? ? hss _]; subst. revert hss. apply forallb_impl.
    intros x _. now destruct x.
  - destruct cunivs as [|ss [|? ?]]; cbn in hm; [now left| |discriminate].
    destruct (forallb Sort.is_propositional ss) eqn:e; [|discriminate].
    right. exists ss. now split.
Qed.

(** The sorts of a context's assumptions whose binders are irrelevant are
    [SProp]. *)
Lemma sorts_fields_sprop (Σ : global_env_ext) Γ Δ us :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us ->
  forallb (fun d => match d.(decl_body) with
    | Some _ => true
    | None => match d.(decl_name).(binder_relevance) with
      | Irrelevant => true | Relevant => false end
    end) Δ ->
  forallb Sort.is_sprop us.
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in us |- *; intros sorted proofs.
  - destruct us; [reflexivity|destruct sorted].
  - destruct sorted as [tail typed]. exact (ih _ tail proofs).
  - destruct us as [|u us]; [destruct sorted|].
    destruct sorted as [tail [typed [equal]]]. cbn in proofs. apply andb_prop in proofs as [proofs rest].
    cbn. rw (ih _ tail rest) andb_true_r. cbn in equal. subst sd.
    destruct typed as [_ [v [_ [[same relevance]]]]]. cbn in same. subst v.
    destruct na as [name [|]]; try discriminate proofs.
    destruct u; [reflexivity|discriminate relevance|discriminate relevance].
Qed.

Lemma cunivs_sprop Σ kn mdecl i idecl
    (hb : on_ind_body (lift_typing typing) Σ kn mdecl i idecl) :
  Forall (fun cd => is_true (constructor_fields_are_proofs cd)) idecl.(ind_ctors) ->
  Forall (fun ss => forallb Sort.is_sprop ss) (ind_cunivs hb).
Proof.
  intros h. have ha := onConstructors hb. clear -h ha.
  induction ha as [|cd ss cds sss oc _ IH]; [constructor|].
  inversion h as [|? ? hcd ht]; subst. constructor; [|exact (IH ht)].
  exact (sorts_fields_sprop _ _ _ _ (on_cargs oc) hcd).
Qed.

(** What [singleton_elim] asks of a body of a supported block. *)
Lemma singleton_elim_body Σ kn mdecl i idecl s
    (hb : on_ind_body (lift_typing typing) Σ kn mdecl i idecl) :
  sprop_elim_proofs mdecl -> nth_error mdecl.(ind_bodies) i = Some idecl ->
  Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
  is_allowed_ind_elimination idecl.(ind_kelim) s ->
  ind_cunivs hb = [] \/ exists ss, ind_cunivs hb = [ss] /\ forallb Sort.is_propositional ss.
Proof.
  intros hsp hn hp hs ha.
  apply (singleton_elim _ _ _ _ _ _ s (ind_sorts hb) (All2_length (onConstructors hb))); try assumption.
  intros e. apply cunivs_sprop.
  have h := proj1 (Forall_forall _ _) hsp idecl (nth_error_In _ _ hn).
  exact (h e s hs ha).
Qed.

Lemma ind_closed_impl (P Q : kername -> bool) mdecl idecl :
  (forall c, P c -> Q c) -> ind_closed P mdecl idecl -> ind_closed Q mdecl idecl.
Proof.
  intros h [h1 h2 h3]. split; [exact h1|exact (tclosed_impl _ _ _ _ h h2)|].
  eapply Forall_impl; [exact h3|]. intros cdecl [ha [hi hl]].
  split; [exact (tclosed_impl _ _ _ _ h ha)|split; [|exact hl]].
  eapply forallb_impl; [|exact hi]. intros t _. now apply wfm_impl.
Qed.

(** The global interpretation of a block together with the declarations
    before it. *)
Definition gself (Σr : global_env) (kn : kername) (mdecl : mutual_inductive_body) : genv :=
  genv_of ((kn, InductiveDecl mdecl) :: Σr.(declarations)).

(** What an inductive block, checked against the environment [Σr] before
    it, provides: its terms are in scope, its constructors' arguments are
    small when the type is not a proposition, its eliminations are those of
    a singleton when it is, its relevance is that of a proposition when it
    is irrelevant, and the types of its recursive arguments have domains and
    indices that do not mention it and conclude at its own instance. *)
Record block_ok (Σr : global_env) (kn : kername)
    (mdecl : mutual_inductive_body) : Type := {
  bo_udecl : on_udecl Σr.(universes) mdecl.(ind_universes);
  bo_params : tclosed (declared_name Σr) 0 (List.rev mdecl.(ind_params));
  bo_closed : forall i idecl, nth_error mdecl.(ind_bodies) i = Some idecl ->
    ind_closed (fun c => (kn == c) || declared_name Σr c) mdecl idecl;
  bo_small : forall i idecl k cdecl v pv, nth_error mdecl.(ind_bodies) i = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (gself Σr kn mdecl) v (ptel mdecl) junk pv ->
    Box (tsmall (gself Σr kn mdecl) v (lvl v idecl.(ind_sort)) (ctel cdecl)
           (penv (gself Σr kn mdecl) v mdecl pv));
  bo_single_ctors : forall i idecl (s : sort) k cdecl, nth_error mdecl.(ind_bodies) i = Some idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0;
  bo_single_args : forall i idecl (s : sort) cdecl v pv bs,
    nth_error mdecl.(ind_bodies) i = Some idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (gself Σr kn mdecl) v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat (gself Σr kn mdecl) v (ctel cdecl) (penv (gself Σr kn mdecl) v mdecl pv) bs ->
    Box (all_in (fun x => x ≡ ∅) bs);
  bo_irr : forall i idecl, nth_error mdecl.(ind_bodies) i = Some idecl ->
    idecl.(ind_relevance) = Irrelevant -> Sort.is_propositional idecl.(ind_sort);
  bo_pos : forall i idecl k cdecl, nth_error mdecl.(ind_bodies) i = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    constructor_telescope_certificate kn mdecl i (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl i cdecl);
  bo_proj_rec : forall i idecl, nth_error mdecl.(ind_bodies) i = Some idecl -> idecl.(ind_projs) <> [] ->
    ∑ cdecl, (idecl.(ind_ctors) = [cdecl]) ×
      on_projections mdecl kn i idecl idecl.(ind_indices) cdecl ×
      (Sort.is_propositional idecl.(ind_sort) -> forallb Sort.is_propositional (asorts cdecl.(cstr_args)));
  bo_field_prop : forall i idecl cdecl v pv bs, nth_error mdecl.(ind_bodies) i = Some idecl ->
    idecl.(ind_projs) <> [] -> nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (gself Σr kn mdecl) v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat (gself Σr kn mdecl) v (ctel cdecl) (penv (gself Σr kn mdecl) v mdecl pv) bs ->
    forall j, j < #|bs| -> Sort.is_propositional (nth j (asorts cdecl.(cstr_args)) Sort.type0) ->
    Box (nth j bs ∅ ≡ ∅);
  bo_recarg : forall i idecl k cdecl q dd ind' u' args',
    nth_error mdecl.(ind_bodies) i = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
    dconcl dd.(decl_type) = tInd ind' u' args' ->
    ind'.(inductive_mind) = kn ->
    dom_noocc kn dd.(decl_type) /\ u' = abstract_ind_instance mdecl /\ forallb (no_ind_occ kn) args';
  bo_idxcl : forall i idecl, nth_error mdecl.(ind_bodies) i = Some idecl ->
    tclosed (declared_name Σr) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices));
  bo_cidx : forall i idecl k cdecl v pv bs, nth_error mdecl.(ind_bodies) i = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (gself Σr kn mdecl) v (ptel mdecl) junk pv ->
    tsat (gself Σr kn mdecl) v (ctel cdecl) (penv (gself Σr kn mdecl) v mdecl pv) bs ->
    Box (tsat (gself Σr kn mdecl) v (List.rev idecl.(ind_indices)) (penv (gself Σr kn mdecl) v mdecl pv)
           (cindices (gself Σr kn mdecl) v mdecl cdecl pv bs))
}.

(** What a declaration, checked against the environment before it, provides:
    a constant's value inhabits its type (for an axiom, the type contains
    the element [ZFchoice] chooses), an inductive block is supported and
    satisfies [block_ok]. *)
Definition decl_ok (Σr : global_env) (kn : kername) (d : global_decl) : Type :=
  match d with
  | ConstantDecl cb =>
    on_udecl Σr.(universes) cb.(cst_universes) ×
    wfm (declared_name Σr) 0 cb.(cst_type) ×
    (forall b, cb.(cst_body) = Some b -> wfm (declared_name Σr) 0 b) ×
    (forall k, cb.(cst_quot) = Some k -> cb.(cst_body) = None /\ exists q m e, cb.(cst_type) = quot_type q m e k) ×
    Box (cb.(cst_quot) = Some QuotLift -> forall u v, lift_ok (genv_of Σr.(declarations)) (subst_instance_valuation u v) cb.(cst_type)) ×
    Box (forall v, satisfies v (global_ext_constraints (Σr, cst_universes cb)) ->
           const_val (genv_of Σr.(declarations)) v cb ∈ interp (genv_of Σr.(declarations)) v (fun _ => ∅) cb.(cst_type))
  | InductiveDecl mdecl => supported_decl kn mdecl × block_ok Σr kn mdecl
  end.

(** What the environment's interpretation provides: for every constant, the
    syntactic invariant of its type and body, the membership of its value in
    its type and the equation with its body; for every inductive, everything
    [model_sound] assumes of it, and the induction principle on its values. *)
Record env_model (Σ : global_env) : Type := {
  em_wfm : forall c cb, declared_constant Σ c cb ->
    wfm (declared_name Σ) 0 cb.(cst_type) /\
    forall b, cb.(cst_body) = Some b -> wfm (declared_name Σ) 0 b;
  em_type : forall φ c cb u v γ,
    declared_constant Σ c cb -> consistent_instance_ext (Σ, φ) cb.(cst_universes) u ->
    satisfies v (global_ext_constraints (Σ, φ)) ->
    Box ((genv_of Σ.(declarations)).(g_const) c u v ∈
         interp (genv_of Σ.(declarations)) v γ (subst_instance u cb.(cst_type)));
  em_body : forall c cb b u v γ,
    declared_constant Σ c cb -> cb.(cst_body) = Some b ->
    Box ((genv_of Σ.(declarations)).(g_const) c u v ≡
         interp (genv_of Σ.(declarations)) v γ (subst_instance u b));
  em_quot : forall c cb k u v,
    declared_constant Σ c cb -> cb.(cst_quot) = Some k ->
    Box ((genv_of Σ.(declarations)).(g_const) c u v ≡
         quot_val (genv_of Σ.(declarations)) (subst_instance_valuation u v) k cb.(cst_type));
  em_quot_ty : forall c cb k, declared_constant Σ c cb -> cb.(cst_quot) = Some k ->
    cb.(cst_body) = None /\ exists q m e, cb.(cst_type) = quot_type q m e k;
  em_quot_lift : forall c cb u v, declared_constant Σ c cb -> cb.(cst_quot) = Some QuotLift ->
    Box (lift_ok (genv_of Σ.(declarations)) (subst_instance_valuation u v) cb.(cst_type));
  em_ind : forall φ ind mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl ->
    consistent_instance_ext (Σ, φ) mdecl.(ind_universes) u ->
    satisfies v (global_ext_constraints (Σ, φ)) ->
    pars_fit (genv_of Σ.(declarations)) mdecl (subst_instance_valuation u v) args ->
    Box ((genv_of Σ.(declarations)).(g_ind) ind u v args ≡
         ind_sem (genv_of Σ.(declarations)) mdecl idecl u v args);
  em_sub : forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl ->
    x ∈ (genv_of Σ.(declarations)).(g_ind) ind u v args ->
    Box (pars_fit (genv_of Σ.(declarations)) mdecl (subst_instance_valuation u v) args ∧
         x ∈ ind_sem (genv_of Σ.(declarations)) mdecl idecl u v args ∧ projs_ok idecl x);
  em_empty : forall ind mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    ~ ind_informative idecl ->
    pars_fit (genv_of Σ.(declarations)) mdecl (subst_instance_valuation u v) args ->
    Box ((genv_of Σ.(declarations)).(g_ind) ind u v args ∈
         interp_sort v (subst_instance_sort u idecl.(ind_sort)));
  em_noctors : forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_ctors) = [] ->
    x ∈ (genv_of Σ.(declarations)).(g_ind) ind u v args -> Box FalseS;
  em_ctor : forall ind k mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    Box ((genv_of Σ.(declarations)).(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args);
  em_branch : forall ind k mdecl idecl u v pv cv, declared_inductive Σ ind mdecl idecl ->
    Box ((genv_of Σ.(declarations)).(g_branch) ind k u v pv cv ≡
         branch_sem (genv_of Σ.(declarations)) mdecl idecl k u v pv cv);
  em_closed : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    ind_closed (declared_name Σ) mdecl idecl;
  em_udecl : forall kn mdecl, declared_minductive Σ kn mdecl ->
    on_udecl Σ.(universes) mdecl.(ind_universes);
  em_small : forall ind mdecl idecl k cdecl v pv,
    declared_inductive Σ ind mdecl idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (genv_of Σ.(declarations)) v (ptel mdecl) junk pv ->
    Box (tsmall (genv_of Σ.(declarations)) v (lvl v idecl.(ind_sort)) (ctel cdecl)
           (penv (genv_of Σ.(declarations)) v mdecl pv));
  em_single_ctors : forall ind mdecl idecl (s : sort) k cdecl,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0;
  em_single_args : forall ind mdecl idecl (s : sort) cdecl v pv bs,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (genv_of Σ.(declarations)) v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat (genv_of Σ.(declarations)) v (ctel cdecl) (penv (genv_of Σ.(declarations)) v mdecl pv) bs ->
    Box (all_in (fun x => x ≡ ∅) bs);
  em_irr : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_relevance) = Irrelevant -> Sort.is_propositional idecl.(ind_sort);
  em_proj_rec : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl -> idecl.(ind_projs) <> [] ->
    ∑ cdecl, (idecl.(ind_ctors) = [cdecl]) ×
      on_projections mdecl ind.(inductive_mind) ind.(inductive_ind) idecl idecl.(ind_indices) cdecl ×
      (Sort.is_propositional idecl.(ind_sort) -> forallb Sort.is_propositional (asorts cdecl.(cstr_args)));
  em_field_prop : forall ind mdecl idecl cdecl v pv bs, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_projs) <> [] -> nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (genv_of Σ.(declarations)) v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat (genv_of Σ.(declarations)) v (ctel cdecl) (penv (genv_of Σ.(declarations)) v mdecl pv) bs ->
    forall j, j < #|bs| -> Sort.is_propositional (nth j (asorts cdecl.(cstr_args)) Sort.type0) ->
    Box (nth j bs ∅ ≡ ∅);
  em_uniq : forall kn m m', declared_minductive Σ kn m -> declared_minductive Σ kn m' -> m = m';
  em_prim_free : Σ.(retroknowledge) = Retroknowledge.empty;
  em_rec_spine : forall kn mdecl u v (P : nat -> list ZFSet -> ZFSet -> SProp),
    declared_minductive Σ kn mdecl ->
    #|u| = #|abstract_instance mdecl.(ind_universes)| ->
    Pure.rec_step_spine (genv_of Σ.(declarations)) kn mdecl u v P ->
    forall j a x,
      x ∈ (genv_of Σ.(declarations)).(g_ind) {| inductive_mind := kn; inductive_ind := j |} u v a ->
      Box (P j a x);
  em_recarg : forall ind mdecl idecl k cdecl q dd Δd ind' u' args' s',
    declared_inductive Σ ind mdecl idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
    FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = ind.(inductive_mind) -> u' = abstract_ind_instance mdecl;
  em_idxcl : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    tclosed (declared_name Σ) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices));
  em_cidx : forall ind mdecl idecl k cdecl v pv bs, declared_inductive Σ ind mdecl idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (genv_of Σ.(declarations)) v (ptel mdecl) junk pv ->
    tsat (genv_of Σ.(declarations)) v (ctel cdecl) (penv (genv_of Σ.(declarations)) v mdecl pv) bs ->
    Box (tsat (genv_of Σ.(declarations)) v (List.rev idecl.(ind_indices))
           (penv (genv_of Σ.(declarations)) v mdecl pv) (cindices (genv_of Σ.(declarations)) v mdecl cdecl pv bs))
}.

(** The current construction supplies the semantic laws independently of
    the internal certificates used to construct its carriers. *)
(** Product-only induction remains available to the structural guard. *)
Lemma em_rec Σ (modeled : env_model Σ) kn mdecl u v P :
  declared_minductive Σ kn mdecl ->
  #|u| = #|abstract_instance mdecl.(ind_universes)| ->
  rec_step (genv_of Σ.(declarations)) kn mdecl u v P ->
  forall j args x,
    x ∈ (genv_of Σ.(declarations)).(g_ind) (mkInd kn j) u v args ->
    Box (P j args x).
Proof.
  intros declared instance step.
  exact (em_rec_spine _ modeled _ _ _ _ _ declared instance
    (SpineProof.rec_step_spine_of_rec_step _ _ _ _ _ _ step)).
Qed.

Lemma env_model_inductive_environment Σ (modeled : env_model Σ)
    (operations : InductiveSpec.InductiveModelOperations)
    (lifting : inductive_hypotheses operations = Pure.rec_ih_spine) :
    InductiveSpec.inductive_environment operations Σ (genv_of Σ.(declarations)).
Proof.
  constructor.
  - exact (em_ind _ modeled).
  - exact (em_sub _ modeled).
  - exact (em_empty _ modeled).
  - exact (em_noctors _ modeled).
  - exact (em_ctor _ modeled).
  - exact (em_branch _ modeled).
  - exact (em_closed _ modeled).
  - exact (em_small _ modeled).
  - exact (em_single_ctors _ modeled).
  - exact (em_single_args _ modeled).
  - exact (em_irr _ modeled).
  - exact (em_proj_rec _ modeled).
  - exact (em_field_prop _ modeled).
  - intros kn mdecl u v P declared instance step j args x member.
    refine (em_rec_spine _ modeled kn mdecl u v P declared instance _ j args x member).
    change (Pure.rec_step_spine (genv_of Σ.(declarations)) kn mdecl u v P).
    unfold Pure.rec_step_spine.
    rewrite <- lifting. exact step.
  - exact (em_idxcl _ modeled).
  - exact (em_cidx _ modeled).
  - constructor. exact (genv_of_ok _).
Qed.

(** A type without constructors is empty, so it is in its sort. *)
Lemma ind_sem_noctors_sorted g mdecl idecl u v args :
  idecl.(ind_ctors) = [] ->
  ind_sem g mdecl idecl u v args ∈ interp_sort v (subst_instance_sort u idecl.(ind_sort)).
Proof.
  intros hc. unfold ind_sem, Pure.ind_sem.
  destruct (Sort.is_propositional (ind_sort idecl)) eqn:hprop.
  - rw interp_sort_prop; [now rw is_propositional_subst_instance|].
    apply ZFinpower. intros x hx. apply ZFincomp in hx. destruct hx as [hx _].
    unfold ind_carrier in hx. now rw hprop in hx.
  - rw interp_sort_relevant; [now rw is_propositional_subst_instance|].
    assert (e : { x ϵ ind_carrier g (subst_instance_valuation u v) mdecl idecl
                    (firstn (ind_npars mdecl) args) ∣
                  is_ctor_val g (subst_instance_valuation u v) mdecl idecl
                    (firstn (ind_npars mdecl) args) (skipn (ind_npars mdecl) args) x } ≡ ∅).
    { apply ZFext; intros x hx; [|destruct (ZFinempty x hx)].
      apply ZFincomp in hx. destruct hx as [_ [k [bs [_ hfit]]]].
      unfold ctor_fits, Pure.ctor_fits in hfit. rw hc in hfit. destruct k; destruct hfit. }
    refine (transpS (fun X => X ∈ _) (sym e) _). apply empty_in_univ.
Qed.

(** The indices of a value of an inductive type are in the telescope of
    its indices: it is a constructor's value, whose indices are. *)
Lemma em_indices (Σ : global_env) φ (Σ0 : global_env) :
  env_model Σ -> wf Σ0 -> Σ0.(universes) = Σ.(universes) ->
  forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
  ind_informative idecl -> consistent_instance_ext (Σ, φ) mdecl.(ind_universes) u ->
  satisfies v (global_ext_constraints (Σ, φ)) -> x ∈ (genv_of Σ.(declarations)).(g_ind) ind u v args ->
  Box (tsat (genv_of Σ.(declarations)) (subst_instance_valuation u v) (List.rev idecl.(ind_indices))
         (penv (genv_of Σ.(declarations)) (subst_instance_valuation u v) mdecl (firstn mdecl.(ind_npars) args))
         (skipn mdecl.(ind_npars) args)).
Proof.
  intros hm wf0 e ind mdecl idecl u v args x hd hinf hu hv hx. constructor.
  destruct (em_sub _ hm ind mdecl idecl u v args x hd hinf hx) as [[[hle hp] [hxs _]]].
  have hv' := instance_valuation_satisfies (pst := pst) Σ Σ0 φ _ u v wf0 e (em_udecl _ hm _ _ (proj1 hd)) hu hv.
  unfold ind_sem, Pure.ind_sem in hxs. apply ZFincomp in hxs. destruct hxs as [_ [k [bs [_ hfit]]]].
  unfold ctor_fits, Pure.ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|destruct hfit].
  destruct hfit as [hbl [hbs hci]].
  have hnp := ic_npars _ _ _ (em_closed _ hm _ _ _ hd).
  destruct (Nat.leb_spec (ind_npars mdecl) #|args|) as [hle'|]; [|destruct hle].
  have hpv : #|firstn (ind_npars mdecl) args| = context_assumptions (ind_params mdecl) by (rw length_firstn; lia).
  destruct (em_cidx _ hm ind mdecl idecl k cdecl _ _ bs hd hk hv' hpv hp hbs) as [h].
  exact (transpS (fun l => tsat _ _ _ _ l) hci h).
Qed.

(** The semantic solution obligation for the selected guard in an environment
    satisfying the inductive laws. No concrete shape checker is selected. *)
Definition fix_blocks (Σ : global_env_ext) (g : genv) : Type :=
  forall Γ mfix, fix_prems Σ g Γ mfix -> guard_environment Σ g ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v γ mfix) (fix_bods g v γ mfix)))).

Lemma fix_blocks_of_spec Σ g : fix_blocks Σ g.
Proof.
  intros Γ mfix hp environment.
  exact (@syntactic_guard_solution cf gc pc guard_model pst Σ g Γ mfix environment hp).
Qed.

Lemma sound_in_fix (Σ : global_env) φ (Σ0 : global_env) :
  env_model Σ -> wf Σ0 -> Σ0.(universes) = Σ.(universes) ->
  fix_blocks (Σ, φ) (genv_of Σ.(declarations)) ->
  (forall Γ t T, (Σ, φ) ;;; Γ |- t : T -> Pty (Σ, φ) (genv_of Σ.(declarations)) Γ t T) ×
  (forall Γ pb t u A, cumulSpec0 typing (Σ, φ) Γ pb t u A ->
     Pcm (Σ, φ) (genv_of Σ.(declarations)) Γ pb t u A).
Proof.
  intros hm wf0 e hfb. apply (model_sound_pty (@syntactic_guard_cofix cf gc pc guard_model)).
  - apply genv_of_ok.
  - intros c cb u v γ hc hu hv. destruct (em_type _ hm φ c cb u v γ hc hu hv) as [h]. exact h.
  - intros c cb b u v γ hc hb. destruct (em_body _ hm c cb b u v γ hc hb) as [h]. exact h.
  - intros c cb k u v hc hk. destruct (em_quot _ hm c cb k u v hc hk) as [h]. exact h.
  - intros c cb k hc hk. exact (proj2 (em_quot_ty _ hm c cb k hc hk)).
  - intros c cb u v hc hk. destruct (em_quot_lift _ hm c cb u v hc hk) as [h]. exact h.
  - intros ind mdecl idecl u v args hd hinf hu hv hpf.
    destruct (em_ind _ hm φ ind mdecl idecl u v args hd hinf hu hv hpf) as [h]. exact h.
  - intros ind mdecl idecl u v args x hd hinf hx.
    destruct (em_sub _ hm ind mdecl idecl u v args x hd hinf hx) as [h]. exact h.
  - intros ind mdecl idecl u v args hd hni _ _ hpf.
    destruct (em_empty _ hm ind mdecl idecl u v args hd hni hpf) as [h]. exact h.
  - intros. destruct (em_ctor _ hm ind k mdecl idecl u v args ltac:(assumption)) as [h]. exact h.
  - intros. destruct (em_branch _ hm ind k mdecl idecl u v pv cv ltac:(assumption)) as [h]. exact h.
  - exact (em_closed _ hm).
  - intros ind mdecl idecl k cdecl u v pv hd hk hu hv hps hpv hf.
    have hv' := instance_valuation_satisfies (pst := pst) Σ Σ0 φ _ u v wf0 e (em_udecl _ hm _ _ (proj1 hd)) hu hv.
    destruct (em_small _ hm ind mdecl idecl k cdecl _ pv hd hk hv' hps hpv hf) as [h]. exact h.
  - exact (em_single_ctors _ hm).
  - intros ind mdecl idecl s cdecl u v pv bs hd hip hs hel hk hu hv hpv hf hbl hbs.
    have hv' := instance_valuation_satisfies (pst := pst) Σ Σ0 φ _ u v wf0 e (em_udecl _ hm _ _ (proj1 hd)) hu hv.
    destruct (em_single_args _ hm ind mdecl idecl s cdecl _ pv bs hd hip hs hel hk hv' hpv hf hbl hbs)
      as [h].
    exact h.
  - exact (em_irr _ hm).
  - exact (em_proj_rec _ hm).
  - intros ind mdecl idecl cdecl u v pv bs hd hne hk hu hv hpv hf hbl hbs j hj hjs.
    have hv' := instance_valuation_satisfies (pst := pst) Σ Σ0 φ _ u v wf0 e (em_udecl _ hm _ _ (proj1 hd)) hu hv.
    destruct (em_field_prop _ hm ind mdecl idecl cdecl _ pv bs hd hne hk hv' hpv hf hbl hbs j hj hjs) as [h].
    exact h.
  - intros Γ mfix hp. apply (hfb Γ mfix hp).
    refine (@Build_guard_environment cf (Σ, φ) (genv_of Σ.(declarations))
      (genv_of_ok _) _ (em_closed _ hm) _ _ _ _ (em_uniq _ hm) _
      (em_recarg _ hm) _ (em_idxcl _ hm)).
    + intros. destruct (em_ctor _ hm ind k mdecl idecl u v args ltac:(assumption)) as [h]. exact h.
    + intros. destruct (em_branch _ hm ind k mdecl idecl u v pv cv ltac:(assumption)) as [h]. exact h.
    + intros ind mdecl idecl u v args x hd hinf hx.
      destruct (em_sub _ hm ind mdecl idecl u v args x hd hinf hx) as [[h1 [h2 _]]]. split; assumption.
    + exact (em_single_ctors _ hm).
    + intros ind mdecl idecl s cdecl u v pv bs hd hip hs hel hk hu hv hpv hf hbl hbs.
      have hv' := instance_valuation_satisfies (pst := pst) Σ Σ0 φ _ u v wf0 e (em_udecl _ hm _ _ (proj1 hd)) hu hv.
      destruct (em_single_args _ hm ind mdecl idecl s cdecl _ pv bs hd hip hs hel hk hv' hpv hf hbl hbs)
        as [h]. exact h.
    + intros kn mdecl u v P hd _ hu hs j a x hx.
      destruct (em_rec _ hm kn mdecl u v P hd hu hs j a x hx) as [h]. exact h.
    + intros ind mdecl idecl u v args x hd hinf hu hv hx.
      destruct (em_indices Σ φ Σ0 hm wf0 e ind mdecl idecl u v args x hd hinf hu hv hx) as [h]. exact h.
  - exact (em_uniq _ hm).
  - exact (em_prim_free _ hm).
Qed.

(** Soundness uses only the semantic guard contract. *)
Lemma sound_in (Σ : global_env) φ (Σ0 : global_env) :
  env_model Σ -> wf Σ0 -> Σ0.(universes) = Σ.(universes) ->
  (forall Γ t T, (Σ, φ) ;;; Γ |- t : T -> Pty (Σ, φ) (genv_of Σ.(declarations)) Γ t T) ×
  (forall Γ pb t u A, cumulSpec0 typing (Σ, φ) Γ pb t u A ->
     Pcm (Σ, φ) (genv_of Σ.(declarations)) Γ pb t u A).
Proof. intros hm wf0 e. exact (sound_in_fix Σ φ Σ0 hm wf0 e (fix_blocks_of_spec _ _)). Qed.

Lemma neq_negb (x y : kername) : x <> y -> negb (y == x).
Proof. intros h. destruct (eqb_spec y x); [congruence|reflexivity]. Qed.

(** ** Supported blocks *)

Lemma supported_rec kn m : supported_decl kn m -> block_noocc kn m = false ->
  prop_block kn m \/ rel_block kn m.
Proof. intros [h|h] hno; [|exact h]. now rw (variant_block_noocc _ _ h) in hno. Qed.

Lemma rel_block_relevant kn m i idecl : rel_block kn m ->
  nth_error m.(ind_bodies) i = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false.
Proof.
  intros h hn. eapply Forall_forall in h; [|exact (nth_error_In _ _ hn)]. exact (proj1 h).
Qed.

(** The [let]s of a recursive block's constructors' arguments do not
    mention it. *)
Lemma rec_block_lets kn m i idecl : prop_block kn m \/ rel_block kn m ->
  nth_error m.(ind_bodies) i = Some idecl ->
  Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true)
                         cdecl.(cstr_args)) idecl.(ind_ctors).
Proof.
  intros [h|h] hn; eapply Forall_forall in h; try exact (nth_error_In _ _ hn).
  - exact (proj2 h).
  - eapply Forall_impl; [exact (proj2 h)|]. intros cdecl [hl _]. exact hl.
Qed.

Lemma prop_block_body kn m i idecl : prop_block kn m ->
  nth_error m.(ind_bodies) i = Some idecl ->
  Sort.is_propositional idecl.(ind_sort) /\
  Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true)
                         cdecl.(cstr_args)) idecl.(ind_ctors).
Proof.
  intros h hn. eapply Forall_forall in h; [|exact (nth_error_In _ _ hn)].
  destruct h as [h1 h2]. now split.
Qed.

(** The block's own global interpretation agrees with the one before it on
    the declarations before it. *)
Lemma gV_agree_rest univs retro kn m rest R :
  fresh_global kn rest ->
  genv_agree (declared_name (mk_global_env univs rest retro))
    (gV (block_base (genv_of rest) kn m) kn m R) (genv_of rest).
Proof.
  intros hfresh.
  have fr : forall c, declared_name (mk_global_env univs rest retro) c -> (c == kn) = false.
  { intros c hc. destruct (eqb_spec c kn) as [e|]; [|reflexivity].
    exfalso. exact (Environment.declared_name_fresh univs retro kn rest c hfresh hc e). }
  split; [|split; [|split]]; cbn; try (intros; reflexivity).
  - intros ind u v args hc. now rw (fr _ hc).
  - intros ind k u v args hc. unfold ctor_of, Pure.ctor_of, Environment.ctor_of. now rw (fr _ hc).
  - intros ind k u v pv cv hc. unfold branch_of, Pure.branch_of, Environment.branch_of. now rw (fr _ hc).
Qed.

(** The fields that are proofs of a value of a record hold the one proof,
    where the universe constraints hold. *)
Lemma block_projs_ok univs retro kn m rest
    (bo : block_ok (mk_global_env univs rest retro) kn m) idecl i w args x :
  nth_error m.(ind_bodies) i = Some idecl ->
  satisfies w (global_ext_constraints (mk_global_env univs rest retro, m.(ind_universes))) ->
  pars_fit (gself (mk_global_env univs rest retro) kn m) m w args ->
  x ∈ ind_sem_v (gself (mk_global_env univs rest retro) kn m) m idecl w args ->
  projs_ok idecl x.
Proof.
  intros hn hw [hle hp] hx. unfold projs_ok.
  destruct (Sort.is_propositional (ind_sort idecl)) eqn:hip; [exact ttS|].
  intros j pdecl hj hps.
  have hne : idecl.(ind_projs) <> [] by (intros e; rw e in hj; destruct j; discriminate).
  destruct (bo_proj_rec _ _ _ bo i idecl hn hne) as [cdecl [hcs [hop _]]].
  destruct (proj_sort_eq {| inductive_mind := kn; inductive_ind := i |} _ _ _ _ _ hop hj) as [hjl hsj].
  have hnp := ic_npars _ _ _ (bo_closed _ _ _ bo i idecl hn).
  destruct (Nat.leb_spec m.(ind_npars) #|args|) as [hle'|]; [|destruct hle].
  apply in_ind_sem_v in hx. destruct hx as [k [bs [ex hfit]]].
  unfold ctor_fits, Pure.ctor_fits in hfit. rw hcs in hfit. destruct k as [|k]; [|destruct k; destruct hfit].
  cbn in hfit. destruct hfit as [hbl [hbs _]]. apply (eqS_nat_elim _ _ _ hbl). intros hbl'.
  have hpv : #|firstn m.(ind_npars) args| = context_assumptions m.(ind_params) by (rw length_firstn; lia).
  destruct (bo_field_prop _ _ _ bo i idecl cdecl w _ bs hn hne (f_equal (fun l => nth_error l 0) hcs)
              hw hpv hp hbl' hbs j ltac:(lia) ltac:(now rw -hsj)) as [h].
  refine (trans (fequal (fun y => dnth j (psnd y)) ex) _).
  exact (trans (proj_dnth idecl j bs hip ltac:(lia)) h).
Qed.

(** Two global interpretations that agree on the [let]s of a telescope give
    the same values to its variables. *)
Lemma tenv_lets g1 g2 v T γ γ' bs :
  Forall (fun d => option_default (fun b => Box (forall E, interp g1 v E b ≡ interp g2 v E b))
                     d.(decl_body) True) T ->
  (forall i, γ i ≡ γ' i) -> forall i, tenv g1 v T γ bs i ≡ tenv g2 v T γ' bs i.
Proof.
  induction 1 as [|d T hd _ IH] in γ, γ', bs |- *; cbn; [intros e; exact e|].
  intros e. destruct (decl_body d) as [b|]; cbn in hd.
  - apply IH. apply scons_ext; [|exact e]. destruct hd as [hb].
    exact (trans (hb γ) (interp_ext _ _ _ _ _ e)).
  - apply IH. apply scons_ext; [reflexivity|exact e].
Qed.

(** At an instance of the right length, the valuation a block's terms are
    read at does not change when the block's own instance is substituted
    into it. *)
Lemma vagree_abstract mdecl u v :
  #|u| = #|abstract_instance mdecl.(ind_universes)| ->
  vagree (subst_instance_valuation (abstract_ind_instance mdecl) (subst_instance_valuation u v))
    (subst_instance_valuation u v).
Proof.
  intros hl. split; [reflexivity|]. intros i.
  have h := proj2 (inst_agree_abstract u (ind_universes mdecl) v hl) i.
  rw nth_subst_instance_val in h. cbn. exact h.
Qed.

(** The premise of the induction principle on a block's values, in two
    global interpretations that agree on what the block mentions. *)
Lemma rec_step_spine_agree (P0 : kername -> bool) g1 g2 kn mdecl u v P :
  genv_agree P0 g1 g2 -> P0 kn ->
  (forall j idecl, nth_error mdecl.(ind_bodies) j = Some idecl -> ind_closed P0 mdecl idecl) ->
  Pure.rec_step_spine g2 kn mdecl u v P -> Pure.rec_step_spine g1 kn mdecl u v P.
Proof.
  intros hg hkn hcl H j idecl k cdecl pv iv bs hn hk hpv hp hfit IH1.
  have hcl' := hcl j idecl hn.
  have ha := ind_agree_closed P0 g1 g2 (subst_instance_valuation u v) mdecl idecl hg hcl'.
  apply (H j idecl k cdecl pv iv bs hn hk hpv).
  - exact (tsat_agree _ _ _ _ _ _ _ _ (fstS ha) (fun _ => eqS_refl _) hp).
  - exact (ctor_fits_agree _ _ _ _ _ _ _ _ _ _ ha hfit).
  - destruct (sndS ha k cdecl hk) as [ht _].
    pose proof (tenv_agree _ _ _ _ _ _ _ bs ht (penv_agree _ _ _ _ _ pv (fstS ha))) as hE.
    intros q dd ind' u' args' hq hb hd hm. cbn zeta. intros e he hx.
    change (dconcl dd.(decl_type) = tInd ind' u' args') in hd.
    have hql := nth_error_Some_length hq.
    assert (hq' : nth_error (ctel cdecl) (#|cstr_args cdecl| - S q) = Some dd).
    { unfold ctel. rw -nth_error_rev; [exact hql|exact hq]. }
    destruct (proj1 (Forall_forall _ _) (ic_ctors _ _ _ hcl') cdecl (nth_error_In _ _ hk)) as [hT _].
    have hw := tclosed_nth _ _ _ _ _ hT hq'.
    destruct (spine_agree_wfm g1 g2 (subst_instance_valuation u v) P0 _ _ _ _ hg hw (fun i => hE (S q + i)))
      as [hdomains henv].
    have hds := dagree_dsetp_spine _ _ _ _ _ _ hdomains.
    have he1 := transpS (fun X => e ∈ X) (sym hds) he.
    have hhead := dconcl_wfm _ _ _ hw.
    rw hd in hhead. cbn in hhead. apply andb_prop in hhead as [_ hargs].
    pose proof (trans (map_interp_genv _ _ _ (subst_instance_valuation u v) _ _ _ hg hargs)
                  (map_interp_env g2 (subst_instance_valuation u v) _ _ args' (henv e))) as eargs.
    have eunc := fequal (fun f => unc dd.(decl_type) f e) (hE q).
    destruct hg as [_ [hi _]].
    have hx1 := transpS (fun X => _ ∈ X)
                  (sym (trans (hi ind' u v _ ltac:(rw hm; exact hkn)) (fequal (g_ind g2 ind' u v) eargs)))
                  (transpS (fun y => y ∈ _) (sym eunc) hx).
    exact (transp2S (fun l y => P _ l y) eargs eunc (IH1 q dd ind' u' args' hq hb hd hm e he1 hx1)).
Qed.

Section Rec.
  Context (univs : ContextSet.t) (retro : Retroknowledge.t)
    (kn : kername) (m : mutual_inductive_body) (rest : global_declarations).
  Context (hfresh : fresh_global kn rest).
  Context (bo : block_ok (mk_global_env univs rest retro) kn m).
  Context (hno : block_noocc kn m = false).

  Abbreviation g0 := (block_base (genv_of rest) kn m).
  Abbreviation L := (block_lfp g0 kn m).

  Lemma rec_hpar R R' w : tagree (gV g0 kn m R) w (gV g0 kn m R') w (ptel m).
  Proof.
    apply (tagree_tclosed (declared_name (mk_global_env univs rest retro)) _ _ w 0).
    - exact (genv_agree_trans _ _ _ _ (gV_agree_rest univs retro kn m rest R hfresh)
               (genv_agree_sym _ _ _ (gV_agree_rest univs retro kn m rest R' hfresh))).
    - exact (bo_params _ _ _ bo).
  Qed.

  Lemma rec_npars i idecl : nth_error m.(ind_bodies) i = Some idecl ->
    m.(ind_npars) = context_assumptions m.(ind_params).
  Proof. intros hn. exact (ic_npars _ _ _ (bo_closed _ _ _ bo i idecl hn)). Qed.

  Lemma rec_ind_eq ind idecl u v args :
    satisfies (subst_instance_valuation u v)
      (global_ext_constraints (mk_global_env univs rest retro, m.(ind_universes))) ->
    ind_sem_v (gself (mk_global_env univs rest retro) kn m) m idecl (subst_instance_valuation u v) args ⊂
      bbnd m (subst_instance_valuation u v) (inductive_ind ind) ->
    inductive_mind ind = kn ->
    nth_error m.(ind_bodies) (inductive_ind ind) = Some idecl ->
    pars_fit (gself (mk_global_env univs rest retro) kn m) m (subst_instance_valuation u v) args ∨
      exS ZFSet (fun x => x ∈ (gself (mk_global_env univs rest retro) kn m).(g_ind) ind u v args) ->
    (gself (mk_global_env univs rest retro) kn m).(g_ind) ind u v args ≡
    ind_sem (gself (mk_global_env univs rest retro) kn m) m idecl u v args.
  Proof.
    intros hw hb em hn hpre.
    assert (hpo : forall x,
      pars_fit (gself (mk_global_env univs rest retro) kn m) m (subst_instance_valuation u v) args ->
      x ∈ ind_sem_v (gself (mk_global_env univs rest retro) kn m) m idecl (subst_instance_valuation u v) args ->
      projs_ok idecl x).
    { intros x hf hx. exact (block_projs_ok univs retro kn m rest bo idecl _ _ args x hn hw hf hx). }
    unfold gself in *. cbn [declarations] in *.
    rw (genv_of_rec kn m rest hno) in hpre hb hpo |- *.
    rw ind_sem_v_eq. cbn [g_ind gV Pure.gV] in hpre |- *. rw em eqb_refl in hpre |- *.
    set (w := subst_instance_valuation u v) in *.
    have hg0 := block_base_ok (genv_of rest) kn m (genv_of_ok rest).
    have hnp := rec_npars _ _ hn.
    have hpos := bo_pos _ _ _ bo.
    assert (hfit : (if m.(ind_npars) <=? #|args| then TrueS else FalseS) ∧
                   tsat (gV g0 kn m L) w (ptel m) junk (firstn m.(ind_npars) args)).
    { destruct hpre as [[hle hp]|[x hx]]; [split; [exact hle|exact hp]|].
      destruct (fib_lfp_params g0 kn m hg0 hnp rec_hpar hpos w _ idecl args x hn hx) as [h1 [h2 _]].
      split; [exact h1|exact h2]. }
    destruct hfit as [hle hp].
    destruct (Nat.leb_spec m.(ind_npars) #|args|) as [hle'|]; [|destruct hle].
    apply (fib_lfp g0 kn m hg0 hnp rec_hpar hpos w _ idecl args hn hle' hp); [exact hb|].
    intros x hx. apply hpo; [split; [|exact hp]|exact hx].
    destruct (Nat.leb_spec m.(ind_npars) #|args|); [exact ttS|lia].
  Qed.

  (** A relevant type of the block is bounded by its universe, where the
      universe constraints hold and its parameters fit. *)
  Lemma rel_ind_bound idecl j w args :
    nth_error m.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
    satisfies w (global_ext_constraints (mk_global_env univs rest retro, m.(ind_universes))) ->
    pars_fit (gself (mk_global_env univs rest retro) kn m) m w args ->
    ind_sem_v (gself (mk_global_env univs rest retro) kn m) m idecl w args ⊂ bbnd m w j.
  Proof.
    intros hn hrel hw [hle hp] x hx. unfold bbnd, Pure.bbnd. rw hn hrel.
    apply ZFincomp in hx. destruct hx as [hx _]. refine (ZFuniv_trans _ _ _ hx _).
    have hnp := rec_npars _ _ hn.
    destruct (Nat.leb_spec m.(ind_npars) #|args|) as [hle'|]; [|destruct hle].
    have hpv : #|firstn m.(ind_npars) args| = context_assumptions m.(ind_params)
      by (rw length_firstn; lia).
    unfold ind_carrier. rw hrel.
    apply union_list_in_univ. apply all_in_mapi_rec. intros k cdecl hk. cbn.
    destruct (bo_small _ _ _ bo j idecl k cdecl w _ hn hk hw hrel hpv hp) as [hs].
    have ht := tset_in_univ _ _ _ _ _ hs.
    apply repl_in_univ; [exact ht|].
    intros e he. apply setMkPair_sorting; [apply tag_in_univ|].
    exact (ZFuniv_trans _ _ _ he ht).
  Qed.

  Lemma rec_sub ind idecl u v args x :
    inductive_mind ind = kn -> nth_error m.(ind_bodies) (inductive_ind ind) = Some idecl ->
    x ∈ (gself (mk_global_env univs rest retro) kn m).(g_ind) ind u v args ->
    pars_fit (gself (mk_global_env univs rest retro) kn m) m (subst_instance_valuation u v) args ∧
    x ∈ ind_sem (gself (mk_global_env univs rest retro) kn m) m idecl u v args ∧ projs_ok idecl x.
  Proof.
    intros em hn hx. unfold gself in *. cbn [declarations] in *.
    rw (genv_of_rec kn m rest hno) in hx |- *.
    rw ind_sem_v_eq. cbn [g_ind gV Pure.gV] in hx. rw em eqb_refl in hx.
    have hg0 := block_base_ok (genv_of rest) kn m (genv_of_ok rest).
    destruct (fib_lfp_params g0 kn m hg0 (rec_npars _ _ hn) rec_hpar (bo_pos _ _ _ bo)
                _ _ idecl args x hn hx) as [h1 [h2 [h3 h4]]].
    split; [split; [exact h1|exact h2]|split; [exact h3|exact h4]].
  Qed.

  (** Induction on the values of the block, along its least fixed point:
      the family of the values of the least fixed point of which [P] holds
      at the valuation of the instance is closed under the block's
      operator.  A recursive argument of a constructor whose arguments
      fit in that family, read at a tuple of its domains, is in the
      family at the block's own instance, which agrees with the valuation
      of the instance when the instance has the right length. *)
  Lemma rec_ind
    (hlets : forall i idecl, nth_error m.(ind_bodies) i = Some idecl ->
       Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true)
                              cdecl.(cstr_args)) idecl.(ind_ctors))
    u v P j a x :
    #|u| = #|abstract_instance m.(ind_universes)| ->
    Pure.rec_step_spine (gself (mk_global_env univs rest retro) kn m) kn m u v P ->
    x ∈ (gself (mk_global_env univs rest retro) kn m).(g_ind)
          {| inductive_mind := kn; inductive_ind := j |} u v a ->
    P j a x.
  Proof.
    intros hu H hx. unfold gself in H, hx. cbn [declarations] in H, hx.
    rw (genv_of_rec kn m rest hno) in H hx.
    cbn [g_ind gV Pure.gV inductive_mind inductive_ind] in hx. rw eqb_refl in hx.
    apply ZFincomp in hx. destruct hx as [_ hx].
    have hg0 := block_base_ok (genv_of rest) kn m (genv_of_ok rest).
    have hpos := bo_pos _ _ _ bo.
    destruct (nth_error m.(ind_bodies) 0) as [idecl0|] eqn:hn0.
    2:{ assert (hnil : m.(ind_bodies) = []) by (destruct (ind_bodies m); [reflexivity|discriminate]).
        assert (hf : vfam_le (blockΨ g0 kn m (fun _ _ _ _ => FalseS)) (fun _ _ _ _ => FalseS)).
        { intros w1 j1 a1 x1. unfold blockΨ, Pure.blockΨ. rw hnil. destruct j1; intros h; exact h. }
        destruct (block_lfp_least g0 kn m (fun _ _ _ _ => FalseS) (fun _ _ _ _ _ _ h => h) hf _ _ _ _ hx). }
    have hnp := rec_npars _ _ hn0.
    set (w := subst_instance_valuation u v) in *.
    pose (R := fun w1 j1 a1 x1 => L w1 j1 a1 x1 ∧ (vagree w1 w -> P j1 a1 x1)).
    assert (hRi : vfam_inv R).
    { intros w1 w2 h12 j1 a1 x1 [h1 h2]. split; [exact (block_lfp_inv _ _ _ w1 w2 h12 j1 a1 x1 h1)|].
      intros h2w. apply h2. exact (vagree_trans'' _ _ _ h12 h2w). }
    assert (hRl : vfam_le R L) by (intros w1 j1 a1 x1 h; exact (fstS h)).
    assert (hRc : vfam_le (blockΨ g0 kn m R) R).
    { intros w1 j1 a1 x1 h. split.
      - apply (block_lfp_closed g0 kn m hnp rec_hpar hpos).
        exact (blockΨ_mono g0 kn m hnp rec_hpar hpos R _ hRl w1 j1 a1 x1 h).
      - intros hw. have h1 := blockΨ_inv g0 kn m hg0 R hRi w1 w hw j1 a1 x1 h.
        unfold blockΨ, Pure.blockΨ in h1. destruct (nth_error (ind_bodies m) j1) as [idecl|] eqn:hn; [|destruct h1].
        destruct h1 as [hle [hp [hxs _]]].
        apply in_ind_sem_v in hxs. destruct hxs as [k [bs [ex hfit]]].
        destruct (Nat.leb_spec m.(ind_npars) #|a1|) as [hle'|]; [|destruct hle].
        have hpv : #|firstn (ind_npars m) a1| = ind_npars m by (rw length_firstn; lia).
        have hfitL := ctor_fits_vmono g0 kn m hnp hpos R L w j1 idecl _ _ k bs hRl hn hpv hp hfit.
        have hpL := tsat_agree _ _ _ _ _ _ _ _ (rec_hpar R L w) (fun _ => eqS_refl _) hp.
        unfold ctor_fits, Pure.ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|destruct hfit].
        destruct hfit as [_ [hts _]].
        assert (hl : Forall (fun d => option_default
                       (fun b => Box (forall E, interp (gV g0 kn m R) w E b ≡ interp (gV g0 kn m L) w E b))
                       d.(decl_body) True) (ctel cdecl)).
        { have hl := hlets _ _ hn. eapply Forall_forall in hl; [|exact (nth_error_In _ _ hk)].
          unfold ctel. apply Forall_rev. eapply Forall_impl; [exact hl|]. intros dd hdd.
          destruct (decl_body dd) as [b|] eqn:eb; [|exact I]. cbn. rw eb in hdd. cbn in hdd.
          constructor. intros E.
          exact (interp_genv_noocc (gV g0 kn m R) (gV g0 kn m L) _ b E kn (fun c u v => eqS_refl _) (gV_agree g0 kn m R L) hdd). }
        pose proof (tenv_lets _ _ _ _ _ _ bs hl (penv_agree _ _ _ _ _ (firstn (ind_npars m) a1) (rec_hpar R L w))) as hE.
        have hP := H j1 idecl k cdecl _ _ bs hn hk hpv hpL hfitL.
        rw firstn_skipn in hP. refine (transpS (fun y => P j1 a1 y) (sym ex) (hP _)).
        intros q dd ind' u' args' hq hb hd hm. cbn zeta. intros e he _.
        change (dconcl dd.(decl_type) = tInd ind' u' args') in hd.
        destruct (bo_recarg _ _ _ bo _ _ _ _ _ _ _ _ _ hn hk hq hb hd hm) as [hdom [-> hargs]].
        have hql := nth_error_Some_length hq.
        assert (hq' : nth_error (ctel cdecl) (#|cstr_args cdecl| - S q) = Some dd).
        { unfold ctel. rw -nth_error_rev; [exact hql|exact hq]. }
        have hmem := tsat_nth _ _ _ _ _ _ _ hts hq' hb.
        have hlen : #|ctel cdecl| = #|cstr_args cdecl| by (unfold ctel; now rw List.length_rev).
        have e1 : #|cstr_args cdecl| - S (#|cstr_args cdecl| - S q) = q by lia.
        have e2 : #|cstr_args cdecl| - (#|cstr_args cdecl| - S q) = S q by lia.
        rw hlen e1 e2 in hmem.
        destruct (spine_agree_noocc (gV g0 kn m R) (gV g0 kn m L) w kn dd.(decl_type) _ _
                    (fun c u v => eqS_refl _) (gV_agree g0 kn m R L) hdom (fun i => hE (S q + i)))
          as [hdomains henv].
        have hds := dagree_dsetp_spine _ _ _ _ _ _ hdomains.
        have hres := unc_in_spine _ _ _ _ _ _ hmem (transpS (fun X => e ∈ X) (sym hds) he).
        rw hd in hres.
        cbn [interp g_ind gV Pure.gV] in hres. rw hm eqb_refl in hres.
        apply ZFincomp in hres. destruct hres as [_ hres].
        have hR := hRi _ _ (vagree_abstract m u v hu) _ _ _ hres.
        pose proof (trans (map_interp_noocc (gV g0 kn m R) (gV g0 kn m L) w kn _ args'
                           (fun c u v => eqS_refl _) (gV_agree g0 kn m R L) hargs)
                      (map_interp_env (gV g0 kn m L) w _ _ args' (henv e))) as eargs.
        have eunc := fequal (fun f => unc dd.(decl_type) f e) (hE q).
        exact (transp2S (fun l y => P _ l y) eargs eunc (sndS hR (vagree_refl' w))). }
    exact (sndS (block_lfp_least g0 kn m R hRi hRc w j a x hx) (vagree_refl' w)).
  Qed.

  Lemma rec_noctors ind idecl u v args x :
    inductive_mind ind = kn -> nth_error m.(ind_bodies) (inductive_ind ind) = Some idecl ->
    idecl.(ind_ctors) = [] ->
    x ∈ (gself (mk_global_env univs rest retro) kn m).(g_ind) ind u v args -> FalseS.
  Proof.
    intros em hn hc hx. unfold gself in hx. cbn [declarations] in hx.
    rw (genv_of_rec kn m rest hno) in hx. cbn [g_ind gV Pure.gV] in hx. rw em eqb_refl in hx.
    have hg0 := block_base_ok (genv_of rest) kn m (genv_of_ok rest).
    destruct (fib_lfp_params g0 kn m hg0 (rec_npars _ _ hn) rec_hpar (bo_pos _ _ _ bo) _ _ idecl args x hn hx)
      as [_ [_ [h _]]].
    apply in_ind_sem_v in h. destruct h as [k [bs [_ hf]]].
    unfold ctor_fits, Pure.ctor_fits in hf. rw hc in hf. destruct k; destruct hf.
  Qed.
End Rec.

(** Two global interpretations that agree on the parameters and on the
    [let]s of the constructors give the same values to a branch's
    variables. *)
Lemma branch_sem_lets g1 g2 mdecl idecl k u v pv cv :
  tagree g1 (subst_instance_valuation u v) g2 (subst_instance_valuation u v) (ptel mdecl) ->
  (forall cdecl, nth_error idecl.(ind_ctors) k = Some cdecl ->
     Forall (fun d => option_default
       (fun b => Box (forall E, interp g1 (subst_instance_valuation u v) E b ≡
                                interp g2 (subst_instance_valuation u v) E b))
       d.(decl_body) True) (ctel cdecl)) ->
  branch_sem g1 mdecl idecl k u v pv cv ≡ branch_sem g2 mdecl idecl k u v pv cv.
Proof.
  intros hp hl. unfold branch_sem.
  destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|reflexivity].
  have hc := hl cdecl eq_refl.
  induction (seq 0 #|cstr_args cdecl|) as [|i l IH]; [reflexivity|].
  refine (fequal2 (fun x y => x :: y) _ IH).
  apply tenv_lets; [exact hc|]. exact (penv_agree _ _ _ _ _ _ hp).
Qed.

(** Extending a modelled environment by a declaration that checks against it. *)
Theorem env_model_cons univs retro kn d rest (Σ0 : global_env) :
  wf Σ0 -> Σ0.(universes) = univs -> fresh_global kn rest ->
  env_model (mk_global_env univs rest retro) ->
  decl_ok (mk_global_env univs rest retro) kn d ->
  env_model (mk_global_env univs ((kn, d) :: rest) retro).
Proof.
  intros wf0 e0 hfresh IH hdecl.
  pose proof (genv_agree_sym _ _ _ (Environment.genv_agree_fresh current_inductive_operations univs retro kn d rest hfresh)) as hgf.
  pose proof (genv_agree_sym _ _ _ (genv_agree_other kn d rest)) as hgo.
  assert (hagree : forall ind m idecl v,
    declared_inductive (mk_global_env univs ((kn, d) :: rest) retro) ind m idecl ->
    (ind.(inductive_mind) = kn -> block_noocc kn m = true) ->
    ind_agree (genv_of rest) v (genv_of ((kn, d) :: rest)) v m idecl).
  { intros ind m idecl v [hdm hn] hno.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[_ hdm']].
    - destruct hdecl as [_ bo].
      apply (ind_agree_noocc (declared_name (mk_global_env univs rest retro)) _ _ v kn m idecl hgf
               (bo_params _ _ _ bo) (fun c u v => eqS_refl _) hgo).
      exact (block_noocc_ctors _ _ _ _ (hno em) hn).
    - exact (ind_agree_closed _ _ _ v m idecl hgf (em_closed _ IH ind m idecl (conj hdm' hn))). }
  constructor.
  - intros c cb hc.
    destruct (Environment.declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [_ [hwty [hwb _]]].
      split; [exact (wfm_impl _ _ _ _ (Environment.declared_name_cons _ _ _ _ _) hwty)|].
      intros b e. exact (wfm_impl _ _ _ _ (Environment.declared_name_cons _ _ _ _ _) (hwb b e)).
    + destruct (em_wfm _ IH c cb hc') as [h1 h2]. split.
      * exact (wfm_impl _ _ _ _ (Environment.declared_name_cons _ _ _ _ _) h1).
      * intros b hb. exact (wfm_impl _ _ _ _ (Environment.declared_name_cons _ _ _ _ _) (h2 b hb)).
  - intros φ c cb u v γ hc hcu hv. constructor.
    destruct (Environment.declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [hud [hwty [_ [_ [_ [hsem]]]]]].
      rw (Environment.genv_of_head current_inductive_operations).
      have hv' := instance_valuation_satisfies (pst := pst) (mk_global_env univs ((kn, ConstantDecl cb) :: rest) retro)
                    Σ0 φ (cst_universes cb) u v wf0 e0 hud hcu hv.
      refine (transpS (fun X => _ ∈ X) _ (hsem _ hv')).
      refine (trans _ (sym (interp_subst_instance _ _ _ _ _ (genv_of_ok _)))).
      refine (trans _ (sym (Environment.interp_genv_fresh current_inductive_operations univs retro kn _ rest _ γ 0 _ hfresh hwty))).
      apply (interp_closed _ _ 0 _ _ _ _ hwty). intros n hn. lia.
    + destruct (em_type _ IH φ c cb u v γ hc' hcu hv) as [h].
      rw (Environment.genv_of_fresh current_inductive_operations); [exact hne|].
      destruct (em_wfm _ IH c cb hc') as [hwty _].
      refine (transpS (fun X => _ ∈ X) _ h).
      refine (trans (interp_subst_instance _ _ _ _ _ (genv_of_ok _)) _).
      refine (trans _ (sym (interp_subst_instance _ _ _ _ _ (genv_of_ok _)))).
      exact (sym (Environment.interp_genv_fresh current_inductive_operations univs retro kn d rest _ γ 0 _ hfresh hwty)).
  - intros c cb b u v γ hc hb. constructor.
    destruct (Environment.declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [_ [_ [hwb _]]]. have hwb' := hwb b hb.
      rw (Environment.genv_of_head current_inductive_operations). unfold const_val, Environment.const_val. rw hb.
      refine (trans _ (sym (interp_subst_instance _ _ _ _ _ (genv_of_ok _)))).
      refine (trans _ (sym (Environment.interp_genv_fresh current_inductive_operations univs retro kn _ rest _ γ 0 _ hfresh hwb'))).
      apply (interp_closed _ _ 0 _ _ _ _ hwb'). intros n hn. lia.
    + destruct (em_body _ IH c cb b u v γ hc' hb) as [h].
      rw (Environment.genv_of_fresh current_inductive_operations); [exact hne|].
      destruct (em_wfm _ IH c cb hc') as [_ hwb].
      refine (trans h _).
      refine (trans (interp_subst_instance _ _ _ _ _ (genv_of_ok _)) _).
      refine (trans _ (sym (interp_subst_instance _ _ _ _ _ (genv_of_ok _)))).
      exact (sym (Environment.interp_genv_fresh current_inductive_operations univs retro kn d rest _ γ 0 _ hfresh (hwb b hb))).
  - intros c cb k u v hc hk. constructor.
    destruct (Environment.declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [_ [hwty [_ [hq _]]]]. destruct (hq k hk) as [hb _].
      rw (Environment.genv_of_head current_inductive_operations). unfold const_val, Environment.const_val. rw hb hk.
      exact (sym (quot_val_ext _ _ _ _ _ (fun k t γ h => Environment.interp_genv_fresh current_inductive_operations univs retro kn _ rest _ γ k t hfresh h)
        (wfm_prod _) _ _ hwty)).
    + destruct (em_quot _ IH c cb k u v hc' hk) as [h].
      rw (Environment.genv_of_fresh current_inductive_operations); [exact hne|].
      destruct (em_wfm _ IH c cb hc') as [hwty _].
      refine (trans h _).
      exact (sym (quot_val_ext _ _ _ _ _ (fun k t γ h => Environment.interp_genv_fresh current_inductive_operations univs retro kn d rest _ γ k t hfresh h)
        (wfm_prod _) _ _ hwty)).
  - intros c cb k hc hk.
    destruct (Environment.declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [_ [_ [_ [hq _]]]]. exact (hq k hk).
    + exact (em_quot_ty _ IH c cb k hc' hk).
  - intros c cb u v hc hk. constructor.
    destruct (Environment.declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [_ [hwty [_ [_ [[hl] _]]]]].
      exact (lift_ok_ext _ _ _ _ _ (fun k t γ h => Environment.interp_genv_fresh current_inductive_operations univs retro kn _ rest _ γ k t hfresh h)
        (wfm_prod _) _ hwty (hl hk u v)).
    + destruct (em_quot_lift _ IH c cb u v hc' hk) as [h].
      destruct (em_wfm _ IH c cb hc') as [hwty _].
      exact (lift_ok_ext _ _ _ _ _ (fun k t γ h => Environment.interp_genv_fresh current_inductive_operations univs retro kn d rest _ γ k t hfresh h)
        (wfm_prod _) _ hwty h).
  - intros φ ind m idecl u v args hd hinf hu hv hpf. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + destruct hdecl as [hsup bo]. destruct (block_noocc kn m) eqn:hno.
      * have ha := hagree ind m idecl (subst_instance_valuation u v) hd (fun _ => hno).
        refine (trans _ (ind_sem_agree _ _ _ _ _ _ _ _ _ ha)).
        cbn. unfold ind_of, Pure.ind_of, extend_inductive_environment, Environment.extend_inductive_environment. cbn. unfold current_inductive_carrier, Pure.current_inductive_carrier. fold block_noocc. rw em eqb_refl hno hn. apply comp_true. intros x hx. split.
        -- destruct hpf as [hle hp]. split; [exact hle|].
           exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp).
        -- refine (block_projs_ok univs retro kn m rest bo idecl _ _ args x hn _ _ _).
           ++ exact (instance_valuation_satisfies (pst := pst) (mk_global_env univs ((kn, InductiveDecl m) :: rest) retro)
                       Σ0 φ _ u v wf0 e0 (bo_udecl _ _ _ bo) hu hv).
           ++ exact hpf.
           ++ exact (transpS (fun X => x ∈ X) (ind_sem_agree _ _ _ _ _ _ _ _ _ ha) hx).
      * refine (rec_ind_eq univs retro kn m rest hfresh bo hno ind idecl u v args _ _ em hn (orS_introl _ _ hpf)).
        { exact (instance_valuation_satisfies (pst := pst) (mk_global_env univs ((kn, InductiveDecl m) :: rest) retro)
                   Σ0 φ _ u v wf0 e0 (bo_udecl _ _ _ bo) hu hv). }
        destruct (supported_rec _ _ hsup hno) as [hpb|hrb].
        -- exact (ind_sem_v_prop_sub _ _ _ _ _ _ hn (proj1 (prop_block_body _ _ _ _ hpb hn))).
        -- apply (rel_ind_bound univs retro kn m rest bo idecl _ _ args hn
                    (rel_block_relevant _ _ _ _ hrb hn)); [|exact hpf].
           exact (instance_valuation_satisfies (pst := pst) (mk_global_env univs ((kn, InductiveDecl m) :: rest) retro)
                    Σ0 φ _ u v wf0 e0 (bo_udecl _ _ _ bo) hu hv).
    + have ha := hagree ind m idecl (subst_instance_valuation u v) hd (fun e => match hne e with end).
      refine (trans _ (ind_sem_agree _ _ _ _ _ _ _ _ _ ha)).
      destruct (genv_agree_other kn d rest) as [_ [hi _]].
      refine (trans (hi ind u v args (neq_negb _ _ hne)) _).
      assert (hpf' : pars_fit (genv_of rest) m (subst_instance_valuation u v) args).
      { destruct hpf as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp). }
      destruct (em_ind _ IH φ ind m idecl u v args (conj hdm' hn) hinf hu hv hpf') as [h]. exact h.
  - intros ind m idecl u v args x hd hinf hx. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + destruct hdecl as [hsup bo]. destruct (block_noocc kn m) eqn:hno.
      * have ha := hagree ind m idecl (subst_instance_valuation u v) hd (fun _ => hno).
        assert (hx2 : x ∈ { y ϵ ind_sem (genv_of rest) m idecl u v args ∣
                              pars_fit (genv_of rest) m (subst_instance_valuation u v) args ∧
                              projs_ok idecl y }).
        { revert hx. cbn. unfold ind_of, Pure.ind_of, extend_inductive_environment, Environment.extend_inductive_environment. cbn. unfold current_inductive_carrier, Pure.current_inductive_carrier. fold block_noocc. rw em eqb_refl hno hn. intros hx. exact hx. }
        clear hx. apply ZFincomp in hx2. destruct hx2 as [hx [[hle hp] hpo]]. split; [|split].
        -- split; [exact hle|].
           exact (tsat_agree _ _ _ _ _ _ _ _ (fstS ha) (fun _ => eqS_refl _) hp).
        -- exact (transpS (fun X => x ∈ X) (ind_sem_agree _ _ _ _ _ _ _ _ _ ha) hx).
        -- exact hpo.
      * exact (rec_sub univs retro kn m rest hfresh bo hno ind idecl u v args x em hn hx).

    + have ha := hagree ind m idecl (subst_instance_valuation u v) hd (fun e => match hne e with end).
      destruct (genv_agree_other kn d rest) as [_ [hi _]].
      have hx' := transpS (fun X => x ∈ X) (hi ind u v args (neq_negb _ _ hne)) hx.
      destruct (em_sub _ IH ind m idecl u v args x (conj hdm' hn) hinf hx') as [[[hle hp] [h hpo]]].
      split; [split; [exact hle|]|split; [exact (transpS (fun X => x ∈ X) (ind_sem_agree _ _ _ _ _ _ _ _ _ ha) h)|exact hpo]].
      exact (tsat_agree _ _ _ _ _ _ _ _ (fstS ha) (fun _ => eqS_refl _) hp).
  - intros ind m idecl u v args hd hni hpf. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + destruct hdecl as [hsup bo]. destruct (block_noocc kn m) eqn:hno.
      * cbn. unfold ind_of, Pure.ind_of, extend_inductive_environment, Environment.extend_inductive_environment. cbn. unfold current_inductive_carrier, Pure.current_inductive_carrier. fold block_noocc. rw em eqb_refl hno hn.
        apply comp_sorted. apply ind_sem_noctors_sorted. destruct (ind_ctors idecl) eqn:hce; [reflexivity|].
        exfalso. apply hni. left. rw hce. discriminate.
      * have hc : ind_ctors idecl = [].
        { destruct (ind_ctors idecl) eqn:hce; [reflexivity|]. exfalso. apply hni. left. rw hce. discriminate. }
        assert (e : (genv_of ((kn, InductiveDecl m) :: rest)).(g_ind) ind u v args ≡ ∅).
        { apply ZFext; intros x hx; [|destruct (ZFinempty _ hx)].
          destruct (rec_noctors univs retro kn m rest hfresh bo hno ind idecl u v args x em hn hc hx). }
        refine (transpS (fun X => X ∈ _) (sym e) _). unfold interp_sort.
        destruct Sort.to_csort; [apply empty_in_power|apply empty_in_power|apply empty_in_univ].
    + have ha := hagree ind m idecl (subst_instance_valuation u v) hd (fun e => match hne e with end).
      destruct (genv_agree_other kn d rest) as [_ [hi _]].
      refine (transpS (fun X => X ∈ _) (sym (hi ind u v args (neq_negb _ _ hne))) _).
      assert (hpf' : pars_fit (genv_of rest) m (subst_instance_valuation u v) args).
      { destruct hpf as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp). }
      destruct (em_empty _ IH ind m idecl u v args (conj hdm' hn) hni hpf') as [h]. exact h.
  - intros ind m idecl u v args x hd hc hx. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + destruct hdecl as [hsup bo]. destruct (block_noocc kn m) eqn:hno.
      * cbn in hx. unfold ind_of, Pure.ind_of, extend_inductive_environment, Environment.extend_inductive_environment in hx. cbn in hx. unfold current_inductive_carrier, Pure.current_inductive_carrier in hx. fold block_noocc in hx. rw em eqb_refl hno hn in hx.
        apply ZFincomp in hx. destruct hx as [hx _].
        unfold ind_sem, Pure.ind_sem in hx. apply ZFincomp in hx. destruct (sndS hx) as [k [bs [_ hf]]].
        unfold ctor_fits, Pure.ctor_fits in hf. rw hc in hf. destruct k; destruct hf.
      * exact (rec_noctors univs retro kn m rest hfresh bo hno ind idecl u v args x em hn hc hx).
    + destruct (genv_agree_other kn d rest) as [_ [hi _]].
      have hx' := transpS (fun X => x ∈ X) (hi ind u v args (neq_negb _ _ hne)) hx.
      destruct (em_noctors _ IH ind m idecl u v args x (conj hdm' hn) hc hx') as [h]. exact h.
  - intros ind k m idecl u v args [hdm hn]. constructor.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + cbn. try unfold ctor_of, Pure.ctor_of, Environment.ctor_of. rw em eqb_refl hn. reflexivity.
    + destruct (genv_agree_other kn d rest) as [_ [_ [hk _]]].
      refine (trans (hk ind k u v args (neq_negb _ _ hne)) _).
      destruct (em_ctor _ IH ind k m idecl u v args (conj hdm' hn)) as [h]. exact h.
  - intros ind k m idecl u v pv cv hd. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + destruct hdecl as [hsup bo].
      refine (trans (_ : _ ≡ branch_sem (genv_of rest) m idecl k u v pv cv) _).
      { cbn. unfold branch_of, Pure.branch_of, Environment.branch_of. rw em eqb_refl hn. reflexivity. }
      destruct (block_noocc kn m) eqn:hno.
      * exact (branch_sem_agree _ _ _ _ _ _ _ _ _ _ _ (hagree ind m idecl _ hd (fun _ => hno))).
      * apply branch_sem_lets.
        -- exact (tagree_tclosed _ _ _ _ 0 _ hgf (bo_params _ _ _ bo)).
        -- intros cdecl hk. have hl := rec_block_lets _ _ _ _ (supported_rec _ _ hsup hno) hn.
           eapply Forall_forall in hl; [|exact (nth_error_In _ _ hk)].
           unfold ctel. apply Forall_rev. eapply Forall_impl; [exact hl|]. intros dd hdd.
           destruct (decl_body dd) as [b|] eqn:eb; [|exact I]. cbn. rw eb in hdd. cbn in hdd.
           constructor. intros E.
           exact (interp_genv_noocc (genv_of rest) (genv_of ((kn, InductiveDecl m) :: rest)) _ b E kn (fun c u v => eqS_refl _) hgo hdd).
    + have ha := hagree ind m idecl (subst_instance_valuation u v) hd (fun e => match hne e with end).
      refine (trans _ (branch_sem_agree _ _ _ _ _ _ _ _ _ _ _ ha)).
      destruct (genv_agree_other kn d rest) as [_ [_ [_ hb]]].
      refine (trans (hb ind k u v pv cv (neq_negb _ _ hne)) _).
      destruct (em_branch _ IH ind k m idecl u v pv cv (conj hdm' hn)) as [h]. exact h.
  - intros ind m idecl [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
    + destruct hdecl as [_ bo]. exact (ind_closed_impl _ _ _ _ (fun c h => h) (bo_closed _ _ _ bo _ _ hn)).
    + exact (ind_closed_impl _ _ _ _ (Environment.declared_name_cons _ _ _ _ _)
               (em_closed _ IH ind m idecl (conj hdm' hn))).
  - intros kn' m hdm.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
    + destruct hdecl as [_ bo]. exact (bo_udecl _ _ _ bo).
    + exact (em_udecl _ IH _ _ hdm').
  - intros ind m idecl k cdecl v pv hd hk hv hps hpv hf. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[hne hdm']].
    + destruct hdecl as [_ bo]. destruct (bo_small _ _ _ bo _ _ _ _ v pv hn hk hv hps hpv hf) as [h].
      exact h.
    + destruct (hagree ind m idecl v hd (fun e => match hne e with end)) as [hp hc].
      destruct (hc k cdecl hk) as [ht _].
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
      destruct (em_small _ IH ind m idecl k cdecl v pv (conj hdm' hn) hk hv hps hpv hfr) as [hr].
      exact (tsmall_agree _ _ _ _ _ _ _ _ ht (penv_agree _ _ _ _ _ _ hp) hr).
  - intros ind m idecl s k cdecl [hdm hn] hip hs hel hk.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
    + destruct hdecl as [_ bo]. exact (bo_single_ctors _ _ _ bo _ _ _ _ _ hn hip hs hel hk).
    + exact (em_single_ctors _ IH ind m idecl s k cdecl (conj hdm' hn) hip hs hel hk).
  - intros ind m idecl s cdecl v pv bs hd hip hs hel hk hv hpv hf hbl hbs. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[hne hdm']].
    + destruct hdecl as [_ bo].
      destruct (bo_single_args _ _ _ bo _ _ _ _ v pv bs hn hip hs hel hk hv hpv hf hbl hbs) as [h].
      exact h.
    + destruct (hagree ind m idecl v hd (fun e => match hne e with end)) as [hp hc].
      destruct (hc 0 cdecl hk) as [ht _].
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ ht)
                    (fun i => sym (penv_agree _ _ _ _ _ _ hp i)) hbs) as hbr.
      destruct (em_single_args _ IH ind m idecl s cdecl v pv bs (conj hdm' hn) hip hs hel hk hv hpv
                  hfr hbl hbr) as [h].
      exact h.
  - intros ind m idecl [hdm hn] hirr.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
    + destruct hdecl as [_ bo]. exact (bo_irr _ _ _ bo _ _ hn hirr).
    + exact (em_irr _ IH ind m idecl (conj hdm' hn) hirr).
  - intros ind m idecl [hdm hn] hne.
    destruct (inductive_mind ind == kn) eqn:hk.
    + have em := eqb_eq _ _ hk.
      have ed : d = InductiveDecl m.
      { destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ e]|[ne _]];
          [exact e|contradiction]. }
      subst d. destruct hdecl as [_ bo]. rw em. exact (bo_proj_rec _ _ _ bo _ _ hn hne).
    + have ne : inductive_mind ind <> kn by (intros e; rw e eqb_refl in hk; discriminate).
      have hdm' : declared_minductive (mk_global_env univs rest retro) (inductive_mind ind) m.
      { destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[e _]|[_ h]];
          [contradiction|exact h]. }
      exact (em_proj_rec _ IH ind m idecl (conj hdm' hn) hne).
  - intros ind m idecl cdecl v pv bs hd hne hk hv hpv hf hbl hbs j hj hjs. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[hne' hdm']].
    + destruct hdecl as [_ bo].
      destruct (bo_field_prop _ _ _ bo _ _ _ v pv bs hn hne hk hv hpv hf hbl hbs j hj hjs) as [h].
      exact h.
    + destruct (hagree ind m idecl v hd (fun e => match hne' e with end)) as [hp hc].
      destruct (hc 0 cdecl hk) as [ht _].
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ ht)
                    (fun i => sym (penv_agree _ _ _ _ _ _ hp i)) hbs) as hbr.
      destruct (em_field_prop _ IH ind m idecl cdecl v pv bs (conj hdm' hn) hne hk hv hpv hfr hbl hbr j hj hjs)
        as [h].
      exact h.
  - intros kn' m m' h1 h2.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh h1) as [[e1 hd1]|[ne1 h1']];
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh h2) as [[e2 hd2]|[ne2 h2']].
    + rw hd1 in hd2. now injection hd2.
    + contradiction.
    + contradiction.
    + exact (em_uniq _ IH _ _ _ h1' h2').
  - exact (em_prim_free _ IH).
  - intros kn' m u v P hdm hu H j a x hx. constructor.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[-> ->]|[hne hdm']].
    + destruct hdecl as [hsup bo]. destruct (block_noocc kn m) eqn:hno.
      * (* a variant: its values are its constructors' values, whose arguments do not mention it *)
        revert hx. cbn. unfold ind_of, Pure.ind_of, extend_inductive_environment, Environment.extend_inductive_environment. cbn. unfold current_inductive_carrier, Pure.current_inductive_carrier. fold block_noocc. cbn [inductive_mind inductive_ind]. rw eqb_refl hno.
        destruct (nth_error (ind_bodies m) j) as [idecl|] eqn:hn; [|intros hx; destruct (ZFinempty _ hx)].
        intros hx. apply ZFincomp in hx. destruct hx as [hx [[hle hp] _]].
        apply ZFincomp in hx. destruct hx as [_ [k [bs [ex hfit]]]].
        have hd : declared_inductive (mk_global_env univs ((kn, InductiveDecl m) :: rest) retro)
                    {| inductive_mind := kn; inductive_ind := j |} m idecl by (split; [exact hdm|exact hn]).
        have ha := hagree _ m idecl (subst_instance_valuation u v) hd (fun _ => hno).
        destruct (Nat.leb_spec m.(ind_npars) #|a|) as [hle'|]; [|destruct hle].
        have hpv : #|firstn (ind_npars m) a| = ind_npars m by (rw length_firstn; lia).
        have hfit' := ctor_fits_agree _ _ _ _ _ _ _ _ _ _ ha hfit.
        unfold ctor_fits, Pure.ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|destruct hfit].
        have hP := H j idecl k cdecl _ _ bs hn hk hpv
                     (tsat_agree _ _ _ _ _ _ _ _ (fstS ha) (fun _ => eqS_refl _) hp) hfit'.
        rw firstn_skipn in hP. refine (transpS (fun y => P j a y) (sym ex) (hP _)).
        intros q dd ind' u' args' hq hb hdec hm. exfalso.
        change (dconcl dd.(decl_type) = tInd ind' u' args') in hdec.
        have hv := block_noocc_ctors _ _ _ _ hno hn.
        eapply Forall_forall in hv; [|exact (nth_error_In _ _ hk)].
        destruct hv as [hv _]. eapply Forall_forall in hv; [|exact (nth_error_In _ _ hq)].
        have hc := dconcl_noocc _ _ (proj1 hv). rw hdec in hc. cbn in hc.
        rw hm eqb_refl in hc. discriminate.
      * exact (rec_ind univs retro kn m rest hfresh bo hno
                 (fun i idecl hn => rec_block_lets _ _ _ _ (supported_rec _ _ hsup hno) hn) u v P j a x hu H hx).
    + have hcl : forall j idecl, nth_error (ind_bodies m) j = Some idecl ->
                   ind_closed (declared_name (mk_global_env univs rest retro)) m idecl
        by (intros j' idecl hn; exact (em_closed _ IH {| inductive_mind := kn'; inductive_ind := j' |} m idecl
                                         (conj hdm' hn))).
      have H' := rec_step_spine_agree _ _ _ kn' m u v P hgf (declared_name_In _ _ _ hdm') hcl H.
      destruct (genv_agree_other kn d rest) as [_ [hi _]].
      have hx' := transpS (fun X => x ∈ X) (hi {| inductive_mind := kn'; inductive_ind := j |} u v a (neq_negb _ _ hne)) hx.
      destruct (em_rec_spine _ IH kn' m u v P hdm' hu H' j a x hx') as [h]. exact h.
  - intros ind m idecl k cdecl q dd Δd ind' u' args' s' [hdm hn] hk hq hb hd hm.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[_ hdm']].
    + destruct hdecl as [_ bo]. rw em in hm.
      have head := SpineProof.products_view_dconcl _ _ _ _ _ _ _ hd.
      exact (proj1 (proj2 (bo_recarg _ _ _ bo _ _ _ _ _ _ _ _ _ hn hk hq hb head hm))).
    + exact (em_recarg _ IH ind m idecl k cdecl q dd Δd ind' u' args' s' (conj hdm' hn) hk hq hb hd hm).
  - intros ind m idecl [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
    + destruct hdecl as [_ bo]. exact (tclosed_impl _ _ _ _ (Environment.declared_name_cons _ _ _ _ _) (bo_idxcl _ _ _ bo _ _ hn)).
    + exact (tclosed_impl _ _ _ _ (Environment.declared_name_cons _ _ _ _ _) (em_idxcl _ IH ind m idecl (conj hdm' hn))).
  - intros ind m idecl k cdecl v pv bs hd hk hv hpv hf hbs. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[hne hdm']].
    + destruct hdecl as [_ bo]. destruct (bo_cidx _ _ _ bo _ _ _ _ v pv bs hn hk hv hpv hf hbs) as [h]. exact h.
    + destruct (hagree ind m idecl v hd (fun e => match hne e with end)) as [hp hc].
      destruct (hc k cdecl hk) as [ht hci].
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ ht)
                    (fun i => sym (penv_agree _ _ _ _ _ _ hp i)) hbs) as hbr.
      destruct (em_cidx _ IH ind m idecl k cdecl v pv bs (conj hdm' hn) hk hv hpv hfr hbr) as [hr].
      have hti := tagree_tclosed _ _ _ v _ _ hgf (em_idxcl _ IH ind m idecl (conj hdm' hn)).
      have hr' := tsat_agree _ _ _ _ _ _ _ _ hti (penv_agree _ _ _ _ _ _ hp) hr.
      refine (transpS (fun l => tsat _ v _ _ l) _ hr').
      unfold cindices. refine (trans (hci _) _). apply map_interp_env.
      exact (tenv_agree _ _ _ _ _ _ _ _ ht (penv_agree _ _ _ _ _ _ hp)).
Qed.

Lemma or_right (kn c : kername) (b : bool) : b -> (kn == c) || b.
Proof. intros ->. now rw orb_true_r. Qed.

Lemma params_sat (Σ : global_env_ext) g
    (hsnd : forall Γ t T, Σ ;;; Γ |- t : T -> Pty Σ g Γ t T) Γ v bs :
  All_local_env (lift_typing typing Σ) Γ -> satisfies v (global_ext_constraints Σ) ->
  tsat g v (List.rev Γ) junk bs -> sat_ctx g v (tenv g v (List.rev Γ) junk bs) Γ.
Proof.
  intros hΓ hv hs.
  assert (hw : All_local_env (lift_typing1 (fun Δ t T => (Σ ;;; Δ |- t : T) × Pty Σ g Δ t T)) ([] ,,, Γ)).
  { rw app_context_nil_l. eapply All_local_env_impl; [exact hΓ|]. intros Δ j hj.
    eapply lift_typing_impl; [exact hj|]. intros t T h. exact (h, hsnd _ _ _ h). }
  destruct (wfl_sat Σ g [] Γ hw) as [h].
  pose proof (h v _ hv ttS (tsat_sat_ass g v Γ junk bs hs)) as hc. rw app_nil_r in hc. exact hc.
Qed.

(** The indices of a type of a block are in the fragment, under its
    parameters: its arity is typed. *)
Lemma ind_indices_closed (Σ : global_env_ext) g
    (hsnd : forall Γ t T, Σ ;;; Γ |- t : T -> Pty Σ g Γ t T) kn mdecl i idecl :
  on_ind_body (lift_typing typing) Σ kn mdecl i idecl ->
  tclosed (declared_name Σ) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices)).
Proof.
  intros hb. destruct (onArity hb) as [_ [s [hty _]]]. destruct (hsnd _ _ _ hty) as [hw _]. cbn in hw.
  rw (ind_arity_eq hb) in hw. destruct (Syntax.wfm_it_mkProd _ _ _ _ _ hw) as [_ hw2].
  destruct (Syntax.wfm_it_mkProd _ _ _ _ _ hw2) as [h _]. rw Nat.add_0_r in h. exact h.
Qed.

(** The arities of a block, which its constructors are checked against. *)
Lemma block_ok_arities univs retro kn mdecl rest :
  wf (mk_global_env univs rest retro) ->
  env_model (mk_global_env univs rest retro) ->
  on_udecl univs mdecl.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl ->
  block_ok (mk_global_env univs rest retro) kn (arities_decl mdecl).
Proof.
  intros wfr IH hud hoi.
  destruct (sound_in _ (ind_universes mdecl) _ IH wfr eq_refl) as [snd _].
  have hp := wfl_tclosed _ _ snd _ (onParams hoi).
  split.
  - exact hud.
  - exact hp.
  - intros i idecl hn. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i) as [idecl0|]; [|discriminate]. cbn in hn. injection hn as <-.
    split; [exact (eq_sym (onNpars hoi))|exact (tclosed_impl _ _ _ _ (fun c h => or_right kn c _ h) hp)|].
    constructor.
  - intros i idecl k cdecl v pv hn hk. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-. destruct k; cbn in hk; discriminate.
  - intros i idecl s k cdecl hn _ _ _ hk. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-. destruct k; cbn in hk; discriminate.
  - intros i idecl s cdecl v pv bs hn _ _ _ hk. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-. cbn in hk; discriminate.
  - intros i idecl hn hirr. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i) as [idecl0|] eqn:e; [|discriminate]. cbn in hn. injection hn as <-.
    have hb := Alli_nth_error _ _ _ _ _ _ (onInductives hoi) e.
    pose proof (ind_relevance_compat hb) as h. cbn in hirr. rw hirr in h.
    exact (irrelevant_propositional _ h).
  - intros i idecl k cdecl hn hk. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-.
    destruct k; cbn in hk; discriminate.
  - intros i idecl hn hne. exfalso. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-. now apply hne.
  - intros i idecl cdecl v pv bs hn hne. exfalso. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-. now apply hne.
  - intros i idecl k cdecl q dd ind' u' args' hn hk. exfalso. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-.
    destruct k; cbn in hk; discriminate.
  - intros i idecl hn. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i) as [idecl0|] eqn:e; [|discriminate]. cbn in hn. injection hn as <-.
    exact (ind_indices_closed _ _ snd _ _ _ _ (Alli_nth_error _ _ _ _ _ _ (onInductives hoi) e)).
  - intros i idecl k cdecl v pv bs hn hk. exfalso. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-.
    destruct k; cbn in hk; discriminate.
Qed.

(** ** The arities read at the block's least fixed point

    A recursive block of propositions is checked against its arities, in
    which the block has no constructors and no eliminations.  The arities
    environment is still sound when its types are read off the block's least
    fixed point, since they only have to be propositions there.  This is
    what tells the values of a constructor's arguments apart. *)

Lemma genv_agree_weaken (P Q : kername -> bool) g1 g2 :
  (forall c, Q c -> P c) -> genv_agree P g1 g2 -> genv_agree Q g1 g2.
Proof.
  intros hqp [hc [hi [hk hb]]]. split; [|split; [|split]]; intros *; intros h.
  - exact (hc _ _ _ (hqp _ h)).
  - exact (hi _ _ _ _ (hqp _ h)).
  - exact (hk _ _ _ _ _ (hqp _ h)).
  - exact (hb _ _ _ _ _ _ (hqp _ h)).
Qed.

Lemma gV_agree_rest' univs retro kn m m' rest R :
  fresh_global kn rest ->
  genv_agree (declared_name (mk_global_env univs rest retro))
    (genv_of rest) (gV (block_base (genv_of rest) kn m') kn m R).
Proof.
  intros hfresh.
  have fr : forall c, declared_name (mk_global_env univs rest retro) c -> (c == kn) = false.
  { intros c hc. destruct (eqb_spec c kn) as [e|]; [|reflexivity].
    exfalso. exact (Environment.declared_name_fresh univs retro kn rest c hfresh hc e). }
  split; [|split; [|split]]; cbn; try (intros; reflexivity).
  - intros ind u v args hc. now rw (fr _ hc).
  - intros ind k u v args hc. unfold ctor_of, Pure.ctor_of, Environment.ctor_of. now rw (fr _ hc).
  - intros ind k u v pv cv hc. unfold branch_of, Pure.branch_of, Environment.branch_of. now rw (fr _ hc).
Qed.

(** The arities, read off a family [X] of the block's types: sound as soon
    as the fibres of [X] are in their sorts. *)
Definition gAr (rest : global_declarations) kn mdecl (X : vfam) : genv :=
  gV (block_base (genv_of rest) kn (arities_decl mdecl)) kn mdecl X.

Lemma arities_rec_sound univs retro kn mdecl rest φ (X : vfam) :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  env_model (mk_global_env univs rest retro) ->
  env_model (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro) ->
  vfam_inv X ->
  fix_blocks (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) (gAr rest kn mdecl X) ->
  (forall u v j idecl args,
     consistent_instance_ext (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
       mdecl.(ind_universes) u ->
     satisfies v (global_ext_constraints
       (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)) ->
     nth_error mdecl.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
     pars_fit (gAr rest kn mdecl X) mdecl (subst_instance_valuation u v) args ->
     fib (bbnd mdecl (subst_instance_valuation u v)) (X (subst_instance_valuation u v)) j args ∈
       𝕍 (lvl (subst_instance_valuation u v) idecl.(ind_sort))) ->
  (forall Γ t T,
    (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) ;;; Γ |- t : T ->
    Pty (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
      (gAr rest kn mdecl X) Γ t T) ×
  (forall Γ pb t u A,
    cumulSpec0 typing (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
      Γ pb t u A ->
    Pcm (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
      (gAr rest kn mdecl X) Γ pb t u A).
Proof.
  intros wfr hfresh IH hma hXi hfb hX.
  set (gA := gAr rest kn mdecl X).
  assert (hra : genv_agree (declared_name (mk_global_env univs rest retro)) (genv_of rest) gA)
    by exact (gV_agree_rest' univs retro kn mdecl (arities_decl mdecl) rest _ hfresh).
  have fr : forall c, c <> kn -> (c == kn) = false.
  { intros c hc. destruct (eqb_spec c kn); [contradiction|reflexivity]. }
  assert (hcases : forall ind m idecl,
    declared_inductive (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro) ind m idecl ->
    (inductive_mind ind = kn /\ m = arities_decl mdecl) \/
    (inductive_mind ind <> kn /\ declared_inductive (mk_global_env univs rest retro) ind m idecl)).
  { intros ind m idecl [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn _ rest _ _ hfresh hdm) as [[em e]|[hne hdm']].
    - left. split; [exact em|]. now injection e.
    - right. split; [exact hne|exact (conj hdm' hn)]. }
  assert (hagr : forall ind m idecl v, declared_inductive (mk_global_env univs rest retro) ind m idecl ->
    ind_agree (genv_of rest) v gA v m idecl).
  { intros ind m idecl v hd. exact (ind_agree_closed _ _ _ v m idecl hra (em_closed _ IH ind m idecl hd)). }
  assert (hgi : forall ind u v args, inductive_mind ind <> kn ->
    gA.(g_ind) ind u v args = (genv_of rest).(g_ind) ind u v args).
  { intros ind u v args hne. cbn. now rw (fr _ hne). }
  pose (Σa := mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro).
  assert (hsubA : forall ind m idecl u v args x, declared_inductive Σa ind m idecl ->
    ind_informative idecl -> x ∈ gA.(g_ind) ind u v args ->
    pars_fit gA m (subst_instance_valuation u v) args ∧ x ∈ ind_sem gA m idecl u v args ∧ projs_ok idecl x).
  { intros ind m idecl u v args x hd hinf hx.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
    + exfalso. destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
      destruct (nth_error (ind_bodies mdecl) _); [|discriminate]. injection hn as <-.
      destruct hinf as [h|h]; apply h; reflexivity.
    + have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
      rw (hgi ind u v args hne) in hx.
      destruct (em_sub _ IH ind m idecl u v args x hd' hinf hx) as [[[hle hp] [h hpo]]].
      split; [split; [exact hle|]|split; [exact (transpS (fun X => x ∈ X) (ind_sem_agree _ _ _ _ _ _ _ _ _ ha) h)|exact hpo]].
      exact (tsat_agree _ _ _ _ _ _ _ _ (fstS ha) (fun _ => eqS_refl _) hp). }
  assert (hctorA : forall ind k m idecl u v args, declared_inductive Σa ind m idecl ->
    gA.(g_ctor) ind k u v args ≡ ctor_sem m idecl k u v args).
  { intros ind k m idecl u v args hd.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
    + destruct hd as [_ hn]. cbn. unfold ctor_of, Pure.ctor_of, Environment.ctor_of. rw em eqb_refl hn. reflexivity.
    + cbn. unfold ctor_of, Pure.ctor_of, Environment.ctor_of. rw (fr _ hne).
      destruct (em_ctor _ IH ind k m idecl u v args hd') as [h]. exact h. }
  assert (hbranchA : forall ind k m idecl u v pv cv, declared_inductive Σa ind m idecl ->
    gA.(g_branch) ind k u v pv cv ≡ branch_sem gA m idecl k u v pv cv).
  { intros ind k m idecl u v pv cv hd.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
    + destruct hd as [_ hn]. cbn. unfold branch_of, Pure.branch_of, Environment.branch_of. rw em eqb_refl hn.
      cbn in hn. rw nth_error_map in hn.
      destruct (nth_error (ind_bodies mdecl) _); [|discriminate]. injection hn as <-.
      unfold branch_sem. cbn. destruct k; reflexivity.
    + cbn. unfold branch_of, Pure.branch_of, Environment.branch_of. rw (fr _ hne).
      have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
      refine (trans _ (branch_sem_agree _ _ _ _ _ _ _ _ _ _ _ ha)).
      destruct (em_branch _ IH ind k m idecl u v pv cv hd') as [h]. exact h. }
  assert (hsingle_argsA : forall ind m idecl (s : sort) cdecl u v pv bs,
    declared_inductive Σa ind m idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    consistent_instance_ext (Σa, φ) m.(ind_universes) u -> satisfies v (global_ext_constraints (Σa, φ)) ->
    #|pv| = context_assumptions m.(ind_params) ->
    tsat gA (subst_instance_valuation u v) (ptel m) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat gA (subst_instance_valuation u v) (ctel cdecl) (penv gA (subst_instance_valuation u v) m pv) bs ->
    all_in (fun x => x ≡ ∅) bs).
  { intros ind m idecl s cdecl u v pv bs hd hip hs hel hk hu hv hpv hf hbl hbs.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
    + exfalso. destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
      destruct (nth_error (ind_bodies mdecl) _); [|discriminate]. injection hn as <-.
      discriminate hk.
    + have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
      destruct ha as [hp hc]. destruct (hc 0 cdecl hk) as [ht _].
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ ht)
                    (fun i => sym (penv_agree _ _ _ _ _ _ hp i)) hbs) as hbr.
      have hv' := instance_valuation_satisfies (pst := pst) (mk_global_env univs rest retro) (mk_global_env univs rest retro)
                    φ _ u v wfr eq_refl (em_udecl _ IH _ _ (proj1 hd')) hu hv.
      destruct (em_single_args _ IH ind m idecl s cdecl _ pv bs hd' hip hs hel hk hv' hpv hfr hbl hbr)
        as [h].
      exact h. }
  apply (model_sound_pty (@syntactic_guard_cofix cf gc pc guard_model)).
  - exact (gV_ok _ kn mdecl (block_base_ok _ kn _ (genv_of_ok rest)) _ hXi).
  - intros c cb u v γ hc hu hv.
    destruct (Environment.declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[_ e]|[_ hc']]; [discriminate|].
    destruct (em_type _ IH φ c cb u v γ hc' hu hv) as [h].
    destruct (em_wfm _ IH c cb hc') as [hw _].
    refine (transpS (fun X => _ ∈ X) _ h).
    exact (interp_genv _ _ _ 0 _ γ _ (wfm_subst_instance _ _ _ _ hw) hra).
  - intros c cb b u v γ hc hb.
    destruct (Environment.declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[_ e]|[_ hc']]; [discriminate|].
    destruct (em_body _ IH c cb b u v γ hc' hb) as [h].
    destruct (em_wfm _ IH c cb hc') as [_ hw].
    refine (trans h _).
    exact (interp_genv _ _ _ 0 _ γ _ (wfm_subst_instance _ _ _ _ (hw b hb)) hra).
  - intros c cb k u v hc hk.
    destruct (Environment.declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[_ e]|[_ hc']]; [discriminate|].
    destruct (em_quot _ IH c cb k u v hc' hk) as [h].
    destruct (em_wfm _ IH c cb hc') as [hw _].
    refine (trans h _).
    exact (quot_val_ext _ _ _ _ _ (fun k t γ h => interp_genv _ _ _ k t γ _ h hra) (wfm_prod _) _ _ hw).
  - intros c cb k hc hk.
    destruct (Environment.declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[_ e]|[_ hc']]; [discriminate|].
    exact (proj2 (em_quot_ty _ IH c cb k hc' hk)).
  - intros c cb u v hc hk.
    destruct (Environment.declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[_ e]|[_ hc']]; [discriminate|].
    destruct (em_quot_lift _ IH c cb u v hc' hk) as [h].
    destruct (em_wfm _ IH c cb hc') as [hw _].
    exact (lift_ok_ext _ _ _ _ _ (fun k t γ h => sym (interp_genv _ _ _ k t γ _ h hra)) (wfm_prod _) _ hw h).
  - intros ind m idecl u v args hd hinf hu hv hpf.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
    + exfalso. destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
      destruct (nth_error (ind_bodies mdecl) _); [|discriminate]. injection hn as <-.
      destruct hinf as [h|h]; apply h; reflexivity.
    + have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
      rw (hgi ind u v args hne).
      refine (trans _ (ind_sem_agree _ _ _ _ _ _ _ _ _ ha)).
      assert (hpf' : pars_fit (genv_of rest) m (subst_instance_valuation u v) args).
      { destruct hpf as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp). }
      destruct (em_ind _ IH φ ind m idecl u v args hd' hinf hu hv hpf') as [h]. exact h.
  - exact hsubA.
  - intros ind m idecl u v args hd hni hu hv hpf.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
    + destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
      destruct (nth_error (ind_bodies mdecl) (inductive_ind ind)) as [idecl0|] eqn:e0; [|discriminate].
      injection hn as <-. cbn. rw em eqb_refl.
      destruct (Sort.is_propositional (ind_sort idecl0)) eqn:hprop.
      * rw interp_sort_prop; [rw is_propositional_subst_instance; exact hprop|].
        apply ZFinpower. intros x hx.
        apply ZFincomp in hx. destruct hx as [hx _]. unfold bbnd, Pure.bbnd in hx. rw e0 hprop in hx. exact hx.
      * rw interp_sort_relevant; [rw is_propositional_subst_instance; exact hprop|].
        rw lvl_subst_instance. exact (hX u v _ idecl0 args hu hv e0 hprop hpf).
    + have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
      rw (hgi ind u v args hne).
      assert (hpf' : pars_fit (genv_of rest) m (subst_instance_valuation u v) args).
      { destruct hpf as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp). }
      destruct (em_empty _ IH ind m idecl u v args hd' hni hpf') as [h]. exact h.
  - exact hctorA.
  - exact hbranchA.
  - exact (em_closed _ hma).
  - intros ind m idecl k cdecl u v pv hd hk hu hv hps hpv hf.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
    + exfalso. destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
      destruct (nth_error (ind_bodies mdecl) _); [|discriminate]. injection hn as <-.
      destruct k; discriminate hk.
    + have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
      destruct ha as [hp hc]. destruct (hc k cdecl hk) as [ht _].
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
      have hv' := instance_valuation_satisfies (pst := pst) (mk_global_env univs rest retro) (mk_global_env univs rest retro)
                    φ _ u v wfr eq_refl (em_udecl _ IH _ _ (proj1 hd')) hu hv.
      destruct (em_small _ IH ind m idecl k cdecl _ pv hd' hk hv' hps hpv hfr) as [hr].
      exact (tsmall_agree _ _ _ _ _ _ _ _ ht (penv_agree _ _ _ _ _ _ hp) hr).
  - exact (em_single_ctors _ hma).
  - exact hsingle_argsA.
  - exact (em_irr _ hma).
  - exact (em_proj_rec _ hma).
  - intros ind m idecl cdecl u v pv bs hd hne hk hu hv hpv hf hbl hbs j hj hjs.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne' hd']].
    + exfalso. destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
      destruct (nth_error (ind_bodies mdecl) _); [|discriminate]. injection hn as <-. now apply hne.
    + have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
      destruct ha as [hp hc]. destruct (hc 0 cdecl hk) as [ht _].
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ ht)
                    (fun i => sym (penv_agree _ _ _ _ _ _ hp i)) hbs) as hbr.
      have hv' := instance_valuation_satisfies (pst := pst) (mk_global_env univs rest retro) (mk_global_env univs rest retro)
                    φ _ u v wfr eq_refl (em_udecl _ IH _ _ (proj1 hd')) hu hv.
      destruct (em_field_prop _ IH ind m idecl cdecl _ pv bs hd' hne hk hv' hpv hfr hbl hbr j hj hjs) as [h].
      exact h.
  - intros Γ mfix hp. apply (hfb Γ mfix hp).
    refine (@Build_guard_environment cf (Σa, φ) gA
      (gV_ok _ kn mdecl (block_base_ok _ kn _ (genv_of_ok rest)) _ hXi)
      hctorA (em_closed _ hma) hbranchA _ (em_single_ctors _ hma)
      hsingle_argsA (em_uniq _ hma) _ (em_recarg _ hma) _ (em_idxcl _ hma)).
    * intros ind m idecl u v args x hd hinf hx.
      destruct (hsubA ind m idecl u v args x hd hinf hx) as [h1 [h2 _]]. split; [exact h1|exact h2].
    * (* the induction principle: the block's arities have no eliminations, the others are
         the environment's *)
      intros kn' m u v P hdm hck hu hs j a x hx.
      destruct (declared_minductive_cons_inv univs retro kn _ rest _ _ hfresh hdm) as [[em e]|[hne hdm']].
      -- subst kn'. injection e as <-.
         cbn in hx. rw eqb_refl in hx. apply ZFincomp in hx. destruct hx as [hx _]. unfold bbnd, Pure.bbnd in hx.
         destruct (nth_error (ind_bodies mdecl) j) as [idecl|] eqn:hn; [|destruct (ZFinempty _ hx)].
         have hl : lookup_env Σa kn = Some (InductiveDecl (arities_decl mdecl)) by (cbn; now rw eqb_refl).
         unfold check_recursivity_kind in hck. rw hl in hck. apply andb_prop in hck as [_ hck].
         have h := proj1 (forallb_forall _ _) hck _ (in_map arities_body _ _ (nth_error_In _ _ hn)).
         discriminate h.
      -- have hcl : forall j idecl, nth_error (ind_bodies m) j = Some idecl ->
           ind_closed (declared_name (mk_global_env univs rest retro)) m idecl
           := fun j idecl hn => em_closed _ IH {| inductive_mind := kn'; inductive_ind := j |} m idecl (conj hdm' hn).
         have hs' := rec_step_spine_agree _ _ _ kn' m u v P hra (declared_name_In _ _ _ hdm') hcl
                       (SpineProof.rec_step_spine_of_rec_step _ _ _ _ _ _ hs).
         rw (hgi {| inductive_mind := kn'; inductive_ind := j |} u v a hne) in hx.
         destruct (em_rec_spine _ IH kn' m u v P hdm' hu hs' j a x hx) as [h]. exact h.
    * (* the indices of the values: the block's arities have no values, the others are the
         environment's *)
      intros ind m idecl u v args x hd hinf hu hv hx.
      destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
      -- exfalso. destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
         destruct (nth_error (ind_bodies mdecl) _); [|discriminate]. injection hn as <-.
         destruct hinf as [h|h]; apply h; reflexivity.
      -- have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
         rw (hgi ind u v args hne) in hx.
         destruct (em_indices (mk_global_env univs rest retro) φ _ IH wfr eq_refl ind m idecl u v args x
                     hd' hinf hu hv hx) as [h].
         exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_tclosed _ _ _ _ _ _ hra (em_idxcl _ IH _ _ _ hd'))
                  (penv_agree _ _ _ _ _ _ (fstS ha)) h).
  - exact (em_uniq _ hma).
  - exact (em_prim_free _ hma).
Qed.

Lemma variant_arities kn mdecl : variant_decl kn (arities_decl mdecl).
Proof.
  apply Forall_forall. intros x hx. cbn in hx.
  apply in_map_iff in hx as [y [<- _]]. cbn. constructor.
Qed.

End Conditions.

End ModelGlobal.

(** * RelBlock correctness *)

(** * The values of a recursive block in [Type] form small sets

    A value of a recursive block in [Type] is a tree: a constructor, the
    values of its arguments that are not recursive, and for each recursive
    argument, a family of values of the block indexed by the tuples of its
    domains, at parameters computed from the tuple.  When no argument
    depends on a recursive one, the constructor and the arguments that are
    not recursive range, at given parameters, over a small set that does
    not depend on the block, and so do the tuples.  The parameters of a node
    are determined by the path of these small choices from the root, so
    [ModelW] bounds the block's values by a small family indexed by the
    paths.  The small sets come from the typing of the constructors'
    arguments, read in the arities with the block's types made trivial. *)

Module ModelRelBlock (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelGlobal Z C.
Import L.

Set Default Goal Selector "!".

Section Conditions.
Context {gc : GuardChecker} {pc : PositivityCriterion}.

(** ** The shape of a recursive argument's type *)

(** Products and harmless lets ending in one of the block's [nb] types. *)
Fixpoint rtype (kn : kername) (nb : nat) (t : term) : bool :=
  match t with
  | tProd _ _ _ A B => no_ind_occ kn A && rtype kn nb B
  | tLetIn _ _ b A B _ => no_ind_occ kn b && no_ind_occ kn A && rtype kn nb B
  | tInd ind _ _ => (ind.(inductive_mind) == kn) && (ind.(inductive_ind) <? nb)
  | _ => false
  end.

Lemma rtype_rshape kn nb t : rtype kn nb t -> rshape t.
Proof.
  induction t; cbn; try discriminate; try reflexivity.
  - intros h. rtoProp. now apply IHt2.
  - intros h. rtoProp. now apply IHt3.
Qed.

Lemma rtype_dom_noocc kn nb t : rtype kn nb t -> dom_noocc kn t.
Proof.
  induction t; cbn; try discriminate; try reflexivity.
  - intros h. rtoProp. now rw IHt2.
  - intros h. apply andb_and in h as [prefix body]. now rw prefix (IHt3 body).
Qed.

(** ** What positivity adds to the shape of a recursive argument

    The review surface only asks a recursive argument's type to be a chain
    of products and harmless lets ending in an inductive type ([constructor_field_shapes]), the restriction
    positivity does not imply.  The model reads it with the rest: domains
    and indices free of the block, and a conclusion that is one of the
    block's types at its own instance. *)

Fixpoint pos_shape (kn : kername) (nb : nat) (u0 : Instance.t) (t : term) : bool :=
  match t with
  | tProd _ _ _ A B => no_ind_occ kn A && pos_shape kn nb u0 B
  | tLetIn _ _ b A B _ => no_ind_occ kn b && no_ind_occ kn A && pos_shape kn nb u0 B
  | tInd ind u l =>
    (ind.(inductive_mind) == kn) && (ind.(inductive_ind) <? nb) && (u == u0) && forallb (no_ind_occ kn) l
  | _ => false
  end.

Fixpoint rec_concl_strong (kn : kername) (mdecl : mutual_inductive_body) (t : term) : bool :=
  match t with
  | tProd _ _ _ A B => no_ind_occ kn A && rec_concl_strong kn mdecl B
  | tLetIn _ _ b A B _ => no_ind_occ kn b && no_ind_occ kn A && rec_concl_strong kn mdecl B
  | tInd ind u l =>
    (ind.(inductive_mind) == kn) && (ind.(inductive_ind) <? #|mdecl.(ind_bodies)|) &&
    (u == abstract_ind_instance mdecl) && forallb (no_ind_occ kn) l
  | _ => false
  end.

Fixpoint rec_args_strong (kn : kername) (mdecl : mutual_inductive_body) (recs : list nat)
    (T : list context_decl) : bool :=
  match T with
  | [] => true
  | d :: T =>
    forallb (fun i => noccur_between i 1 d.(decl_type) &&
                      option_default (noccur_between i 1) d.(decl_body) true) recs &&
    let isrec := match d.(decl_body) with
                 | None => negb (no_ind_occ kn d.(decl_type))
                 | Some _ => false
                 end in
    (negb isrec || rec_concl_strong kn mdecl d.(decl_type)) &&
    rec_args_strong kn mdecl (if isrec then 0 :: map S recs else map S recs) T
  end.

Lemma rec_concl_strong_of kn mdecl t :
  pos_shape kn #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) t ->
  rec_concl_strong kn mdecl t.
Proof.
  induction t; cbn; try discriminate.
  - intros h2. apply andb_prop in h2 as [h2 h2'].
    rw h2 /=. now apply IHt2.
  - intros h. apply andb_and in h as [prefix body]. now rw prefix (IHt3 body).
  - intros h2. exact h2.
Qed.

Lemma rec_args_strong_of kn mdecl recs T :
  rec_args_ok kn recs T ->
  (forall q d, nth_error T q = Some d -> d.(decl_body) = None -> no_ind_occ kn d.(decl_type) = false ->
     pos_shape kn #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) d.(decl_type)) ->
  rec_args_strong kn mdecl recs T.
Proof.
  induction T as [|d T IH] in recs |- *; cbn; [reflexivity|]. intros h hp.
  apply andb_prop in h as [h1 h3].
  rw h1 /=. apply andb_true_intro. split.
  - destruct (decl_body d) eqn:hb; [reflexivity|]. destruct (no_ind_occ kn (decl_type d)) eqn:hno; [reflexivity|].
    cbn. exact (rec_concl_strong_of _ _ _ (hp 0 d eq_refl hb hno)).
  - apply IH; [exact h3|]. intros q d' hq. exact (hp (S q) d' hq).
Qed.

(** The binder spine of products and lets ending in an inductive type. *)
Fixpoint pshape (t : term) : bool :=
  match t with
  | tProd _ _ _ _ B => pshape B
  | tLetIn _ _ _ _ B _ => pshape B
  | tInd _ _ _ => true
  | _ => false
  end.

Lemma prod_ind_pshape kn t : recursive_spine_shape kn t -> pshape t.
Proof.
  induction t; cbn; try discriminate; try reflexivity.
  - exact IHt2.
  - intros h. apply andb_and in h as [_ body]. exact (IHt3 body).
Qed.

Inductive substs_of (kn : kername) : term -> term -> Type :=
| so_refl t : substs_of kn t t
| so_step s k t t' : forallb (no_ind_occ kn) s ->
    substs_of kn (subst s k t) t' -> substs_of kn t t'.

Lemma pshape_subst s k t : pshape t -> pshape (subst s k t).
Proof. induction t in k |- *; cbn; try discriminate; try reflexivity; [apply IHt2|apply IHt3]. Qed.

Lemma pos_shape_subst kn nb u0 s k t :
  pshape t -> pos_shape kn nb u0 (subst s k t) -> pos_shape kn nb u0 t.
Proof.
  induction t in k |- *; cbn; try discriminate.
  - intros hs h. apply andb_prop in h as [h1 h2]. apply andb_true_intro.
    split; [exact (no_ind_occ_subst_rev _ _ _ _ h1)|exact (IHt2 _ hs h2)].
  - intros hs h. apply andb_and in h as [prefix body].
    apply andb_and in prefix as [value domain].
    apply andb_and. split.
    + apply andb_and. split; eapply no_ind_occ_subst_rev; eassumption.
    + exact (IHt3 _ hs body).
  - intros _ h. apply andb_prop in h as [h h4]. rw h /=. rw forallb_map in h4.
    apply forallb_forall. intros x hx. exact (no_ind_occ_subst_rev _ s k _ (proj1 (forallb_forall _ _) h4 x hx)).
Qed.

Lemma pos_shape_substs kn nb u0 t t' :
  substs_of kn t t' -> pshape t -> pos_shape kn nb u0 t' -> pos_shape kn nb u0 t.
Proof.
  induction 1 as [t|s k t t' free _ IH]; intros hs h; [exact h|].
  apply (pos_shape_subst _ _ _ s k _ hs). apply IH; [exact (pshape_subst _ _ _ hs)|exact h].
Qed.

Lemma pos_shape_of_positive kn mdecl Γ t :
  positive_field_certificate kn mdecl Γ t -> no_ind_occ kn t = false -> recursive_spine_shape kn t ->
  pos_shape kn #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) t.
Proof.
  induction 1 as [Γ ty hty|Γ l ind idecl hl hall [hk hn]|Γ na s b ty ty' T _ IH|Γ na sA sB ty ty' hty _ IH];
    cbn; intros hno hs; try discriminate.
  - congruence.
  - rw hk eqb_refl (proj2 (Nat.ltb_lt _ _) (nth_error_Some_length hn)) eqb_refl /=.
    apply All_forallb. eapply All_impl; [exact hall|]. intros x absent. exact absent.
  - apply andb_and in hs as [prefix body].
    apply andb_and in prefix as [value domain].
    rw value domain. cbn.
    apply (pos_shape_subst _ _ _ [b] 0 ty' (prod_ind_pshape _ _ body)).
    apply IH.
    + destruct (no_ind_occ kn (subst [b] 0 ty')) eqn:absent; [|reflexivity].
      pose proof (no_ind_occ_subst_rev _ _ _ _ absent) as absent_body.
      rw value domain absent_body in hno. discriminate.
    + apply recursive_spine_shape_subst; [cbn; now rw value|exact body].
  - rw hty /=. rw hty in hno. cbn in hno. exact (IH hno hs).
Qed.

(** The types of a telescope's assumptions are strictly positive, once the
    [let]s before them are substituted. *)
Lemma constructor_telescope_certificate_args kn mdecl i T t :
  constructor_telescope_certificate kn mdecl i T t ->
  forall q d, nth_error T q = Some d -> d.(decl_body) = None ->
  ∑ Γ ty', substs_of kn d.(decl_type) ty' × positive_field_certificate kn mdecl Γ ty'.
Proof.
  induction 1 as [Σ0 Γ t hp|Γ d T t hb ha _ IH|d b T t hb free _ IH]; intros q d' hq hb'.
  - destruct q; discriminate.
  - destruct q as [|q]; cbn in hq.
    + injection hq as <-. exact (Γ; (_; (so_refl kn _, ha))).
    + exact (IH q d' hq hb').
  - destruct q as [|q]; cbn in hq; [injection hq as <-; congruence|].
    have hq' : nth_error (subst_telescope [b] 0 T) q = Some (map_decl (subst [b] (q + 0)) d').
    { unfold subst_telescope. rw nth_error_mapi hq. reflexivity. }
    destruct (IH q _ hq' ltac:(cbn; now rw hb')) as [Γ' [ty' [hs hp]]].
    exact (Γ'; (ty'; (so_step kn [b] (q + 0) _ _ ltac:(cbn; now rw free) hs, hp))).
Qed.

Lemma noocc_substs kn t t' : substs_of kn t t' -> no_ind_occ kn t' -> no_ind_occ kn t.
Proof. induction 1 as [t|s k t t' free _ IH]; intros h; [exact h|]. exact (no_ind_occ_subst_rev _ _ _ _ (IH h)). Qed.

Lemma pshape_substs kn t t' : substs_of kn t t' -> pshape t -> pshape t'.
Proof. induction 1 as [t|s k t t' free _ IH]; intros h; [exact h|]. exact (IH (pshape_subst _ _ _ h)). Qed.

Lemma prod_shape_substs kn t t' :
  substs_of kn t t' -> recursive_spine_shape kn t -> recursive_spine_shape kn t'.
Proof.
  induction 1 as [t|s k t t' free _ IH]; intros shape; [exact shape|].
  apply IH. exact (recursive_spine_shape_subst _ _ _ _ free shape).
Qed.

Lemma rec_args_prod_shape kn T q d :
  constructor_field_shapes kn T -> nth_error T q = Some d -> d.(decl_body) = None ->
  no_ind_occ kn d.(decl_type) = false -> recursive_spine_shape kn d.(decl_type).
Proof.
  intros h hq hb hno. destruct (proj1 (Forall_forall _ _) h d (nth_error_In _ _ hq)) as [_ h2].
  have h3 := h2 hb. rw hno in h3. exact h3.
Qed.

(** A recursive block's constructor, checked positive, has recursive
    arguments of the shape the model reads. *)
Lemma rec_args_of_positive kn mdecl i cdecl :
  constructor_telescope_certificate kn mdecl i (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl i cdecl) ->
  rec_args_ok kn [] (ctel cdecl) -> constructor_field_shapes kn (ctel cdecl) -> rec_args_strong kn mdecl [] (ctel cdecl).
Proof.
  intros hpos h hpl. apply (rec_args_strong_of _ _ _ _ h). intros q d hq hb hno.
  have hq' : nth_error (ptel mdecl ++ ctel cdecl) (#|ptel mdecl| + q) = Some d
    by (rw nth_error_app2; [lia|]; now replace (#|ptel mdecl| + q - #|ptel mdecl|) with q by lia).
  destruct (constructor_telescope_certificate_args _ _ _ _ _ hpos _ _ hq' hb) as [Γ [ty' [hs hp]]].
  have hsh := rec_args_prod_shape _ _ _ _ hpl hq hb hno.
  apply (pos_shape_substs _ _ _ _ _ hs (prod_ind_pshape _ _ hsh)).
  apply (pos_shape_of_positive _ _ _ _ hp); [|exact (prod_shape_substs _ _ _ hs hsh)].
  destruct (no_ind_occ kn ty') eqn:e; [|reflexivity].
  now rw (noocc_substs _ _ _ hs e) in hno.
Qed.

Lemma rec_concl_rtype kn mdecl t : rec_concl_strong kn mdecl t -> rtype kn #|mdecl.(ind_bodies)| t.
Proof.
  induction t; cbn; try discriminate.
  - intros h. apply andb_prop in h as [h2 h3].
    rw h2 /=. exact (IHt2 h3).
  - intros h. apply andb_and in h as [prefix body]. now rw prefix (IHt3 body).
  - intros h. now rtoProp.
Qed.

(** The arguments of the conclusion of a product ending in an inductive
    type. *)
Definition dargs (t : term) : list term :=
  match dconcl t with tInd _ _ l => l | _ => [] end.

Definition concl_ind (t : term) : nat :=
  match dconcl t with tInd ind _ _ => ind.(inductive_ind) | _ => 0 end.

Lemma pos_shape_rtype kn nb u0 t : pos_shape kn nb u0 t -> rtype kn nb t.
Proof.
  induction t; cbn; try discriminate.
  - intros h. apply andb_prop in h as [h1 h2]. rw h1 /=. exact (IHt2 h2).
  - intros h. apply andb_and in h as [prefix body]. now rw prefix (IHt3 body).
  - intros h. now rtoProp.
Qed.

Lemma dsmall_incl g v n n' t γ : 𝕍 n ⊂ 𝕍 n' -> dsmall g v n t γ -> dsmall g v n' t γ.
Proof.
  intros hn. induction t in γ |- *; cbn [dsmall]; try (intros h; exact h).
  all: try solve [apply IHt3].
  destruct (Sort.is_propositional sB); [intros h; exact h|].
  intros [h1 h2]. split; [exact (hn _ h1)|]. intros a ha. exact (IHt2 _ (h2 a ha)).
Qed.

(** ** Inverting the typing of a product *)

Section Inv.
Context {cf : checker_flags} (Σ : global_env_ext) (g : genv).
Context (hsnd : forall Γ t T, Σ ;;; Γ |- t : T -> Pty Σ g Γ t T).
Context (hcm : forall Γ pb t u A, cumulSpec0 typing Σ Γ pb t u A -> Pcm Σ g Γ pb t u A).

Lemma prod_inv Γ na s1 s2 A B T :
  Σ ;;; Γ |- tProd na s1 s2 A B : T ->
  (Σ ;;; Γ |- A : tSort s1) × (Σ ;;; Γ ,, vass na s1 A |- B : tSort s2) ×
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
         interp g v γ T ≡ interp_sort v (Sort.sort_of_product s1 s2)).
Proof.
  intros h. remember (tProd na s1 s2 A B) as t eqn:e. induction h; try discriminate.
  - injection e as -> -> -> -> ->. destruct (lift_sort l) as [hA _].
    split; [exact hA|]. split; [exact h|]. constructor. intros v γ _ _. reflexivity.
  - destruct (IHh1 hsnd hcm e) as [hA [hB [hT]]]. split; [exact hA|]. split; [exact hB|].
    destruct (hcm _ _ _ _ _ c) as [hc']. constructor. intros v γ hv hγ.
    exact (trans (sym (sndS (hc' v γ hv hγ))) (hT v γ hv hγ)).
Qed.

(** A let binds its interpreted value; its result type is read in that
    extended environment, including when typing ends with conversion. *)
Lemma let_inv Γ na s b B t T U :
  Σ ;;; Γ |- tLetIn na s b B t T : U ->
  (Σ ;;; Γ |- b : B) × (Σ ;;; Γ ,, vdef na s b B |- t : T) ×
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    interp g v γ U ≡ interp g v (scons (interp g v γ b) γ) T).
Proof.
  intros h. remember (tLetIn na s b B t T) as source eqn:e.
  induction h; try discriminate.
  - injection e as -> -> -> -> -> ->.
    split; [exact (unlift_TermTyp l)|]. split; [assumption|].
    constructor. intros v γ _ _. exact (interp_subst0 _ _ _ _ _).
  - destruct (IHh1 hsnd hcm e) as [hb [ht [hU]]].
    split; [exact hb|]. split; [exact ht|].
    destruct (hcm _ _ _ _ _ c) as [hc]. constructor. intros v γ hv hγ.
    exact (trans (sym (sndS (hc v γ hv hγ))) (hU v γ hv hγ)).
Qed.

(** The typing of an inductive type gives its declaration, its instance and
    the typing of its arguments. *)
Lemma ind_inv Γ ind u args T :
  Σ ;;; Γ |- tInd ind u args : T ->
  ∑ mdecl idecl, declared_inductive Σ ind mdecl idecl ×
    consistent_instance_ext Σ mdecl.(ind_universes) u ×
    ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ×
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           interp g v γ T ≡ interp_sort v (subst_instance_sort u idecl.(ind_sort))).
Proof.
  intros h. remember (tInd ind u args) as t eqn:e. induction h; try discriminate.
  - injection e as -> -> ->. exists mdecl, idecl.
    split; [assumption|]. split; [assumption|]. split; [assumption|].
    constructor. intros v γ _ _. reflexivity.
  - destruct (IHh1 hsnd hcm e) as [mdecl [idecl [hd [hu [hc [hT]]]]]].
    exists mdecl, idecl. split; [exact hd|]. split; [exact hu|]. split; [exact hc|].
    destruct (hcm _ _ _ _ _ c) as [hc']. constructor. intros v γ hv hγ.
    exact (trans (sym (sndS (hc' v γ hv hγ))) (hT v γ hv hγ)).
Qed.

(** The values of the arguments of an inductive type fit its telescope. *)
Lemma ind_tsat Γ ind u args T :
  Σ ;;; Γ |- tInd ind u args : T ->
  ∑ mdecl idecl, declared_inductive Σ ind mdecl idecl ×
    (#|args| = context_assumptions (List.rev (ind_telescope mdecl idecl u))) ×
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           tsat g v (List.rev (ind_telescope mdecl idecl u)) γ (map (interp g v γ) args)) ×
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
           interp g v γ T ≡ interp_sort v (subst_instance_sort u idecl.(ind_sort))).
Proof.
  intros h. destruct (ind_inv _ _ _ _ _ h) as [mdecl [idecl [hd [_ [hc hT]]]]].
  exists mdecl, idecl. split; [exact hd|]. split; [exact (ctx_inst_length hc)|]. split; [|exact hT].
  constructor. intros v γ hv hγ. apply (ctx_inst_tsat g v (fun γ => sat_ctx g v γ Γ) Γ args _); [|exact hγ].
  eapply ctx_inst_impl; [exact hc|]. intros t U ht. destruct (hsnd _ _ _ ht) as [_ [hs]]. constructor.
  intros γ' hγ'. exact (hs v γ' hv hγ').
Qed.

Lemma interp_sort_relevant' v (s : sort) :
  Sort.is_propositional s = false -> interp_sort v s = 𝕍 (lvl v s).
Proof. destruct s; easy. Qed.

(** The canonical value of a recursive argument's type whose conclusion
    holds [∅]: the constant function.  Where the conclusion is at the
    instance [u0], its arguments have a property [Fit] its typing gives,
    also knowing the conclusion's type of the block and that the
    conclusion's type is within the universe [n]. *)
Lemma canon_typed' kn nb n u0 (Fit : valuation -> nat -> list ZFSet -> SProp)
    (hbot : forall v γ ind u l, inductive_mind ind = kn -> inductive_ind ind < nb ->
       ∅ ∈ interp g v γ (tInd ind u l))
    (hfit : forall Γ ind l T v γ, inductive_mind ind = kn -> Σ ;;; Γ |- tInd ind u0 l : T ->
       satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ -> (∀ X ∈ interp g v γ T, X ∈ 𝕍 n) ->
       Fit v (inductive_ind ind) (map (interp g v γ) l)) :
  forall t Γ T, rtype kn nb t -> Σ ;;; Γ |- t : T ->
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
         (∀ X ∈ interp g v γ T, X ∈ 𝕍 n) ->
         cur g v t γ (fun _ => ∅) ∈ interp g v γ t ∧ dsmall g v n t γ ∧
         (pos_shape kn nb u0 t -> ∀ e ∈ dset g v t γ, Fit v (concl_ind t) (map (interp g v (denv g v t γ e)) (dargs t)))).
Proof.
  induction t; intros Γ T; cbn [rtype]; try discriminate.
  - intros hr ht. apply andb_prop in hr as [_ hr2].
    destruct (prod_inv _ _ _ _ _ _ _ ht) as [hA [hB [hT]]].
    destruct (hsnd _ _ _ hA) as [_ [hAs]]. destruct (hsnd _ _ _ hB) as [_ [hBs]].
    destruct (IHt2 _ _ hr2 hB) as [IH].
    destruct (Sort.is_propositional sB) eqn:hs2.
    { (* A product into a proposition: its one value is [∅]. *)
      constructor. intros v γ hv hγ _. cbn [cur dsmall]. rw hs2. split; [|split; [exact ttS|]].
      2:{ intros _ e he. cbn in he. rw hs2 in he. destruct (ZFinempty _ he). }
      cbn. rw hs2. apply empty_in_propPi. intros a ha.
      assert (hsat : sat_ctx g v (scons a γ) (Γ ,, vass na sA t1))
        by (cbn; split; [exact hγ|split; [exact ha|exact ttS]]).
      pose proof (hBs v _ hv hsat) as hP. rw interp_tSort interp_sort_prop in hP; [exact hs2|].
      assert (hn : forall X, X ∈ interp g v (scons a γ) (tSort sB) -> X ∈ 𝕍 n).
      { intros X hX. rw interp_tSort interp_sort_prop in hX; [exact hs2|].
        apply sub_oneS_in_univ. apply ZFinpower in hX. exact hX. }
      have hc := fstS (IH v _ hv hsat hn).
      exact (transpS (fun x => x ∈ _) (in_prop_empty _ _ hP hc) hc). }
    constructor. intros v γ hv hγ hTn.
    set (m := lvl v (Sort.sort_of_product sA sB)).
    have hsop : interp_sort v (Sort.sort_of_product sA sB) = 𝕍 m.
    { apply interp_sort_relevant'. now rw sort_of_product_propositional. }
    pose proof (hAs v γ hv hγ) as hA'. rw interp_tSort in hA'.
    have hAm := lvl_product_dom v sA sB _ hs2 hA'.
    assert (hAn : interp g v γ t1 ∈ 𝕍 n).
    { apply hTn. refine (transpS (fun X => _ ∈ X) (sym (hT v γ hv hγ)) _). rw hsop. exact hAm. }
    assert (hsat : forall a, a ∈ interp g v γ t1 -> sat_ctx g v (scons a γ) (Γ ,, vass na sA t1)).
    { intros a ha. cbn. split; [exact hγ|split; [exact ha|exact ttS]]. }
    assert (hBm : ∀ a ∈ interp g v γ t1, interp g v (scons a γ) t2 ∈ 𝕍 m).
    { intros a ha. pose proof (hBs v _ hv (hsat a ha)) as h. rw interp_tSort in h.
      exact (lvl_product_cod v sA sB _ hs2 h). }
    assert (hIH : ∀ a ∈ interp g v γ t1,
              cur g v t2 (scons a γ) (fun _ => ∅) ∈ interp g v (scons a γ) t2 ∧
              dsmall g v n t2 (scons a γ) ∧
              (pos_shape kn nb u0 t2 -> ∀ e ∈ dset g v t2 (scons a γ),
                 Fit v (concl_ind t2) (map (interp g v (denv g v t2 (scons a γ) e)) (dargs t2)))).
    { intros a ha. apply (IH v _ hv (hsat a ha)). intros X hX. rw interp_tSort in hX.
      apply hTn. refine (transpS (fun Y => _ ∈ Y) (sym (hT v γ hv hγ)) _). rw hsop.
      exact (lvl_product_cod v sA sB _ hs2 hX). }
    split; [|split].
    + rw interp_prod_rel; [exact hs2|]. cbn [cur]. rw hs2.
      apply lam_in_pi; [exact hBm|]. intros a ha. exact (fstS (hIH a ha)).
    + cbn [dsmall]. rw hs2. split; [exact hAn|]. intros a ha. exact (fstS (sndS (hIH a ha))).
    + intros hps e he. cbn [pos_shape] in hps. apply andb_prop in hps as [_ hps].
      apply (in_dset_prod _ _ _ _ _ _ _ _ _ hs2) in he. destruct he as [a [ha [e' [he' ee]]]]. destruct (sym ee).
      change (dargs (tProd na sA sB t1 t2)) with (dargs t2).
      change (concl_ind (tProd na sA sB t1 t2)) with (concl_ind t2). cbn [denv].
      refine (transp2S (fun x y => Fit v (concl_ind t2) (map (interp g v (denv g v t2 (scons x γ) y)) (dargs t2)))
                (sym (pfst_pair a e')) (sym (psnd_pair a e')) _).
      exact (sndS (sndS (hIH a ha)) hps e' he').
  - intros hr ht. apply andb_prop in hr as [_ hrbody].
    destruct (let_inv _ _ _ _ _ _ _ _ ht) as [hb [hbody [hU]]].
    destruct (hsnd _ _ _ hb) as [_ [hbsem]].
    destruct (IHt3 _ _ hrbody hbody) as [IH].
    constructor. intros v γ hv hγ hUn.
    assert (hsat : sat_ctx g v (scons (interp g v γ t1) γ) (Γ ,, vdef na sB t1 t2)).
    { cbn. split; [exact hγ|]. split; [exact (hbsem v γ hv hγ)|reflexivity]. }
    assert (hTn : ∀ X ∈ interp g v (scons (interp g v γ t1) γ) t4, X ∈ 𝕍 n).
    { intros X hX. apply hUn.
      exact (transpS (fun Y => X ∈ Y) (sym (hU v γ hv hγ)) hX). }
    destruct (IH v _ hv hsat hTn) as [hc [hd hf]].
    cbn [cur dsmall]. split; [exact hc|]. split; [exact hd|].
    intros shape e he. cbn [pos_shape] in shape. apply andb_prop in shape as [_ shape].
    exact (hf shape e he).
  - intros hr ht. apply andb_prop in hr as [hk hj]. constructor. intros v γ hv hγ hTn. cbn [cur dsmall].
    split; [apply hbot; [now apply eqb_eq|now apply Nat.ltb_lt]|]. split; [exact ttS|].
    intros hps e _. cbn [pos_shape] in hps. apply andb_prop in hps as [hps _].
    apply andb_prop in hps as [_ hu]. apply eqb_eq in hu. subst ui.
    exact (hfit Γ ind args T v γ (eqb_eq _ _ hk) ht hv hγ hTn).
Qed.

Lemma canon_typed kn nb n
    (hbot : forall v γ ind u l, inductive_mind ind = kn -> inductive_ind ind < nb ->
       ∅ ∈ interp g v γ (tInd ind u l)) :
  forall t Γ T, rtype kn nb t -> Σ ;;; Γ |- t : T ->
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
         (∀ X ∈ interp g v γ T, X ∈ 𝕍 n) ->
         cur g v t γ (fun _ => ∅) ∈ interp g v γ t ∧ dsmall g v n t γ).
Proof.
  intros t Γ T hr ht.
  destruct (canon_typed' kn nb n Instance.empty (fun _ _ _ => TrueS) hbot (fun _ _ _ _ _ _ _ _ _ _ _ => ttS)
              t Γ T hr ht) as [h].
  constructor. intros v γ hv hγ hn. destruct (h v γ hv hγ hn) as [h1 [h2 _]]. split; [exact h1|exact h2].
Qed.

End Inv.

(** ** Telescopes whose types satisfy a property of the type and its
    environment *)

Section TallD.
Context (g : genv) (v : valuation).

Fixpoint tallD (Q : term -> (nat -> ZFSet) -> SProp) (T : list context_decl) (γ : nat -> ZFSet) : SProp :=
  match T with
  | [] => TrueS
  | d :: T =>
    match d.(decl_body) with
    | Some b => tallD Q T (scons (interp g v γ b) γ)
    | None => Q d.(decl_type) γ ∧ (∀ a ∈ interp g v γ d.(decl_type), tallD Q T (scons a γ))
    end
  end.

Lemma tallD_app Q T1 T2 γ :
  tallD Q T1 γ -> (forall bs, tsat g v T1 γ bs -> tallD Q T2 (tenv g v T1 γ bs)) ->
  tallD Q (T1 ++ T2) γ.
Proof.
  induction T1 as [|[na [b|] ty s] T1 IH] in γ |- *; cbn.
  - intros _ h. exact (h [] ttS).
  - intros h1 h2. exact (IH _ h1 h2).
  - intros [hq h1] h2. split; [exact hq|]. intros a ha.
    apply (IH _ (h1 a ha)). intros bs hbs. apply (h2 (a :: bs)). cbn.
    split; [exact ha|exact hbs].
Qed.

Lemma tallD_tsmall n Q T γ :
  (forall t E, Q t E -> interp g v E t ∈ 𝕍 n) -> tallD Q T γ -> tsmall g v n T γ.
Proof.
  intros hQ. induction T as [|[na [b|] ty s] T IH] in γ |- *; cbn; [intros h; exact h|apply IH|].
  intros [h1 h2]. split; [exact (hQ _ _ h1)|]. intros a ha. exact (IH _ (h2 a ha)).
Qed.

Lemma tallD_impl (Q Q' : term -> (nat -> ZFSet) -> SProp) T γ :
  (forall t E, Q t E -> Q' t E) -> tallD Q T γ -> tallD Q' T γ.
Proof.
  intros hQ. induction T as [|[na [b|] ty s] T IH] in γ |- *; cbn; [intros h; exact h|apply IH|].
  intros [h1 h2]. split; [exact (hQ _ _ h1)|]. intros a ha. exact (IH _ (h2 a ha)).
Qed.

End TallD.

Section SortsCtxD.
Context {cf : checker_flags} (Σ : global_env_ext) (g : genv).
Context (hsnd : forall Γ t T, Σ ;;; Γ |- t : T -> Pty Σ g Γ t T).

Lemma sorts_ctx_tallD (Q : term -> (nat -> ZFSet) -> SProp) Γ Δ us :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us ->
  forall v, satisfies v (global_ext_constraints Σ) ->
  (forall Γ' t s, Σ ;;; Γ' |- t : tSort s -> In s us ->
     forall E, sat_ctx g v E Γ' -> Q t E) ->
  forall γ, sat_ctx g v γ Γ -> tallD g v Q (List.rev Δ) γ.
Proof.
  induction Δ as [|[na [b|] ty s] Δ IH] in us |- *; cbn [List.rev].
  - intros _ v _ _ γ _. exact ttS.
  - intros [hΔ _] v hv hq γ hγ. apply tallD_app; [exact (IH _ hΔ v hv hq γ hγ)|].
    intros bs _. cbn. exact ttS.
  - destruct us as [|u us]; [intros []|].
    intros [hΔ [hj [e]]] v hv hq γ hγ.
    apply tallD_app; [exact (IH _ hΔ v hv (fun Γ' t s ht hs => hq Γ' t s ht (or_intror hs)) γ hγ)|].
    intros bs hbs. cbn. split; [|intros a _; exact ttS].
    set (E := tenv g v (List.rev Δ) γ bs).
    assert (hsh : sat_ctx g v (fun n => E (#|Δ| + n)) Γ).
    { apply (sat_ctx_ext g v Γ γ); [|exact hγ]. intros i. apply sym. unfold E.
      have e' := tenv_shift g v (List.rev Δ) γ bs i. rw List.length_rev in e'. exact e'. }
    have hsat := sorts_ctx_sat Σ g hsnd Γ Δ us hΔ v E hv hsh (tsat_sat_ass g v Δ γ bs hbs).
    destruct (lift_sort hj) as [hty _].
    exact (hq _ _ s hty (or_introl (eq_sym e)) E hsat).
Qed.

End SortsCtxD.

(** ** The recursive arguments among a constructor's arguments *)

Definition precs (recs : list nat) : nat -> bool := fun i => existsb (Nat.eqb i) recs.

Lemma precs_noccur recs t b :
  forallb (fun i => noccur_between i 1 t && option_default (noccur_between i 1) b true) recs ->
  (forall k, precs recs k -> noccur_between k 1 t) /\
  (forall k, precs recs k -> option_default (noccur_between k 1) b true).
Proof.
  intros h. split; intros k hk; unfold precs in hk; apply existsb_exists in hk as [i [hi e]];
    apply Nat.eqb_eq in e; subst i; eapply forallb_forall in h; try exact hi; now rtoProp.
Qed.

Lemma precs_map_S recs i : precs (map S recs) (S i) = precs recs i.
Proof.
  unfold precs. induction recs as [|r recs IH]; cbn; [reflexivity|]. now rw IH.
Qed.

Lemma agree_scons_same recs a a' γ γ' :
  a ≡ a' -> (forall i, precs recs i = false -> γ i ≡ γ' i) ->
  forall i, precs (map S recs) i = false -> scons a γ i ≡ scons a' γ' i.
Proof. intros ea h [|i] hi; [exact ea|]. apply h. now rw precs_map_S in hi. Qed.

Lemma agree_scons_rec recs a a' γ γ' :
  (forall i, precs recs i = false -> γ i ≡ γ' i) ->
  forall i, precs (0 :: map S recs) i = false -> scons a γ i ≡ scons a' γ' i.
Proof.
  intros h [|i] hi; [discriminate|]. apply h. unfold precs in hi |- *. cbn in hi.
  change (precs (map S recs) (S i) = false) in hi. now rw precs_map_S in hi.
Qed.

Lemma rec_args_cons kn mdecl recs d T :
  rec_args_strong kn mdecl recs (d :: T) ->
  (forall j, precs recs j -> noccur_between j 1 d.(decl_type)) /\
  (forall j, precs recs j -> option_default (noccur_between j 1) d.(decl_body) true) /\
  (match d.(decl_body) with
   | None => no_ind_occ kn d.(decl_type) = false -> rec_concl_strong kn mdecl d.(decl_type)
   | Some _ => True end) /\
  rec_args_strong kn mdecl
    (match d.(decl_body) with
     | None => if no_ind_occ kn d.(decl_type) then map S recs else 0 :: map S recs
     | Some _ => map S recs end) T.
Proof.
  cbn. intros h. apply andb_prop in h as [h1 h]. apply andb_prop in h as [h2 h3].
  destruct (precs_noccur _ _ _ h1) as [hn1 hn2]. split; [exact hn1|]. split; [exact hn2|].
  destruct (decl_body d); [split; [exact I|exact h3]|].
  destruct (no_ind_occ kn (decl_type d)); cbn in h2, h3; split; try exact h3.
  - intros e; discriminate.
  - intros _; exact h2.
Qed.

(** The types of the recursive arguments have the expected shape. *)
Definition rtypes (kn : kername) (nb : nat) (T : list context_decl) : Prop :=
  Forall (fun d => d.(decl_body) = None -> no_ind_occ kn d.(decl_type) = false -> rtype kn nb d.(decl_type)) T.

Lemma rec_args_rtypes kn mdecl recs T :
  rec_args_strong kn mdecl recs T -> rtypes kn #|mdecl.(ind_bodies)| T.
Proof.
  induction T as [|d T IH] in recs |- *; intros h; constructor.
  - destruct (rec_args_cons _ _ _ _ _ h) as [_ [_ [h3 _]]].
    intros hb hno. rw hb in h3. exact (rec_concl_rtype _ _ _ (h3 hno)).
  - destruct (rec_args_cons _ _ _ _ _ h) as [_ [_ [_ h4]]]. exact (IH _ h4).
Qed.

(** The types of the recursive arguments are products ending in one of the
    block's types at the instance [u0], with arguments free of the block. *)
Definition ptypes (kn : kername) (nb : nat) (u0 : Instance.t) (T : list context_decl) : Prop :=
  Forall (fun d => d.(decl_body) = None -> no_ind_occ kn d.(decl_type) = false ->
                   pos_shape kn nb u0 d.(decl_type)) T.

Lemma ptypes_rtypes kn nb u0 T : ptypes kn nb u0 T -> rtypes kn nb T.
Proof. intros h. eapply Forall_impl; [exact h|]. intros d hd hb hno. exact (pos_shape_rtype _ _ _ _ (hd hb hno)). Qed.

Lemma rec_concl_pos_shape kn mdecl t :
  rec_concl_strong kn mdecl t -> pos_shape kn #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) t.
Proof.
  induction t; cbn; try discriminate.
  - intros h. apply andb_prop in h as [h1 h2]. rw h1 /=. exact (IHt2 h2).
  - intros h. apply andb_and in h as [prefix body]. now rw prefix (IHt3 body).
  - intros h. exact h.
Qed.

Lemma rec_args_ptypes kn mdecl recs T :
  rec_args_strong kn mdecl recs T -> ptypes kn #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) T.
Proof.
  induction T as [|d T IH] in recs |- *; intros h; constructor.
  - destruct (rec_args_cons _ _ _ _ _ h) as [_ [_ [h3 _]]].
    intros hb hno. rw hb in h3. exact (rec_concl_pos_shape _ _ _ (h3 hno)).
  - destruct (rec_args_cons _ _ _ _ _ h) as [_ [_ [_ h4]]]. exact (IH _ h4).
Qed.

Lemma rtype_concl kn nb t :
  rtype kn nb t -> exists ind u l, dconcl t = tInd ind u l /\ inductive_mind ind = kn.
Proof.
  induction t; cbn; try discriminate.
  - intros h. apply andb_prop in h as [_ h]. exact (IHt2 h).
  - intros h. apply andb_prop in h as [_ h]. exact (IHt3 h).
  - intros h. apply andb_prop in h as [h _]. do 3 eexists. split; [reflexivity|]. now apply eqb_eq.
Qed.

Lemma cons_inj (x y : ZFSet) l l' : x :: l ≡ y :: l' -> x ≡ y ∧ l ≡ l'.
Proof. intros e. split; [exact (fequal (hd ∅) e)|exact (fequal (@tl _) e)]. Qed.

(** ** The tree of a value of a recursive block *)

Section Walks.
Context (kn : kername) (gT : genv) (w : valuation).

(** The values of the arguments, with the recursive ones replaced by the
    constant function, read in [gT]. *)
Fixpoint shadow (T : list context_decl) (γ : nat -> ZFSet) (bs : list ZFSet) : list ZFSet :=
  match T with
  | [] => []
  | d :: T =>
    match d.(decl_body) with
    | Some b => shadow T (scons (interp gT w γ b) γ) bs
    | None =>
      let a := if no_ind_occ kn d.(decl_type) then hd ∅ bs
               else cur gT w d.(decl_type) γ (fun _ => ∅) in
      a :: shadow T (scons a γ) (tl bs)
    end
  end.

(** The values of the arguments, the recursive ones given by their values
    at the tuples of their domains. *)
Fixpoint merge (T : list context_decl) (γ : nat -> ZFSet) (bs : list ZFSet)
    (h : nat -> ZFSet -> ZFSet) (q : nat) : list ZFSet :=
  match T with
  | [] => []
  | d :: T =>
    match d.(decl_body) with
    | Some b => merge T (scons (interp gT w γ b) γ) bs h (S q)
    | None =>
      (if no_ind_occ kn d.(decl_type) then hd ∅ bs else cur gT w d.(decl_type) γ (h q))
        :: merge T (scons (hd ∅ bs) γ) (tl bs) h (S q)
    end
  end.

(** The tuples of the domains of the [p]-th argument, if recursive. *)
Fixpoint domw (T : list context_decl) (γ : nat -> ZFSet) (bs : list ZFSet) (q p : nat) : ZFSet :=
  match T with
  | [] => ∅
  | d :: T =>
    match d.(decl_body) with
    | Some b => if p =? q then ∅ else domw T (scons (interp gT w γ b) γ) bs (S q) p
    | None =>
      if p =? q then (if no_ind_occ kn d.(decl_type) then ∅ else dset gT w d.(decl_type) γ)
      else domw T (scons (hd ∅ bs) γ) (tl bs) (S q) p
    end
  end.

(** The values of the arguments of the conclusion of the [p]-th argument,
    if recursive, at a tuple of its domains. *)
Fixpoint cargw (T : list context_decl) (γ : nat -> ZFSet) (bs : list ZFSet) (q p : nat) (e : ZFSet) :
    list ZFSet :=
  match T with
  | [] => []
  | d :: T =>
    match d.(decl_body) with
    | Some b => if p =? q then [] else cargw T (scons (interp gT w γ b) γ) bs (S q) p e
    | None =>
      if p =? q then
        (if no_ind_occ kn d.(decl_type) then []
         else map (interp gT w (denv gT w d.(decl_type) γ e)) (dargs d.(decl_type)))
      else cargw T (scons (hd ∅ bs) γ) (tl bs) (S q) p e
    end
  end.

End Walks.

(** The values of the [p]-th argument at the tuples of its domains. *)
Fixpoint hact (T : list context_decl) (bs : list ZFSet) (q p : nat) (e : ZFSet) : ZFSet :=
  match T with
  | [] => ∅
  | d :: T =>
    match d.(decl_body) with
    | Some _ => hact T bs (S q) p e
    | None => if p =? q then unc d.(decl_type) (hd ∅ bs) e else hact T (tl bs) (S q) p e
    end
  end.

(** The type of the block the values of the [p]-th argument are in. *)
Fixpoint cbw (T : list context_decl) (q p : nat) : nat :=
  match T with
  | [] => 0
  | d :: T => if p =? q then concl_ind d.(decl_type) else cbw T (S q) p
  end.

Section WalkLemmas.
Context (kn : kername) (gT : genv) (w : valuation).

Lemma domw_range T γ bs q p e : e ∈ domw kn gT w T γ bs q p -> q <= p.
Proof.
  induction T as [|d T IH] in γ, bs, q |- *; cbn; [intros h; destruct (ZFinempty _ h)|].
  destruct (decl_body d); destruct (Nat.eqb_spec p q); try lia; intros h; have := IH _ _ _ h; lia.
Qed.

Lemma merge_hext T γ bs h h' q :
  (forall p e, q <= p -> h p e ≡ h' p e) -> merge kn gT w T γ bs h q ≡ merge kn gT w T γ bs h' q.
Proof.
  induction T as [|d T IH] in γ, bs, q |- *; intros he; cbn; [reflexivity|].
  destruct (decl_body d); [apply IH; intros p e hp; apply he; lia|].
  refine (fequal2 (fun x y => x :: y) _ (IH (scons (hd ∅ bs) γ) (tl bs) (S q) (fun p e hp => he p e ltac:(lia)))).
  destruct no_ind_occ; [reflexivity|]. apply cur_ext_all. intros e. apply he. lia.
Qed.

Lemma merge_ext T γ bs h h' q :
  (forall p e, e ∈ domw kn gT w T γ bs q p -> h p e ≡ h' p e) ->
  merge kn gT w T γ bs h q ≡ merge kn gT w T γ bs h' q.
Proof.
  induction T as [|d T IH] in γ, bs, q |- *; intros he; cbn; [reflexivity|].
  destruct (decl_body d) eqn:hb.
  - apply IH. intros p e hp. apply he. cbn. rw hb. destruct (Nat.eqb_spec p q); [|exact hp].
    have := domw_range _ _ _ _ _ _ hp. lia.
  - refine (fequal2 (fun x y => x :: y) _ _).
    + destruct (no_ind_occ kn (decl_type d)) eqn:hno; [reflexivity|]. apply cur_ext.
      intros e he'. apply he. cbn. rw hb Nat.eqb_refl hno. exact he'.
    + apply IH. intros p e hp. apply he. cbn. rw hb. destruct (Nat.eqb_spec p q); [|exact hp].
      have := domw_range _ _ _ _ _ _ hp. lia.
Qed.

Lemma merge_length T γ bs h q : #|merge kn gT w T γ bs h q| = context_assumptions T.
Proof.
  induction T as [|d T IH] in γ, bs, q |- *; cbn; [reflexivity|].
  destruct (decl_body d); cbn; [apply IH|]. now rw IH.
Qed.

Lemma shadow_length T γ bs : #|shadow kn gT w T γ bs| = context_assumptions T.
Proof.
  induction T as [|d T IH] in γ, bs |- *; cbn; [reflexivity|].
  destruct (decl_body d); cbn; [apply IH|]. now rw IH.
Qed.

(** What the typing of a constructor's arguments says of their types, read
    in [gT]. *)
Definition QT (n nb : nat) (t : term) (E : nat -> ZFSet) : SProp :=
  interp gT w E t ∈ 𝕍 n ∧
  (rtype kn nb t -> cur gT w t E (fun _ => ∅) ∈ interp gT w E t ∧ dsmall gT w n t E).

(** The same, with what the typing says of the arguments of a recursive
    argument's conclusion at the instance [u0]. *)
Definition QTf (n nb : nat) (u0 : Instance.t) (Fit : nat -> list ZFSet -> SProp) (t : term) (E : nat -> ZFSet) : SProp :=
  QT n nb t E ∧
  (pos_shape kn nb u0 t -> ∀ e ∈ dset gT w t E, Fit (concl_ind t) (map (interp gT w (denv gT w t E e)) (dargs t))).

Lemma domw_small n nb T γ bs q p :
  rtypes kn nb T -> tallD gT w (QT n nb) T γ -> tsat gT w T γ bs ->
  domw kn gT w T γ bs q p ∈ 𝕍 n.
Proof.
  induction T as [|d T IH] in γ, bs, q |- *; intros hr ht hs; cbn; [apply empty_in_univ|].
  inversion hr as [|? ? hd hr']; subst. cbn in ht, hs.
  destruct (decl_body d) eqn:hb.
  - destruct (p =? q); [apply empty_in_univ|]. exact (IH _ _ _ hr' ht hs).
  - destruct (p =? q).
    + destruct (no_ind_occ kn (decl_type d)) eqn:hno; [apply empty_in_univ|].
      apply dset_in_univ. exact (sndS (sndS (fstS ht) (hd eq_refl eq_refl))).
    + destruct ht as [_ ht]. destruct hs as [ha hs]. exact (IH _ _ _ hr' (ht _ ha) hs).
Qed.

Lemma cargw_fit n nb u0 Fit T γ bs q p e :
  ptypes kn nb u0 T -> tallD gT w (QTf n nb u0 Fit) T γ -> tsat gT w T γ bs ->
  e ∈ domw kn gT w T γ bs q p -> Fit (cbw T q p) (cargw kn gT w T γ bs q p e).
Proof.
  induction T as [|d T IH] in γ, bs, q |- *; intros hr ht hs he; cbn in he |- *; [destruct (ZFinempty _ he)|].
  inversion hr as [|? ? hd hr']; subst. cbn in ht, hs.
  destruct (decl_body d) eqn:hb.
  - destruct (p =? q); [destruct (ZFinempty _ he)|]. exact (IH _ _ _ hr' ht hs he).
  - destruct (p =? q).
    + destruct (no_ind_occ kn (decl_type d)) eqn:hno; [destruct (ZFinempty _ he)|].
      exact (sndS (fstS ht) (hd eq_refl eq_refl) e he).
    + destruct ht as [_ ht]. destruct hs as [ha hs]. exact (IH _ _ _ hr' (ht _ ha) hs he).
Qed.

Lemma QT_incl n n' nb t E : 𝕍 n ⊂ 𝕍 n' -> QT n nb t E -> QT n' nb t E.
Proof.
  intros hn [h1 h2]. split; [exact (hn _ h1)|]. intros hr. destruct (h2 hr) as [h3 h4].
  split; [exact h3|exact (dsmall_incl _ _ _ _ _ _ hn h4)].
Qed.

Lemma QTf_incl n n' nb u0 (Fit Fit' : nat -> list ZFSet -> SProp) t E :
  𝕍 n ⊂ 𝕍 n' -> (forall j al, Fit j al -> Fit' j al) -> QTf n nb u0 Fit t E -> QTf n' nb u0 Fit' t E.
Proof.
  intros hn hF [h1 h2]. split; [exact (QT_incl _ _ _ _ _ hn h1)|]. intros hps e he. exact (hF _ _ (h2 hps e he)).
Qed.

Lemma merge_small n nb T γ bs h q :
  rtypes kn nb T -> tallD gT w (QT n nb) T γ -> tsat gT w T γ bs ->
  (forall p e, e ∈ domw kn gT w T γ bs q p -> h p e ∈ 𝕍 n) ->
  all_in (fun x => x ∈ 𝕍 n) (merge kn gT w T γ bs h q).
Proof.
  induction T as [|d T IH] in γ, bs, q |- *; intros hr ht hs hh; cbn; [exact ttS|].
  inversion hr as [|? ? hd hr']; subst. cbn in ht, hs.
  destruct (decl_body d) eqn:hb.
  - apply (IH _ _ _ hr' ht hs). intros p e he. apply hh. cbn. rw hb.
    destruct (Nat.eqb_spec p q); [|exact he]. have := domw_range _ _ _ _ _ _ he. lia.
  - destruct ht as [hq ht]. destruct hs as [ha hs]. split.
    + destruct (no_ind_occ kn (decl_type d)) eqn:hno.
      * exact (ZFuniv_trans _ _ _ ha (fstS hq)).
      * apply cur_in_univ; [exact (sndS (sndS hq (hd eq_refl eq_refl)))|].
        intros e he. apply hh. cbn. rw hb Nat.eqb_refl hno. exact he.
    + apply (IH _ _ _ hr' (ht _ ha) hs). intros p e he. apply hh. cbn. rw hb.
      destruct (Nat.eqb_spec p q); [|exact he]. have := domw_range _ _ _ _ _ _ he. lia.
Qed.

Context (hTbot : forall v γ ind u l x, inductive_mind ind = kn -> x ∈ interp gT v γ (tInd ind u l) -> x ≡ ∅).

Lemma merge_inj nb T γ bs1 bs2 h h' q :
  rtypes kn nb T -> tsat gT w T γ bs1 -> tsat gT w T γ bs2 ->
  #|bs1| = context_assumptions T -> #|bs2| = context_assumptions T ->
  merge kn gT w T γ bs1 h q ≡ merge kn gT w T γ bs2 h' q ->
  bs1 ≡ bs2 ∧ (forall p e, e ∈ domw kn gT w T γ bs1 q p -> h p e ≡ h' p e).
Proof.
  induction T as [|d T IH] in γ, bs1, bs2, q |- *; intros hr hs1 hs2 hl1 hl2 e; cbn in *.
  - destruct bs1, bs2; try discriminate. split; [reflexivity|]. intros p x hx. destruct (ZFinempty _ hx).
  - inversion hr as [|? ? hd hr']; subst.
    destruct (decl_body d) eqn:hb.
    + destruct (IH _ _ _ _ hr' hs1 hs2 hl1 hl2 e) as [h1 h2]. split; [exact h1|].
      intros p x hx. destruct (Nat.eqb_spec p q); [destruct (ZFinempty _ hx)|]. exact (h2 _ _ hx).
    + destruct bs1 as [|a1 bs1]; [discriminate|]. destruct bs2 as [|a2 bs2]; [discriminate|].
      cbn in hs1, hs2, hl1, hl2, e. destruct hs1 as [ha1 hs1]. destruct hs2 as [ha2 hs2].
      destruct (cons_inj _ _ _ _ e) as [eh et].
      destruct (no_ind_occ kn (decl_type d)) eqn:hno.
      * destruct eh. destruct (IH _ _ _ _ hr' hs1 hs2 ltac:(lia) ltac:(lia) et) as [h1 h2].
        split; [exact (fequal2 (fun x y => x :: y) (eqS_refl a1) h1)|].
        intros p x hx. destruct (Nat.eqb_spec p q); [destruct (ZFinempty _ hx)|]. exact (h2 _ _ hx).
      * have hrt := hd eq_refl eq_refl.
        assert (e12 : a1 ≡ a2).
        { apply (rshape_unique _ _ _ _ _ _ (rtype_rshape _ _ _ hrt) ha1 ha2).
          intros x y _ hy. destruct (rtype_concl _ _ _ hrt) as [ind [u [l [el hk]]]].
          rw el in hy. exact (hTbot _ _ _ _ _ _ hk hy). }
        destruct e12. destruct (IH _ _ _ _ hr' hs1 hs2 ltac:(lia) ltac:(lia) et) as [h1 h2].
        split; [exact (fequal2 (fun x y => x :: y) (eqS_refl a1) h1)|].
        intros p x hx. destruct (Nat.eqb_spec p q); [|exact (h2 _ _ hx)]. subst p.
        refine (trans (sym (unc_cur _ _ _ _ (h q) _ hx)) _).
        refine (trans (fequal (fun f => unc (decl_type d) f x) eh) _).
        exact (unc_cur _ _ _ _ _ _ hx).
Qed.

End WalkLemmas.

(** ** Taking a value of a recursive block apart *)
(** The arguments of a recursive argument's conclusion are read alike by two
    interpretations that agree but on the block, in environments that agree
    but on variables it does not mention. *)
Lemma dargs_agree g1 g2 v kn nb u0 t (P : nat -> bool) γ γ' e :
  (forall c u v, g1.(g_const) c u v ≡ g2.(g_const) c u v) ->
  genv_agree (fun c => negb (kn == c)) g1 g2 ->
  pos_shape kn nb u0 t -> (forall k, P k -> noccur_between k 1 t) ->
  (forall i, P i = false -> γ i ≡ γ' i) ->
  map (interp g1 v (denv g1 v t γ e)) (dargs t) ≡ map (interp g2 v (denv g2 v t γ' e)) (dargs t).
Proof.
  intros hc hg. induction t in P, γ, γ', e |- *; cbn [pos_shape]; try discriminate.
  - intros hps hP he. apply andb_prop in hps as [_ hps]. cbn [denv].
    change (dargs (tProd na sA sB t1 t2)) with (dargs t2).
    apply (IHt2 (pshift 1 P)); [exact hps| |exact (pshift_scons _ _ _ _ he)].
    apply pshift_noccur. intros k hk. specialize (hP k hk). cbn in hP. now rtoProp.
  - intros hps hP he. apply andb_prop in hps as [prefix body].
    apply andb_prop in prefix as [value domain].
    assert (hb : interp g1 v γ t1 ≡ interp g2 v γ' t1).
    { refine (trans (interp_genv_noocc g1 g2 v t1 γ kn hc hg value) _).
      apply (interp_noccur _ _ _ P); [|exact he].
      intros k hk. specialize (hP k hk). cbn in hP. now rtoProp. }
    cbn [denv dargs dconcl]. destruct hb.
    apply (IHt3 (pshift 1 P)); [exact body| |exact (pshift_scons _ _ _ _ he)].
    apply pshift_noccur. intros k hk. specialize (hP k hk). cbn in hP. now rtoProp.
  - intros hps hP he. apply andb_prop in hps as [_ hl]. cbn [denv dargs dconcl].
    refine (trans (map_interp_noocc g1 g2 v kn γ args hc hg hl) _).
    assert (hall : forall k, P k -> forallb (noccur_between k 1) args).
    { intros k hk. specialize (hP k hk). cbn in hP. exact hP. }
    clear hl hP. induction args as [|a l IHl]; [reflexivity|]. cbn.
    refine (fequal2 (fun x y => x :: y) _ (IHl _)).
    + apply (interp_noccur _ _ _ P); [|exact he]. intros k hk. specialize (hall k hk). cbn in hall. now rtoProp.
    + intros k hk. specialize (hall k hk). cbn in hall. now rtoProp.
Qed.

Section Decomp.
Context (kn : kername) (mdecl : mutual_inductive_body) (g0 gT : genv) (w : valuation) (R : vfam).
Context (hc : forall c u v, g0.(g_const) c u v ≡ gT.(g_const) c u v).
Context (hag : genv_agree (fun c => negb (kn == c)) (gV g0 kn mdecl R) gT).

(** The valuation the recursive occurrences of the block are read at. *)
Definition wabs : valuation := subst_instance_valuation (abstract_ind_instance mdecl) w.

(** The value of a recursive argument at a tuple of its domains is a value
    of the block at the arguments of the argument's conclusion. *)
Lemma rec_child ty γ f e :
  rec_concl_strong kn mdecl ty -> f ∈ interp (gV g0 kn mdecl R) w γ ty ->
  e ∈ dset (gV g0 kn mdecl R) w ty γ ->
  R wabs (concl_ind ty) (map (interp (gV g0 kn mdecl R) w (denv (gV g0 kn mdecl R) w ty γ e)) (dargs ty)) (unc ty f e).
Proof.
  induction ty in γ, f, e |- *; cbn [rec_concl_strong]; try discriminate.
  - intros hok hf he.
    apply andb_prop in hok as [_ hB].
    destruct (Sort.is_propositional sB) eqn:hs2; [cbn in he; rw hs2 in he; destruct (ZFinempty _ he)|].
    rw interp_prod_rel in hf; [exact hs2|].
    apply (in_dset_prod _ _ _ _ _ _ _ _ _ hs2) in he. destruct he as [a [ha [e' [he' ee]]]]. destruct (sym ee).
    refine (transp2S (fun x y => R wabs (concl_ind ty2)
                       (map (interp (gV g0 kn mdecl R) w (denv (gV g0 kn mdecl R) w ty2 (scons x γ) y)) (dargs ty2)) (unc ty2 (app f x) y))
              (sym (pfst_pair a e')) (sym (psnd_pair a e')) _).
    exact (IHty2 (scons a γ) (app f a) e' hB (app_in_pi _ _ _ _ _ hf ha) he').
  - intros hok hf he. apply andb_prop in hok as [_ body].
    exact (IHty3 _ _ _ body hf he).
  - intros hok hf _.
    apply andb_prop in hok as [hok _]. apply andb_prop in hok as [hok hu]. apply andb_prop in hok as [hk _].
    apply eqb_eq in hu. subst ui.
    cbn in hf. rw hk in hf. apply ZFincomp in hf. destruct hf as [_ hR]. exact hR.
Qed.

Lemma decomp n T : forall recs q γa γs bs,
  rec_args_strong kn mdecl recs T ->
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) T ->
  (forall i, precs recs i = false -> γa i ≡ γs i) ->
  tsat (gV g0 kn mdecl R) w T γa bs -> #|bs| = context_assumptions T ->
  tallD gT w (QT kn gT w n #|mdecl.(ind_bodies)|) T γs ->
  tsat gT w T γs (shadow kn gT w T γs bs) ∧
  merge kn gT w T γs (shadow kn gT w T γs bs) (hact T bs q) q ≡ bs ∧
  (forall p e, e ∈ domw kn gT w T γs (shadow kn gT w T γs bs) q p ->
     R wabs (cbw T q p) (cargw kn gT w T γs (shadow kn gT w T γs bs) q p e) (hact T bs q p e)).
Proof.
  assert (hgc : forall t E, no_ind_occ kn t ->
    interp (gV g0 kn mdecl R) w E t ≡ interp gT w E t).
  { intros t E h. exact (interp_genv_noocc (gV g0 kn mdecl R) gT w t E kn hc hag h). }
  induction T as [|d T IH]; intros recs q γa γs bs hok hlets hagr hsat hlen htl.
  - destruct bs; [|discriminate]. cbn. split; [exact ttS|]. split; [reflexivity|].
    intros p e he. destruct (ZFinempty _ he).
  - destruct (rec_args_cons _ _ _ _ _ hok) as [hn1 [hn2 [hrc hok']]].
    inversion hlets as [|? ? hlet hlets']; subst.
    destruct d as [na [b|] ty sd]; cbn in hn1, hn2, hrc, hok', hlet, hsat, hlen, htl |- *.
    + assert (eb : interp (gV g0 kn mdecl R) w γa b ≡ interp gT w γs b).
      { refine (trans (hgc _ _ hlet) _). apply (interp_noccur _ _ _ (precs recs)); [exact hn2|exact hagr]. }
      destruct (IH (map S recs) (S q) _ _ bs hok' hlets' (agree_scons_same _ _ _ _ _ eb hagr)
                  hsat hlen htl) as [h1 [h2 h3]].
      split; [exact h1|]. split; [exact h2|].
      intros p e he. destruct (Nat.eqb_spec p q) as [->|hne]; [destruct (ZFinempty _ he)|]. exact (h3 p e he).
    + destruct (no_ind_occ kn ty) eqn:hno.
      * destruct bs as [|a bs]; [discriminate|]. cbn in hsat, hlen |- *.
        destruct hsat as [ha hsat]. destruct htl as [hq htl].
        assert (ea : interp (gV g0 kn mdecl R) w γa ty ≡ interp gT w γs ty).
        { refine (trans (hgc _ _ hno) _). apply (interp_noccur _ _ _ (precs recs)); [exact hn1|exact hagr]. }
        have ha' := transpS (fun X => a ∈ X) ea ha.
        destruct (IH (map S recs) (S q) (scons a γa) (scons a γs) bs hok' hlets'
                    (agree_scons_same _ _ _ _ _ (eqS_refl a) hagr) hsat ltac:(lia)
                    (htl a ha')) as [h1 [h2 h3]].
        split; [split; [exact ha'|exact h1]|]. split.
        -- refine (fequal2 (fun x y => x :: y) (eqS_refl a) (trans _ h2)).
           apply merge_hext. intros p e hp. cbn. destruct (Nat.eqb_spec p q); [lia|reflexivity].
        -- intros p e he. destruct (Nat.eqb_spec p q) as [->|hne]; [destruct (ZFinempty _ he)|].
           exact (h3 p e he).
      * have hrok := hrc eq_refl. have hrt := rec_concl_rtype _ _ _ hrok.
        destruct bs as [|f bs]; [discriminate|]. cbn in hsat, hlen |- *.
        destruct hsat as [hf hsat]. destruct htl as [hq htl].
        destruct (sndS hq hrt) as [hcn _].
        destruct (IH (0 :: map S recs) (S q) (scons f γa) (scons (cur gT w ty γs (fun _ => ∅)) γs) bs
                    hok' hlets' (agree_scons_rec _ _ _ _ _ hagr) hsat ltac:(lia)
                    (htl _ hcn)) as [h1 [h2 h3]].
        assert (hdag : dagree gT (gV g0 kn mdecl R) w ty γs γa).
        { apply (dagree_of _ _ _ kn _ (precs recs)).
          - intros c u v. exact (sym (hc c u v)).
          - exact (genv_agree_sym _ _ _ hag).
          - exact (rtype_dom_noocc _ _ _ hrt).
          - exact hn1.
          - intros i hi. exact (sym (hagr i hi)). }
        split; [split; [exact hcn|exact h1]|]. split.
        -- refine (fequal2 (fun x y => x :: y) _ (trans _ h2)).
           ++ refine (trans (cur_ext_all _ _ _ _ _ (unc ty f) _) _).
              { intros e. cbn. rw Nat.eqb_refl. reflexivity. }
              refine (trans (dagree_cur _ _ _ _ _ _ _ hdag) _).
              exact (cur_unc _ _ _ _ _ (rtype_rshape _ _ _ hrt) hf).
           ++ apply merge_hext. intros p e hp. cbn. destruct (Nat.eqb_spec p q); [lia|reflexivity].
        -- intros p e he. destruct (Nat.eqb_spec p q) as [->|hne]; [|exact (h3 p e he)].
           have he' := transpS (fun X => e ∈ X) (dagree_dset _ _ _ _ _ _ hdag) he.
           refine (transpS (fun al => R wabs _ al _) _ (rec_child ty γa f e hrok hf he')).
           exact (dargs_agree (gV g0 kn mdecl R) gT w kn _ _ ty (precs recs) γa γs e hc hag
                    (rec_concl_pos_shape _ _ _ hrok) hn1 hagr).
Qed.

End Decomp.

(** ** The kinds of nodes of a block's trees *)

Lemma domw_bound kn gT w T γ bs q p e : e ∈ domw kn gT w T γ bs q p -> p < q + #|T|.
Proof.
  induction T as [|d T IH] in γ, bs, q |- *; cbn; [intros h; destruct (ZFinempty _ h)|].
  destruct (decl_body d); destruct (Nat.eqb_spec p q); try lia; intros h; have := IH _ _ _ h; lia.
Qed.

(** A bound on the number of constructors of each type of a block. *)
Definition kbound (mdecl : mutual_inductive_body) : nat :=
  S (fold_right (fun idecl acc => #|idecl.(ind_ctors)| + acc) 0 mdecl.(ind_bodies)).

Lemma kbound_lt mdecl j idecl :
  nth_error mdecl.(ind_bodies) j = Some idecl -> #|idecl.(ind_ctors)| < kbound mdecl.
Proof.
  unfold kbound. generalize (ind_bodies mdecl) as l. intros l.
  induction l as [|id l IH] in j |- *; [destruct j; discriminate|].
  destruct j as [|j]; cbn; intros h.
  - injection h as ->. lia.
  - specialize (IH j h). cbn in IH. lia.
Qed.

Lemma kind_div mdecl j k : k < kbound mdecl ->
  (j * kbound mdecl + k) / kbound mdecl = j /\ (j * kbound mdecl + k) mod kbound mdecl = k.
Proof.
  intros hk. have hK : kbound mdecl <> 0 by (unfold kbound; lia).
  split.
  - rw Nat.div_add_l; [exact hK|]. rw Nat.div_small; [exact hk|]. lia.
  - rw Nat.add_comm Nat.Div0.mod_add. now apply Nat.mod_small.
Qed.

Lemma kind_eq mdecl c c' :
  c / kbound mdecl = c' / kbound mdecl -> c mod kbound mdecl = c' mod kbound mdecl -> c = c'.
Proof.
  intros e1 e2. have hK : kbound mdecl <> 0 by (unfold kbound; lia).
  rw (Nat.div_mod_eq c (kbound mdecl)) (Nat.div_mod_eq c' (kbound mdecl)) e1 e2. reflexivity.
Qed.

Definition kctor (mdecl : mutual_inductive_body) (c : nat) : option constructor_body :=
  match nth_error mdecl.(ind_bodies) (c / kbound mdecl) with
  | Some idecl => nth_error idecl.(ind_ctors) (c mod kbound mdecl)
  | None => None
  end.

Lemma kctor_spec mdecl c cdecl : kctor mdecl c = Some cdecl ->
  exists idecl, nth_error mdecl.(ind_bodies) (c / kbound mdecl) = Some idecl /\
                nth_error idecl.(ind_ctors) (c mod kbound mdecl) = Some cdecl.
Proof.
  unfold kctor. destruct nth_error as [idecl|]; [|discriminate]. intros h. now exists idecl.
Qed.

Lemma kctor_of mdecl j idecl k cdecl :
  nth_error mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  kctor mdecl (j * kbound mdecl + k) = Some cdecl /\ (j * kbound mdecl + k) / kbound mdecl = j /\
  (j * kbound mdecl + k) mod kbound mdecl = k /\ j * kbound mdecl + k < #|mdecl.(ind_bodies)| * kbound mdecl.
Proof.
  intros hj hk.
  have hkl : k < kbound mdecl.
  { have := kbound_lt _ _ _ hj. apply nth_error_Some_length in hk. lia. }
  destruct (kind_div mdecl j k hkl) as [e1 e2].
  split; [unfold kctor; now rw e1 hj e2|]. split; [exact e1|]. split; [exact e2|].
  apply nth_error_Some_length in hj. nia.
Qed.

Section Kinds.
Context (kn : kername) (mdecl : mutual_inductive_body) (gT : genv) (w : valuation) (pv : list ZFSet).

Definition kE0 : nat -> ZFSet := penv gT w mdecl pv.

Definition kNR (c : nat) : ZFSet :=
  match kctor mdecl c with Some cdecl => tset gT w (ctel cdecl) kE0 | None => ∅ end.

Definition knpos (c : nat) : nat :=
  match kctor mdecl c with Some cdecl => #|ctel cdecl| | None => 0 end.

Definition kDom (c p : nat) (nr : ZFSet) : ZFSet :=
  match kctor mdecl c with
  | Some cdecl => domw kn gT w (ctel cdecl) kE0 (dec (context_assumptions (ctel cdecl)) nr) 0 p
  | None => ∅
  end.

Definition kcb (c p : nat) : nat :=
  match kctor mdecl c with Some cdecl => cbw (ctel cdecl) 0 p | None => 0 end.

Definition kmkv (c : nat) (nr : ZFSet) (h : nat -> ZFSet -> ZFSet) : ZFSet :=
  match kctor mdecl c with
  | Some cdecl =>
    ⟨ tag (c mod kbound mdecl) ;
      enc (merge kn gT w (ctel cdecl) kE0 (dec (context_assumptions (ctel cdecl)) nr) h 0) ⟩
  | None => ∅
  end.

Definition kbd (c : nat) : nat := c / kbound mdecl.

Definition knsh : nat := #|mdecl.(ind_bodies)| * kbound mdecl.

End Kinds.

(** The sort of the [j]-th type of a block. *)
Definition ksort (mdecl : mutual_inductive_body) (j : nat) : sort :=
  match nth_error mdecl.(ind_bodies) j with Some idecl => idecl.(ind_sort) | None => Sort.type0 end.

(** What the typing of a recursive argument's conclusion of a constructor of
    the kind [c] says, given the levels [nl] of the block's types: the
    parameters fit, and the universe of the conclusion's type is included in
    the one of [c]'s type. *)
Definition kFit (gT : genv) (mdecl : mutual_inductive_body) (w : valuation) (nl : nat -> nat) (c : nat)
    (j : nat) (al : list ZFSet) : SProp :=
  pars_fit gT mdecl w al ∧ (𝕍 (nl j) ⊂ 𝕍 (nl (kbd mdecl c))).

(** The values of the arguments of a node in [gT]. *)
Lemma kNR_inv mdecl gT w pv c cdecl nr :
  kctor mdecl c = Some cdecl -> nr ∈ kNR mdecl gT w pv c ->
  exS (list ZFSet) (fun bs => nr ≡ enc bs ∧ #|bs| ≡ context_assumptions (ctel cdecl) ∧
    dec (context_assumptions (ctel cdecl)) nr ≡ bs ∧ tsat gT w (ctel cdecl) (kE0 mdecl gT w pv) bs).
Proof.
  intros hc hnr. unfold kNR in hnr. rw hc in hnr. apply in_tset in hnr.
  destruct hnr as [bs [e [hl hs]]]. apply (eqS_nat_elim _ _ _ hl). intros hl'.
  exists bs. split; [exact e|]. split; [exact hl|]. split; [|exact hs].
  refine (trans (fequal _ e) _). rw -hl'. apply dec_enc.
Qed.

(** ** The kinds of nodes at given parameters, one at a time *)

Section KindFacts.
Context (kn : kername) (mdecl : mutual_inductive_body) (gT : genv) (w : valuation) (pv : list ZFSet) (n : nat).
Context (hTbot : forall v γ ind u l x, inductive_mind ind = kn -> x ∈ interp gT v γ (tInd ind u l) -> x ≡ ∅).
Context (hrt : forall c cdecl, kctor mdecl c = Some cdecl -> rtypes kn #|mdecl.(ind_bodies)| (ctel cdecl)).
Context (adm : nat -> SProp).
Context (htall : forall c cdecl, adm c -> kctor mdecl c = Some cdecl ->
  tallD gT w (QT kn gT w n #|mdecl.(ind_bodies)|) (ctel cdecl) (kE0 mdecl gT w pv)).

Lemma kNR_small c : adm c -> kNR mdecl gT w pv c ∈ 𝕍 n.
Proof.
  intros ha. unfold kNR. destruct (kctor mdecl c) as [cdecl|] eqn:hc; [|apply empty_in_univ].
  apply tset_in_univ. apply (tallD_tsmall _ _ n (QT kn gT w n #|mdecl.(ind_bodies)|)); [|exact (htall _ _ ha hc)].
  intros t E h. exact (fstS h).
Qed.

Lemma kDom_small c p nr : adm c -> nr ∈ kNR mdecl gT w pv c -> kDom kn mdecl gT w pv c p nr ∈ 𝕍 n.
Proof.
  intros ha hnr. unfold kDom. destruct (kctor mdecl c) as [cdecl|] eqn:hc; [|apply empty_in_univ].
  destruct (kNR_inv _ _ _ _ _ _ _ hc hnr) as [bs [_ [_ [ed hs]]]].
  refine (transpS (fun l => domw kn gT w _ _ l 0 p ∈ 𝕍 n) (sym ed) _).
  exact (domw_small kn gT w n _ _ _ _ _ _ (hrt _ _ hc) (htall _ _ ha hc) hs).
Qed.

Lemma kmkv_ext c nr h h' :
  (forall p d, p < knpos mdecl c -> d ∈ kDom kn mdecl gT w pv c p nr -> h p d ≡ h' p d) ->
  kmkv kn mdecl gT w pv c nr h ≡ kmkv kn mdecl gT w pv c nr h'.
Proof.
  intros he. unfold kmkv. destruct (kctor mdecl c) as [cdecl|] eqn:hc; [|reflexivity].
  apply fequal, fequal. apply merge_ext. intros p e hp. apply he; [|unfold kDom; rw hc; exact hp].
  unfold knpos. rw hc. have := domw_bound _ _ _ _ _ _ _ _ _ hp. lia.
Qed.

Lemma kmkv_small c nr h : adm c -> nr ∈ kNR mdecl gT w pv c ->
  (forall p d, p < knpos mdecl c -> d ∈ kDom kn mdecl gT w pv c p nr -> h p d ∈ 𝕍 n) ->
  kmkv kn mdecl gT w pv c nr h ∈ 𝕍 n.
Proof.
  intros ha hnr hh. unfold kmkv. destruct (kctor mdecl c) as [cdecl|] eqn:hc; [|apply empty_in_univ].
  destruct (kNR_inv _ _ _ _ _ _ _ hc hnr) as [bs [_ [_ [ed hs]]]].
  apply setMkPair_sorting; [apply tag_in_univ|]. apply enc_in_univ.
  refine (transpS (fun l => all_in _ (merge kn gT w _ _ l h 0)) (sym ed) _).
  apply (merge_small kn gT w n _ _ _ _ _ _ (hrt _ _ hc) (htall _ _ ha hc) hs).
  intros p e he. apply hh; [|unfold kDom; rw hc; exact (transpS (fun l => e ∈ domw kn gT w _ _ l 0 p) (sym ed) he)].
  unfold knpos. rw hc. have := domw_bound _ _ _ _ _ _ _ _ _ he. lia.
Qed.

Lemma kmkv_inj c c' nr nr' h h' : kbd mdecl c = kbd mdecl c' ->
  nr ∈ kNR mdecl gT w pv c -> nr' ∈ kNR mdecl gT w pv c' ->
  kmkv kn mdecl gT w pv c nr h ≡ kmkv kn mdecl gT w pv c' nr' h' ->
  c ≡ c' ∧ nr ≡ nr' ∧ (forall p d, d ∈ kDom kn mdecl gT w pv c p nr -> h p d ≡ h' p d).
Proof.
  intros hbd hnr hnr' e. unfold kmkv in e.
  destruct (kctor mdecl c) as [cdecl|] eqn:hc; [|unfold kNR in hnr; rw hc in hnr; destruct (ZFinempty _ hnr)].
  destruct (kctor mdecl c') as [cdecl'|] eqn:hc'; [|unfold kNR in hnr'; rw hc' in hnr'; destruct (ZFinempty _ hnr')].
  destruct (pair_inj _ _ _ _ e) as [et eb].
  apply (eqS_nat_elim _ _ _ (tag_inj _ _ et)). intros hm.
  have ecc := kind_eq _ _ _ hbd hm. subst c'. rw hc in hc'. injection hc' as <-.
  destruct (kNR_inv _ _ _ _ _ _ _ hc hnr) as [bs1 [e1 [hl1 [ed1 hs1]]]].
  destruct (kNR_inv _ _ _ _ _ _ _ hc hnr') as [bs2 [e2 [hl2 [ed2 hs2]]]].
  apply (eqS_nat_elim _ _ _ hl1). clear hl1. intros hl1.
  apply (eqS_nat_elim _ _ _ hl2). clear hl2. intros hl2.
  have em := enc_inj _ _ (eq_trans (merge_length _ _ _ _ _ _ _ _) (eq_sym (merge_length _ _ _ _ _ _ _ _))) eb.
  have em' := trans (trans (fequal (fun l => merge kn gT w _ _ l h 0) (sym ed1)) em)
                    (fequal (fun l => merge kn gT w _ _ l h' 0) ed2).
  destruct (merge_inj kn gT w hTbot _ _ _ _ _ _ _ _ (hrt _ _ hc) hs1 hs2 hl1 hl2 em') as [eb12 eh].
  split; [reflexivity|]. split; [exact (trans e1 (trans (fequal enc eb12) (sym e2)))|].
  intros p d hd. unfold kDom in hd. rw hc in hd. apply eh.
  exact (transpS (fun l => d ∈ domw kn gT w _ _ l 0 p) ed1 hd).
Qed.

End KindFacts.

(** ** Finite and countable unions *)

Lemma in_union_list_map {A : Set} (F : A -> ZFSet) l y (Q : SProp) :
  y ∈ union_list (map F l) -> (forall x, In x l -> y ∈ F x -> Q) -> Q.
Proof.
  induction l as [|x l IH]; cbn; [intros h; destruct (ZFinempty _ h)|].
  intros h hQ. apply inSetUnion in h. destruct h as [h|h].
  - exact (hQ x (or_introl eq_refl) h).
  - exact (IH h (fun x' hx => hQ x' (or_intror hx))).
Qed.

Lemma union_list_map_in {A : Set} (F : A -> ZFSet) l x y :
  In x l -> y ∈ F x -> y ∈ union_list (map F l).
Proof.
  induction l as [|x' l IH]; cbn; [intros []|]. intros [<-|hx] hy; apply inSetUnion; [left; exact hy|right].
  exact (IH hx hy).
Qed.

Lemma union_list_map_in_univ {A : Set} n (F : A -> ZFSet) l :
  (forall x, In x l -> F x ∈ 𝕍 n) -> union_list (map F l) ∈ 𝕍 n.
Proof.
  induction l as [|x l IH]; cbn; intros h; [apply empty_in_univ|].
  apply setUnion_typing; [exact (h x (or_introl eq_refl))|]. apply IH. intros x' hx. exact (h x' (or_intror hx)).
Qed.

Lemma union_repl_in_univ n A f : A ∈ 𝕍 n -> (∀ a ∈ A, f a ∈ 𝕍 n) -> ⋃ (repl A f) ∈ 𝕍 n.
Proof.
  intros hA hf. apply union_in_univ; [exact (repl_in_univ _ _ _ hA hf)|].
  intros y hy. apply in_repl in hy. destruct hy as [a [ha e]]. exact (transpS (fun X => X ∈ 𝕍 n) (sym e) (hf a ha)).
Qed.

Lemma some_guard_In {A : Type} (G : A -> SProp) (F : A -> ZFSet) l x v :
  In x l -> G x -> F x ≡ v -> some_guard (map (fun y => (G y, F y)) l) v.
Proof.
  induction l as [|y l IH]; cbn; [intros []|]. intros [<-|hx] hg hv; [left; split; [exact hg|exact hv]|right].
  exact (IH hx hg hv).
Qed.

Lemma dec_length k x : #|dec k x| = k.
Proof. induction k in x |- *; cbn; [reflexivity|]. now rw IHk. Qed.

(** ** Paths of reachable parameters

    With non-uniform parameters, the children of a node are values of the
    block at parameters computed from the node's datum and the child's
    index.  The parameters of a node are recorded by the path of small
    choices that leads to it from the root: the kind, the datum, the
    position and the index at each step.  The parameters themselves need
    not be small, the paths are. *)

Lemma comp_in_univ n A (φ : ZFSet -> SProp) : A ∈ 𝕍 n -> ZFcomp A φ ∈ 𝕍 n.
Proof. intros hA. refine (sub_in_univ _ _ _ _ hA). intros x hx. apply ZFincomp in hx. exact (fstS hx). Qed.

(** The kinds whose type's universe, given the levels [nl] of the block's
    types, is included in [𝕍 n]. *)
Definition kadm (mdecl : mutual_inductive_body) (nl : nat -> nat) (n : nat) (c : nat) : SProp :=
  𝕍 (nl (kbd mdecl c)) ⊂ 𝕍 n.

Section KindsNU.
Context (kn : kername) (mdecl : mutual_inductive_body) (gT : genv) (w : valuation) (pv0 : list ZFSet).

(** The arguments of the conclusion of the [p]-th argument of the kind [c],
    at a node with datum [nr] and a tuple [d] of the argument's domains. *)
Definition kcarg (pv : list ZFSet) (c p : nat) (nr d : ZFSet) : list ZFSet :=
  match kctor mdecl c with
  | Some cdecl => cargw kn gT w (ctel cdecl) (kE0 mdecl gT w pv) (dec (context_assumptions (ctel cdecl)) nr) 0 p d
  | None => []
  end.

(** The parameters of the child. *)
Definition kcpar (pv : list ZFSet) (c p : nat) (nr d : ZFSet) : list ZFSet :=
  firstn mdecl.(ind_npars) (kcarg pv c p nr d).

(** A bound on the positions of all kinds. *)
Definition kP : nat := fold_right (fun c m => knpos mdecl c + m) 0 (seq 0 (knsh mdecl)).

Lemma knpos_le c : c < knsh mdecl -> knpos mdecl c <= kP.
Proof.
  intros hc. unfold kP. have hin : In c (seq 0 (knsh mdecl)) by (apply in_seq; lia).
  revert hin. generalize (seq 0 (knsh mdecl)). intros l. induction l as [|c' l IH]; cbn; [easy|].
  intros [->|h]; [lia|]. specialize (IH h). lia.
Qed.

Definition kstep (ρ : ZFSet) (c : nat) (nr : ZFSet) (p : nat) (d : ZFSet) : ZFSet :=
  ⟨ ρ ; ⟨ tag c ; ⟨ nr ; ⟨ tag p ; d ⟩ ⟩ ⟩ ⟩.

Definition kgrid : list (nat * nat) := list_prod (seq 0 (knsh mdecl)) (seq 0 kP).

Lemma in_kgrid c p : c < knsh mdecl -> p < kP -> In (c, p) kgrid.
Proof. intros hc hp. apply in_prod; apply in_seq; lia. Qed.

Lemma in_kgrid_inv cp : In cp kgrid -> cp.1 < knsh mdecl /\ cp.2 < kP.
Proof. destruct cp as [c p]. intros h. apply in_prod_iff in h as [h1 h2]. apply in_seq in h1, h2. cbn. lia. Qed.

(** The parameters at the end of a step, read off the step. *)
Definition kendS (s : ZFSet) (pv : list ZFSet) : ZFSet :=
  choose (map (fun cp => (pfst s ≡ tag cp.1 ∧ pfst (psnd (psnd s)) ≡ tag cp.2,
                          enc (kcpar pv cp.1 cp.2 (pfst (psnd s)) (psnd (psnd (psnd s)))))) kgrid).

(** The parameters at the end of a path of length [k], encoded. *)
Fixpoint kend (k : nat) (ρ : ZFSet) : ZFSet :=
  match k with
  | 0 => enc pv0
  | S k => kendS (psnd ρ) (dec mdecl.(ind_npars) (kend k (pfst ρ)))
  end.

Definition kpv (k : nat) (ρ : ZFSet) : list ZFSet := dec mdecl.(ind_npars) (kend k ρ).

Lemma kend_step k ρ c nr p d : c < knsh mdecl -> p < kP ->
  kend (S k) (kstep ρ c nr p d) ≡ enc (kcpar (kpv k ρ) c p nr d).
Proof.
  intros hc hp. cbn [kend]. unfold kpv.
  refine (trans (fequal2 (fun a b => kendS b (dec mdecl.(ind_npars) (kend k a))) (pfst_pair _ _) (psnd_pair _ _)) _).
  set (s := ⟨ tag c ; ⟨ nr ; ⟨ tag p ; d ⟩ ⟩ ⟩).
  assert (e1 : pfst s ≡ tag c) by exact (pfst_pair _ _).
  assert (e2 : pfst (psnd s) ≡ nr) by exact (trans (fequal pfst (psnd_pair _ _)) (pfst_pair _ _)).
  assert (e3 : pfst (psnd (psnd s)) ≡ tag p)
    by exact (trans (fequal (fun x => pfst (psnd x)) (psnd_pair _ _)) (trans (fequal pfst (psnd_pair _ _)) (pfst_pair _ _))).
  assert (e4 : psnd (psnd (psnd s)) ≡ d)
    by exact (trans (fequal (fun x => psnd (psnd x)) (psnd_pair _ _)) (trans (fequal psnd (psnd_pair _ _)) (psnd_pair _ _))).
  unfold kendS. apply choose_eq.
  - generalize kgrid. intros l. induction l as [|[c' p'] l IH]; cbn; [exact ttS|].
    split; [|exact IH]. intros [g1 g2].
    destruct (tag_inj _ _ (trans (sym e1) g1)). destruct (tag_inj _ _ (trans (sym e3) g2)).
    exact (fequal2 (fun a b => enc (kcpar _ c p a b)) e2 e4).
  - apply (some_guard_In _ _ _ (c, p)); [exact (in_kgrid c p hc hp)|split; [exact e1|exact e3]|].
    exact (fequal2 (fun a b => enc (kcpar _ c p a b)) e2 e4).
Qed.

Context (nl : nat -> nat) (n : nat).

(** The paths of length [k], through kinds whose type is in [𝕍 n]. *)
Fixpoint kPaths (k : nat) : ZFSet :=
  match k with
  | 0 => setSingl ∅
  | S k => union_list (map (fun cp =>
             ⋃ (repl (ZFcomp (kPaths k) (fun ρ => kadm mdecl nl n cp.1)) (fun ρ =>
               ⋃ (repl (kNR mdecl gT w (kpv k ρ) cp.1) (fun nr =>
                 repl (kDom kn mdecl gT w (kpv k ρ) cp.1 cp.2 nr) (fun d => kstep ρ cp.1 nr cp.2 d))))))
           kgrid)
  end.

Lemma in_kPaths_S k ρ' : ρ' ∈ kPaths (S k) ->
  exS nat (fun c => ltS c (knsh mdecl) ∧ kadm mdecl nl n c ∧ exS nat (fun p => ltS p kP ∧
    exS ZFSet (fun ρ => ρ ∈ kPaths k ∧ exS ZFSet (fun nr => nr ∈ kNR mdecl gT w (kpv k ρ) c ∧
      exS ZFSet (fun d => d ∈ kDom kn mdecl gT w (kpv k ρ) c p nr ∧ kstep ρ c nr p d ≡ ρ'))))).
Proof.
  cbn [kPaths]. intros h. apply (in_union_list_map _ _ _ _ h). intros [c p] hcp h'. clear h. rename h' into h.
  destruct (in_kgrid_inv _ hcp) as [hc hp]. cbn in hc, hp, h.
  apply ZFinunion in h. destruct h as [X [hX h]]. apply in_repl in hX. destruct hX as [ρ [hρ e]].
  apply ZFincomp in hρ. destruct hρ as [hρ ha].
  exists c. split; [exact (lt_ltS _ _ hc)|]. split; [exact ha|]. exists p. split; [exact (lt_ltS _ _ hp)|].
  have h1 := transpS (fun Y => ρ' ∈ Y) e h. apply ZFinunion in h1. destruct h1 as [Y [hY h1]].
  apply in_repl in hY. destruct hY as [nr [hnr e']].
  have h2 := transpS (fun Z => ρ' ∈ Z) e' h1. apply in_repl in h2. destruct h2 as [d [hd e'']].
  exists ρ. split; [exact hρ|]. exists nr. split; [exact hnr|]. exists d. split; [exact hd|exact (sym e'')].
Qed.

Lemma kstep_in k ρ c nr p d : ρ ∈ kPaths k -> c < knsh mdecl -> kadm mdecl nl n c -> p < kP ->
  nr ∈ kNR mdecl gT w (kpv k ρ) c -> d ∈ kDom kn mdecl gT w (kpv k ρ) c p nr ->
  kstep ρ c nr p d ∈ kPaths (S k).
Proof.
  intros hρ hc ha hp hnr hd. cbn [kPaths].
  apply (union_list_map_in _ _ (c, p)); [exact (in_kgrid c p hc hp)|]. cbn.
  assert (hρ' : ρ ∈ ZFcomp (kPaths k) (fun ρ => kadm mdecl nl n c)) by (apply ZFincomp; split; [exact hρ|exact ha]).
  apply ZFinunion. eexists. split; [exact (repl_in _ _ ρ hρ')|].
  apply ZFinunion. eexists. split; [exact (repl_in (kNR mdecl gT w (kpv k ρ) c) _ nr hnr)|].
  exact (repl_in _ (fun d => kstep ρ c nr p d) d hd).
Qed.

(** Where the parameters fit and the constructors' arguments are typed, the
    parameters of the children fit, so do the parameters at the end of
    every path, and the paths of each length form a small set. *)
Context (hnp : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params)).
Context (hTbot : forall v γ ind u l x, inductive_mind ind = kn -> x ∈ interp gT v γ (tInd ind u l) -> x ≡ ∅).
Context (hpt : forall c cdecl, kctor mdecl c = Some cdecl ->
  ptypes kn #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) (ctel cdecl)).
Context (htallf : forall pv c cdecl, #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gT w (ptel mdecl) junk pv -> kctor mdecl c = Some cdecl ->
  tallD gT w (QTf kn gT w (nl (kbd mdecl c)) #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) (kFit gT mdecl w nl c))
    (ctel cdecl) (kE0 mdecl gT w pv)).
Context (hpv0 : #|pv0| = context_assumptions mdecl.(ind_params)).
Context (hfit0 : tsat gT w (ptel mdecl) junk pv0).

Lemma kpv_length k ρ : #|kpv k ρ| = context_assumptions mdecl.(ind_params).
Proof. unfold kpv. rw dec_length. exact hnp. Qed.

Lemma khrt c cdecl : kctor mdecl c = Some cdecl -> rtypes kn #|mdecl.(ind_bodies)| (ctel cdecl).
Proof. intros hc. exact (ptypes_rtypes _ _ _ _ (hpt c cdecl hc)). Qed.

Lemma khtall pv : #|pv| = context_assumptions mdecl.(ind_params) -> tsat gT w (ptel mdecl) junk pv ->
  forall c cdecl, kadm mdecl nl n c -> kctor mdecl c = Some cdecl ->
  tallD gT w (QT kn gT w n #|mdecl.(ind_bodies)|) (ctel cdecl) (kE0 mdecl gT w pv).
Proof.
  intros hl hs c cdecl ha hc.
  apply (tallD_impl _ _ (QTf kn gT w (nl (kbd mdecl c)) #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) (kFit gT mdecl w nl c)));
    [|exact (htallf pv c cdecl hl hs hc)].
  intros t E h. exact (QT_incl _ _ _ _ _ _ _ _ ha (fstS h)).
Qed.

Lemma kcarg_fit pv c p nr d : #|pv| = context_assumptions mdecl.(ind_params) -> tsat gT w (ptel mdecl) junk pv ->
  nr ∈ kNR mdecl gT w pv c -> d ∈ kDom kn mdecl gT w pv c p nr ->
  kFit gT mdecl w nl c (kcb mdecl c p) (kcarg pv c p nr d).
Proof.
  intros hl hs hnr hd. unfold kDom in hd. unfold kcarg, kcb.
  destruct (kctor mdecl c) as [cdecl|] eqn:hc; [|destruct (ZFinempty _ hd)].
  destruct (kNR_inv _ _ _ _ _ _ _ hc hnr) as [bs [_ [_ [ed hbs]]]].
  have hd' := transpS (fun l => d ∈ domw kn gT w _ _ l 0 p) ed hd.
  refine (transpS (fun l => kFit gT mdecl w nl c (cbw (ctel cdecl) 0 p) (cargw kn gT w _ _ l 0 p d)) (sym ed) _).
  exact (cargw_fit kn gT w _ _ _ _ _ _ _ _ _ _ (hpt c cdecl hc) (htallf pv c cdecl hl hs hc) hbs hd').
Qed.

Lemma kpv_step k ρ c nr p d : c < knsh mdecl -> p < kP ->
  mdecl.(ind_npars) <= #|kcarg (kpv k ρ) c p nr d| ->
  kpv (S k) (kstep ρ c nr p d) ≡ kcpar (kpv k ρ) c p nr d.
Proof.
  intros hc hp hl. unfold kpv at 1. refine (trans (fequal _ (kend_step k ρ c nr p d hc hp)) _).
  have hl' : #|kcpar (kpv k ρ) c p nr d| = mdecl.(ind_npars)
    by (unfold kcpar; rw length_firstn; exact (Nat.min_l _ _ hl)).
  rw -{1}hl'. apply dec_enc.
Qed.

(** Fitting preservation. *)
Lemma kfit k ρ : ρ ∈ kPaths k -> tsat gT w (ptel mdecl) junk (kpv k ρ).
Proof.
  induction k as [|k IH] in ρ |- *.
  - intros _. unfold kpv. cbn [kend].
    refine (transpS (fun l => tsat gT w (ptel mdecl) junk l) (sym _) hfit0).
    rw hnp -hpv0. apply dec_enc.
  - intros h. destruct (in_kPaths_S k ρ h) as [c [hc [_ [p [hp [ρ0 [hρ0 [nr [hnr [d [hd e]]]]]]]]]]].
    destruct e. have hc' := ltS_lt _ _ hc. have hp' := ltS_lt _ _ hp.
    have hf := kcarg_fit (kpv k ρ0) c p nr d (kpv_length k ρ0) (IH ρ0 hρ0) hnr hd.
    destruct hf as [[hle hs] _].
    have hle' : mdecl.(ind_npars) <= #|kcarg (kpv k ρ0) c p nr d|.
    { destruct (Nat.leb_spec mdecl.(ind_npars) #|kcarg (kpv k ρ0) c p nr d|); [exact H|destruct hle]. }
    refine (transpS (fun l => tsat gT w (ptel mdecl) junk l) (sym (kpv_step k ρ0 c nr p d hc' hp' hle')) hs).
Qed.

Lemma kNR_small' k ρ c : ρ ∈ kPaths k -> kadm mdecl nl n c -> kNR mdecl gT w (kpv k ρ) c ∈ 𝕍 n.
Proof. intros hρ. exact (kNR_small kn mdecl gT w _ n _ (khtall _ (kpv_length k ρ) (kfit k ρ hρ)) c). Qed.

Lemma kDom_small' k ρ c p nr : ρ ∈ kPaths k -> kadm mdecl nl n c -> nr ∈ kNR mdecl gT w (kpv k ρ) c ->
  kDom kn mdecl gT w (kpv k ρ) c p nr ∈ 𝕍 n.
Proof. intros hρ. exact (kDom_small kn mdecl gT w _ n khrt _ (khtall _ (kpv_length k ρ) (kfit k ρ hρ)) c p nr). Qed.

Lemma kPaths_small k : kPaths k ∈ 𝕍 n.
Proof.
  induction k as [|k IH]; cbn [kPaths]; [apply setSingl_sorting, empty_in_univ|].
  apply union_list_map_in_univ. intros [c p] _. cbn.
  apply union_repl_in_univ; [exact (comp_in_univ _ _ _ IH)|]. intros ρ hρ.
  apply ZFincomp in hρ. destruct hρ as [hρ ha].
  apply union_repl_in_univ; [exact (kNR_small' k ρ c hρ ha)|]. intros nr hnr.
  apply repl_in_univ; [exact (kDom_small' k ρ c p nr hρ ha hnr)|]. intros d hd. unfold kstep.
  apply setMkPair_sorting; [exact (ZFuniv_trans _ _ _ hρ IH)|].
  apply setMkPair_sorting; [apply tag_in_univ|].
  apply setMkPair_sorting; [exact (ZFuniv_trans _ _ _ hnr (kNR_small' k ρ c hρ ha))|].
  apply setMkPair_sorting; [apply tag_in_univ|].
  exact (ZFuniv_trans _ _ _ hd (kDom_small' k ρ c p nr hρ ha hnr)).
Qed.

End KindsNU.

(** ** Families indexed by paths, closed under the nodes *)

Section KindsBoundNU.
Context (kn : kername) (mdecl : mutual_inductive_body) (gT : genv) (w : valuation) (pv0 : list ZFSet).
Context (nl : nat -> nat) (n : nat).

Abbreviation kpv' := (kpv kn mdecl gT w pv0).
Abbreviation kPaths' := (kPaths kn mdecl gT w pv0 nl n).

(** A family indexed by the length of a path, the path and a type of the
    block, closed under the nodes: a node at the end of a path, whose
    children are in the family at the paths one step further, is in the
    family at its path, for the kinds whose type is in [𝕍 n]. *)
Definition kclosed' (Sb : nat -> ZFSet -> nat -> ZFSet) : SProp :=
  forall k ρ c nr h, ρ ∈ kPaths' k -> c < knsh mdecl -> kadm mdecl nl n c -> nr ∈ kNR mdecl gT w (kpv' k ρ) c ->
    (forall p d, p < knpos mdecl c -> d ∈ kDom kn mdecl gT w (kpv' k ρ) c p nr ->
       h p d ∈ Sb (S k) (kstep ρ c nr p d) (kcb mdecl c p)) ->
    kmkv kn mdecl gT w (kpv' k ρ) c nr h ∈ Sb k ρ (kbd mdecl c).

Context (hnp : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params)).
Context (hTbot : forall v γ ind u l x, inductive_mind ind = kn -> x ∈ interp gT v γ (tInd ind u l) -> x ≡ ∅).
Context (hpt : forall c cdecl, kctor mdecl c = Some cdecl ->
  ptypes kn #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) (ctel cdecl)).
Context (htallf : forall pv c cdecl, #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gT w (ptel mdecl) junk pv -> kctor mdecl c = Some cdecl ->
  tallD gT w (QTf kn gT w (nl (kbd mdecl c)) #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) (kFit gT mdecl w nl c))
    (ctel cdecl) (kE0 mdecl gT w pv)).
Context (hpv0 : #|pv0| = context_assumptions mdecl.(ind_params)).
Context (hfit0 : tsat gT w (ptel mdecl) junk pv0).

Definition kKd (k : nat) : ZFSet :=
  union_list (map (fun c => repl (ZFcomp (kPaths' k) (fun ρ => kadm mdecl nl n c)) (fun ρ => ⟨ ρ ; tag c ⟩)) (seq 0 (knsh mdecl))).
Definition kbdd (k : nat) (x : ZFSet) : ZFSet := ⟨ pfst x ; tsel (knsh mdecl) (psnd x) (fun c => tag (kbd mdecl c)) ⟩.
Definition kNRd (k : nat) (x : ZFSet) : ZFSet := tsel (knsh mdecl) (psnd x) (fun c => kNR mdecl gT w (kpv' k (pfst x)) c).
Definition kDomd (k : nat) (x : ZFSet) (p : nat) (nr : ZFSet) : ZFSet :=
  tsel (knsh mdecl) (psnd x) (fun c => if p <? knpos mdecl c then kDom kn mdecl gT w (kpv' k (pfst x)) c p nr else ∅).
Definition kcbd (k : nat) (x : ZFSet) (p : nat) (nr d : ZFSet) : ZFSet :=
  ⟨ ⟨ pfst x ; ⟨ psnd x ; ⟨ nr ; ⟨ tag p ; d ⟩ ⟩ ⟩ ⟩ ; tsel (knsh mdecl) (psnd x) (fun c => tag (kcb mdecl c p)) ⟩.
Definition kmkvd (k : nat) (x nr : ZFSet) (h : nat -> ZFSet -> ZFSet) : ZFSet :=
  tsel (knsh mdecl) (psnd x) (fun c => kmkv kn mdecl gT w (kpv' k (pfst x)) c nr h).

Lemma in_kKd k x : x ∈ kKd k -> exS nat (fun c => ltS c (knsh mdecl) ∧ kadm mdecl nl n c ∧
  exS ZFSet (fun ρ => ρ ∈ kPaths' k ∧ ⟨ ρ ; tag c ⟩ ≡ x)).
Proof.
  unfold kKd. intros h. apply in_union_seq in h. destruct h as [c [hc h]].
  apply in_repl in h. destruct h as [ρ [hρ e]]. apply ZFincomp in hρ. destruct hρ as [hρ ha]. exists c. split.
  - apply lt_ltS. destruct (Nat.leb_spec 0 c), (Nat.ltb_spec c (0 + knsh mdecl)); cbn in hc; try destruct hc; lia.
  - split; [exact ha|]. exists ρ. split; [exact hρ|exact (sym e)].
Qed.

Lemma kKd_in k ρ c : c < knsh mdecl -> kadm mdecl nl n c -> ρ ∈ kPaths' k -> ⟨ ρ ; tag c ⟩ ∈ kKd k.
Proof.
  intros hc ha hρ. unfold kKd. apply in_union_seq. exists c. split.
  - destruct (Nat.leb_spec 0 c), (Nat.ltb_spec c (0 + knsh mdecl)); try lia. exact ttS.
  - assert (hρ' : ρ ∈ ZFcomp (kPaths' k) (fun ρ => kadm mdecl nl n c)) by (apply ZFincomp; split; [exact hρ|exact ha]).
    exact (repl_in _ (fun ρ => ⟨ ρ ; tag c ⟩) ρ hρ').
Qed.

Lemma tsel_pair {A : Set} (F : A -> nat -> ZFSet) (G : ZFSet -> A) ρ c : c < knsh mdecl ->
  tsel (knsh mdecl) (psnd ⟨ ρ ; tag c ⟩) (F (G (pfst ⟨ ρ ; tag c ⟩))) ≡ F (G ρ) c.
Proof.
  intros hc. refine (trans (fequal2 (fun a b => tsel (knsh mdecl) b (F (G a))) (pfst_pair _ _) (psnd_pair _ _)) _).
  exact (tsel_tag _ _ _ hc).
Qed.

Lemma kNRd_eq k ρ c : c < knsh mdecl -> kNRd k ⟨ ρ ; tag c ⟩ ≡ kNR mdecl gT w (kpv' k ρ) c.
Proof. intros hc. exact (tsel_pair (fun r c => kNR mdecl gT w (kpv' k r) c) (fun r => r) ρ c hc). Qed.

Lemma kDomd_eq k ρ c p nr : c < knsh mdecl ->
  kDomd k ⟨ ρ ; tag c ⟩ p nr ≡ (if p <? knpos mdecl c then kDom kn mdecl gT w (kpv' k ρ) c p nr else ∅).
Proof.
  intros hc.
  exact (tsel_pair (fun r c => if p <? knpos mdecl c then kDom kn mdecl gT w (kpv' k r) c p nr else ∅)
           (fun r => r) ρ c hc).
Qed.

Lemma kmkvd_eq k ρ c nr h : c < knsh mdecl -> kmkvd k ⟨ ρ ; tag c ⟩ nr h ≡ kmkv kn mdecl gT w (kpv' k ρ) c nr h.
Proof. intros hc. exact (tsel_pair (fun r c => kmkv kn mdecl gT w (kpv' k r) c nr h) (fun r => r) ρ c hc). Qed.

Lemma kbdd_eq k ρ c : c < knsh mdecl -> kbdd k ⟨ ρ ; tag c ⟩ ≡ ⟨ ρ ; tag (kbd mdecl c) ⟩.
Proof.
  intros hc. unfold kbdd. refine (fequal2 ZFpair (pfst_pair _ _) _).
  refine (trans (fequal (fun b => tsel (knsh mdecl) b _) (psnd_pair _ _)) _). exact (tsel_tag _ _ _ hc).
Qed.

Lemma kcbd_eq k ρ c p nr d : c < knsh mdecl ->
  kcbd k ⟨ ρ ; tag c ⟩ p nr d ≡ ⟨ kstep ρ c nr p d ; tag (kcb mdecl c p) ⟩.
Proof.
  intros hc. unfold kcbd, kstep.
  refine (fequal2 ZFpair (fequal2 (fun a b => ⟨ a ; ⟨ b ; ⟨ nr ; ⟨ tag p ; d ⟩ ⟩ ⟩ ⟩) (pfst_pair _ _) (psnd_pair _ _)) _).
  refine (trans (fequal (fun b => tsel (knsh mdecl) b _) (psnd_pair _ _)) _). exact (tsel_tag _ _ _ hc).
Qed.

Lemma kDomd_inv k ρ c p nr d : c < knsh mdecl -> d ∈ kDomd k ⟨ ρ ; tag c ⟩ p nr ->
  p < knpos mdecl c /\ Box (d ∈ kDom kn mdecl gT w (kpv' k ρ) c p nr).
Proof.
  intros hc hd. have hd' := transpS (fun X => d ∈ X) (kDomd_eq k ρ c p nr hc) hd. cbn beta in hd'.
  destruct (Nat.ltb_spec p (knpos mdecl c)); [split; [easy|exact (box hd')]|destruct (ZFinempty _ hd')].
Qed.

Lemma kDomd_in k ρ c p nr d : c < knsh mdecl -> p < knpos mdecl c ->
  d ∈ kDom kn mdecl gT w (kpv' k ρ) c p nr -> d ∈ kDomd k ⟨ ρ ; tag c ⟩ p nr.
Proof.
  intros hc hp hd. refine (transpS (fun X => d ∈ X) (sym (kDomd_eq k ρ c p nr hc)) _). cbn beta.
  rw (proj2 (Nat.ltb_lt _ _) hp). exact hd.
Qed.

Lemma kbound_exists' :
  exS (nat -> ZFSet -> nat -> ZFSet) (fun Sb => (forall k ρ j, Sb k ρ j ∈ 𝕍 n) ∧ kclosed' Sb).
Proof.
  have hrt := khrt kn mdecl hpt.
  have hfit := kfit kn mdecl gT w pv0 nl n hnp hpt htallf hpv0 hfit0.
  have htl := fun k ρ hρ => khtall kn mdecl gT w nl n htallf (kpv' k ρ) (kpv_length kn mdecl gT w pv0 hnp k ρ) (hfit k ρ hρ).
  have hPs := kPaths_small kn mdecl gT w pv0 nl n hnp hpt htallf hpv0 hfit0.
  destruct (W_bound_nat n kKd kbdd kNRd (kP mdecl) kDomd kcbd kmkvd) as [Sb [hS hcl]].
  - intros k. unfold kKd. apply union_seq_in_univ. intros c _ _.
    apply repl_in_univ; [exact (comp_in_univ _ _ _ (hPs k))|]. intros ρ hρ.
    apply ZFincomp in hρ. destruct hρ as [hρ _].
    apply setMkPair_sorting; [exact (ZFuniv_trans _ _ _ hρ (hPs k))|apply tag_in_univ].
  - intros k x hx. destruct (in_kKd k x hx) as [c [hc [ha [ρ [hρ e]]]]]. destruct e. have hc' := ltS_lt _ _ hc.
    refine (transpS (fun X => X ∈ 𝕍 n) (sym (kbdd_eq k ρ c hc')) _).
    apply setMkPair_sorting; [exact (ZFuniv_trans _ _ _ hρ (hPs k))|apply tag_in_univ].
  - intros k x hx. destruct (in_kKd k x hx) as [c [hc [ha [ρ [hρ e]]]]]. destruct e. have hc' := ltS_lt _ _ hc.
    refine (transpS (fun X => X ∈ 𝕍 n) (sym (kNRd_eq k ρ c hc')) _).
    exact (kNR_small kn mdecl gT w _ n _ (htl k ρ hρ) c ha).
  - intros k x p nr hx _ hnr. destruct (in_kKd k x hx) as [c [hc [ha [ρ [hρ e]]]]]. destruct e. have hc' := ltS_lt _ _ hc.
    have hnr' := transpS (fun X => nr ∈ X) (kNRd_eq k ρ c hc') hnr.
    refine (transpS (fun X => X ∈ 𝕍 n) (sym (kDomd_eq k ρ c p nr hc')) _). cbn beta.
    destruct (p <? knpos mdecl c); [exact (kDom_small kn mdecl gT w _ n hrt _ (htl k ρ hρ) c p nr ha hnr')|apply empty_in_univ].
  - intros k x p nr d hx hp hnr hd. destruct (in_kKd k x hx) as [c [hc [ha [ρ [hρ e]]]]]. destruct e. have hc' := ltS_lt _ _ hc.
    have hnr' := transpS (fun X => nr ∈ X) (kNRd_eq k ρ c hc') hnr.
    destruct (kDomd_inv k ρ c p nr d hc' hd) as [hp' [hd']].
    refine (transpS (fun X => X ∈ 𝕍 n) (sym (kcbd_eq k ρ c p nr d hc')) _).
    apply setMkPair_sorting; [|apply tag_in_univ].
    exact (ZFuniv_trans _ _ _ (kstep_in kn mdecl gT w pv0 nl n k ρ c nr p d hρ hc' ha hp hnr' hd') (hPs (S k))).
  - intros k x nr h h' hx hnr _ he. destruct (in_kKd k x hx) as [c [hc [ha [ρ [hρ e]]]]]. destruct e. have hc' := ltS_lt _ _ hc.
    have hnr' := transpS (fun X => nr ∈ X) (kNRd_eq k ρ c hc') hnr.
    refine (trans (kmkvd_eq k ρ c nr h hc') (trans _ (sym (kmkvd_eq k ρ c nr h' hc')))).
    apply kmkv_ext. intros p d hp hd. apply he; [have := knpos_le mdecl c hc'; lia|exact (kDomd_in k ρ c p nr d hc' hp hd)].
  - intros k x nr h hx hnr hh. destruct (in_kKd k x hx) as [c [hc [ha [ρ [hρ e]]]]]. destruct e. have hc' := ltS_lt _ _ hc.
    have hnr' := transpS (fun X => nr ∈ X) (kNRd_eq k ρ c hc') hnr.
    refine (transpS (fun X => X ∈ 𝕍 n) (sym (kmkvd_eq k ρ c nr h hc')) _).
    apply (kmkv_small kn mdecl gT w _ n hrt _ (htl k ρ hρ) c nr h ha hnr'). intros p d hp hd.
    apply hh; [have := knpos_le mdecl c hc'; lia|exact (kDomd_in k ρ c p nr d hc' hp hd)].
  - intros k x x' nr nr' h h' hx hx' hbd hnr hnr' _ _ e.
    destruct (in_kKd k x hx) as [c [hc [_ [ρ [hρ ex]]]]]. destruct ex. have hc' := ltS_lt _ _ hc.
    destruct (in_kKd k x' hx') as [c' [hc2 [_ [ρ' [hρ' ex']]]]]. destruct ex'. have hc2' := ltS_lt _ _ hc2.
    destruct (pair_inj _ _ _ _ (trans (sym (kbdd_eq k ρ c hc')) (trans hbd (kbdd_eq k ρ' c' hc2')))) as [eρ eb].
    destruct eρ.
    have hnr1 := transpS (fun X => nr ∈ X) (kNRd_eq k ρ c hc') hnr.
    have hnr2 := transpS (fun X => nr' ∈ X) (kNRd_eq k ρ c' hc2') hnr'.
    have e' := trans (sym (kmkvd_eq k ρ c nr h hc')) (trans e (kmkvd_eq k ρ c' nr' h' hc2')).
    apply (eqS_nat_elim _ _ _ (tag_inj _ _ eb)). intros eb'.
    destruct (kmkv_inj kn mdecl gT w _ hTbot hrt c c' nr nr' h h' eb' hnr1 hnr2 e') as [ec [enr eh]].
    split; [exact (fequal (fun c => ⟨ ρ ; tag c ⟩) ec)|]. split; [exact enr|].
    intros p d _ hd. destruct (kDomd_inv k ρ c p nr d hc' hd) as [_ [hd']]. exact (eh p d hd').
  - exists (fun k ρ j => Sb k ⟨ ρ ; tag j ⟩). split; [intros k ρ j; exact (hS _ _)|].
    intros k ρ c nr h hρ hc ha hnr hch.
    have hnr' := transpS (fun X => nr ∈ X) (sym (kNRd_eq k ρ c hc)) hnr.
    have hm := hcl k ⟨ ρ ; tag c ⟩ nr h (kKd_in k ρ c hc ha hρ) hnr'.
    refine (transp2S (fun X Y => X ∈ Sb k Y) (kmkvd_eq k ρ c nr h hc) (kbdd_eq k ρ c hc) (hm _)).
    intros p d _ hd. destruct (kDomd_inv k ρ c p nr d hc hd) as [hp [hd']].
    refine (transpS (fun X => h p d ∈ Sb (S k) X) (sym (kcbd_eq k ρ c p nr d hc)) _).
    exact (hch p d hp hd').
Qed.

End KindsBoundNU.

(** ** The values of a recursive block are in every family closed under the
    nodes *)

Section KindIn.
Context (kn : kername) (mdecl : mutual_inductive_body) (g0 gT : genv) (w : valuation)
  (pv0 : list ZFSet) (nl : nat -> nat) (n : nat) (R : vfam).
Context (hc : forall c u v, g0.(g_const) c u v ≡ gT.(g_const) c u v).
Context (hag : genv_agree (fun c => negb (kn == c)) (gV g0 kn mdecl R) gT).
Context (hnp : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params)).
Context (hparT : tagree (gV g0 kn mdecl R) w gT w (ptel mdecl)).
Context (hrel : forall c cdecl, kctor mdecl c = Some cdecl ->
  rec_args_strong kn mdecl [] (ctel cdecl) /\
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) (ctel cdecl)).
Context (hrelv : forall j idecl, nth_error mdecl.(ind_bodies) j = Some idecl ->
  Sort.is_propositional idecl.(ind_sort) = false).
Context (htallf : forall pv c cdecl, #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gT w (ptel mdecl) junk pv -> kctor mdecl c = Some cdecl ->
  tallD gT w (QTf kn gT w (nl (kbd mdecl c)) #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) (kFit gT mdecl w nl c))
    (ctel cdecl) (kE0 mdecl gT w pv)).
Context (hpv0 : #|pv0| = context_assumptions mdecl.(ind_params)).
Context (hfit0 : tsat gT w (ptel mdecl) junk pv0).

Lemma khpt c cdecl : kctor mdecl c = Some cdecl ->
  ptypes kn #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) (ctel cdecl).
Proof. intros hk. exact (rec_args_ptypes _ _ _ _ (proj1 (hrel c cdecl hk))). Qed.

(** A value of the block at the parameters at the end of a path is in a
    family closed under the nodes, if its children, values of the block at
    the parameters at the end of the paths one step further, are; for a
    type of the block in [𝕍 n], whose children's types are then in [𝕍 n]. *)
Lemma kind_in Sb k ρ j idecl args x :
  kclosed' kn mdecl gT w pv0 nl n Sb -> ρ ∈ kPaths kn mdecl gT w pv0 nl n k -> 𝕍 (nl j) ⊂ 𝕍 n ->
  (forall ρ' j' args' y, ρ' ∈ kPaths kn mdecl gT w pv0 nl n (S k) -> 𝕍 (nl j') ⊂ 𝕍 n ->
     firstn mdecl.(ind_npars) args' ≡ kpv kn mdecl gT w pv0 (S k) ρ' ->
     R (wabs mdecl w) j' args' y -> y ∈ Sb (S k) ρ' j') ->
  nth_error mdecl.(ind_bodies) j = Some idecl ->
  firstn mdecl.(ind_npars) args ≡ kpv kn mdecl gT w pv0 k ρ ->
  x ∈ ind_sem_v (gV g0 kn mdecl R) mdecl idecl w args -> x ∈ Sb k ρ j.
Proof.
  intros hS hρ hjn hch hj hpv' hx.
  set (pv := kpv kn mdecl gT w pv0 k ρ) in *.
  have hpvl : #|pv| = context_assumptions mdecl.(ind_params) := kpv_length kn mdecl gT w pv0 hnp k ρ.
  have hfit := kfit kn mdecl gT w pv0 nl n hnp khpt htallf hpv0 hfit0 k ρ hρ.
  apply in_ind_sem_v in hx. destruct hx as [kc [bs [ex hfitc]]].
  unfold ctor_fits, Pure.ctor_fits in hfitc. destruct (nth_error (ind_ctors idecl) kc) as [cdecl|] eqn:hk; [|destruct hfitc].
  destruct hfitc as [hl [hs _]].
  destruct (kctor_of _ _ _ _ _ hj hk) as [hkc [ediv [emod hlt]]].
  set (c := j * kbound mdecl + kc) in *.
  assert (ha : kadm mdecl nl n c) by (unfold kadm, kbd; rw ediv; exact hjn).
  have hs' := transpS (fun p => tsat (gV g0 kn mdecl R) w (ctel cdecl) (penv (gV g0 kn mdecl R) w mdecl p) bs)
                hpv' hs.
  apply (eqS_nat_elim _ _ _ hl). intros hl'.
  destruct (hrel _ _ hkc) as [hok hlets].
  have hl'' : #|bs| = context_assumptions (ctel cdecl) by (unfold ctel; rw context_assumptions_rev; exact hl').
  have hpen := penv_agree _ _ _ _ mdecl pv hparT.
  destruct (decomp kn mdecl g0 gT w R hc hag n (ctel cdecl) [] 0
              (penv (gV g0 kn mdecl R) w mdecl pv) (kE0 mdecl gT w pv) bs hok hlets
              (fun i _ => hpen i) hs' hl'' (khtall kn mdecl gT w nl n htallf pv hpvl hfit c cdecl ha hkc))
    as [h1 [h2 h3]].
  set (sh := shadow kn gT w (ctel cdecl) (kE0 mdecl gT w pv) bs) in *.
  have hshl := shadow_length kn gT w (ctel cdecl) (kE0 mdecl gT w pv) bs. fold sh in hshl.
  assert (hnr : enc sh ∈ kNR mdecl gT w pv c).
  { unfold kNR. rw hkc. apply in_tset. exists sh. split; [reflexivity|]. split; [rw hshl; reflexivity|].
    exact h1. }
  assert (hdec : dec (context_assumptions (ctel cdecl)) (enc sh) ≡ sh).
  { rw -hshl. apply dec_enc. }
  have hcl := hS k ρ c (enc sh) (hact (ctel cdecl) bs 0) hρ hlt ha hnr.
  unfold kmkv, kbd, knpos, kcb in hcl. rw hkc ediv emod in hcl.
  refine (transpS (fun y => y ∈ Sb k ρ j) (sym ex) _).
  unfold ctor_val. rw (hrelv _ _ hj).
  refine (transpS (fun l => ⟨ tag kc ; enc l ⟩ ∈ Sb k ρ j) h2 _).
  refine (transpS (fun l => ⟨ tag kc ; enc (merge kn gT w (ctel cdecl) (kE0 mdecl gT w pv) l _ 0) ⟩ ∈ Sb k ρ j)
            hdec _).
  apply hcl. intros p d hp hdk.
  assert (hd : d ∈ domw kn gT w (ctel cdecl) (kE0 mdecl gT w pv) (dec (context_assumptions (ctel cdecl)) (enc sh)) 0 p)
    by (unfold kDom in hdk; rw hkc in hdk; exact hdk).
  have hd' := transpS (fun l => d ∈ domw kn gT w _ _ l 0 p) hdec hd.
  have hp' : p < kP mdecl.
  { have hle0 := knpos_le mdecl c hlt. unfold knpos in hle0. rw hkc in hle0. lia. }
  destruct (kcarg_fit kn mdecl gT w nl khpt htallf pv c p (enc sh) d hpvl hfit hnr hdk) as [[hle _] hlv].
  unfold kcb, kbd in hlv. rw hkc ediv in hlv.
  have hle' : mdecl.(ind_npars) <= #|kcarg kn mdecl gT w pv c p (enc sh) d|.
  { destruct (Nat.leb_spec mdecl.(ind_npars) #|kcarg kn mdecl gT w pv c p (enc sh) d|); [exact H|destruct hle]. }
  apply (hch (kstep ρ c (enc sh) p d) (cbw (ctel cdecl) 0 p) (cargw kn gT w (ctel cdecl) (kE0 mdecl gT w pv) sh 0 p d)).
  - exact (kstep_in kn mdecl gT w pv0 nl n k ρ c (enc sh) p d hρ hlt ha hp' hnr hdk).
  - intros X hX. exact (hjn _ (hlv _ hX)).
  - refine (sym (trans (kpv_step kn mdecl gT w pv0 k ρ c (enc sh) p d hlt hp' hle') _)).
    unfold kcpar, kcarg. rw hkc. exact (fequal (fun l => firstn mdecl.(ind_npars) (cargw kn gT w _ _ l 0 p d)) hdec).
  - exact (h3 p d hd').
Qed.

End KindIn.

Section LfpBound.
Context (kn : kername) (mdecl : mutual_inductive_body) (g0 gT : genv) (nlvl : valuation -> nat -> nat).
Context (hg0 : genv_ok g0).
Context (hnp : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params)).
Context (hpar : forall R R' w, tagree (gV g0 kn mdecl R) w (gV g0 kn mdecl R') w (ptel mdecl)).
Context (hpos : forall j idecl k cdecl, nth_error mdecl.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  constructor_telescope_certificate kn mdecl j (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl j cdecl)).
Context (hc : forall c u v, g0.(g_const) c u v ≡ gT.(g_const) c u v).
Context (hag : forall R, genv_agree (fun c => negb (kn == c)) (gV g0 kn mdecl R) gT).
Context (hparT : forall R w, tagree (gV g0 kn mdecl R) w gT w (ptel mdecl)).
Context (hrel : forall c cdecl, kctor mdecl c = Some cdecl ->
  rec_args_strong kn mdecl [] (ctel cdecl) /\
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) (ctel cdecl)).
Context (hrelv : forall j idecl, nth_error mdecl.(ind_bodies) j = Some idecl ->
  Sort.is_propositional idecl.(ind_sort) = false).
(** The valuations where the typing of the constructors' arguments is
    known: they agree with their normal form, at which the recursive
    occurrences are read. *)
Context (Gd : valuation -> Prop).
Context (hGd_inv : forall w w', vagree w w' -> Gd w -> Gd w').
Context (hGd_norm : forall w, Gd w -> vagree w (wabs mdecl w)).
Context (htallf : forall w pv c cdecl, Gd w -> #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gT w (ptel mdecl) junk pv -> kctor mdecl c = Some cdecl ->
  tallD gT w (QTf kn gT w (nlvl w (kbd mdecl c)) #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) (kFit gT mdecl w (nlvl w) c))
    (ctel cdecl) (kE0 mdecl gT w pv)).

(** The values of the least fixed point that are, where the typing is
    known, in every family closed under the nodes whose types are in a
    universe [𝕍 n] including their type's, at the end of every path from
    parameters that fit to their own parameters. *)
Definition Rgood : vfam :=
  fun w j args x => block_lfp g0 kn mdecl w j args x ∧
    (Gd w -> forall w', vagree w w' -> forall n, 𝕍 (nlvl w' j) ⊂ 𝕍 n ->
       forall pv0, #|pv0| = context_assumptions mdecl.(ind_params) ->
       tsat gT w' (ptel mdecl) junk pv0 -> forall k ρ, ρ ∈ kPaths kn mdecl gT w' pv0 (nlvl w') n k ->
       kpv kn mdecl gT w' pv0 k ρ ≡ firstn mdecl.(ind_npars) args ->
       forall Sb, kclosed' kn mdecl gT w' pv0 (nlvl w') n Sb -> x ∈ Sb k ρ j).

Lemma vagree_trans' w1 w2 w3 : vagree w1 w2 -> vagree w2 w3 -> vagree w1 w3.
Proof. intros [h1 h2] [h3 h4]. split; intros; [now rw h1 h3|now rw h2 h4]. Qed.

Lemma Rgood_inv : vfam_inv Rgood.
Proof.
  intros w w2 hw j args x [hL hS]. split; [exact (block_lfp_inv g0 kn mdecl w w2 hw j args x hL)|].
  intros hG w' hw'. apply (hS (hGd_inv _ _ (vagree_sym _ _ hw) hG) w' (vagree_trans' _ _ _ hw hw')).
Qed.

Lemma Rgood_closed : vfam_le (blockΨ g0 kn mdecl Rgood) Rgood.
Proof.
  intros w j args x hΨ. split.
  - apply (block_lfp_closed g0 kn mdecl hnp hpar hpos).
    refine (blockΨ_mono g0 kn mdecl hnp hpar hpos Rgood _ _ w j args x hΨ).
    intros w0 j0 a0 x0 h. exact (fstS h).
  - intros hG w' hw n hjn pv0 hpv0 hfit0 k ρ hρ hend Sb hS.
    have hΨ' := blockΨ_inv g0 kn mdecl hg0 Rgood Rgood_inv w w' hw j args x hΨ.
    unfold blockΨ, Pure.blockΨ in hΨ'. destruct (nth_error (ind_bodies mdecl) j) as [idecl|] eqn:hj; [|destruct hΨ'].
    destruct hΨ' as [hle [hp [hx _]]].
    have hG' := hGd_inv _ _ hw hG.
    apply (kind_in kn mdecl g0 gT w' pv0 (nlvl w') n Rgood hc (hag Rgood) hnp (hparT Rgood w') hrel hrelv
             (fun pv c cdecl hpv hs hc' => htallf w' pv c cdecl hG' hpv hs hc') hpv0 hfit0
             Sb k ρ j idecl args x hS hρ hjn); [|exact hj|exact (sym hend)|exact hx].
    intros ρ' j' args' y hρ' hj' hpars' hR.
    exact (sndS hR (hGd_inv _ _ (hGd_norm _ hG') hG') w' (vagree_sym _ _ (hGd_norm _ hG')) n hj' pv0 hpv0 hfit0
             (S k) ρ' hρ' (sym hpars') Sb hS).
Qed.

(** Where the typing is known, a type of the block is within every family
    closed under the nodes in a universe including its own, at the end of a
    path from parameters that fit to its parameters. *)
Lemma lfp_in_closed w j args x pv0 n k ρ Sb :
  Gd w -> 𝕍 (nlvl w j) ⊂ 𝕍 n -> #|pv0| = context_assumptions mdecl.(ind_params) -> tsat gT w (ptel mdecl) junk pv0 ->
  ρ ∈ kPaths kn mdecl gT w pv0 (nlvl w) n k -> kpv kn mdecl gT w pv0 k ρ ≡ firstn mdecl.(ind_npars) args ->
  kclosed' kn mdecl gT w pv0 (nlvl w) n Sb -> block_lfp g0 kn mdecl w j args x -> x ∈ Sb k ρ j.
Proof.
  intros hG hjn hpv0 hfit0 hρ he hS hx.
  have h := block_lfp_least g0 kn mdecl Rgood Rgood_inv Rgood_closed w j args x hx.
  exact (sndS h hG w (vagree_sym _ _ (vagree_sym _ _ (conj (fun _ => eq_refl) (fun _ => eq_refl))))
           n hjn pv0 hpv0 hfit0 k ρ hρ he Sb hS).
Qed.

End LfpBound.

(** ** Valuations at their normal form *)

Lemma satisfies_vagree w w' φ : vagree w w' -> satisfies w φ -> satisfies w' φ.
Proof.
  intros hv h c hc. specialize (h c hc).
  destruct h; constructor; now rw -?(val_agree _ _ _ hv).
Qed.

Lemma wabs_vagree mdecl w w' : vagree w w' -> vagree (wabs mdecl w) (wabs mdecl w').
Proof. intros hv. split; [exact (proj1 hv)|]. intros i. cbn. now apply val_agree. Qed.

(** At an instance of the right length, the valuation of a block's terms is
    its own normal form. *)
Lemma wabs_normal mdecl u v :
  #|u| = #|abstract_instance mdecl.(ind_universes)| ->
  vagree (subst_instance_valuation u v) (wabs mdecl (subst_instance_valuation u v)).
Proof.
  intros hl. split; [reflexivity|]. intros i.
  have h := proj2 (inst_agree_abstract u (ind_universes mdecl) v hl) i.
  rw nth_subst_instance_val in h. cbn. exact (eq_sym h).
Qed.

(** ** Arguments that agree in two interpretations *)

(** The assumptions' types and the [let]s' bodies of a telescope, the only
    terms of it the model reads, agree in two interpretations. *)
Fixpoint tagreeA g1 v1 g2 v2 (T : list context_decl) : SProp :=
  match T with
  | [] => TrueS
  | d :: T =>
    match d.(decl_body) with
    | Some b => (forall γ, interp g1 v1 γ b ≡ interp g2 v2 γ b) ∧ tagreeA g1 v1 g2 v2 T
    | None => (forall γ, interp g1 v1 γ d.(decl_type) ≡ interp g2 v2 γ d.(decl_type)) ∧ tagreeA g1 v1 g2 v2 T
    end
  end.

Lemma tenv_agreeA g1 v1 g2 v2 T γ γ' bs :
  tagreeA g1 v1 g2 v2 T -> (forall i, γ i ≡ γ' i) ->
  forall i, tenv g1 v1 T γ bs i ≡ tenv g2 v2 T γ' bs i.
Proof.
  induction T as [|d T IH] in γ, γ', bs |- *; cbn; [intros _ e; exact e|].
  destruct (decl_body d) as [b|].
  - intros [hb ha] e. apply IH; [exact ha|]. apply scons_ext; [|exact e].
    exact (trans (hb γ) (interp_ext _ _ _ _ _ e)).
  - intros [_ ha] e. apply IH; [exact ha|]. apply scons_ext; [reflexivity|exact e].
Qed.

Lemma tsmall_agreeA g1 v1 g2 v2 n T γ γ' :
  tagreeA g1 v1 g2 v2 T -> (forall i, γ i ≡ γ' i) ->
  tsmall g1 v1 n T γ -> tsmall g2 v2 n T γ'.
Proof.
  induction T as [|d T IH] in γ, γ' |- *; cbn; [intros _ _ h; exact h|].
  destruct (decl_body d) as [b|].
  - intros [hb ha] e. apply IH; [exact ha|]. apply scons_ext; [|exact e].
    exact (trans (hb γ) (interp_ext _ _ _ _ _ e)).
  - intros [hty ha] e [h1 h2].
    pose proof (trans (hty γ) (interp_ext g2 v2 (decl_type d) _ _ e)) as et.
    split.
    + exact (transpS (fun X => X ∈ 𝕍 n) et h1).
    + intros a ha'. apply (IH _ _ ha (scons_ext _ _ _ _ (eqS_refl a) e)).
      apply h2. exact (transpS (fun X => a ∈ X) (sym et) ha').
Qed.

Lemma tsat_agreeA g1 v1 g2 v2 T γ γ' bs :
  tagreeA g1 v1 g2 v2 T -> (forall i, γ i ≡ γ' i) ->
  tsat g1 v1 T γ bs -> tsat g2 v2 T γ' bs.
Proof.
  induction T as [|d T IH] in γ, γ', bs |- *; cbn; [intros _ _ h; exact h|].
  destruct (decl_body d) as [b|].
  - intros [hb ha] e. apply IH; [exact ha|]. apply scons_ext; [|exact e].
    exact (trans (hb γ) (interp_ext _ _ _ _ _ e)).
  - intros [hty ha] e [h1 h2]. split.
    + exact (transpS (fun X => _ ∈ X) (trans (hty γ) (interp_ext _ _ _ _ _ e)) h1).
    + exact (IH _ _ _ ha (scons_ext _ _ _ _ (eqS_refl _) e) h2).
Qed.

(** A recursive argument's type is read alike by two interpretations that
    agree but on the block's constructors and matches. *)
Lemma interp_rec_genv kn mdecl g1 g2 v t γ :
  (forall c u v, g1.(g_const) c u v ≡ g2.(g_const) c u v) ->
  genv_agree (fun c => negb (kn == c)) g1 g2 ->
  (forall ind u v args, g1.(g_ind) ind u v args ≡ g2.(g_ind) ind u v args) ->
  rec_concl_strong kn mdecl t -> interp g1 v γ t ≡ interp g2 v γ t.
Proof.
  intros hc hg hi. induction t in γ |- *; cbn [rec_concl_strong]; try discriminate.
  - intros h. apply andb_prop in h as [hA hB].
    have eA := interp_genv_noocc g1 g2 v t1 γ kn hc hg hA.
    cbn. destruct Sort.is_propositional.
    + apply propPi_ext; [exact eA|]. intros a _. exact (IHt2 _ hB).
    + apply setPi_ext; [exact eA|]. intros a _. exact (IHt2 _ hB).
  - intros h. apply andb_prop in h as [prefix body].
    apply andb_prop in prefix as [value domain].
    have eb := interp_genv_noocc g1 g2 v t1 γ kn hc hg value.
    cbn. destruct eb. exact (IHt3 _ body).
  - intros h. apply andb_prop in h as [_ hl].
    cbn. refine (trans (hi _ _ _ _) _). apply fequal.
    exact (map_interp_noocc _ _ _ _ _ _ hc hg hl).
Qed.

Lemma genv_agree_refl P g : genv_agree P g g.
Proof. split; [|split; [|split]]; intros; reflexivity. Qed.

Lemma tagreeA_rec kn mdecl g1 g2 v recs T :
  (forall c u v, g1.(g_const) c u v ≡ g2.(g_const) c u v) ->
  genv_agree (fun c => negb (kn == c)) g1 g2 ->
  (forall ind u v args, g1.(g_ind) ind u v args ≡ g2.(g_ind) ind u v args) ->
  rec_args_strong kn mdecl recs T ->
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) T ->
  tagreeA g1 v g2 v T.
Proof.
  intros hc hg hi. induction T as [|d T IH] in recs |- *; intros hok hl; cbn; [exact ttS|].
  destruct (rec_args_cons _ _ _ _ _ hok) as [_ [_ [hrc hok']]].
  inversion hl as [|? ? hd hl']; subst.
  destruct (decl_body d) as [b|] eqn:hb; cbn in hd.
  - split; [intros γ; exact (interp_genv_noocc _ _ _ _ γ kn hc hg hd)|exact (IH _ hok' hl')].
  - split; [|exact (IH _ hok' hl')]. intros γ.
    destruct (no_ind_occ kn (decl_type d)) eqn:hno.
    + exact (interp_genv_noocc _ _ _ _ γ kn hc hg hno).
    + exact (interp_rec_genv kn mdecl _ _ _ _ γ hc hg hi (hrc eq_refl)).
Qed.

(** ** A recursive block in [Type] checked against its arities *)

(** The trivial family: the types of the block hold [∅] only. *)
Definition Tfam : vfam := fun _ _ _ x => x ≡ ∅.

Lemma Tfam_inv : vfam_inv Tfam.
Proof. intros w w' _ j args x h. exact h. Qed.

Lemma rel_block_body kn mdecl j idecl :
  rel_block kn mdecl -> nth_error mdecl.(ind_bodies) j = Some idecl ->
  Sort.is_propositional idecl.(ind_sort) = false /\
  Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) cdecl.(cstr_args) /\
                       rec_args_ok kn [] (List.rev cdecl.(cstr_args))) idecl.(ind_ctors).
Proof.
  intros h hj. unfold rel_block in h. eapply Forall_forall in h; [|exact (nth_error_In _ _ hj)].
  destruct h as [h1 h2]. now split.

Qed.

(** ** Fields that are proofs *)

Lemma sorts_ctx_sorts {cf : checker_flags} (Σ : global_env_ext) Γ Δ us :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us -> map decl_sort (filter is_ass Δ) = us.
Proof.
  induction Δ as [|[na [b|] ty s] Δ IH] in us |- *; cbn.
  - destruct us; [reflexivity|intros []].
  - intros [h _]. exact (IH _ h).
  - destruct us as [|u us]; [intros []|]. intros [h [_ [e]]]. rw (IH _ h). now rw e.
Qed.

Section Props.
Context {cf : checker_flags} (Σ : global_env_ext) (g : genv).
Context (hsnd : forall Γ t T, Σ ;;; Γ |- t : T -> Pty Σ g Γ t T).

(** The values of the arguments whose sort is a proposition are the one
    proof. *)
Lemma sorts_ctx_props Γ Δ us :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us ->
  forall v γ bs, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
  tsat g v (List.rev Δ) γ bs -> #|bs| = context_assumptions Δ ->
  forall j, j < #|bs| -> Sort.is_propositional (nth j (asorts Δ) Sort.type0) -> nth j bs ∅ ≡ ∅.
Proof.
  induction Δ as [|[na [b|] ty s] Δ IH] in us |- *; cbn [List.rev].
  - intros _ v γ bs _ _ _ hl j hj. cbn in hl. lia.
  - intros [hΔ _] v γ bs hv hγ hs hl j hj hp.
    apply tsat_app in hs. destruct hs as [hs _].
    exact (IH _ hΔ v γ bs hv hγ hs hl j hj hp).
  - destruct us as [|u us]; [intros []|]. intros [hΔ [hjd e]] v γ bs hv hγ hs hl j hj hp.
    cbn in hl. apply tsat_app in hs. destruct hs as [hs1 hs2].
    have hca : context_assumptions (List.rev Δ) = context_assumptions Δ by apply context_assumptions_rev.
    have has : asorts ({| decl_name := na; decl_body := None; decl_type := ty; decl_sort := s |} :: Δ) =
               asorts Δ ++ [s] by reflexivity.
    rw has in hp.
    destruct (Nat.ltb_spec j (context_assumptions Δ)) as [hjl|hjl].
    + rw app_nth1 in hp; [rw asorts_length; lia|].
      assert (hs1' : tsat g v (List.rev Δ) γ (firstn (context_assumptions Δ) bs)).
      { apply (tsat_args_app _ _ _ _ _ (skipn (context_assumptions Δ) bs)); [rw length_firstn; lia|].
        now rw firstn_skipn. }
      have h := IH _ hΔ v γ _ hv hγ hs1' ltac:(rw length_firstn; lia) j ltac:(rw length_firstn; lia) hp.
      rw nth_firstn in h. destruct (Nat.ltb_spec j (context_assumptions Δ)); [exact h|lia].
    + replace j with (context_assumptions Δ) in * by lia.
      rw app_nth2 in hp; [rw asorts_length; lia|]. rw asorts_length Nat.sub_diag in hp. cbn in hp.
      rw hca in hs2. cbn in hs2. destruct hs2 as [hb _].
      set (E := tenv g v (List.rev Δ) γ bs) in *.
      assert (hsh : sat_ctx g v (fun n => E (#|Δ| + n)) Γ).
      { apply (sat_ctx_ext g v Γ γ); [|exact hγ]. intros i. apply sym. unfold E.
        have e' := tenv_shift g v (List.rev Δ) γ bs i. rw List.length_rev in e'. exact e'. }
      have hsat := sorts_ctx_sat Σ g hsnd Γ Δ us hΔ v E hv hsh (tsat_sat_ass g v Δ γ bs hs1).
      destruct (lift_sort hjd) as [hty _]. destruct (hsnd _ _ _ hty) as [_ [hm]].
      pose proof (hm v E hv hsat) as hX. rw interp_tSort interp_sort_prop in hX; [exact hp|].
      have hnth : forall (l : list ZFSet) n, nth n l ∅ = hd ∅ (skipn n l).
      { clear. intros l. induction l as [|b l IH]; intros [|n]; cbn; try reflexivity.
        all: rw ?skipn_nil ?skipn_S; try reflexivity. apply IH. }
      rw hnth. exact (in_prop_empty _ _ hX hb).
Qed.

End Props.

Section RelOk.
Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (kn : kername) (mdecl : mutual_inductive_body) (rest : global_declarations).
Context (wfr : wf (mk_global_env univs rest retro)) (hfresh : fresh_global kn rest).
Context (IH : env_model (mk_global_env univs rest retro)).
Context (hud : on_udecl univs mdecl.(ind_universes)).
Context (hoi : on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl).
Context (hrel : rel_block kn mdecl).
Context (hma : env_model (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro)).
Context {gcc : @GuardCheckerCorrect cf gc} {pst : @PositivityStable pc}.
Context {support : kername -> mutual_inductive_body -> Type}.
Context {positivity : @SyntacticPositivityCertificates cf gc pc support}.
Context {guard_model : SyntacticGuardSolutions gc pc}.
Context (hsupport : support kn mdecl).
Let hpp := @positivity_model_shapes cf gc pc support positivity kn mdecl hsupport.

Abbreviation Σr := (mk_global_env univs rest retro).
Abbreviation Σa := (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro).
Abbreviation g0 := (block_base (genv_of rest) kn mdecl).
Abbreviation gT := (gAr rest kn mdecl Tfam).
Abbreviation L := (block_lfp (block_base (genv_of rest) kn mdecl) kn mdecl).
Abbreviation nb := #|mdecl.(ind_bodies)|.

Lemma ro_sndr : (forall Γ t T, (Σr, mdecl.(ind_universes)) ;;; Γ |- t : T ->
  Pty (Σr, mdecl.(ind_universes)) (genv_of rest) Γ t T).
Proof. exact (fst (sound_in (guard_model := guard_model) _ (ind_universes mdecl) _ IH wfr eq_refl)). Qed.

Lemma ro_hp : tclosed (declared_name Σr) 0 (List.rev mdecl.(ind_params)).
Proof. exact (wfl_tclosed _ _ ro_sndr _ (onParams hoi)). Qed.

Lemma ro_hnp : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params).
Proof. exact (eq_sym (onNpars hoi)). Qed.

Lemma ro_hctor i idecl k cdecl : nth_error (ind_bodies mdecl) i = Some idecl ->
  nth_error (ind_ctors idecl) k = Some cdecl ->
  ∑ (hb : on_ind_body (lift_typing typing) (Σr, mdecl.(ind_universes)) kn mdecl i idecl) cunivs,
    (nth_error (ind_cunivs hb) k = Some cunivs) ×
    on_constructor (lift_typing typing) (Σr, mdecl.(ind_universes)) kn mdecl i idecl (ind_indices idecl) cdecl cunivs.
Proof.
  intros hn hk.
  have hb := Alli_nth_error _ _ _ _ _ _ (onInductives hoi) hn.
  destruct (All2_nth_error_Some _ _ (onConstructors hb) hk) as [cunivs [hc oc]].
  exact (hb; (cunivs; (hc, oc))).
Qed.

Lemma ro_hpos i idecl k cdecl : nth_error (ind_bodies mdecl) i = Some idecl ->
  nth_error (ind_ctors idecl) k = Some cdecl ->
  constructor_telescope_certificate kn mdecl i (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl i cdecl).
Proof.
  intros hn hk. destruct (ro_hctor i idecl k cdecl hn hk) as [hb [cunivs [_ oc]]].
  exact (@positivity_model_constructor cf gc pc support positivity _ kn mdecl i idecl k cdecl cunivs hsupport hoi hn hk oc).
Qed.

Lemma ro_hplain i idecl k cdecl : nth_error (ind_bodies mdecl) i = Some idecl ->
  nth_error (ind_ctors idecl) k = Some cdecl -> constructor_field_shapes kn (ctel cdecl).
Proof.
  intros hn hk. have h := constructor_field_shapes_ctor _ _ _ _ _ _ hpp hn hk.
  unfold ctel, constructor_field_shapes. apply Forall_rev. exact (proj1 (proj1 (List.Forall_app _ _ _) h)).
Qed.

(** The constructors' arguments of a relevant body are in its universe. *)
Lemma ro_hq i idecl k cdecl v (hn : nth_error (ind_bodies mdecl) i = Some idecl)
    (hk : nth_error (ind_ctors idecl) k = Some cdecl) :
  satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  forall s, In s (projT1 (projT2 (ro_hctor i idecl k cdecl hn hk))) ->
  forall X, X ∈ interp_sort v s -> X ∈ 𝕍 (lvl v (ind_sort idecl)).
Proof.
  destruct (ro_hctor i idecl k cdecl hn hk) as [hb [cunivs [hcu oc]]]. cbn.
  intros hv hps. pose proof (ind_sorts hb) as [_ [hsm]]. revert hsm hps.
  destruct (ind_sort idecl) as [| |u']; cbn; [discriminate|discriminate|].
  intros hsm _ s hs X hX.
  have hall := proj1 (Forall_forall _ _) hsm cunivs (nth_error_In _ _ hcu).
  have hle := proj1 (Forall_forall _ _) hall s hs.
  destruct hle as [hprop|hle].
  { rw (interp_sort_prop v s hprop) in hX. apply sub_oneS_in_univ. now apply ZFinpower. }
  destruct s as [| |u]; cbn in hle; try contradiction. cbn in hX |- *.
  exact (univ_le_incl (hle v hv) X hX).
Qed.

Lemma ro_rest_agree X : genv_agree (declared_name Σr) (genv_of rest) (gAr rest kn mdecl X).
Proof. exact (gV_agree_rest' univs retro kn mdecl (arities_decl mdecl) rest X hfresh). Qed.

Lemma ro_rest_agree' R : genv_agree (declared_name Σr) (gV g0 kn mdecl R) (genv_of rest).
Proof. exact (gV_agree_rest univs retro kn mdecl rest R hfresh). Qed.

Lemma ro_ptel g1 g2 w :
  genv_agree (declared_name Σr) g1 (genv_of rest) -> genv_agree (declared_name Σr) g2 (genv_of rest) ->
  tagree g1 w g2 w (ptel mdecl).
Proof.
  intros h1 h2. apply (tagree_tclosed (declared_name Σr) _ _ w 0); [|exact ro_hp].
  exact (genv_agree_trans _ _ _ _ h1 (genv_agree_sym _ _ _ h2)).
Qed.

(** The parameters' values satisfy the parameters' context in the arities,
    read off any family. *)
Lemma ro_psat X w pv :
  satisfies w (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
  tsat (gAr rest kn mdecl X) w (ptel mdecl) junk pv ->
  sat_ctx (gAr rest kn mdecl X) w (penv (gAr rest kn mdecl X) w mdecl pv) (ind_params mdecl).
Proof.
  intros hv hs.
  have ha := ro_ptel (gAr rest kn mdecl X) (genv_of rest) w
               (genv_agree_sym _ _ _ (ro_rest_agree X)) (genv_agree_refl _ _).
  have hfr := tsat_agree _ _ _ _ _ _ _ _ ha (fun _ => eqS_refl _) hs.
  have h := params_sat _ _ ro_sndr _ w pv (onParams hoi) hv hfr.
  apply (sat_ctx_genv _ _ _ _ _ _ (ro_rest_agree X) ro_hp) in h.
  refine (sat_ctx_ext _ _ _ _ _ _ h). intros i. apply sym. exact (penv_agree _ _ _ _ _ _ ha i).
Qed.

(** The arities read off the trivial family are sound. *)
Lemma ro_sndT :
  (forall Γ t T, (Σa, mdecl.(ind_universes)) ;;; Γ |- t : T -> Pty (Σa, mdecl.(ind_universes)) gT Γ t T) ×
  (forall Γ pb t u A, cumulSpec0 typing (Σa, mdecl.(ind_universes)) Γ pb t u A ->
     Pcm (Σa, mdecl.(ind_universes)) gT Γ pb t u A).
Proof.
  apply (arities_rec_sound (guard_model := guard_model) univs retro kn mdecl rest _ Tfam wfr hfresh IH hma Tfam_inv
    (fix_blocks_of_spec (guard_model := guard_model) (_, _) _)).
  intros u v j idecl args _ _ _ _ _. apply sub_oneS_in_univ.
  intros x hx. apply ZFincomp in hx. apply in_oneS. exact (sndS hx).
Qed.

Lemma ro_hTbot v γ ind u l x : inductive_mind ind = kn -> x ∈ interp gT v γ (tInd ind u l) -> x ≡ ∅.
Proof.
  intros hk hx. cbn in hx. rw hk eqb_refl in hx. apply ZFincomp in hx. exact (sndS hx).
Qed.

Lemma ro_hbotT v γ ind u l : inductive_mind ind = kn -> inductive_ind ind < nb ->
  ∅ ∈ interp gT v γ (tInd ind u l).
Proof.
  intros hk hj. cbn. rw hk eqb_refl. apply ZFincomp. split; [|reflexivity].
  unfold bbnd, Pure.bbnd. destruct (nth_error (ind_bodies mdecl) (inductive_ind ind)) as [idecl|] eqn:e.
  - destruct Sort.is_propositional; [exact empty_in_oneS|apply empty_in_univ].
  - apply nth_error_None in e. lia.
Qed.

Lemma ro_hag R : genv_agree (fun c => negb (kn == c)) (gV g0 kn mdecl R) gT.
Proof.
  have fr : forall c, negb (kn == c) -> (c == kn) = false.
  { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
  split; [|split; [|split]]; cbn; try (intros; reflexivity).
  - intros ind u w args h. now rw (fr _ h).
  - intros ind k u w args h. unfold ctor_of, Pure.ctor_of. now rw (fr _ h).
  - intros ind k u w pv cv h. unfold branch_of, Pure.branch_of. now rw (fr _ h).
Qed.

Lemma ro_kctor c cdecl : kctor mdecl c = Some cdecl ->
  ∑ j idecl k, (nth_error mdecl.(ind_bodies) j = Some idecl) × (nth_error idecl.(ind_ctors) k = Some cdecl).
Proof.
  unfold kctor. destruct nth_error as [idecl|] eqn:hj; [|discriminate]. intros hk.
  exact (_; (idecl; (_; (hj, hk)))).
Qed.

Lemma ro_hrel c cdecl : kctor mdecl c = Some cdecl ->
  rec_args_strong kn mdecl [] (ctel cdecl) /\
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) (ctel cdecl).
Proof.
  intros hc. destruct (ro_kctor c cdecl hc) as [j [idecl [k [hj hk]]]].
  destruct (rel_block_body _ _ _ _ hrel hj) as [_ h].
  eapply Forall_forall in h; [|exact (nth_error_In _ _ hk)]. destruct h as [h1 h2].
  split; [exact (rec_args_of_positive _ _ _ _ (ro_hpos _ _ _ _ hj hk) h2 (ro_hplain _ _ _ _ hj hk))|]. unfold ctel. now apply Forall_rev.
Qed.

Lemma ro_hrelv j idecl : nth_error mdecl.(ind_bodies) j = Some idecl ->
  Sort.is_propositional idecl.(ind_sort) = false.
Proof. intros hj. exact (proj1 (rel_block_body _ _ _ _ hrel hj)). Qed.

Definition ro_Gd (w : valuation) : Prop :=
  vagree w (wabs mdecl w) /\ satisfies w (global_ext_constraints (Σa, mdecl.(ind_universes))).

Lemma ro_Gd_inv w w' : vagree w w' -> ro_Gd w -> ro_Gd w'.
Proof.
  intros hw [h1 h2]. split; [|exact (satisfies_vagree _ _ _ hw h2)].
  exact (vagree_trans' _ _ _ (vagree_sym _ _ hw) (vagree_trans' _ _ _ h1 (wabs_vagree _ _ _ hw))).
Qed.

(** ** The parameters of the recursive arguments fit *)

Lemma ro_gTok : genv_ok gT.
Proof. exact (gV_ok _ kn mdecl (block_base_ok _ kn _ (genv_of_ok rest)) Tfam Tfam_inv). Qed.

(** What the typing of a recursive argument's conclusion says of its
    arguments and its type of the block, within the universe [n]: the
    parameters fit, read at the block's own instance, and the type's
    universe is included in [𝕍 n]. *)
Definition ro_Fit (n : nat) (v : valuation) (j : nat) (al : list ZFSet) : SProp :=
  pars_fit gT mdecl (wabs mdecl v) al ∧ (interp_sort (wabs mdecl v) (ksort mdecl j) ⊂ 𝕍 n).

Lemma ro_hleaf n Γ ind l T v γ : inductive_mind ind = kn ->
  (Σa, mdecl.(ind_universes)) ;;; Γ |- tInd ind (abstract_ind_instance mdecl) l : T ->
  satisfies v (global_ext_constraints (Σa, mdecl.(ind_universes))) -> sat_ctx gT v γ Γ ->
  (∀ X ∈ interp gT v γ T, X ∈ 𝕍 n) ->
  ro_Fit n v (inductive_ind ind) (map (interp gT v γ) l).
Proof.
  intros hk ht hv hγ hTn.
  destruct (ind_tsat _ gT (fst ro_sndT) (snd ro_sndT) _ _ _ _ _ ht) as [m [idecl [hd [hlen [[hs] [hT]]]]]].
  have hcl := em_closed _ hma _ _ _ hd.
  destruct (declared_minductive_cons_inv univs retro kn _ rest _ _ hfresh (proj1 hd)) as [[_ e]|[hne _]];
    [|contradiction].
  injection e as e. subst m.
  set (av := map (interp gT v γ) l).
  split.
  - destruct (ind_telescope_split gT ro_gTok v _ _ idecl γ av (ic_npars _ _ _ hcl) (hs v γ hv hγ)) as [hp _].
    have hpf := params_fit (Σa, mdecl.(ind_universes)) gT _ _ γ _ (ic_params _ _ _ hcl) hp.
    split; [|exact hpf].
    have hlen' : (arities_decl mdecl).(ind_npars) <= #|av|.
    { unfold av. rw length_map hlen (ic_npars _ _ _ hcl).
      unfold ind_telescope. rw context_assumptions_rev context_assumptions_subst_instance.
      rw context_assumptions_app. lia. }
    cbn in hlen'. destruct (Nat.leb_spec mdecl.(ind_npars) #|av|); [exact ttS|lia].
  - intros X hX. apply hTn. refine (transpS (fun Y => X ∈ Y) (sym (hT v γ hv hγ)) _).
    have hj := proj2 hd. unfold arities_decl in hj. cbn [ind_bodies] in hj. rw nth_error_map in hj.
    unfold ksort in hX. destruct (nth_error (ind_bodies mdecl) (inductive_ind ind)) as [idecl0|]; [|discriminate].
    injection hj as <-. cbn [ind_sort arities_body]. unfold wabs in hX.
    unfold interp_sort in hX |- *. rw subst_instance_sort_val'. exact hX.
Qed.

Lemma ro_ksort_rel j : Sort.is_propositional (ksort mdecl j) = false.
Proof.
  unfold ksort. destruct (nth_error (ind_bodies mdecl) j) eqn:hj; [exact (ro_hrelv _ _ hj)|reflexivity].
Qed.

(** The level of each type of the block. *)
Definition ro_nlv (w : valuation) (j : nat) : nat := lvl w (ksort mdecl j).

(** The typing of the constructors' arguments, in the universe of the
    constructor's type, with the fitting of the parameters of the recursive
    arguments' conclusions and the inclusion of their types' universes. *)
Lemma ro_htallf_body w pv c cdecl : ro_Gd w -> #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gT w (ptel mdecl) junk pv -> kctor mdecl c = Some cdecl ->
  tallD gT w (QTf kn gT w (ro_nlv w (kbd mdecl c)) nb (abstract_ind_instance mdecl) (kFit gT mdecl w (ro_nlv w) c))
    (ctel cdecl) (kE0 mdecl gT w pv).
Proof.
  intros [hw hv] hpv hs hc. unfold kctor in hc.
  destruct (nth_error (ind_bodies mdecl) (c / kbound mdecl)) as [idecl|] eqn:hj; [|discriminate].
  assert (el : ro_nlv w (kbd mdecl c) = lvl w (ind_sort idecl)) by (unfold ro_nlv, ksort, kbd; now rw hj).
  have hq := ro_hq _ idecl _ cdecl w hj hc hv (ro_hrelv _ _ hj).
  destruct (ro_hctor _ idecl _ cdecl hj hc) as [hb [cunivs [hcu oc]]]. cbn in hq.
  rw el.
  apply (sorts_ctx_tallD _ gT (fst ro_sndT) _ _ _ _ (on_cargs oc) w hv); [|exact (ro_psat Tfam w pv hv hs)].
  intros Γ' t s ht hs' E hE.
  have hct := fun hr => canon_typed' _ gT (fst ro_sndT) (snd ro_sndT) kn nb (lvl w (ind_sort idecl))
                          (abstract_ind_instance mdecl) (ro_Fit (lvl w (ind_sort idecl))) ro_hbotT
                          (ro_hleaf (lvl w (ind_sort idecl))) t Γ' (tSort s) hr ht.
  split; [split|].
  - destruct (fst ro_sndT _ _ _ ht) as [_ [hm]]. exact (hq s hs' _ (hm w E hv hE)).
  - intros hr. destruct (hct hr) as [hcn].
    destruct (hcn w E hv hE (fun X hX => hq s hs' X hX)) as [h1 [h2 _]]. split; [exact h1|exact h2].
  - intros hps e he. destruct (hct (pos_shape_rtype _ _ _ _ hps)) as [hcn].
    destruct (sndS (sndS (hcn w E hv hE (fun X hX => hq s hs' X hX))) hps e he) as [hf hl].
    split; [exact (pars_fit_vagree _ _ _ _ _ ro_gTok (vagree_sym _ _ hw) hf)|].
    rw el. intros X hX. apply hl. unfold ro_nlv in hX.
    rw -(interp_sort_relevant' w _ (ro_ksort_rel _)) in hX.
    unfold interp_sort in hX |- *. rw (to_csort_agree _ _ _ hw) in hX. exact hX.
Qed.

(** The values of the block are bounded by a family indexed by the paths
    of reachable parameters, at any parameters that fit, in any universe
    [𝕍 n], for the types of the block in [𝕍 n]. *)
Lemma ro_kbound' w pv0 n : ro_Gd w -> #|pv0| = context_assumptions mdecl.(ind_params) ->
  tsat gT w (ptel mdecl) junk pv0 ->
  exS (nat -> ZFSet -> nat -> ZFSet) (fun Sb => (forall k ρ j, Sb k ρ j ∈ 𝕍 n) ∧
    kclosed' kn mdecl gT w pv0 (ro_nlv w) n Sb).
Proof.
  intros hG hpv0 hfit0.
  exact (kbound_exists' kn mdecl gT w pv0 (ro_nlv w) n ro_hnp ro_hTbot
           (fun c cdecl hc => rec_args_ptypes _ _ _ _ (proj1 (ro_hrel c cdecl hc)))
           (fun pv c cdecl hpv hs hc => ro_htallf_body w pv c cdecl hG hpv hs hc) hpv0 hfit0).
Qed.

(** The fibres of the block's least fixed point are in their universe, where
    the typing of the constructors' arguments is known. *)
Lemma ro_hX u v j idecl args :
  consistent_instance_ext (Σa, mdecl.(ind_universes)) mdecl.(ind_universes) u ->
  satisfies v (global_ext_constraints (Σa, mdecl.(ind_universes))) ->
  nth_error mdecl.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
  pars_fit (gAr rest kn mdecl L) mdecl (subst_instance_valuation u v) args ->
  fib (bbnd mdecl (subst_instance_valuation u v)) (L (subst_instance_valuation u v)) j args ∈
    𝕍 (lvl (subst_instance_valuation u v) idecl.(ind_sort)).
Proof.
  intros hu hv hj _ [hle hp].
  set (w := subst_instance_valuation u v).
  have hG : ro_Gd w.
  { split; [exact (wabs_normal mdecl u v (consistent_instance_length hu))|].
    exact (instance_valuation_satisfies (pst := pst) Σa Σr _ _ u v wfr eq_refl hud hu hv). }
  destruct (Nat.leb_spec mdecl.(ind_npars) #|args|) as [hle'|]; [|destruct hle].
  set (pv := firstn mdecl.(ind_npars) args) in *.
  have hnp := ro_hnp.
  have hpv : #|pv| = context_assumptions mdecl.(ind_params) by (unfold pv; rw length_firstn; lia).
  have hpT := tsat_agree _ _ _ _ _ _ _ _
                (ro_ptel (gAr rest kn mdecl L) gT w (genv_agree_sym _ _ _ (ro_rest_agree L))
                   (genv_agree_sym _ _ _ (ro_rest_agree Tfam))) (fun _ => eqS_refl _) hp.
  set (n := lvl w idecl.(ind_sort)).
  assert (hjn : 𝕍 (ro_nlv w j) ⊂ 𝕍 n) by (unfold ro_nlv, ksort; rw hj; intros X hX; exact hX).
  destruct (ro_kbound' w pv n hG hpv hpT) as [Sb [hSs hScl]].
  assert (hroot : ∅ ∈ kPaths kn mdecl gT w pv (ro_nlv w) n 0) by (cbn; apply inSetSingl; reflexivity).
  assert (hend : kpv kn mdecl gT w pv 0 ∅ ≡ pv) by (unfold kpv; cbn [kend]; rw hnp -hpv; apply dec_enc).
  assert (hsub : fib (bbnd mdecl w) (L w) j args ⊂ Sb 0 ∅ j).
  { intros x hx. apply ZFincomp in hx. destruct hx as [_ hx].
    refine (lfp_in_closed kn mdecl g0 gT ro_nlv (block_base_ok _ kn mdecl (genv_of_ok rest)) ro_hnp
              (fun R R' w => ro_ptel _ _ w (ro_rest_agree' R) (ro_rest_agree' R')) ro_hpos
              (fun c u v => eqS_refl _) ro_hag
              (fun R w => ro_ptel _ _ w (ro_rest_agree' R) (genv_agree_sym _ _ _ (ro_rest_agree Tfam)))
              ro_hrel ro_hrelv ro_Gd ro_Gd_inv (fun w hw => proj1 hw) ro_htallf_body w j args x pv n 0 ∅ Sb
              hG hjn hpv hpT hroot hend hScl hx). }
  exact (sub_in_univ _ _ _ hsub (hSs 0 ∅ j)).
Qed.

Lemma ro_sndL :
  (forall Γ t T, (Σa, mdecl.(ind_universes)) ;;; Γ |- t : T ->
     Pty (Σa, mdecl.(ind_universes)) (gAr rest kn mdecl L) Γ t T) ×
  (forall Γ pb t u A, cumulSpec0 typing (Σa, mdecl.(ind_universes)) Γ pb t u A ->
     Pcm (Σa, mdecl.(ind_universes)) (gAr rest kn mdecl L) Γ pb t u A).
Proof. exact (arities_rec_sound (guard_model := guard_model) univs retro kn mdecl rest _ L wfr hfresh IH hma (block_lfp_inv _ kn mdecl)
  (fix_blocks_of_spec (guard_model := guard_model) (_, _) _) ro_hX). Qed.

Lemma ro_hag' R : genv_agree (fun c => negb (kn == c)) (gV g0 kn mdecl R) (gAr rest kn mdecl R).
Proof.
  have fr : forall c, negb (kn == c) -> (c == kn) = false.
  { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
  split; [|split; [|split]]; cbn; try (intros; reflexivity).
  - intros ind k u w args h. unfold ctor_of, Pure.ctor_of. now rw (fr _ h).
  - intros ind k u w pv cv h. unfold branch_of, Pure.branch_of. now rw (fr _ h).
Qed.

(** The constructors' arguments are in the block's universe, read in the
    block's own interpretation. *)
Lemma rel_small i idecl k cdecl v pv :
  nth_error mdecl.(ind_bodies) i = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat (gV g0 kn mdecl L) v (ptel mdecl) junk pv ->
  tsmall (gV g0 kn mdecl L) v (lvl v idecl.(ind_sort)) (ctel cdecl) (penv (gV g0 kn mdecl L) v mdecl pv).
Proof.
  intros hn hk hv hps hpv hs.
  have hq := ro_hq i idecl k cdecl v hn hk hv hps.
  destruct (ro_hctor i idecl k cdecl hn hk) as [hb [cunivs [hcu oc]]]. cbn in hq.
  have ha := ro_ptel (gV g0 kn mdecl L) (gAr rest kn mdecl L) v (ro_rest_agree' L)
               (genv_agree_sym _ _ _ (ro_rest_agree L)).
  have hsA := tsat_agree _ _ _ _ _ _ _ _ ha (fun _ => eqS_refl _) hs.
  have ht := sorts_ctx_tall _ _ (fst ro_sndL) _ _ _ _ (on_cargs oc) v hv hq _ (ro_psat L v pv hv hsA).
  have hsm := tall_tsmall _ _ _ _ _ ht.
  destruct (rel_block_body _ _ _ _ hrel hn) as [_ hc].
  eapply Forall_forall in hc; [|exact (nth_error_In _ _ hk)]. destruct hc as [hl hok].
  have hok' := rec_args_of_positive _ _ _ _ (ro_hpos _ _ _ _ hn hk) hok (ro_hplain _ _ _ _ hn hk).
  refine (tsmall_agreeA _ _ _ _ _ _ _ _ _ (fun i => sym (penv_agree _ _ _ _ _ _ ha i)) hsm).
  apply (tagreeA_rec kn mdecl _ _ v []).
  - intros c u v'. reflexivity.
  - exact (genv_agree_sym _ _ _ (ro_hag' L)).
  - intros ind u v' args. reflexivity.
  - exact hok'.
  - unfold ctel. now apply Forall_rev.
Qed.

(** The constructors' arguments that are proofs hold the one proof, read in
    the block's own interpretation. *)
Lemma rel_field_prop i idecl k cdecl v pv bs :
  nth_error mdecl.(ind_bodies) i = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat (gV g0 kn mdecl L) v (ptel mdecl) junk pv ->
  #|bs| = context_assumptions cdecl.(cstr_args) ->
  tsat (gV g0 kn mdecl L) v (ctel cdecl) (penv (gV g0 kn mdecl L) v mdecl pv) bs ->
  forall j, j < #|bs| -> Sort.is_propositional (nth j (asorts cdecl.(cstr_args)) Sort.type0) ->
  nth j bs ∅ ≡ ∅.
Proof.
  intros hn hk hv hpv hs hbl hbs j hj hjs.
  destruct (ro_hctor i idecl k cdecl hn hk) as [hb [cunivs [hcu oc]]].
  have ha := ro_ptel (gV g0 kn mdecl L) (gAr rest kn mdecl L) v (ro_rest_agree' L)
               (genv_agree_sym _ _ _ (ro_rest_agree L)).
  have hsA := tsat_agree _ _ _ _ _ _ _ _ ha (fun _ => eqS_refl _) hs.
  destruct (rel_block_body _ _ _ _ hrel hn) as [_ hc].
  eapply Forall_forall in hc; [|exact (nth_error_In _ _ hk)]. destruct hc as [hl hok].
  have hok' := rec_args_of_positive _ _ _ _ (ro_hpos _ _ _ _ hn hk) hok (ro_hplain _ _ _ _ hn hk).
  assert (hag : tagreeA (gV g0 kn mdecl L) v (gAr rest kn mdecl L) v (ctel cdecl)).
  { apply (tagreeA_rec kn mdecl _ _ v []).
    - intros c u v'. reflexivity.
    - exact (ro_hag' L).
    - intros ind u v' args. reflexivity.
    - exact hok'.
    - unfold ctel. now apply Forall_rev. }
  have hbA := tsat_agreeA _ _ _ _ _ _ _ _ hag (fun i => penv_agree _ _ _ _ _ _ ha i) hbs.
  exact (sorts_ctx_props _ _ (fst ro_sndL) _ _ _ (on_cargs oc) v _ bs hv (ro_psat L v pv hv hsA) hbA hbl j hj hjs).
Qed.

End RelOk.

End Conditions.

End ModelRelBlock.

(** * Axioms correctness *)

(** The concrete construction reuses the generic logical-axiom proofs.
    Only its environment certificate and soundness theorem are adapted here. *)
Module ModelAxioms (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelRelBlock Z C.
Module Generic := ModelSemanticAxioms.ModelSemanticAxioms Z C.
Import L.

Definition axiom_ok {cf : checker_flags} := @Generic.axiom_ok current_inductive_operations cf.
Definition em_hyp := Generic.em_hyp.
Definition ac_hyp := Generic.ac_hyp.

(** The axioms of [decls] have types satisfying [P], each read in the
    declarations before it.  A quotient constant is not an axiom: the
    model gives it a value ([ModelSound.quot_val]). *)
Fixpoint axioms_ok (P : global_declarations -> term -> Prop) (decls : global_declarations) : Prop :=
  match decls with
  | [] => True
  | (_, ConstantDecl cb) :: rest =>
    (cb.(cst_body) = None -> cb.(cst_quot) = None -> P rest cb.(cst_type)) /\ axioms_ok P rest
  | (_, InductiveDecl _) :: rest => axioms_ok P rest
  end.

(** Keep each axiom's universe declaration when passing its semantic
    validity to the environment-construction proof. *)
Fixpoint axioms_ok_universes
    (P : global_declarations -> universes_decl -> term -> Prop)
    (decls : global_declarations) : Prop :=
  match decls with
  | [] => True
  | (_, ConstantDecl cb) :: rest =>
    (cb.(cst_body) = None -> cb.(cst_quot) = None ->
      P rest cb.(cst_universes) cb.(cst_type)) /\ axioms_ok_universes P rest
  | (_, InductiveDecl _) :: rest => axioms_ok_universes P rest
  end.

Lemma axioms_ok_universes_tail P kn d rest :
  axioms_ok_universes P ((kn, d) :: rest) -> axioms_ok_universes P rest.
Proof. destruct d; cbn; [intros [_ valid]; exact valid|exact id]. Qed.

Lemma axioms_ok_universes_of_axioms_ok P decls :
  axioms_ok P decls -> axioms_ok_universes (fun rest _ T => P rest T) decls.
Proof.
  induction decls as [|[kn [cb|mib]] rest IH]; cbn; [exact id| |exact IH].
  intros [valid rest_valid]. split; [exact valid|exact (IH rest_valid)].
Qed.

Lemma axioms_ok_tail P kn d rest : axioms_ok P ((kn, d) :: rest) -> axioms_ok P rest.
Proof. destruct d; cbn; [intros [_ h]; exact h|exact id]. Qed.

Lemma safe_axioms_ok em ac decls :
  safe_axioms_decls em ac decls -> axioms_ok (fun rest T => safe_axiom_type em ac rest T) decls.
Proof.
  induction decls as [|[kn [cb|mdecl]] rest IH]; cbn; [easy| |exact IH].
  intros [h1 h2]. exact (conj h1 (IH h2)).
Qed.

Section Model.
Context {cf : checker_flags}.

Definition semantic_environment Σ (modeled : env_model Σ) :
    Generic.Model.env_model current_inductive_operations Σ.
Proof.
  constructor.
  - exact (em_wfm Σ modeled).
  - exact (em_type Σ modeled).
  - exact (em_body Σ modeled).
  - exact (em_quot Σ modeled).
  - exact (em_quot_ty Σ modeled).
  - exact (em_quot_lift Σ modeled).
  - destruct (env_model_inductive_environment Σ modeled current_inductive_operations eq_refl).
    constructor; assumption.
  - exact (em_udecl Σ modeled).
  - exact (em_uniq Σ modeled).
  - exact (em_prim_free Σ modeled).
Defined.

Lemma eq_elim Σ (modeled : env_model Σ) ind u v A x y :
  ind_shaped eq_shape Σ.(declarations) ind ->
  ∅ ∈ (genv_of Σ.(declarations)).(g_ind) ind u v [A; x; y] -> x ≡ y.
Proof.
  exact (@Generic.eq_elim current_inductive_operations cf Σ (semantic_environment Σ modeled)
    ind u v A x y).
Qed.

Context {gc : GuardChecker} {gcc : @GuardCheckerCorrect cf gc}
  {pc : PositivityCriterion} {pst : @PositivityStable pc}.
Context {support : kername -> mutual_inductive_body -> Type}
  {positivity : @SyntacticPositivityCertificates cf gc pc support}
  {guard_model : SyntacticGuardSolutions gc pc}.

Lemma safe_axiom_ok Σ (modeled : env_model Σ) (formed : wf Σ)
    em ac (hem : em = true -> em_hyp) (hac : ac = true -> ac_hyp) φ T s :
  safe_axiom_type em ac Σ.(declarations) T ->
  (Σ, φ) ;;; [] |- T : tSort s -> axiom_ok Σ φ T.
Proof.
  exact (@Generic.safe_axiom_ok current_inductive_operations cf gc Σ
    (semantic_environment Σ modeled)
    (fun φ Γ t T typed => fst (sound_in
      (guard_model := guard_model) Σ φ Σ modeled formed eq_refl) Γ t T typed)
    em ac hem hac φ T s).
Qed.
End Model.

Lemma quot_eq_shaped {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    Σ (formed : wf Σ) e :
  quot_eq_shape Σ (Some e) -> ind_shaped eq_shape Σ.(declarations) (mkInd e 0).
Proof. exact (@Generic.quot_eq_shaped cf gc pc Σ formed e). Qed.

End ModelAxioms.

(** * Blocks correctness *)

(** * The interpretation of a well-formed environment is a model

    Each supported block, checked against its arities, provides what
    [env_model_cons] asks of it, so by induction on a well-formed
    environment with supported blocks whose axioms are true propositions,
    its interpretation is a model. *)

Module ModelBlocks (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelAxioms Z C.
Import L.

Set Default Goal Selector "!".

Section Conditions.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : @GuardCheckerCorrect cf gc}.
Context {pc : PositivityCriterion} {pst : @PositivityStable pc}.
Context {support : kername -> mutual_inductive_body -> Type}.
Context {positivity : @SyntacticPositivityCertificates cf gc pc support}.
Context {guard_model : SyntacticGuardSolutions gc pc}.

Lemma all_in_nth_empty (l : list ZFSet) j : all_in (fun x => x ≡ ∅) l -> nth j l ∅ ≡ ∅.
Proof.
  induction l as [|a l IH] in j |- *; destruct j as [|j]; cbn; try (intros; reflexivity).
  - intros [h _]. exact h.
  - intros [_ h]. exact (IH j h).
Qed.

(** ** The recursive arguments' types, taken apart

    Positivity says that the domains and the indices of a recursive
    argument's type do not mention the block, and that its conclusion is
    one of the block's types at the block's own instance. *)

Lemma pos_shape_dom kn nb u0 t : pos_shape kn nb u0 t -> dom_noocc kn t.
Proof.
  induction t; cbn; try (intros; reflexivity).
  - intros h. apply andb_prop in h as [h1 h2]. now rw h1 (IHt2 h2).
  - intros h. apply andb_prop in h as [prefix body]. now rw prefix (IHt3 body).
Qed.

Lemma pos_shape_concl kn nb u0 t ind u args :
  pos_shape kn nb u0 t -> dconcl t = tInd ind u args ->
  u = u0 /\ forallb (no_ind_occ kn) args.
Proof.
  induction t; cbn [pos_shape dconcl]; try discriminate.
  - intros shape head. apply andb_prop in shape as [_ body]. exact (IHt2 body head).
  - intros shape head. apply andb_prop in shape as [_ body]. exact (IHt3 body head).
  - intros shape [= <- <- <-].
    apply andb_prop in shape as [shape args_free].
    apply andb_prop in shape as [_ instance].
    split; [exact (eqb_eq _ _ instance)|exact args_free].
Qed.

Lemma recarg_pos_shape kn mdecl i cdecl q dd ind' u' args' :
  constructor_telescope_certificate kn mdecl i (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl i cdecl) ->
  constructor_field_shapes kn cdecl.(cstr_args) ->
  nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
  dconcl dd.(decl_type) = tInd ind' u' args' ->
  ind'.(inductive_mind) = kn ->
  pos_shape kn #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) dd.(decl_type).
Proof.
  intros hpos field_shapes hq hb hd hm.
  have hql := nth_error_Some_length hq.
  assert (hq' : nth_error (ptel mdecl ++ ctel cdecl) (#|ptel mdecl| + (#|cstr_args cdecl| - S q)) = Some dd).
  { rw nth_error_app2; [lia|].
    replace (#|ptel mdecl| + (#|cstr_args cdecl| - S q) - #|ptel mdecl|) with (#|cstr_args cdecl| - S q)
      by lia.
    unfold ctel. rw -nth_error_rev; [exact hql|exact hq]. }
  have hno : no_ind_occ kn dd.(decl_type) = false.
  { destruct (no_ind_occ kn (decl_type dd)) eqn:e; [|reflexivity].
    have hc := dconcl_noocc _ _ e. rw hd in hc. cbn in hc. rw hm eqb_refl in hc. discriminate. }
  destruct (constructor_telescope_certificate_args _ _ _ _ _ hpos _ _ hq' hb) as [Γ [ty' [hs hp]]].
  have raw_shape := rec_args_prod_shape _ _ _ _ field_shapes hq hb hno.
  apply (pos_shape_substs _ _ _ _ _ hs (prod_ind_pshape _ _ raw_shape)).
  apply (pos_shape_of_positive _ _ _ _ hp); [|exact (prod_shape_substs _ _ _ hs raw_shape)].
  destruct (no_ind_occ kn ty') eqn:e; [|reflexivity].
  now rw (noocc_substs _ _ _ hs e) in hno.
Qed.

(** A block whose constructors are checked against its arities. *)
Lemma block_ok_of univs retro kn mdecl rest :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  env_model (mk_global_env univs rest retro) ->
  on_udecl univs mdecl.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl ->
  support kn mdecl -> supported_decl kn mdecl -> sprop_elim_proofs mdecl ->
  block_ok (mk_global_env univs rest retro) kn mdecl.
Proof.
  intros wfr hfresh IH hud hoi hsupport hsup hspe.
  destruct (sound_in (guard_model := guard_model) _ (ind_universes mdecl) _ IH wfr eq_refl) as [sndr _].
  have hp := wfl_tclosed _ _ sndr _ (onParams hoi).
  have hma := env_model_cons (pst := pst) univs retro kn (InductiveDecl (arities_decl mdecl)) rest
                (mk_global_env univs rest retro) wfr eq_refl hfresh IH
                (or_introl (variant_arities kn mdecl),
                 block_ok_arities (pst := pst) (guard_model := guard_model) univs retro kn mdecl rest wfr IH hud hoi).
  destruct (sound_in (guard_model := guard_model) _ (ind_universes mdecl) _ hma wfr eq_refl) as [snda _].
  pose proof (genv_agree_sym _ _ _ (Environment.genv_agree_fresh current_inductive_operations univs retro kn
                (InductiveDecl (arities_decl mdecl)) rest hfresh)) as hra.
  pose proof (genv_agree_other kn (InductiveDecl (arities_decl mdecl)) rest) as har.
  assert (hctor : forall i idecl k cdecl, nth_error (ind_bodies mdecl) i = Some idecl ->
    nth_error (ind_ctors idecl) k = Some cdecl ->
    ∑ (hb : on_ind_body (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes))
                kn mdecl i idecl) cunivs,
      (nth_error (ind_cunivs hb) k = Some cunivs) ×
      on_constructor (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes))
        kn mdecl i idecl (ind_indices idecl) cdecl cunivs).
  { intros i idecl k cdecl hn hk.
    have hb := Alli_nth_error _ _ _ _ _ _ (onInductives hoi) hn.
    destruct (All2_nth_error_Some _ _ (onConstructors hb) hk) as [cunivs [hc oc]].
    exact (hb; (cunivs; (hc, oc))). }
  assert (hpos : forall i idecl k cdecl, nth_error (ind_bodies mdecl) i = Some idecl ->
    nth_error (ind_ctors idecl) k = Some cdecl ->
    constructor_telescope_certificate kn mdecl i (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl i cdecl)).
  { intros i idecl k cdecl hn hk. destruct (hctor i idecl k cdecl hn hk) as [hb [cunivs [_ oc]]].
    exact (@positivity_model_constructor cf gc pc support positivity _ kn mdecl i idecl k cdecl cunivs hsupport hoi hn hk oc). }
  assert (hpsat : forall v pv,
    satisfies v (global_ext_constraints (mk_global_env univs rest retro, mdecl.(ind_universes))) ->
    tsat (genv_of rest) v (ptel mdecl) junk pv ->
    sat_ctx (genv_of ((kn, InductiveDecl (arities_decl mdecl)) :: rest)) v
      (penv (genv_of rest) v mdecl pv) (ind_params mdecl)).
  { intros v pv hv hf. apply (sat_ctx_genv _ _ _ _ _ _ hra hp).
    exact (params_sat _ _ sndr _ v pv (onParams hoi) hv hf). }
  assert (hvc : forall i idecl k cdecl, block_noocc kn mdecl = true ->
    nth_error (ind_bodies mdecl) i = Some idecl -> nth_error (ind_ctors idecl) k = Some cdecl ->
    Forall (fun d => no_ind_occ kn d.(decl_type) /\ option_default (no_ind_occ kn) d.(decl_body) true)
      (ctel cdecl)).
  { intros i idecl k cdecl hno hn hk. have hv := block_noocc_ctors _ _ _ _ hno hn.
    eapply Forall_forall in hv; [|exact (nth_error_In _ _ hk)].
    unfold ctel. apply Forall_rev. exact (proj1 hv). }
  assert (hctel : forall i idecl k cdecl v, block_noocc kn mdecl = true ->
    nth_error (ind_bodies mdecl) i = Some idecl -> nth_error (ind_ctors idecl) k = Some cdecl ->
    tagree (genv_of ((kn, InductiveDecl (arities_decl mdecl)) :: rest)) v (genv_of rest) v (ctel cdecl)).
  { intros i idecl k cdecl v hno hn hk.
    exact (tagree_noocc (genv_of ((kn, InductiveDecl (arities_decl mdecl)) :: rest)) (genv_of rest) _ kn _
             (fun c u v => eqS_refl _) har (hvc i idecl k cdecl hno hn hk)). }
  assert (hpg : forall v, tagree (genv_of rest) v (gself (mk_global_env univs rest retro) kn mdecl) v
                            (ptel mdecl)).
  { intros v. exact (tagree_tclosed _ _ _ v 0 _
      (genv_agree_sym _ _ _ (Environment.genv_agree_fresh current_inductive_operations univs retro kn (InductiveDecl mdecl) rest hfresh)) hp). }
  assert (hcself : forall i idecl k cdecl v, block_noocc kn mdecl = true ->
    nth_error (ind_bodies mdecl) i = Some idecl -> nth_error (ind_ctors idecl) k = Some cdecl ->
    tagree (genv_of rest) v (gself (mk_global_env univs rest retro) kn mdecl) v (ctel cdecl)).
  { intros i idecl k cdecl v hno hn hk.
    exact (tagree_noocc (genv_of rest) (genv_of ((kn, InductiveDecl mdecl) :: rest)) _ kn _
             (fun c u v => eqS_refl _)
             (genv_agree_sym _ _ _ (genv_agree_other kn (InductiveDecl mdecl) rest))
             (hvc i idecl k cdecl hno hn hk)). }
  (** The arguments of a constructor of a proposition with singleton
      elimination are the one proof. *)
  assert (hsingle : forall i idecl (s : sort) cdecl v pv bs,
    nth_error mdecl.(ind_bodies) i = Some idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (mk_global_env univs rest retro, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (gself (mk_global_env univs rest retro) kn mdecl) v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat (gself (mk_global_env univs rest retro) kn mdecl) v (ctel cdecl)
      (penv (gself (mk_global_env univs rest retro) kn mdecl) v mdecl pv) bs ->
    Box (all_in (fun x => x ≡ ∅) bs)).
  { intros i idecl s cdecl v pv bs hn hip hs hel hk hv hpv hf hbl hbs. constructor.
  destruct (hctor i idecl 0 cdecl hn hk) as [hb [cunivs [hcu oc]]].
  destruct (singleton_elim_body _ _ _ _ _ _ hb hspe hn hip hs hel) as [e|[ss [e hss]]];
    rw e in hcu; cbn in hcu; [discriminate|]. injection hcu as ->.
  assert (hq : forall s, In s cunivs -> forall X, X ∈ interp_sort v s -> X ∈ 𝒫 oneS).
  { intros s' hs' X hX. rw interp_sort_prop in hX; [|exact hX].
    exact (proj1 (forallb_forall _ _) hss s' hs'). }
  have hfr := tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hpg v)) (fun _ => eqS_refl _) hf.
  have hbl' : #|bs| = context_assumptions (ctel cdecl) by (unfold ctel; now rw context_assumptions_rev).
  destruct (block_noocc kn mdecl) eqn:hno.
  + pose proof (sorts_ctx_tall _ _ snda _ _ _ _ (on_cargs oc) v hv hq _ (hpsat v pv hv hfr)) as ht.
    pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hcself i idecl 0 cdecl v eq_refl hn hk))
                  (fun i => sym (penv_agree _ _ _ _ _ _ (hpg v) i)) hbs) as hbr.
    pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hctel i idecl 0 cdecl v eq_refl hn hk))
                  (fun i => eqS_refl _) hbr) as hba.
    exact (tall_empty _ _ _ _ _ ht hba hbl').
  + destruct (supported_rec _ _ hsup hno) as [hpb|hrb];
      [|exfalso; now rw (rel_block_relevant _ _ _ _ hrb hn) in hip].
    have hall : forall j id, nth_error (ind_bodies mdecl) j = Some id -> Sort.is_propositional id.(ind_sort)
      by (intros j id hj; exact (proj1 (prop_block_body _ _ _ _ hpb hj))).
    set (gA := gV (block_base (genv_of rest) kn (arities_decl mdecl)) kn mdecl
                 (block_lfp (block_base (genv_of rest) kn mdecl) kn mdecl)).
    have snd' := fst (arities_rec_sound (pst := pst) (guard_model := guard_model) univs retro kn mdecl rest (ind_universes mdecl)
                        (block_lfp (block_base (genv_of rest) kn mdecl) kn mdecl) wfr hfresh IH hma
                        (block_lfp_inv _ kn mdecl)
                        (fix_blocks_of_spec (pst := pst) (guard_model := guard_model) (_, _) _)
                        (fun u v j idecl args _ _ hj hp _ => match eq_true_false_abs _ (hall j idecl hj) hp with end)).
    assert (hgA : genv_agree (declared_name (mk_global_env univs rest retro)) (genv_of rest) gA)
      by exact (gV_agree_rest' univs retro kn mdecl (arities_decl mdecl) rest _ hfresh).
    have hpsatA := sat_ctx_genv _ _ _ _ _ _ hgA hp (params_sat _ _ sndr _ v pv (onParams hoi) hv hfr).
    pose proof (sorts_ctx_tall _ _ snd' _ _ _ _ (on_cargs oc) v hv hq _ hpsatA) as ht.
    (* the constructor's arguments, read in the arities at the fixed point *)
    have hca : context_assumptions (ptel mdecl) = #|pv| by (unfold ptel; rw context_assumptions_rev; lia).
    have hskip : skipn (context_assumptions (ptel mdecl)) (pv ++ bs) = bs
      by (rw hca; apply skipn_all_app).
    unfold gself in hf, hbs. cbn [declarations] in hf, hbs.
    rw (genv_of_rec kn mdecl rest hno) in hf hbs.
    set (gS := gV (block_base (genv_of rest) kn mdecl) kn mdecl
                 (block_lfp (block_base (genv_of rest) kn mdecl) kn mdecl)) in hf, hbs.
    assert (htot : tsat gS v (ptel mdecl ++ ctel cdecl) junk (pv ++ bs)).
    { apply tsat_app. split.
      - exact (sndS (tsat_args_app_iff _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca)) hf).
      - rw hskip. refine (tsat_ext _ _ _ _ _ _ _ hbs). intros n.
        unfold penv. apply sym. exact (tenv_args_app _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca) n). }
    assert (hagS : genv_agree (fun c => negb (kn == c)) gS gA).
    { have fr : forall c, negb (kn == c) -> (c == kn) = false.
      { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
      split; [|split; [|split]]; cbn; try (intros; reflexivity).
      - intros ind k u w args h. unfold ctor_of, Pure.ctor_of. now rw (fr _ h).
      - intros ind k u w pv' cv h. unfold branch_of, Pure.branch_of. now rw (fr _ h). }
    destruct (constructor_telescope_certificate_sub2 kn mdecl gS gA v (fun _ _ _ => eqS_refl _) hagS
                (fun ind args hk' x hx => hx) i _ _ (hpos i idecl 0 cdecl hn hk) _ _ _ eq_refl junk (pv ++ bs))
      as [hm _].
    pose proof (hm htot) as htotA. apply tsat_app in htotA. destruct htotA as [_ hsA].
    rw hskip in hsA.
    assert (hpA : tagree gA v (genv_of rest) v (ptel mdecl))
      by exact (tagree_tclosed _ _ _ v 0 _ (genv_agree_sym _ _ _ hgA) hp).
    assert (henv : forall n, tenv gA v (ptel mdecl) junk (pv ++ bs) n ≡ penv (genv_of rest) v mdecl pv n).
    { intros n. refine (trans (tenv_args_app _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca) n) _).
      exact (penv_agree _ _ _ _ _ _ hpA n). }
    exact (tall_empty _ _ _ _ _ ht (tsat_ext _ _ _ _ _ _ henv hsA) hbl').
  }
  split.
  - exact hud.
  - exact hp.
  - intros i idecl hn.
    split; [exact (eq_sym (onNpars hoi))|exact (tclosed_impl _ _ _ _ (fun c h => or_right kn c _ h) hp)|].
    apply Forall_forall. intros cdecl hin. destruct (In_nth_error _ _ hin) as [k hk].
    destruct (hctor i idecl k cdecl hn hk) as [hb [cunivs [_ oc]]].
    split; [|split].
    + exact (tclosed_impl _ _ _ _ (fun c h => h) (sorts_tclosed _ _ snda _ _ _ (on_cargs oc))).
    + eapply (ctx_inst_forallb _ _ _ _ (on_cindices oc)). intros t U hj.
      destruct (snda _ _ _ hj.1) as [hw _]. rw app_context_length in hw.
      exact (wfm_impl _ _ _ _ (fun c h => h) hw).
    + have hl := ctx_inst_length (on_cindices oc).
      rw context_assumptions_rev context_assumptions_lift_context in hl. exact hl.
  - intros i idecl k cdecl v pv hn hk hv hps hpv hf. constructor.
    destruct (block_noocc kn mdecl) eqn:hno.
    2:{ destruct (supported_rec _ _ hsup hno) as [hpb|hrb].
        - exfalso. destruct (prop_block_body _ _ _ _ hpb hn) as [hpr _]. now rw hpr in hps.
        - unfold gself in hf |- *. cbn [declarations] in hf |- *.
          rw (genv_of_rec kn mdecl rest hno) in hf |- *.
          exact (rel_small (positivity := positivity) (guard_model := guard_model) univs retro kn mdecl rest wfr hfresh IH hud hoi hrb hma hsupport i idecl k cdecl v pv
                   hn hk hv hps hpv hf). }
    have hfr := tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hpg v)) (fun _ => eqS_refl _) hf.
    destruct (hctor i idecl k cdecl hn hk) as [hb [cunivs [hcu oc]]].
    assert (hq : forall s, In s cunivs -> forall X, X ∈ interp_sort v s ->
                 X ∈ 𝕍 (lvl v (ind_sort idecl))).
    { pose proof (ind_sorts hb) as [_ [hsm]]. revert hsm hps.
      destruct (ind_sort idecl) as [| |u']; cbn; [discriminate|discriminate|].
      intros hsm _ s hs X hX.
      have hall := proj1 (Forall_forall _ _) hsm cunivs (nth_error_In _ _ hcu).
      have hle := proj1 (Forall_forall _ _) hall s hs.
      destruct hle as [hprop|hle].
      { rw (interp_sort_prop v s hprop) in hX. apply sub_oneS_in_univ. now apply ZFinpower. }
      destruct s as [| |u]; cbn in hle; try contradiction. cbn in hX |- *.
      exact (univ_le_incl (hle v hv) X hX). }
    pose proof (sorts_ctx_tall _ _ snda _ _ _ _ (on_cargs oc) v hv hq _ (hpsat v pv hv hfr)) as ht.
    have hr0 := tsmall_agree _ _ _ _ _ _ _ _ (hctel i idecl k cdecl v eq_refl hn hk) (fun i => eqS_refl _)
                  (tall_tsmall _ _ _ _ _ ht).
    exact (tsmall_agree _ _ _ _ _ _ _ _ (hcself i idecl k cdecl v eq_refl hn hk)
             (penv_agree _ _ _ _ _ _ (hpg v)) hr0).
  - intros i idecl s k cdecl hn hip hs hel hk.
    destruct (hctor i idecl k cdecl hn hk) as [hb [cunivs [hcu oc]]].
    have hl := All2_length (onConstructors hb). apply nth_error_Some_length in hk.
    destruct (singleton_elim_body _ _ _ _ _ _ hb hspe hn hip hs hel) as [e|[ss [e _]]];
      rw e in hl; cbn in hl; lia.
  - exact hsingle.
  - intros i idecl hn hirr.
    have hb := Alli_nth_error _ _ _ _ _ _ (onInductives hoi) hn.
    pose proof (ind_relevance_compat hb) as h. rw hirr in h.
    exact (irrelevant_propositional _ h).
  - exact hpos.
  - intros i idecl hn hne.
    have hb := Alli_nth_error _ _ _ _ _ _ (onInductives hoi) hn.
    have hop := onProjections hb. cbn in hop.
    have hcs := onConstructors hb.
    destruct (ind_projs idecl) as [|p0 ps] eqn:hps; [now exfalso|].
    destruct (ind_ctors idecl) as [|o [|o' os]] eqn:hcs'; [destruct hop| |destruct hop].
    exists o. split; [reflexivity|]. split; [exact hop|].
    intros hip.
    destruct (singleton_elim_body _ _ _ _ _ Sort.type0 hb hspe hn hip eq_refl
                ltac:(rw (on_projs_elim _ _ _ _ _ _ hop); reflexivity)) as [e|[ss [e hss]]].
    + exfalso. have hl := All2_length hcs. rw e in hl. cbn in hl. discriminate.
    + revert hcs. rw e. intros hcs. inversion hcs as [|? ? ? ? oc _]; subst.
      rw /asorts (sorts_ctx_sorts _ _ _ _ (on_cargs oc)) forallb_rev. exact hss.
  - intros i idecl cdecl v pv bs hn hne hk hv hpv hf hbl hbs j hj hjs. constructor.
    destruct (block_noocc kn mdecl) eqn:hno.
    2:{ destruct (supported_rec _ _ hsup hno) as [hpb|hrb].
        - assert (hel : ind_kelim idecl = Some IntoAny).
          { have hb := Alli_nth_error _ _ _ _ _ _ (onInductives hoi) hn.
            have hop := onProjections hb. cbn in hop.
            destruct (ind_projs idecl); [now exfalso|].
            destruct (ind_ctors idecl) as [|o [|o' os]]; [destruct hop|exact (on_projs_elim _ _ _ _ _ _ hop)|destruct hop]. }
          destruct (hsingle i idecl Sort.type0 cdecl v pv bs hn (proj1 (prop_block_body _ _ _ _ hpb hn)) eq_refl
                      ltac:(rw hel; reflexivity) hk hv hpv hf hbl hbs) as [h].
          exact (all_in_nth_empty _ _ h).
        - unfold gself in hf, hbs. cbn [declarations] in hf, hbs.
          rw (genv_of_rec kn mdecl rest hno) in hf hbs.
          exact (rel_field_prop (positivity := positivity) (guard_model := guard_model) univs retro kn mdecl rest wfr hfresh IH hud hoi hrb hma hsupport i idecl 0 cdecl v pv bs
                   hn hk hv hpv hf hbl hbs j hj hjs). }
    destruct (hctor i idecl 0 cdecl hn hk) as [hb [cunivs [hcu oc]]].
    have hfr := tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hpg v)) (fun _ => eqS_refl _) hf.
    pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hcself i idecl 0 cdecl v eq_refl hn hk))
                  (fun i => sym (penv_agree _ _ _ _ _ _ (hpg v) i)) hbs) as hbr.
    pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hctel i idecl 0 cdecl v eq_refl hn hk))
                  (fun i => eqS_refl _) hbr) as hba.
    exact (sorts_ctx_props _ _ snda _ _ _ (on_cargs oc) v _ bs hv (hpsat v pv hv hfr) hba hbl j hj hjs).
  - intros i idecl k cdecl q dd ind' u' args' hn hk hq hb hd hm.
    destruct (@positivity_model_shapes cf gc pc support positivity kn mdecl hsupport) as [_ fields].
    have constructor_fields := nth_error_forall hk (nth_error_forall hn fields).
    have hps := recarg_pos_shape _ _ _ _ _ _ _ _ _ (hpos i idecl k cdecl hn hk)
      constructor_fields hq hb hd hm.
    destruct (pos_shape_concl _ _ _ _ _ _ _ hps hd) as [hu ha].
    split; [exact (pos_shape_dom _ _ _ _ hps)|split; [exact hu|exact ha]].
  - intros i idecl hn.
    exact (ind_indices_closed _ _ sndr _ _ _ _ (Alli_nth_error _ _ _ _ _ _ (onInductives hoi) hn)).
  - intros i idecl k cdecl v pv bs hn hk hv hpv hf hbs. constructor.
    destruct (hctor i idecl k cdecl hn hk) as [hb [cunivs [_ oc]]].
    have hic := ind_indices_closed _ _ sndr _ _ _ _ hb.
    have hfr := tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hpg v)) (fun _ => eqS_refl _) hf.
    have hself : genv_agree (declared_name (mk_global_env univs rest retro)) (genv_of rest)
                   (gself (mk_global_env univs rest retro) kn mdecl)
      := genv_agree_sym _ _ _ (Environment.genv_agree_fresh current_inductive_operations univs retro kn (InductiveDecl mdecl) rest hfresh).
    destruct (block_noocc kn mdecl) eqn:hno.
    + (* a variant: its constructors' indices are typed in the arities, which agree with it *)
      set (gA := genv_of ((kn, InductiveDecl (arities_decl mdecl)) :: rest)).
      have hpRA : forall i, penv (genv_of rest) v mdecl pv i ≡ penv gA v mdecl pv i
        := penv_agree _ _ _ _ _ _ (tagree_tclosed _ _ _ v 0 _ hra hp).
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hcself i idecl k cdecl v eq_refl hn hk))
                    (fun i => sym (penv_agree _ _ _ _ _ _ (hpg v) i)) hbs) as hbr.
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hctel i idecl k cdecl v eq_refl hn hk))
                    hpRA hbr) as hba.
      have hpsA := sat_ctx_ext _ _ _ _ _ hpRA (hpsat v pv hv hfr).
      have hres := cindices_tsat _ gA snda mdecl _ cdecl cunivs (on_cargs oc) (on_cindices oc) v pv bs hv hpsA hba.
      have h1 := tsat_agree _ _ _ _ _ _ _ _ (tagree_tclosed _ _ _ v _ _ (genv_agree_sym _ _ _ hra) hic)
                   (fun i => sym (hpRA i)) hres.
      have h2 := tsat_agree _ _ _ _ _ _ _ _ (tagree_tclosed _ _ _ v _ _ hself hic) (penv_agree _ _ _ _ _ _ (hpg v)) h1.
      refine (transpS (fun l => tsat _ v _ _ l) _ h2).
      have hnoi : forallb (no_ind_occ kn) cdecl.(cstr_indices).
      { have hv' := block_noocc_ctors _ _ _ _ hno hn. eapply Forall_forall in hv'; [|exact (nth_error_In _ _ hk)].
        exact (proj2 hv'). }
      unfold cindices.
      refine (trans (map_interp_noocc gA (genv_of rest) _ kn _ _ (fun c u v => eqS_refl _) har hnoi) _).
      refine (trans (map_interp_env _ _ _ _ _ (tenv_agree _ _ _ _ _ _ _ _ (hctel i idecl k cdecl v eq_refl hn hk)
                                                 (fun i => sym (hpRA i)))) _).
      refine (trans (map_interp_noocc (genv_of rest) (genv_of ((kn, InductiveDecl mdecl) :: rest)) _ kn _ _
                       (fun c u v => eqS_refl _)
                       (genv_agree_sym _ _ _ (genv_agree_other kn (InductiveDecl mdecl) rest)) hnoi) _).
      exact (map_interp_env _ _ _ _ _ (tenv_agree _ _ _ _ _ _ _ _ (hcself i idecl k cdecl v eq_refl hn hk)
                                         (penv_agree _ _ _ _ _ _ (hpg v)))).
    + (* a recursive block: they are typed in the arities at the block's fixed point *)
      set (L := block_lfp (block_base (genv_of rest) kn mdecl) kn mdecl).
      set (gA := gAr rest kn mdecl L).
      assert (hsndA : forall Γ t T,
        (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, mdecl.(ind_universes)) ;;; Γ |- t : T ->
        Pty (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, mdecl.(ind_universes)) gA Γ t T).
      { destruct (Sort.is_propositional (ind_sort idecl)) eqn:hip.
        - assert (hall : forall j id, nth_error (ind_bodies mdecl) j = Some id -> Sort.is_propositional id.(ind_sort)).
          { destruct (supported_rec _ _ hsup hno) as [hpb|hrb].
            - intros j id hj. exact (proj1 (prop_block_body _ _ _ _ hpb hj)).
            - exfalso. now rw (rel_block_relevant _ _ _ _ hrb hn) in hip. }
          exact (fst (arities_rec_sound (pst := pst) (guard_model := guard_model) univs retro kn mdecl rest (ind_universes mdecl) L wfr hfresh IH hma
                        (block_lfp_inv _ kn mdecl)
                        (fix_blocks_of_spec (pst := pst) (guard_model := guard_model) (_, _) _)
                        (fun u v j idecl args _ _ hj hp _ => match eq_true_false_abs _ (hall j idecl hj) hp with end))).
        - assert (hrb : rel_block kn mdecl).
          { destruct (supported_rec _ _ hsup hno) as [hpb|hrb]; [|exact hrb].
            exfalso. rw (proj1 (prop_block_body _ _ _ _ hpb hn)) in hip. discriminate. }
          exact (fst (ro_sndL (positivity := positivity) (guard_model := guard_model) univs retro kn mdecl rest wfr hfresh IH hud hoi hrb hma hsupport)). }
      assert (hgA : genv_agree (declared_name (mk_global_env univs rest retro)) (genv_of rest) gA)
        by exact (gV_agree_rest' univs retro kn mdecl (arities_decl mdecl) rest _ hfresh).
      have hca : context_assumptions (ptel mdecl) = #|pv| by (unfold ptel; rw context_assumptions_rev; lia).
      have hskip : skipn (context_assumptions (ptel mdecl)) (pv ++ bs) = bs
        by (rw hca; apply skipn_all_app).
      unfold gself in hf, hbs, hself |- *. cbn [declarations] in hf, hbs, hself |- *.
      rw (genv_of_rec kn mdecl rest hno) in hf hbs hself |- *.
      set (gS := gV (block_base (genv_of rest) kn mdecl) kn mdecl L) in *.
      assert (htot : tsat gS v (ptel mdecl ++ ctel cdecl) junk (pv ++ bs)).
      { apply tsat_app. split.
        - exact (sndS (tsat_args_app_iff _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca)) hf).
        - rw hskip. refine (tsat_ext _ _ _ _ _ _ _ hbs). intros n.
          unfold penv. apply sym. exact (tenv_args_app _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca) n). }
      assert (hagS : genv_agree (fun c => negb (kn == c)) gS gA).
      { have fr : forall c, negb (kn == c) -> (c == kn) = false.
        { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
        split; [|split; [|split]]; cbn; try (intros; reflexivity).
        - intros ind k' u w args h. unfold ctor_of, Pure.ctor_of. now rw (fr _ h).
        - intros ind k' u w pv' cv h. unfold branch_of, Pure.branch_of. now rw (fr _ h). }
      destruct (constructor_telescope_certificate_sub2 kn mdecl gS gA v (fun _ _ _ => eqS_refl _) hagS
                  (fun ind args hk' x hx => hx) i _ _ (hpos i idecl k cdecl hn hk) _ _ _ eq_refl junk (pv ++ bs))
        as [hm hl].
      pose proof (hm htot) as htotA. apply tsat_app in htotA. destruct htotA as [_ hsA].
      rw hskip in hsA.
      assert (hpA : tagree gA v (genv_of rest) v (ptel mdecl))
        by exact (tagree_tclosed _ _ _ v 0 _ (genv_agree_sym _ _ _ hgA) hp).
      assert (henv : forall g n, tenv g v (ptel mdecl) junk (pv ++ bs) n ≡ penv g v mdecl pv n).
      { intros g n. exact (tenv_args_app _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca) n). }
      have hpsA := sat_ctx_genv _ _ _ _ _ _ hgA hp (params_sat _ _ sndr _ v pv (onParams hoi) hv hfr).
      have hpsA' := sat_ctx_ext _ _ _ _ _ (fun i => sym (penv_agree _ _ _ _ _ _ hpA i)) hpsA.
      have hres := cindices_tsat _ gA hsndA mdecl _ cdecl cunivs (on_cargs oc) (on_cindices oc) v pv bs hv hpsA'
                     (tsat_ext _ _ _ _ _ _ (henv gA) hsA).
      have hSr := gV_agree_rest univs retro kn mdecl rest L hfresh.
      have h1 := tsat_agree _ _ _ _ _ _ _ _ (tagree_tclosed _ _ _ v _ _ (genv_agree_sym _ _ _ hgA) hic)
                   (penv_agree _ _ _ _ _ _ hpA) hres.
      have h2 := tsat_agree _ _ _ _ _ _ _ _ (tagree_tclosed _ _ _ v _ _ (genv_agree_sym _ _ _ hSr) hic)
                   (penv_agree _ _ _ _ _ _ (tagree_tclosed _ _ _ v 0 _ (genv_agree_sym _ _ _ hSr) hp)) h1.
      refine (transpS (fun l => tsat _ v _ _ l) _ h2).
      have hl' := fequal (skipn #|to_extended_list_k mdecl.(ind_params) #|cdecl.(cstr_args)| |) hl.
      rw !map_app !skipn_all_app_eq in hl'; [now rw length_map|now rw length_map|].
      unfold cindices.
      assert (hE : forall g, map (interp g v (tenv g v (ptel mdecl ++ ctel cdecl) junk (pv ++ bs))) cdecl.(cstr_indices) ≡
                             map (interp g v (tenv g v (ctel cdecl) (penv g v mdecl pv) bs)) cdecl.(cstr_indices)).
      { intros g. apply map_interp_env. intros n. refine (trans (tenv_app _ _ _ _ _ _ n) _).
        rw hskip. apply tenv_ext. exact (henv g). }
      exact (trans (sym (hE gA)) (trans (sym hl') (hE gS))).
Qed.

Lemma model_supported_tail univs retro kn d rest :
  model_supported support (mk_global_env univs ((kn, d) :: rest) retro) ->
  model_supported support (mk_global_env univs rest retro).
Proof. intros h. now inversion h. Qed.

(** ** The interpretation of quotients

    The value of a quotient constant ([ModelSound.quot_val]), the
    abstraction over the binders of its schema around [quot_sem], inhabits
    the schema: [Quot α r] denotes the set of the classes of [α] for the
    equivalence [r] generates, [Quot.mk α r a] the class of [a],
    [Quot.lift α r β f h q] the union of the image of [q] under [f], which
    is [f a] for [q] the class of [a] since [h] makes [f] constant on the
    classes, and [Quot.ind] a proof. *)

(** The abstractions over the first [n] products of [T] are in [T]. *)
Fixpoint pi_ok g v (n : nat) (body : (nat -> ZFSet) -> ZFSet) (T : term) (γ : nat -> ZFSet) : SProp :=
  match n, T with
  | 0, _ => body γ ∈ interp g v γ T
  | S n, tProd _ _ s2 A B =>
    if Sort.is_propositional s2 then FalseS
    else ∀ a ∈ interp g v γ A, pi_ok g v n body B (scons a γ)
  | S _, _ => FalseS
  end.

Lemma pi_lam_mem g v n : forall body T γ, headok g v γ T -> pi_ok g v n body T γ ->
  pi_lam_sem g v n body T γ ∈ interp g v γ T.
Proof.
  induction n as [|n IH]; intros body T γ hT h; [exact h|].
  destruct T; try (cbn [pi_ok] in h; destruct h; fail).
  cbn [pi_ok] in h. cbn [headok] in hT.
  match goal with h : context [Sort.is_propositional ?s] |- _ => destruct (Sort.is_propositional s) eqn:hs end;
    [destruct h|].
  cbn [pi_lam_sem interp]. rw hs. apply lam_in_pi.
  - intros a ha. exact (lvl_product_cod v _ _ _ hs (fstS (sndS hT a ha))).
  - intros a ha. exact (IH _ _ _ (sndS (sndS hT a ha)) (h a ha)).
Qed.

Definition quot_lu : Universe.t := Universe.make (LevelExpr.make (Level.lvar 0)).
Definition quot_kn : kername := (MPfile [], "").
Definition quot_rel : term :=
  match quot_type quot_kn quot_kn quot_kn QuotType with
  | tProd _ _ _ _ (tProd _ _ _ R _) => R
  | _ => tRel 0
  end.

Lemma quot_name_declared Σ c k : quot_name_kind Σ (Some c) k ->
  exists d, declared_constant Σ c d /\ d.(cst_quot) = Some k.
Proof.
  cbn. destruct (lookup_env Σ c) as [[d|]|] eqn:h; try easy.
  intros hk. exists d. split; [apply lookup_global_Some_if_In; exact h|exact hk].
Qed.

Lemma quot_type_value Σ q cbq v α r :
  env_model Σ -> declared_constant Σ q cbq -> cbq.(cst_quot) = Some QuotType ->
  α ∈ interp_sort v (sType quot_lu) ->
  r ∈ interp (genv_of Σ.(declarations)) v (scons α (fun _ => ∅)) quot_rel ->
  app (app ((genv_of Σ.(declarations)).(g_const) q [quot_lu] v) α) r ≡ quotSet α r.
Proof.
  intros hm hq hk hα hr.
  destruct (em_quot _ hm q cbq QuotType [quot_lu] v hq hk) as [e].
  destruct (em_quot_ty _ hm q cbq QuotType hq hk) as [_ [q' [m' [e' hT]]]].
  rw hT in e.
  refine (trans (fequal (fun X => app (app X α) r) e) _).
  cbn.
  refine (trans (fequal (fun X => app X r) (app_lam _ _ α hα)) _).
  exact (app_lam _ _ r hr).
Qed.

Lemma quot_mk_value Σ mk cbm v α r a :
  env_model Σ -> declared_constant Σ mk cbm -> cbm.(cst_quot) = Some QuotMk ->
  α ∈ interp_sort v (sType quot_lu) ->
  r ∈ interp (genv_of Σ.(declarations)) v (scons α (fun _ => ∅)) quot_rel ->
  a ∈ α ->
  app (app (app ((genv_of Σ.(declarations)).(g_const) mk [quot_lu] v) α) r) a ≡ qcls α r a.
Proof.
  intros hm hq hk hα hr ha.
  destruct (em_quot _ hm mk cbm QuotMk [quot_lu] v hq hk) as [e].
  destruct (em_quot_ty _ hm mk cbm QuotMk hq hk) as [_ [q' [m' [e' hT]]]].
  rw hT in e.
  refine (trans (fequal (fun X => app (app (app X α) r) a) e) _).
  cbn.
  refine (trans (fequal (fun X => app (app X r) a) (app_lam _ _ α hα)) _).
  refine (trans (fequal (fun X => app X a) (app_lam _ _ r hr)) _).
  exact (app_lam _ _ a ha).
Qed.

(** The domains of [Quot.lift]: its quotient argument is a class and its
    function respects the relation, by the equality [h] proves. *)
Lemma quot_lift_facts univs retro rest q mk e w α r β f h x :
  env_model (mk_global_env univs rest retro) -> wf (mk_global_env univs rest retro) ->
  quot_name_kind (mk_global_env univs rest retro) (Some q) QuotType ->
  quot_eq_shape (mk_global_env univs rest retro) (Some e) ->
  tele_in (genv_of rest) w (quot_type q mk e QuotLift) (fun _ => ∅) [α; r; β; f; h; x] ->
  (∃ a ∈ α, x ≡ qcls α r a) ∧ (∀ a ∈ α, ∀ b ∈ α, qrel r a b -> app f a ≡ app f b).
Proof.
  intros hm wfr hq he ht. destruct (quot_name_declared _ _ _ hq) as [dq [hdq hkq]].
  cbn in ht. destruct ht as [hα [hr [hβ [hf [hh [hx _]]]]]].
  have hx' := transpS (fun X => x ∈ X) (quot_type_value _ _ _ w α r hm hdq hkq hα hr) hx.
  refine (mkAndS (quotSet_inv _ _ _ hx') _).
  intros a ha b hb hab.
  have h1 := propPi_app _ _ _ _ hh ha.
  have h2 := propPi_app _ _ _ _ h1 hb.
  have h3 := propPi_app _ _ _ _ h2 hab.
  have hs := quot_eq_shaped _ wfr e he.
  eapply eq_elim; [eassumption|exact hs|exact h3].
Qed.

Lemma quot_mem univs retro rest kn cb k v :
  env_model (mk_global_env univs rest retro) -> wf (mk_global_env univs rest retro) ->
  cb.(cst_quot) = Some k -> cb.(cst_body) = None ->
  quot_schema retro k = Some cb.(cst_type) -> quot_names_kinds (mk_global_env univs rest retro) kn k ->
  headok (genv_of rest) v (fun _ => ∅) cb.(cst_type) ->
  const_val (genv_of rest) v cb ∈ interp (genv_of rest) v (fun _ => ∅) cb.(cst_type).
Proof.
  intros hm wfr hk hb hs hn hh. unfold const_val, Environment.const_val, quot_val. rw hb hk.
  unfold quot_schema in hs.
  destruct (Retroknowledge.retro_quot retro) as [q|] eqn:eq; [|discriminate].
  destruct (Retroknowledge.retro_quot_mk retro) as [mk|] eqn:em; [|discriminate].
  destruct (Retroknowledge.retro_eq retro) as [e|] eqn:ee; [|discriminate].
  injection hs as hT. rw -hT in hh |- *.
  destruct k; cbn [quot_names_kinds retroknowledge] in hn.
  - apply pi_lam_mem; [exact hh|]. cbn. intros α hα r hr. exact (quotSet_in_univ _ α r hα).
  - destruct hn as [_ hq]. rw eq in hq. destruct (quot_name_declared _ _ _ hq) as [dq [hdq hkq]].
    apply pi_lam_mem; [exact hh|]. cbn. intros α hα r hr a ha.
    exact (transpS (fun X => qcls α r a ∈ X) (sym (quot_type_value _ _ _ v α r hm hdq hkq hα hr)) (qcls_in _ _ _ ha)).
  - destruct hn as [hq [_ he]]. rw eq in hq. rw ee in he.
    apply pi_lam_mem; [exact hh|]. cbn. intros α hα r hr β hβ f hf h hh' x hx.
    destruct (quot_lift_facts univs retro rest q mk e v α r β f h x hm wfr hq he
      (mkAndS hα (mkAndS hr (mkAndS hβ (mkAndS hf (mkAndS hh' (mkAndS hx ttS))))))) as [[a0 [ha0 ex]] hresp].
    refine (transpS (fun X => X ∈ β)
      (sym (trans (fequal (fun X => ⋃ (repl X (app f))) ex) (qlift_cls _ _ _ a0 hresp ha0))) _).
    exact (app_in_pi _ _ _ _ _ hf ha0).
  - destruct hn as [hq hmk]. rw eq in hq. rw em in hmk.
    destruct (quot_name_declared _ _ _ hq) as [dq [hdq hkq]].
    destruct (quot_name_declared _ _ _ hmk) as [dm [hdm hkm]].
    cbn. apply empty_in_propPi; intros α hα. apply empty_in_propPi; intros r hr.
    apply empty_in_propPi; intros β hβ. apply empty_in_propPi; intros h hh'.
    apply empty_in_propPi; intros x hx.
    have hx' := transpS (fun X => x ∈ X) (quot_type_value _ _ _ v α r hm hdq hkq hα hr) hx.
    destruct (quotSet_inv _ _ _ hx') as [a0 [ha0 ex]].
    have h1 := propPi_app _ _ _ _ hh' ha0.
    exact (transpS (fun X => ∅ ∈ app β X) (trans (quot_mk_value _ _ _ v α r a0 hm hdm hkm hα hr ha0) (sym ex)) h1).
Qed.

Lemma quot_decl_info Σ kn cb k : on_quot_decl Σ kn cb -> cb.(cst_quot) = Some k ->
  cb.(cst_body) = None /\ quot_schema Σ.1.(retroknowledge) k = Some cb.(cst_type) /\ quot_names_kinds Σ.1 kn k.
Proof. unfold on_quot_decl. intros h hk. rw hk in h. destruct h as [hb [_ [hs hn]]]. easy. Qed.

Lemma quot_schema_type retro k T : quot_schema retro k = Some T -> exists q m e, T = quot_type q m e k.
Proof.
  intros h. unfold quot_schema in h.
  destruct (Retroknowledge.retro_quot retro), (Retroknowledge.retro_quot_mk retro), (Retroknowledge.retro_eq retro);
    try discriminate h. injection h as <-. eexists _, _, _. reflexivity.
Qed.

(** By induction on a well-formed environment with supported blocks whose
    axioms have types satisfying [P], its interpretation is a model, provided
    those types contain the element chosen in them. *)
Theorem env_model_wf_universes_gen (P : global_declarations -> universes_decl -> term -> Prop) univs retro decls :
  retro = Retroknowledge.empty ->
  (forall rest φ T s,
     let Σr := mk_global_env univs rest retro in
     env_model Σr -> wf Σr -> P rest φ T ->
     (Σr, φ) ;;; [] |- T : tSort s -> axiom_ok Σr φ T) ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  model_supported support (mk_global_env univs decls retro) ->
  axioms_ok_universes P decls ->
  env_model (mk_global_env univs decls retro).
Proof.
  intros hretro hval hu hdecls. induction hdecls as [|rest kn d hrest IH hd]; intros hov hna.
  { constructor; try exact hretro; intros *; intros hc; exfalso; first [exact hc|exact (proj1 hc)]. }
  have wfr : wf (mk_global_env univs rest retro) by (split; [exact (MRSquash.box hu)|exact hrest]).
  specialize (IH (model_supported_tail _ _ _ _ _ hov) (axioms_ok_universes_tail _ _ _ _ hna)).
  pose proof (kn_fresh _ _ _ _ _ _ hd) as hfresh. pose proof (on_udecl_udecl _ _ _ _ _ _ hd) as hud.
  pose proof (on_global_decl_d _ _ _ _ _ _ hd) as hon. cbn in hud, hon.
  apply (env_model_cons (pst := pst) univs retro kn d rest _ wfr eq_refl hfresh IH).
  destruct d as [cb|mdecl]; cbn.
  - unfold on_constant_decl in hon. destruct hon as [hon [hquot]]. destruct hon as [hbody' [s [hty _]]].
    cbn in hbody', hty.
    destruct (sound_in (guard_model := guard_model) _ (cst_universes cb) _ IH wfr eq_refl) as [snd _].
    destruct (snd [] _ _ hty) as [hwty [_ hhd]].
    split; [exact hud|]. split; [exact hwty|].
    have hqi : forall k, cst_quot cb = Some k -> cst_body cb = None /\ exists q m e, cst_type cb = quot_type q m e k.
    { intros k hk. destruct (quot_decl_info _ _ _ _ hquot hk) as [hb [hs _]].
      split; [exact hb|exact (quot_schema_type _ _ _ hs)]. }
    have hql : Box (cst_quot cb = Some QuotLift ->
      forall u v, lift_ok (genv_of rest) (subst_instance_valuation u v) (cst_type cb)).
    { constructor. intros hk u v. destruct (quot_decl_info _ _ _ _ hquot hk) as [_ [hs hn]].
      change (quot_schema retro QuotLift = Some (cst_type cb)) in hs. unfold quot_schema in hs.
      destruct (Retroknowledge.retro_quot retro) as [q|] eqn:eq; [|discriminate].
      destruct (Retroknowledge.retro_quot_mk retro) as [mk|] eqn:em; [|discriminate].
      destruct (Retroknowledge.retro_eq retro) as [e|] eqn:ee; [|discriminate].
      injection hs as hT.
      change (quot_names_kinds (mk_global_env univs rest retro) kn QuotLift) in hn.
      cbn [quot_names_kinds retroknowledge] in hn. destruct hn as [hq [_ he]]. rw eq in hq. rw ee in he.
      intros α r β f h x ht. rw -hT in ht.
      exact (quot_lift_facts univs retro rest q mk e _ α r β f h x IH wfr hq he ht). }
    cbn in hna. destruct (cst_body cb) as [b|] eqn:hb; cbn in hbody'.
    + destruct (snd [] _ _ hbody') as [hwb [hsem]].
      split; [intros b' e; injection e as <-; exact hwb|]. split; [exact hqi|]. split; [exact hql|].
      constructor. intros v hv. unfold const_val, Environment.const_val. rw hb. exact (hsem v (fun _ => ∅) hv ttS).
    + split; [intros b' e; discriminate e|]. split; [exact hqi|]. split; [exact hql|].
      destruct (cst_quot cb) as [k|] eqn:hk.
      * destruct (quot_decl_info _ _ _ _ hquot hk) as [_ [hs hn]].
        constructor. intros v hv.
        exact (quot_mem univs retro rest kn cb k v IH wfr hk hb hs hn (hhd v (fun _ => ∅) hv ttS)).
      * assert (hP : P rest (cst_universes cb) (cst_type cb)) by (destruct hna as [h _]; exact (h eq_refl eq_refl)).
        constructor. intros v hv. unfold const_val, Environment.const_val. rw hb hk. exact (hval _ _ _ _ IH wfr hP hty v hv).
  - have hvar : (support kn mdecl × (supported_decl kn mdecl /\ sprop_elim_proofs mdecl))%type by (inversion hov; assumption).
    destruct hvar as [hsupport [hvar hspe]].
    exact (hvar, block_ok_of univs retro kn mdecl rest wfr hfresh IH hud hon hsupport hvar hspe).
Qed.

Theorem env_model_wf_gen (P : global_declarations -> term -> Prop) univs retro decls :
  retro = Retroknowledge.empty ->
  (forall Σr φ T s, env_model Σr -> wf Σr -> P Σr.(declarations) T ->
     (Σr, φ) ;;; [] |- T : tSort s -> axiom_ok Σr φ T) ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  model_supported support (mk_global_env univs decls retro) ->
  axioms_ok P decls ->
  env_model (mk_global_env univs decls retro).
Proof.
  intros hretro hval hu formed supported axioms.
  refine (env_model_wf_universes_gen (fun rest _ T => P rest T)
    univs retro decls hretro _ hu formed supported
    (axioms_ok_universes_of_axioms_ok _ _ axioms)).
  intros rest φ T sort Σr modeled wellformed accepted typed.
  exact (hval (mk_global_env univs rest retro) φ T sort modeled wellformed accepted typed).
Qed.

(** By induction on a well-formed environment with supported blocks and
    safe axioms, its interpretation is a model. *)
Theorem env_model_wf em ac (hem : em = true -> em_hyp) (hac : ac = true -> ac_hyp)
    univs retro decls :
  retro = Retroknowledge.empty ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  model_supported support (mk_global_env univs decls retro) ->
  safe_axioms_decls em ac decls ->
  env_model (mk_global_env univs decls retro).
Proof.
  intros hretro hu hdecls hov hsa.
  refine (env_model_wf_gen (fun rest T => safe_axiom_type em ac rest T) univs retro decls hretro _ hu hdecls hov
            (safe_axioms_ok _ _ _ hsa)).
  intros Σr φ T s hm wfr hT hty. exact (safe_axiom_ok (guard_model := guard_model) Σr hm wfr em ac hem hac φ T s hT hty).
Qed.

End Conditions.

End ModelBlocks.

(** * Public model instance *)
Module PCUICSyntacticPositivitySemanticsCorrect (Z : IZFU) (C : ChoiceOp Z).
Module Import Backend := ModelBlocks Z C.
Module Core := ModelSemanticConsistency.ModelSemanticConsistency Z C.
Module Public := Core.M.Positivity.
Module RecursionProof := ModelRecursionDefinitions Z.
Module Structural := PCUICStructuralGuardModel.PCUICStructuralGuardModel Z.
Module SemanticStructural := PCUICStructuralGuardModel.PCUICStructuralGuardSemanticModel Z C.
Import L.
#[local] Existing Instances structural_guard_checker structural_guard_checker_correct.
#[local] Existing Instance syntactic_positivity_criterion.
#[local] Existing Instance syntactic_positivity_stable.

#[local] Instance backend_guard {cf : checker_flags} :
    SyntacticGuardSolutions structural_guard_checker syntactic_positivity_criterion.
Proof.
  refine {| syntactic_guard_cofix := PCUICGuardCorrectProofs.structural_cofix_guard_false;
            syntactic_guard_solution := _ |}.
  intros stable Σ g Γ mfix environment premises.
  refine (Structural.structural_guard_unique_solution Σ g _ Γ mfix premises).
  destruct environment. constructor; assumption.
Defined.

(** Track the actual declaration and universe context of each user axiom. *)
Definition actual_axiom (Σ : global_env) rest φ T : Prop :=
  exists pre kn cb,
    Σ.(declarations) = pre ++ (kn, ConstantDecl cb) :: rest /\
    cb.(cst_universes) = φ /\ cb.(cst_type) = T /\
    cb.(cst_body) = None /\ cb.(cst_quot) = None.

Lemma actual_axioms_ok (Σ : global_env) :
  axioms_ok_universes (actual_axiom Σ) Σ.(declarations).
Proof.
  assert (certify : forall suffix pre,
    Σ.(declarations) = pre ++ suffix -> axioms_ok_universes (actual_axiom Σ) suffix).
  { induction suffix as [|[kn [cb|mib]] suffix IH]; intros pre split; cbn; [exact I| |].
    - split.
      + intros body quotient. exists pre, kn, cb. repeat split; assumption || reflexivity.
      + apply (IH (pre ++ [(kn, ConstantDecl cb)])).
        rw -app_assoc. exact split.
    - apply (IH (pre ++ [(kn, InductiveDecl mib)])).
      rw -app_assoc. exact split. }
  exact (certify Σ.(declarations) [] eq_refl).
Qed.

(** Certify the same inductive interpretation for any guard that supplies
    solutions in the environments used to check inductive declarations. *)
Lemma model_positivity_semantics_with_guard {cf : checker_flags} (gc : GuardChecker)
    (solutions : SyntacticGuardSolutions gc syntactic_positivity_criterion) :
    @Public.PositivityModelSpecification cf gc syntactic_positivity_criterion
      current_inductive_operations syntactic_positivity_stable.
Proof.
  constructor.
  - constructor. exact RecursionProof.rec_ih_spine_monotone.
  - intros Σ no_retro formed restricted axioms.
    have supported := @syntactic_model_supported_from_formation cf gc Σ formed restricted.
    destruct Σ as [univs decls retro]. cbn in *.
    destruct formed as [[universes] declarations].
    have modeled : env_model (mk_global_env univs decls retro).
    { refine (env_model_wf_universes_gen (gc := gc)
        (pc := syntactic_positivity_criterion) (pst := syntactic_positivity_stable)
        (positivity := @syntactic_model_certificates cf gc) (guard_model := solutions)
        (actual_axiom (mk_global_env univs decls retro)) univs retro decls
        no_retro _ universes declarations supported (actual_axioms_ok _)).
      intros rest φ T s prefix modeled_prefix prefix_formed
        [pre [kn [cb [declared [context [type [body quotient]]]]]]] typed.
      subst φ T. intros v valid.
      pose proof (axioms pre kn cb rest declared body quotient v valid) as member.
      unfold Public.Environment.const_val in member. rw body quotient in member.
      exact member. }
    destruct (env_model_inductive_environment _ modeled current_inductive_operations eq_refl).
    constructor; assumption.
Defined.

#[export] Instance model_positivity_semantics {cf : checker_flags} :
    Public.PositivityModelSpecification syntactic_positivity_criterion current_inductive_operations :=
  @model_positivity_semantics_with_guard cf structural_guard_checker backend_guard.

(** Package the structural guard for the same generic theorem instance. *)
#[export] Instance model_guard_semantics {cf : checker_flags} :
    Core.M.Guard.GuardModelSpecification structural_guard_checker
      syntactic_positivity_criterion current_inductive_operations.
Proof.
  refine {| Core.M.Guard.guard_model_cofix := PCUICGuardCorrectProofs.structural_cofix_guard_false;
            Core.M.Guard.guard_model_solution := _ |}.
  intros stable Σ g Γ mfix wellformed coherent instances environment premises.
  pose proof (@SemanticStructural.structural_semantic_guard_model cf
    syntactic_positivity_criterion current_inductive_operations
    RecursionProof.rec_ih_spine_implies_rec_ih) as certified.
  refine (@SemanticStructural.Guard.guard_model_solution cf structural_guard_checker
    syntactic_positivity_criterion current_inductive_operations certified stable
    Σ g Γ mfix wellformed coherent instances _ premises).
  - destruct environment. constructor; assumption.
Defined.
(** Inputs for the common model theorem interface. *)
Definition guard := structural_guard_checker.
Definition positivity (cf : checker_flags) := syntactic_positivity_criterion.
Definition stable (cf : checker_flags) :=
  syntactic_positivity_stable.
Definition operations := Backend.current_inductive_operations.
Definition guard_pcuic_correct (cf : checker_flags) := @structural_guard_checker_correct cf.
Definition guard_correct (cf : checker_flags) := @model_guard_semantics cf.
Definition positivity_correct (cf : checker_flags) := @model_positivity_semantics cf.

End PCUICSyntacticPositivitySemanticsCorrect.
