(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuard
  PCUICGuardSpecification PCUICGuardObligations PCUICGuardCorrectSpec PCUICNamelessDef PCUICInstDef PCUICSigmaCalculus PCUICInstConv
  PCUICRecursionSyntax PCUICRecursionSyntaxLemmas PCUICUnivSubst PCUICEquality.
From MetaRocq.PCUIC.ElimGuard Require Import PCUICFixElimGuardCorrect.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape
  PCUICGuardCorrectProofs PCUICFixShapeNameless PCUICFixShapeInst PCUICFixShapeUnivSubst PCUICNestedStructural
  PCUICNestedStructuralCorrect PCUICNestedMatches PCUICNestedMatchesCorrect.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets
  NestedMatchesDirect RecursorView ScopedDescent Nonrecursive.

(** Transport the proof on the original annotated term through the
    operations recorded by the scoped guard. A fresh scan after a
    substitution need not give the same answer. *)
Module UnaryDescent (Import Z : IZFU) (Import C : ChoiceOp Z).
Module N := NestedMatchesDirect.NestedMatchesDirect Z C.
Import N NestedMatches ClosedBlock.
Set Default Goal Selector "!".

Lemma reads_inst i h t σ :
  reads i h t -> reads i h (inst (up (S h) σ) t).
Proof.
  induction 1.
  - apply read_free. replace (S h) with (h + 1) by lia. now rw Nonrecursive.free_inst.
  - cbn [inst]. rw !up_lt; try lia. apply read_call_here.
  - cbn [inst]. now apply read_app.
  - cbn [inst]. rw (up_lt (S h) σ 0 (Nat.lt_0_succ h)) !inst_up_up. apply read_method. exact IHreads.
  - apply read_rule. replace (S h) with (h + 1) in * by lia. now rw RecursorView.rule_inst.
Qed.

Lemma descent_inst i h t σ :
  descent i h t -> descent i h (inst (up (S h) σ) t).
Proof.
  induction 1 as [h t deep leaf|h ci p z s ei pu pars idx sort lz ls free step ih|h t step ih].
  - apply at_predecessor; [exact deep|now apply reads_inst].
  - cbn [inst]. rw (up_lt (S h) σ 0 (Nat.lt_0_succ h)).
    cbn [inst_branches map]. apply on_case_rule; try assumption;
      cbn [inst_branch inst_predicate map_branch map_predicate bbody bcontext
        pparams pindices puinst psort]; rw ?pars ?idx ?lz ?ls ?inst_up_up; try reflexivity.
    + replace (S h) with (h + 1) by lia. now rw RecursorView.rule_inst Nonrecursive.free_inst.
    + exact ih.
  - apply on_rule. replace (S h) with (h + 1) in * by lia. now rw RecursorView.rule_inst.
Qed.

Lemma reads_su i h t u :
  reads i h t -> reads i h (subst_instance u t).
Proof.
  induction 1.
  - apply read_free. now rw Nonrecursive.free_su.
  - apply read_call_here.
  - cbn. now apply read_app.
  - cbn. now apply read_method.
  - apply read_rule. now rw RecursorView.rule_su.
Qed.

Lemma descent_su i h t u :
  descent i h t -> descent i h (subst_instance u t).
Proof.
  induction 1 as [h t deep leaf|h ci p z s ei pu pars idx sort lz ls free step ih|h t step ih].
  - apply at_predecessor; [exact deep|now apply reads_su].
  - cbn. apply on_case_rule; try assumption; cbn [map_branch map_predicate bbody bcontext
        pparams pindices puinst psort]; rw ?pu ?pars ?idx ?lz ?ls;
        try reflexivity; try assumption.
    + cbn. now rw is_propositional_subst_instance_univ.
    + now rw RecursorView.rule_su Nonrecursive.free_su.
  - apply on_rule. now rw RecursorView.rule_su.
Qed.

Lemma ty_nl i t : nl t = ty i -> t = ty i.
Proof.
  destruct t; try discriminate. unfold ty. cbn. intros [= -> -> e].
  destruct args; [reflexivity|discriminate].
Qed.

Lemma reads_names i h t : reads i h t -> forall u, nl t = nl u -> reads i h u.
Proof.
  induction 1; intros u e.
  - apply read_free. now rw -RecursorView.free_nl -e RecursorView.free_nl.
  - destruct u; try discriminate. cbn in e. injection e as _ _ _ _ _ ef ex.
    destruct u3; try discriminate. destruct u4; try discriminate.
    injection ef as <-. injection ex as <-. apply read_call_here.
  - destruct u; try discriminate. cbn in e. injection e as _ _ _ _ _ ef ex.
    apply read_app; auto.
  - destruct u; try discriminate. cbn in e. injection e as _ _ _ _ _ ef ex.
    destruct u3; try discriminate. destruct u4; try discriminate.
    injection ex as <-. injection ef as _ _ _ ed _ eb.
    apply eq_sym in ed. apply ty_nl in ed. subst.
    apply read_method. auto.
  - apply read_rule. apply IHreads. now rw -!RecursorView.rule_nl e.
Qed.

Lemma descent_names i h t : descent i h t -> forall u, nl t = nl u -> descent i h u.
Proof.
  induction 1 as [h t deep leaf|h ci p z s ei pu pars idx sort lz ls free step ih|h t step ih]; intros u e.
  - apply at_predecessor; [exact deep|exact (reads_names _ _ _ leaf _ e)].
  - destruct u; try discriminate.
    match goal with l : list (branch term) |- _ => rename l into brs end.
    destruct brs as [|z' [|s' [|]]]; try discriminate.
    destruct u; try discriminate. cbn in e. injection e.
    intros bs cs bz cz <- _ _ eu es ei' ep <-.
    apply (f_equal (@length _)) in cs,cz. rw !length_map in cs,cz.
    apply on_case_rule.
    + exact ei.
    + now rw -eu.
    + rw pars in ep. destruct (pparams p0); [reflexivity|discriminate].
    + rw idx in ei'. destruct (pindices p0); [reflexivity|discriminate].
    + now rw -es.
    + now rw -cz.
    + now rw -cs.
    + now rw -RecursorView.free_nl -RecursorView.rule_nl -bz RecursorView.rule_nl RecursorView.free_nl.
    + exact (ih _ bs).
  - apply on_rule. apply ih. now rw -!RecursorView.rule_nl e.
Qed.
Lemma change_env Σ Σ' mf :
    answers_alike Σ Σ' FixShape.lookup_ind ->
    unary_descent Σ mf -> unary_descent Σ' mf.
Proof.
  intros keep (d & na & sa & sc & i & n & s & r & A & B & t & md & eq & ar & typ & bod & lk & un & rel & ch).
  exists d, na, sa, sc, i, n, s, r, A, B, t, md. repeat split; try assumption.
  rw (keep _ md (proj1 (lookup_ind_Some _ _ _) lk)
    (proj1 (usable_spec md) (OpenStructural.usable_unary _ _ un))). exact lk.
Qed.

Lemma change_inst Σ mf σ : unary_descent Σ mf -> unary_descent Σ (inst_mfix mf σ).
Proof.
  intros (d & na & sa & sc & i & n & s & r & A & B & t & md & eq & ar & typ & bod & lk & un & rel & ch).
  destruct mf as [|x [|]]; try discriminate. injection eq as <-.
  cbn [canonical_def dtype dbody rarg] in typ, bod, ar.
  cbn [inst_mfix map length].
  eexists _, na, sa, sc, i, n, s, r, _, _, _, md.
  split; [reflexivity|]. cbn [canonical_def dtype dbody dsort rarg map_def map_def_su].
  rw strip_up_s_inst bod. destruct (RecursionSyntax.strip_up_s (dtype x) (dsort x)) as [X level].
  cbn in typ. subst X. cbn [fst inst ty RecursionSyntax.strip_up_s]. rw !inst_up_up.
  repeat split; try assumption. exact (descent_inst _ _ _ σ ch).
Qed.

Lemma change_su Σ mf u : unary_descent Σ mf -> unary_descent Σ (subst_instance_mfix mf u).
Proof.
  intros (d & na & sa & sc & i & n & s & r & A & B & t & md & eq & ar & typ & bod & lk & un & rel & ch).
  unfold unary_descent. rw canonical_universes eq. cbn [subst_instance_mfix map].
  eexists _, na, _, _, i, n, _, _, _, _, _, md.
  split; [reflexivity|]. cbn [dtype dbody rarg map_def_su]. rw typ bod. cbn.
  repeat split; try assumption.
  - now rw is_propositional_subst_instance_univ.
  - exact (descent_su _ _ _ u ch).
Qed.

Lemma change_names Σ mf mf' k :
    upto_names (tFix mf k) (tFix mf' k) ->
    unary_descent Σ mf -> unary_descent Σ mf'.
Proof.
  intros same (d & na & sa & sc & i & n & s & r & A & B & t & md & eq & ar & typ & bod & lk & un & rel & ch).
  have e := nl_upto_names_gen _ _ _ same.
  destruct mf as [|x [|]]; try discriminate. injection eq as <-.
  destruct mf' as [|y [|]]; try discriminate.
  cbn [canonical_def dtype dbody rarg] in typ, bod, ar.
  cbn in e. injection e. intros _ arg body sig _.
  rw RecursionSyntax.strip_up_s_fst in typ.
  apply (f_equal RecursionSyntax.strip_up) in sig. rw !strip_up_nl typ in sig. rw bod in body.
  destruct (RecursionSyntax.strip_up (dtype y)) eqn:prod; try discriminate.
  destruct (dbody y) eqn:lam; try discriminate.
  cbn in sig, body. injection sig. injection body.
  intros et _ _ _ _ _ cod dom <- <- _.
  rw (ty_nl i _ (eq_sym dom)) (ty_nl i _ (eq_sym cod)) in prod.
  eexists (canonical_def y), _, sa, sc, i, _, _, _, _, _, _, md.
  split; [reflexivity|]. cbn [canonical_def dtype dbody rarg].
  rw RecursionSyntax.strip_up_s_fst prod lam -arg.
  repeat split; try assumption. exact (descent_names _ _ _ ch _ et).
Qed.

Lemma preserved Σ mf Σ' mf' :
    ScopedDescent.transport Fix Σ mf Σ' mf' ->
    unary_descent Σ mf -> unary_descent Σ' mf'.
Proof.
  intros change. destruct change as [Σ Σ' mf agree|Σ kn md mf decl|Σ mf mf' raised|
    Σ mf mf' k same|Σ mf u|Σ mf σ].
  - apply change_env. now apply answers_alike_agree.
  - apply change_env. apply answers_alike_arities.
  - have eq : map canonical_def mf' = map canonical_def mf.
    { apply raised_mfix_map; [intros s d; reflexivity|exact raised]. }
    unfold unary_descent. now rw eq.
  - exact (change_names _ _ _ k same).
  - apply change_su.
  - apply change_inst.
Qed.

Lemma family_descent Σ mf Σ' mf' :
    ScopedDescent.family Fix Σ mf Σ' mf' ->
    unary_descent Σ mf -> unary_descent Σ' mf'.
Proof.
  induction 1 as [|Σ1 mf1 Σ2 mf2 prev ih change].
  - trivial.
  - intro proof. exact (preserved _ _ _ _ change (ih proof)).
Qed.

Import N.D N.D.L.

(** The source shape is sufficient for the actual scoped policy even
    when the current block was obtained by a sequence of transports. *)
Theorem scoped_family_solution {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) g (env : guard_environment (cf:=cf) Σ g)
    Γ mf (hp : @fix_prems cf ScopedDescent.policy Σ g Γ mf)
    (hdom : forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      dom_ok g v γ mf)
    prefix original (derived : ScopedDescent.family Fix prefix original Σ.1 mf)
    (source : unary_descent prefix original) :
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf)))).
Proof.
  exact (descent_solution Σ g env Γ mf hp hdom (family_descent _ _ _ _ derived source)).
Qed.
Import N.R.

(** The model may supply arbitrary candidate recursive values during
    branch induction. It is enough to know the result at one assignment.
    Neither a typing derivation for the contracted term nor a domain
    membership hypothesis for each beta step is needed. *)
Lemma contracted_branch {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) g
    (env : guard_environment (cf:=cf) Σ g) v i md id u args k n t
    (ρ : (fnode -> ZFSet) -> nat -> ZFSet) seed D0 T :
    declared_inductive Σ i md id -> ind_informative id ->
    Sort.is_propositional id.(ind_sort) = false ->
    satisfies v (global_ext_constraints Σ) ->
    interp g v (ρ seed) t ∈ g.(g_ind) i u v args ->
    (forall rec, agree_outside k n (ρ seed) (ρ rec)) ->
    branch_ih D0 T (fun rec => interp g v (ρ rec) (RecursorView.rule k n t))
      (g.(g_ind) i u v args) ->
    branch_ih D0 T (fun rec => interp g v (ρ rec) t) (g.(g_ind) i u v args).
Proof.
  intros decl info sort hv mem same branch.
  refine (branch_eq _ _ _ _ _ branch _).
  intro rec. exact (sym (constructor_rule Σ g env v i md id u args k n t _
    decl info sort hv mem _ (same rec))).
Qed.

End UnaryDescent.
