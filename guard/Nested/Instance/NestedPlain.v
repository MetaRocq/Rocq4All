(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICRecursionSyntax PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard PCUICFixShape PCUICGuardCorrectProofs
  PCUICNestedListGuard PCUICNestedStructural PCUICNestedStructuralCorrect
  PCUICNestedMatches PCUICNestedMatchesCorrect PCUICListMethod PCUICListMethodCorrect.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets
  NestedListGuardDirect NestedMatchesDirect ListMethodDirect AutomaticNested.

(** With [spines = true] the model provides plain constructor fields.
    The list-specific rule needs a genuinely nested field, so it cannot
    fire here. The other rules still include successive matches, independent
    mutual definitions and closed Replay. This result is complementary
    to [NestedListGuardDirect] for actual nested fields. *)
Module NestedPlain (Import Z : IZFU) (Import C : ChoiceOp Z).
Module A := AutomaticNested.AutomaticNested Z C.
Module M := A.B.U.Methods.
Module N := M.N.
Module D := N.D.
Import D D.L NestedListGuard ClosedBlock.

Lemma no_list_field Σ mf :
  environment_constructor_fields Σ -> nested_listb Σ mf = true -> False.
Proof.
  intros fields hn.
  destruct (nested_listb_shape Σ mf hn)
    as (d & na & sT & sP & T & P & na' & s1 & s2 & A & B & ci & p & brs & _ & hd & ht & hb).
  destruct (outer_okb_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd ht hb)
    as (_ & _ & _ & _ & _ & plain & _ & ty & _ & sQ & Q & cod & _).
  destruct (plain_blockb_inv _ _ plain) as (md & id & lookup & member & _ & lets).
  destruct (outer_first_leaf Σ d na sT sP T P na' s1 s2 A B ci p brs sQ Q hd ht hb cod)
    as (k & br & d' & j & na1 & sL & ci' & p' & bn & bc & na3 & s3 & s4 & A' & B' &
        args & field & _ & _ & _ & _ & shape & _ & args_of & slot & field_ty).
  unfold ctor_args_of in args_of. rw lookup member in args_of. cbn in args_of.
  destruct (nth_error id.(ind_ctors) k) as [cd|] eqn:ctor; [|discriminate].
  injection args_of as <-.
  have body : field.(decl_body) = None.
  { have h := lets k cd ctor. unfold no_letsb in h. move/forallb_forall: h => h.
    move: (h _ (nth_error_In _ _ slot)). now destruct (decl_body field). }
  have tel := fields _ _ (lookup_global_In' _ _ _ lookup) _ _ _ _ member ctor.
  have h := (proj2 (proj1 (Forall_forall _ _) tel _ (nth_error_In _ _ slot))) body.
  rw ty in field_ty. rw field_ty in h. cbn in h. rw eqb_refl in h. cbn in h.
  move: h. destruct (eqb_spec ci'.(ci_ind).(inductive_mind) ci.(ci_ind).(inductive_mind)) as [same|ne].
  - intros _. rw -same in lookup.
    exact (list_shape_field_ne Σ _ md _ id k cd j field _ _ _ _ _ shape lookup member ctor slot field_ty).
  - intros h. rw andb_false_r in h. discriminate.
Qed.

Section Solutions.
Context {cf : checker_flags} {gc0 : GuardChecker} {gc : GuardChecker} (Σ : global_env_ext) (g : genv)
  (env : guard_environment (cf:=cf) (gc:=gc0) Σ g)
  (fields : environment_constructor_fields Σ.1)
  (nd : NoDup (map fst Σ.1.(declarations)))
  (Γ : context) (mf : mfixpoint) (hp : @fix_prems cf gc Σ g Γ mf)
  (hdepth : forall d, PCUICGuardDepth.def_depth d <= @guard_depth gc Σ d).

Local Abbreviation Sol := (Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
  exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf))))).

Lemma ordinary :
  @guard_obligations gc Σ mf = FixShape.fix_obligation_list Σ.1 mf -> Sol.
Proof.
  intros eq. have prem : structural_prems (gc:=gc) Σ g Γ mf.
  { destruct hp as (ctx & gd & ty & bd & wff & obs & dobs).
    refine (ctx, (gd, (ty, (bd, (wff, (_, dobs)))))). now rw -eq. }
  apply (structural_solution_of_environment (gc:=gc) Σ g env Γ mf hdepth prem).
  intros obs bf. destruct (fix_prems_obligations_real _ _ _ _ prem) as [obs' ho].
  exact (kernel_fix_checks_ok Σ.1 mf obs' _ _ _ ho (bf_map _ _ _ bf)
    (bf_lookup _ _ _ bf) (bf_kn_eq _ _ _ bf)).
Qed.

Lemma valid : @guard_obligations gc Σ mf <> [FixShape.annotation_mismatch].
Proof.
  intro bad. destruct hp as (_ & _ & _ & _ & _ & obs & _).
  rw bad in obs. inversion obs as [|? ? [[ill _] _]]. exact (typing_annotation_mismatch ill).
Qed.

Lemma closed_rule :
  @guard_obligations gc Σ mf = NestedStructural.obligations Σ.1 mf -> Sol.
Proof.
  intros eq. unfold NestedStructural.obligations in eq.
  destruct (FixShape.skeleton_accepted Σ.1 mf); [exact (ordinary eq)|].
  destruct (NestedStructural.annotated Σ.1 mf) as [obs|] eqn:a; [|exact (False_rect _ (valid eq))].
  destruct (NestedLookup.annotated_sound _ _ _ nd a) as [ok _].
  exact (False_rect _ (no_list_field _ _ fields ok)).
Qed.

Lemma matches_rule :
  @guard_obligations gc Σ mf = OpenStructural.obligations Σ.1 mf -> Sol.
Proof.
  intros eq. unfold OpenStructural.obligations in eq.
  destruct (NestedStructural.accepts Σ.1 mf); [exact (closed_rule eq)|].
  destruct (NestedMatches.check _ _) as [obs|] eqn:a; [|exact (False_rect _ (valid eq))].
  exact (N.matches_solution Σ g env Γ mf hp hdepth obs a eq).
Qed.

Import ListMethod MethodStructural.
(** The selected block can be the view of a different typed block.
    Only the original block has a body typing judgment. *)
Lemma method_cases viewed :
  @guard_obligations gc Σ mf = MethodStructural.obligations Σ.1 viewed ->
  (FixShape.skeleton_accepted Σ.1 viewed = true /\
   @guard_obligations gc Σ mf = FixShape.fix_obligation_list Σ.1 viewed) \/
  (exists obs, NestedMatches.check (FixShape.lookup_ind Σ.1)
     (map canonical_def viewed) = Some obs /\ @guard_obligations gc Σ mf = obs).
Proof.
  intros eq. unfold MethodStructural.obligations in eq.
  destruct (extra Σ.1 viewed).
  2: { unfold OpenStructural.obligations in eq.
       destruct (NestedStructural.accepts Σ.1 viewed).
       - unfold NestedStructural.obligations in eq.
         destruct (FixShape.skeleton_accepted Σ.1 viewed) eqn:ok; [now left|].
         destruct (NestedStructural.annotated Σ.1 viewed) as [obs|] eqn:a; [|exact (False_rect _ (valid eq))].
         destruct (NestedLookup.annotated_sound _ _ _ nd a) as [nested _].
         exact (False_rect _ (no_list_field _ _ fields nested)).
       - destruct (NestedMatches.check _ _) as [obs|] eqn:a; [right; now exists obs|].
         exact (False_rect _ (valid eq)). }
  have good := valid.
  unfold local_env in eq.
  destruct project as [[s a]|]; [|contradiction]. cbn [RecursionSyntax.obind] in eq.
  destruct NestedStructural.dependencies as [small|] eqn:dep; [|contradiction].
  cbn [RecursionSyntax.obind] in eq. unfold annotated in eq.
  destruct (project _) as [[r b]|] eqn:p; [|contradiction].
  destruct (_ && nested_listb small (proxy r)) eqn:h; [|contradiction].
  apply andb_prop in h as [_ ok].
  have real := valid_sealed _ _ b (NestedLookup.lift_block _ _ (NestedLookup.selected _ _ _ dep) nd _ ok).
  exact (False_rect _ (no_list_field _ _ fields real)).
Qed.

Lemma method_rule :
  @guard_obligations gc Σ mf = MethodStructural.obligations Σ.1 mf -> Sol.
Proof.
  intro checks. destruct (method_cases mf checks) as [[_ eq]|[obs [a eq]]].
  - exact (ordinary eq).
  - exact (N.matches_solution Σ g env Γ mf hp hdepth obs a eq).
Qed.
End Solutions.

Definition list_guard_solves {cf : checker_flags} {pc : PositivityCriterion} :
  @GuardSolves cf list_nested_guard pc true.
Proof.
  constructor.
  - intros Σ g _ env sp Γ mf hp. apply (ordinary Σ g env Γ mf hp (fun d => le_n _)).
    apply list_nested_obligations. destruct (nested_listb Σ.1 mf) eqn:h; [|reflexivity].
    exact (False_rect _ (no_list_field _ _ (sp eq_refl).2 h)).
  - intros Σ g _ Γ mf [_ [bad _]]. exact bad.
Defined.

Definition structural_guard_solves {cf : checker_flags} {pc : PositivityCriterion} :
  @GuardSolves cf NestedStructural.checker pc true.
Proof.
  constructor.
  - intros Σ g [_ wf] env sp Γ mf hp.
    exact (closed_rule Σ g env (sp eq_refl).2 (NoDup_on_global_decls _ _ _ _ wf) Γ mf hp (fun d => le_n _) eq_refl).
  - intros Σ g _ Γ mf [_ [bad _]]. exact bad.
Defined.

Definition matches_guard_solves {cf : checker_flags} {pc : PositivityCriterion} :
  @GuardSolves cf OpenStructural.checker pc true.
Proof.
  constructor.
  - intros Σ g [_ wf] env sp Γ mf hp.
    exact (matches_rule Σ g env (sp eq_refl).2 (NoDup_on_global_decls _ _ _ _ wf) Γ mf hp (fun d => le_n _) eq_refl).
  - intros Σ g _ Γ mf [_ [bad _]]. exact bad.
Defined.

Definition method_guard_solves {cf : checker_flags} {pc : PositivityCriterion} :
  @GuardSolves cf MethodStructural.checker pc true.
Proof.
  constructor.
  - intros Σ g [_ wf] env sp Γ mf hp.
    exact (method_rule Σ g env (sp eq_refl).2 (NoDup_on_global_decls _ _ _ _ wf) Γ mf hp (fun d => le_n _) eq_refl).
  - intros Σ g _ Γ mf [_ [bad _]]. exact bad.
Defined.
Definition automatic_guard_solves {cf : checker_flags} {pc : PositivityCriterion} :
  @GuardSolves cf A.checker pc true.
Proof.
  constructor.
  - intros Σ g [_ wf] env sp Γ mf hp.
    have ok : A.accepts Σ mf = true := hp.2.1.
    unfold A.accepts in ok. destruct (A.align mf) eqn:route.
    + unfold A.F.fallbackb in ok.
      destruct (FixShape.skeleton_accepted Σ.1 mf) eqn:old.
      * apply (ordinary Σ g env Γ mf hp (fun d => le_n _)).
        change (A.obligations Σ mf = FixShape.fix_obligation_list Σ.1 mf).
        unfold A.obligations, A.F.fallback_obs. now rw route old.
      * refine (A.F.closed_solution Σ g env Γ mf hp ok (fun d => le_n _) _).
        change (@guard_obligations A.F.closed_replay Σ mf = A.obligations Σ mf).
        unfold A.obligations, A.F.fallback_obs. now rw route old.
    + destruct (A.Base.independent mf) eqn:free.
      * refine (A.B.independent_solution Σ g Γ mf hp _).
        change (A.obligations Σ mf = A.Base.steps mf).
        unfold A.obligations, A.Base.obligations. now rw route free.
      * refine (method_rule Σ g env (sp eq_refl).2 (NoDup_on_global_decls _ _ _ _ wf) Γ mf hp (fun d => le_n _) _).
        change (A.obligations Σ mf = MethodStructural.obligations Σ.1 mf).
        unfold A.obligations, A.Base.obligations. now rw route free.
  - intros Σ g _ Γ mf [_ [bad _]]. exact bad.
Defined.

Definition list_consistency_production {cf : checker_flags} :=
  @production_consistency cf list_nested_guard true list_guard_solves.
Definition structural_consistency_production {cf : checker_flags} :=
  @production_consistency cf NestedStructural.checker true structural_guard_solves.
Definition matches_consistency_production {cf : checker_flags} :=
  @production_consistency cf OpenStructural.checker true matches_guard_solves.
Definition method_consistency_production {cf : checker_flags} :=
  @production_consistency cf MethodStructural.checker true method_guard_solves.
Definition automatic_consistency_production {cf : checker_flags} :=
  @production_consistency cf A.checker true automatic_guard_solves.
End NestedPlain.
