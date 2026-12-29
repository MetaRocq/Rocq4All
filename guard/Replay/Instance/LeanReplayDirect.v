(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SetModel Require ModelNoInductives.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ConsistencySpec.
From MetaRocq.SetModel Require Import GuardShape PositivityShape ModelAxioms ModelNestedShapeC.
From MetaRocq.SetModel Require Import GuardInst PositivityInst NestedDirectConsistency NestedGuardDirect.
From MetaRocq.SetModel Require Import ModelLeanGuard ReplaySelection GuardInterface GuardPositivity.

Module LeanReplayDirect (Import Z : IZFU) (Import C : ChoiceOp Z).
Module D := GuardPositivity.GuardPositivityF Z C.
Module Select := ReplaySelectionF Z C D.
Module R := Select.M.
Import D L.

Theorem replay_at {cf : checker_flags} {gc : GuardChecker} find :
  guard_solutions_at (R.replay_guard find).
Proof.
  intros Σ φ hm _ _ hu _.
  exact (@R.replay_solutions cf gc ModelNoInductives.no_positivity
    ModelNoInductives.no_positivity_stable Σ φ
    (mk_global_env Σ.(universes) [] Retroknowledge.empty) hm
    (wf_univs (cf:=cf) (gc:=gc) (pc:=ModelNoInductives.no_positivity) _ _ hu) eq_refl find).
Qed.

Theorem selected_at {cf : checker_flags} {gc : GuardChecker} stage :
  guard_solutions_at (R.replay_guard (Select.selected stage)).
Proof. exact (replay_at _). Qed.

(** Definitions checked with replay may use all the inductive blocks
    of a structurally checked base. The hints are unrestricted. *)
Section Extension.
Context {cf : checker_flags} (find : R.hints)
  (Σ : global_env_ext) (top bottom : global_declarations).
Let base := mk_global_env Σ.1.(universes) bottom Σ.1.(retroknowledge).
Local Existing Instance structural_guard_checker.
Context (empty : Σ.1.(retroknowledge) = Retroknowledge.empty)
  (split_env : Σ.1.(declarations) = top ++ bottom)
  (base_wf : @wf (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker base)
  (free : axiom_free base)
  (accepted : direct_okb base = true)
  (defs : Forall is_definition top)
  (typed : @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf (R.replay_guard find) Σ).

Theorem replay_model : env_model Σ.1.
Proof.
  unfold base in *. destruct Σ as [[univs decls retro] φ].
  cbn in *. subst decls. destruct base_wf as [[hu] hbot]. destruct typed as [[_ htop] _].
  have hn := accepted. rw direct_okb_spec in hn.
  refine (@env_model_wf_nestedc_guard (R.replay_guard find) cf structural_guard_checker
    (@pcuic_positivity_criterion cf structural_guard_checker) _ _ _
    (fun _ _ => False) univs retro top bottom empty _ hu hbot hn
    (axiom_free_axioms_ok _ _ free) defs htop (fun _ _ _ h => h) (fun _ d => le_n _) (replay_at find)).
  intros ????? _ [].
Qed.

Theorem replay_typing Γ t T :
  @typing cf (R.replay_guard find) Σ Γ t T ->
  PtyX Σ (genv_of Σ.1.(declarations)) Γ t T.
Proof.
  have hm := replay_model. destruct Σ as [Σ1 φ].
  exact ((@R.replay_sound_in cf structural_guard_checker
    (@pcuic_positivity_criterion cf structural_guard_checker) _ Σ1 φ
    (mk_global_env Σ1.(universes) bottom Σ1.(retroknowledge)) hm base_wf eq_refl find).2 Γ t T).
Qed.

Definition replay_typing_model : @TypingModel cf structural_guard_checker (R.replay_guard find) Σ :=
  {| interpretation := replay_model;
     typing_sound := fun Γ t T ht => (replay_typing Γ t T ht).1 |}.

Theorem replay_consistency na s t :
  Sort.is_propositional s = true ->
  @typing cf (R.replay_guard find) Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  exact (consistency_of_typing_model Σ typed replay_typing_model na s t).
Qed.

Theorem replay_empty_inductive ind u args t md id :
  declared_inductive Σ.1 ind md id -> id.(ind_ctors) = [] ->
  @typing cf (R.replay_guard find) Σ [] t (tInd ind u args) -> False.
Proof.
  exact (empty_inductive_of_typing_model Σ typed replay_typing_model ind u args t md id).
Qed.
End Extension.

(** ** One-guard replay route

    The replay guard has the [GuardSolves] interface at every [spines]: fixpoints by
    [replay_solutions_in] (which ignores the spine induction hypotheses), cofixpoints by
    [replay_semantic_guard_sound]. At [spines := false] the fields side condition is
    vacuous, so the whole environment is checked under the replay guard alone: no
    structurally checked [bottom], no [top ++ bottom] split, no [Forall is_definition top]. *)
Definition replay_guard_solves {cf : checker_flags} {pc : PositivityCriterion} (find : R.hints)
    (spines : bool) : @GuardSolves cf (R.replay_guard find) pc spines.
Proof.
  constructor.
  - intros Σ g _ env _. exact (R.replay_solutions_in find Σ g env).
  - exact (sgs_cofix _ _ _ _ (R.replay_semantic_guard_sound (pc:=pc) find)).
Defined.

(** At the PRODUCTION criterion, with no positivity hypothesis: [replay_guard_solves] at
    the postel criterion feeds [production_*] ([GuardPositivity]). *)
Section OneGuard.
Context {cf : checker_flags} (find : R.hints).

Theorem replay_env_model_production (Σ : global_env) :
  Σ.(retroknowledge) = Retroknowledge.empty ->
  @wf (@pcuic_positivity_criterion cf (R.replay_guard find)) cf (R.replay_guard find) Σ ->
  axiom_free Σ -> direct_okb Σ = true ->
  env_model (gc:=R.replay_guard find) Σ.
Proof.
  intros hr hw ha hok.
  exact (@production_env_model cf (R.replay_guard find) false
    (replay_guard_solves (pc:=postel_positivity_criterion) find false) Σ hr hw ha hok ltac:(discriminate)).
Qed.

Theorem replay_consistency_production (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf (R.replay_guard find)) cf (R.replay_guard find) Σ ->
  axiom_free Σ.1 -> direct_okb Σ.1 = true ->
  Sort.is_propositional s = true ->
  @typing cf (R.replay_guard find) Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros hr hw ha hok.
  exact (@production_consistency cf (R.replay_guard find) false
    (replay_guard_solves (pc:=postel_positivity_criterion) find false) Σ na s t hr hw ha hok ltac:(discriminate)).
Qed.

Theorem replay_empty_inductive_production (Σ : global_env_ext) ind u args t md id :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf (R.replay_guard find)) cf (R.replay_guard find) Σ ->
  axiom_free Σ.1 -> direct_okb Σ.1 = true ->
  declared_inductive Σ.1 ind md id -> id.(ind_ctors) = [] ->
  @typing cf (R.replay_guard find) Σ [] t (tInd ind u args) -> False.
Proof.
  intros hr hw ha hok.
  exact (@production_empty_inductive cf (R.replay_guard find) false
    (replay_guard_solves (pc:=postel_positivity_criterion) find false) Σ ind u args t md id
    hr hw ha hok ltac:(discriminate)).
Qed.
End OneGuard.
End LeanReplayDirect.
