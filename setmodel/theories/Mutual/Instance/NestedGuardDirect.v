(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ConsistencySpec.
From MetaRocq.SetModel Require Import GuardShape PositivityShape ModelAxioms ModelNestedShapeC.
From MetaRocq.SetModel Require Import GuardInst PositivityInst NestedDirectConsistency.

Module NestedGuardDirectCore (Import Z : IZFU) (Import C : ChoiceOp Z).
Include NestedDirectConsistency.NestedDirectConsistencyCore Z C.
Import L.

(** A definition: a constant with a body. *)
Definition is_definition (decl : kername * global_decl) : Prop :=
  match decl.2 with
  | ConstantDecl cb => match cb.(cst_body) with Some _ => True | None => False end
  | InductiveDecl _ => False
  end.

(** The environment of universes [univs] and no declaration is well formed. *)
Lemma wf_univs {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} univs retro :
  on_global_univs univs -> wf (mk_global_env univs [] retro).
Proof. intros hu. split; [exact (MRSquash.box hu)|constructor]. Qed.

(** The guard facts of [other] at every model of an environment over [univs]. *)
Definition guard_solutions_at {cf : checker_flags} (other : GuardChecker) : Type :=
  forall (Σ : global_env) φ, env_model Σ -> on_global_univs Σ.(universes) ->
    guard_solutions (Σ, φ) (genv_of Σ.(declarations)) other.

(** The base guard has them ([structural_solution] through [GuardShape]). *)
Lemma shape_guard_solutions_at {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} :
  guard_solutions_at gc.
Proof.
  intros Σ φ hm hu Γ mfix hp.
  exact (structural_solution Σ φ (mk_global_env Σ.(universes) [] Retroknowledge.empty) hm
    (wf_univs (cf:=cf) (gc:=gc) (pc:=pc) _ _ hu) eq_refl gc Γ mfix (shape_prems _ _ _ _ hp)).
Qed.

(** One definition typed under [other], over a model. *)
Lemma definition_step {cf : checker_flags} {base : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} (other : GuardChecker)
    univs retro rest kn cb body :
  on_global_univs univs ->
  (forall Σ Γ defs, @cofix_guard other Σ Γ defs -> False) ->
  guard_solutions_at other ->
  env_model (mk_global_env univs rest retro) ->
  fresh_global kn rest ->
  on_udecl univs cb.(cst_universes) ->
  on_constant_decl (lift_typing (@typing cf other)) (mk_global_env univs rest retro, cb.(cst_universes)) kn cb ->
  cb.(cst_body) = Some body ->
  env_model (mk_global_env univs ((kn, ConstantDecl cb) :: rest) retro).
Proof.
  intros hu hcof hgs hm fresh ud [[typed [s [sorted _]]] [quot]] value.
  assert (noquot : cb.(cst_quot) = None).
  { unfold on_quot_decl in quot. destruct (cst_quot cb); [|reflexivity].
    destruct quot as [none _]. congruence. }
  rw value in typed. cbn in typed.
  have w0 := wf_univs (cf:=cf) (gc:=base) (pc:=pc) univs retro hu.
  have sound := snd (@sound_in_guard cf base pc pst gcc (mk_global_env univs rest retro) cb.(cst_universes) _ hm w0 eq_refl
    other (hcof _) (hgs _ _ hm hu)).
  destruct (sound [] _ _ sorted) as [[scope [_ heads]] _].
  destruct (sound [] _ _ typed) as [[bound [member _]] _].
  refine (env_model_cons univs retro kn (ConstantDecl cb) rest _ w0 eq_refl fresh hm _).
  split; [exact ud|]. split; [exact scope|]. split.
  - intros b e. rw value in e. injection e as <-. exact bound.
  - split; [intros k eq; rw noquot in eq; discriminate|].
    split; constructor.
    + intro eq. rw noquot in eq. discriminate.
    + intros v valid. unfold const_val. rw value.
      exact (member v (fun _ => ∅) valid ttS).
Qed.

(** ** The direct route with a second guard (run 292)

    [env_model_wf_nestedc] with constants checked by a second guard
    [other].  The environment is [top ++ bottom]: [bottom] satisfies the
    hypotheses of [env_model_wf_nestedc] under the base guard (a
    [GuardShape], the structural guard); [top] holds definitions only (no
    inductive block, no axiom), each typed under [other] over the
    declarations below it ([on_global_decls] at [other] of the whole
    environment).  [other] rejects cofixpoints and has the guard facts at
    every model ([guard_solutions_at]).

    Why the inductive blocks are in [bottom]: the interpretation of a
    block ([positivity_sound], [GMB.block_ok_of]) uses the soundness of
    typing at the guard of its [on_inductive] and the well-formedness of
    the declarations below it at that guard, and solves the fixpoints of
    the block's arities extension through [GuardShape]
    ([ModelGlobal.GM], [shape_prems]).  A block declared above a constant
    that only [other] accepts has no well-formed prefix at the base
    guard. *)
Theorem env_model_wf_nestedc_guard (other : GuardChecker) {cf : checker_flags} {base : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} {psh : PositivityShape}
    (P : global_declarations -> term -> Prop) univs retro top bottom :
  retro = Retroknowledge.empty ->
  (forall Σr φ T s, env_model Σr -> wf Σr -> P Σr.(declarations) T ->
     (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_ok Σr φ T) ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro bottom ->
  cont_okbA (valtC (snd univs)) (Some (snd univs)) bottom -> nested_env_okcb (snd univs) bottom ->
  axioms_ok P bottom ->
  Forall is_definition top ->
  on_global_decls (lift_typing (@typing cf other)) univs retro (top ++ bottom) ->
  (forall Σ Γ defs, @cofix_guard other Σ Γ defs -> False) ->
  guard_solutions_at other ->
  env_model (mk_global_env univs (top ++ bottom) retro).
Proof.
  intros hretro hval hu hbot hc hn hax hdef htop hcof hgs.
  induction top as [|[kn d] top IH]; cbn [app].
  { exact (@env_model_wf_nestedc cf base pc pst gcc gsh psh P univs retro bottom hretro hval hu hbot hc hn hax). }
  apply List.Forall_cons_iff in hdef as [yes more].
  inversion htop as [|? ? ? prev data]; subst.
  have hm := IH more prev.
  destruct d as [cb|mdecl]; [|destruct yes].
  unfold is_definition in yes. cbn [snd] in yes.
  destruct (cst_body cb) as [body|] eqn:value; [|destruct yes].
  exact (definition_step other univs _ (top ++ bottom) kn cb body hu hcof hgs hm
    (kn_fresh _ _ _ _ _ _ data) (on_udecl_udecl _ _ _ _ _ _ data) (on_global_decl_d _ _ _ _ _ _ data) value).
Qed.
End NestedGuardDirectCore.
