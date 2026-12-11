(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInductive.
From MetaRocq.SetModel Require ModelSound.
Import PCUICEnvironment.

(** Interpretation of declarations, parameterised by inductive carriers.
    This module selects no positivity criterion or guard implementation. *)
Module ModelEnvironment (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelInductive.ModelInductive Z.
Module Sound := ModelSound.ModelSound Z.
Import L.

Definition const_val (g : genv) (v : valuation) (cb : constant_body) : ZFSet :=
  match cb.(cst_body) with
  | Some b => interp g v (fun _ => ∅) b
  | None =>
    match cb.(cst_quot) with
    | Some k => Sound.quot_val g v k cb.(cst_type)
    | None => ZFchoice (interp g v (fun _ => ∅) cb.(cst_type))
    end
  end.

Definition const_of (g : genv) (kn : kername) (cb : constant_body) :
    kername -> Instance.t -> valuation -> ZFSet :=
  fun c u v => if c == kn then const_val g (subst_instance_valuation u v) cb else g.(g_const) c u v.

Fixpoint genv_of_with (operations : InductiveModelOperations) (decls : global_declarations) : genv :=
  match decls with
  | [] => mk_genv (fun _ _ _ => ∅) (fun _ _ _ _ => ∅) (fun _ _ _ _ _ => ∅) (fun _ _ _ _ _ _ => [])
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_of_with operations rest in
    mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl mdecl) :: rest =>
    let g := genv_of_with operations rest in
    extend_inductive_environment operations g kn mdecl
  end.

Section Extension.
Context (operations : InductiveModelOperations).
Let genv_of := genv_of_with operations.

Lemma genv_of_fresh kn d rest c u v :
  c <> kn -> (genv_of ((kn, d) :: rest)).(g_const) c u v = (genv_of rest).(g_const) c u v.
Proof.
  intros hc. destruct d; cbn; [|reflexivity].
  unfold const_of. destruct (eqb_spec c kn); [contradiction|reflexivity].
Qed.

Lemma genv_of_head kn cb rest u v :
  (genv_of ((kn, ConstantDecl cb) :: rest)).(g_const) kn u v =
  const_val (genv_of rest) (subst_instance_valuation u v) cb.
Proof. cbn. unfold const_of. now rw eqb_refl. Qed.

Lemma declared_name_fresh univs retro kn rest c :
  fresh_global kn rest -> declared_name (mk_global_env univs rest retro) c -> c <> kn.
Proof.
  intros hfresh hc ->. unfold declared_name in hc. cbn in hc.
  apply existsb_exists in hc. destruct hc as [[c d] [hin e]]. cbn in e.
  apply eqb_eq in e. subst c.
  unfold fresh_global in hfresh. rw Forall_forall in hfresh.
  exact (hfresh _ hin eq_refl).
Qed.

(** The interpretation of the declarations before a fresh one agrees with
    the extended one on the names declared before it. *)
Lemma genv_agree_fresh univs retro kn d rest :
  fresh_global kn rest ->
  genv_agree (declared_name (mk_global_env univs rest retro)) (genv_of ((kn, d) :: rest)) (genv_of rest).
Proof.
  intros hfresh.
  have fr : forall c, declared_name (mk_global_env univs rest retro) c -> (c == kn) = false.
  { intros c hc. destruct (eqb_spec c kn) as [e|]; [|reflexivity].
    exfalso. exact (declared_name_fresh univs retro kn rest c hfresh hc e). }
  destruct d as [cb|mdecl]; (split; [|split; [|split]]); cbn; try (intros; reflexivity).
  - intros c u v hc. unfold const_of. now rw (fr c hc).
  - intros ind u v args hc. unfold extend_inductive_environment. cbn. now rw (fr _ hc).
  - intros ind k u v args hc. unfold ctor_of. now rw (fr _ hc).
  - intros ind k u v pv cv hc. unfold branch_of. now rw (fr _ hc).
Qed.

(** The interpretation of a term over the declarations before a fresh one
    does not see it. *)
Lemma interp_genv_fresh univs retro kn d rest v γ k t :
  fresh_global kn rest ->
  wfm (declared_name (mk_global_env univs rest retro)) k t ->
  interp (genv_of ((kn, d) :: rest)) v γ t ≡ interp (genv_of rest) v γ t.
Proof.
  intros hfresh ht. exact (interp_genv _ _ _ k _ _ _ ht (genv_agree_fresh univs retro kn d rest hfresh)).
Qed.

Lemma declared_cons_inv univs retro kn d rest c cb :
  fresh_global kn rest ->
  declared_constant (mk_global_env univs ((kn, d) :: rest) retro) c cb ->
  (c = kn /\ d = ConstantDecl cb) \/
  (c <> kn /\ declared_constant (mk_global_env univs rest retro) c cb).
Proof.
  intros hfresh [e|hin].
  - left. injection e as -> ->. now split.
  - right. split; [|exact hin].
    intros ->. unfold fresh_global in hfresh. rw Forall_forall in hfresh.
    exact (hfresh _ hin eq_refl).
Qed.

Lemma declared_name_cons univs retro kn d rest c :
  declared_name (mk_global_env univs rest retro) c ->
  declared_name (mk_global_env univs ((kn, d) :: rest) retro) c.
Proof. unfold declared_name. cbn. intros ->. now rw orb_true_r. Qed.


End Extension.

(** User axioms must denote inhabitants of their declared types. The
    interpretation of a declaration is read in its preceding environment. *)
Definition axioms_valid (operations : InductiveModelOperations) (Σ : global_env) : SProp :=
  forall pre kn cb rest,
    Σ.(declarations) = pre ++ (kn, ConstantDecl cb) :: rest ->
    cb.(cst_body) = None -> cb.(cst_quot) = None ->
    forall v, satisfies v (global_ext_constraints
      (mk_global_env Σ.(universes) rest Σ.(retroknowledge), cb.(cst_universes))) ->
    const_val (genv_of_with operations rest) v cb ∈
      interp (genv_of_with operations rest) v (fun _ => ∅) cb.(cst_type).

(** Validity of user axioms is inherited by a preceding environment. *)
Lemma axioms_valid_tail operations univs retro kn d rest :
  axioms_valid operations (mk_global_env univs ((kn, d) :: rest) retro) ->
  axioms_valid operations (mk_global_env univs rest retro).
Proof.
  intros valid pre c cb suffix declarations body quotient v constraints.
  apply (valid ((kn, d) :: pre) c cb suffix); try assumption.
  cbn in declarations |- *. now rewrite declarations.
Qed.

End ModelEnvironment.
