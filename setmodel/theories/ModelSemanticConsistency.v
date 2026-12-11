(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelSemanticSound
  ModelSemanticAxioms ModelAxiomDefinitions.
From MetaRocq.Recursion.Specification Require Import ModelPositivitySpecification.

(** Consistency depends on semantic model contracts, independently of the
    positivity and guard algorithms that supply their instances. *)
Module ModelSemanticConsistency (Z : IZFU) (C : ChoiceOp Z).
Import Z.
Module Axioms := ModelSemanticAxioms.ModelSemanticAxioms Z C.
Module Import M := Axioms.Model.
Import L.

Section Conditions.
Context {cf : checker_flags} {gc : GuardChecker}.
Context {pc : PositivityCriterion} {pst : @PositivityStable pc}.
Context (operations : InductiveModelOperations).
Context {guard_model : GuardModelSpecification gc pc operations}.

(** A closed proof of [forall P : s, P] would inhabit the empty set. *)
Lemma consistency_of_model (Σ : global_env_ext) na s t :
  env_model operations Σ.1 -> wf_ext Σ -> model_inductive_restrictions Σ.1 ->
  Sort.is_propositional s = true ->
  Σ ;;; [] |- t : tProd na (Sort.super s) s (tSort s) (tRel 0) -> False.
Proof.
  destruct Σ as [Σ φ]. intros modeled [formed universes] restricted propositional typed.
  destruct (sound_in operations Σ φ modeled formed restricted) as [sound _].
  destruct (sound [] _ _ typed) as [_ [membership]].
  destruct universes as [[_ [_ [v valid]]]].
  pose proof (membership v (fun _ => ∅) valid ttS) as member.
  cbn in member. rw propositional in member.
  assert (empty_sort : ∅ ∈ interp_sort v s).
  { rw interp_sort_prop; [exact propositional|]. apply empty_in_power. }
  pose proof (propPi_app _ _ _ ∅ member empty_sort) as impossible.
  cbn in impossible. destruct (ZFinempty _ impossible).
Qed.

(** Constructor-free inductive types have no closed inhabitants. *)
Lemma empty_inductive_of_model (Σ : global_env_ext) ind u args t mib component :
  env_model operations Σ.1 -> wf_ext Σ -> model_inductive_restrictions Σ.1 ->
  declared_inductive Σ.1 ind mib component -> component.(ind_ctors) = [] ->
  Σ ;;; [] |- t : tInd ind u args -> False.
Proof.
  destruct Σ as [Σ φ]. intros modeled [formed universes] restricted declared empty typed.
  destruct (sound_in operations Σ φ modeled formed restricted) as [sound _].
  destruct (sound [] _ _ typed) as [_ [membership]].
  destruct universes as [[_ [_ [v valid]]]].
  enough (impossible : FalseS) by destruct impossible.
  pose proof (membership v (fun _ => ∅) valid ttS) as member. cbn in member.
  destruct (em_noctors operations Σ modeled ind mib component u v _ _ declared empty member)
    as [impossible]. exact impossible.
Qed.

(** Split declaration formation at an arbitrary declared name. *)
Lemma declaration_prefix univs retro pre kn d rest :
  on_global_decls (lift_typing typing) univs retro (pre ++ (kn, d) :: rest) ->
  on_global_decls (lift_typing typing) univs retro rest ×
  on_global_decls_data (lift_typing typing) univs retro rest kn d.
Proof.
  induction pre as [|[kn' d'] pre IH]; cbn; intros formed; inversion formed; subst;
    [split; assumption|exact (IH X)].
Qed.

(** A model for the declarations preceding each constant suffices to show
    that its declared type contains a semantic value. *)
Lemma constant_sem (Σ : global_env) kn cb :
  Σ.(retroknowledge) = Retroknowledge.empty -> wf Σ ->
  model_inductive_restrictions Σ -> Environment.axioms_valid operations Σ ->
  (forall pre rest, Σ.(declarations) = pre ++ (kn, ConstantDecl cb) :: rest ->
    env_model operations (mk_global_env Σ.(universes) rest Σ.(retroknowledge))) ->
  In (kn, ConstantDecl cb) Σ.(declarations) ->
  exists pre rest,
    Σ.(declarations) = pre ++ (kn, ConstantDecl cb) :: rest /\
    exists v,
      satisfies v (global_ext_constraints
        (mk_global_env Σ.(universes) rest Σ.(retroknowledge), cb.(cst_universes))) /\
      Box (exS ZFSet (fun x => x ∈ interp (genv_of operations rest) v (fun _ => ∅) cb.(cst_type))).
Proof.
  destruct Σ as [univs decls retro]; cbn.
  intros no_retro [universes formed] restricted axioms modeled declared.
  destruct (in_split _ _ declared) as [pre [rest split]]. subst decls.
  destruct (declaration_prefix univs retro pre kn (ConstantDecl cb) rest formed)
    as [prefix_formed checked].
  pose proof (on_udecl_udecl _ _ _ _ _ _ checked) as local_universes.
  pose proof (on_global_decl_d _ _ _ _ _ _ checked) as declaration.
  cbn in local_universes, declaration.
  have prefix_wf : wf (mk_global_env univs rest retro) by (split; assumption).
  specialize (modeled pre rest eq_refl).
  have prefix_restricted : model_inductive_restrictions (mk_global_env univs rest retro).
  { unfold model_inductive_restrictions in *. cbn in *.
    apply All_app in restricted as [_ restricted]. inversion restricted. assumption. }
  destruct (sound_in operations _ cb.(cst_universes) modeled prefix_wf prefix_restricted) as [sound _].
  destruct local_universes as [_ [_ [v valid]]].
  exists pre, rest. split; [reflexivity|]. exists v. split; [exact valid|]. constructor.
  unfold on_constant_decl in declaration.
  destruct declaration as [[body_typed [s [type_typed _]]] [quotient]].
  cbn in body_typed, type_typed.
  destruct (cst_body cb) as [body|] eqn:body_value.
  - destruct (sound [] _ _ body_typed) as [_ [member]].
    exact (exS_intro _ _ _ (member v (fun _ => ∅) valid ttS)).
  - destruct (cst_quot cb) as [k|] eqn:quotient_value.
    + unfold on_quot_decl in quotient. rw quotient_value in quotient.
      destruct quotient as [_ [_ [schema _]]].
      change (quot_schema retro k = Some cb.(cst_type)) in schema.
      rw no_retro in schema. destruct k; discriminate schema.
    + exact (exS_intro _ _ _ (axioms pre kn cb rest eq_refl body_value quotient_value v valid)).
Qed.

Lemma forall_P_P_empty g v na sA sB s x :
  Sort.is_propositional s = true ->
  x ∈ interp g v (fun _ => ∅) (tProd na sA sB (tSort s) (tRel 0)) -> FalseS.
Proof.
  intros propositional member. cbn in member.
  assert (empty_sort : ∅ ∈ interp_sort v s).
  { rw interp_sort_prop; [exact propositional|]. apply empty_in_power. }
  destruct (Sort.is_propositional sB).
  - pose proof (propPi_app _ _ _ ∅ member empty_sort) as impossible.
    cbn in impossible. destruct (ZFinempty _ impossible).
  - pose proof (app_in_pi _ _ _ _ ∅ member empty_sort) as impossible.
    cbn in impossible. destruct (ZFinempty _ impossible).
Qed.

(** The checker-facing result concerns constant declarations, so its
    hypotheses certify the interpretation of each preceding environment. *)
Lemma wf_env_no_forall_P_P_of_models (Σ : global_env) :
  Σ.(retroknowledge) = Retroknowledge.empty -> wf Σ ->
  model_inductive_restrictions Σ -> Environment.axioms_valid operations Σ ->
  (forall pre kn cb rest, Σ.(declarations) = pre ++ (kn, ConstantDecl cb) :: rest ->
    env_model operations (mk_global_env Σ.(universes) rest Σ.(retroknowledge))) ->
  forall kn cb na sA sB s, In (kn, ConstantDecl cb) Σ.(declarations) ->
  Sort.is_propositional s = true ->
  cb.(cst_type) = tProd na sA sB (tSort s) (tRel 0) -> False.
Proof.
  intros no_retro formed restricted axioms modeled kn cb na sA sB s declared propositional type_value.
  destruct (constant_sem Σ kn cb no_retro formed restricted axioms
    (fun pre rest => modeled pre kn cb rest) declared)
    as [pre [rest [_ [v [_ [inhabited]]]]]].
  rw type_value in inhabited.
  enough (impossible : FalseS) by destruct impossible.
  destruct inhabited as [x member].
  exact (forall_P_P_empty _ v na sA sB s x propositional member).
Qed.

Lemma g_ind_undeclared (decls : global_declarations) ind u v args :
  lookup_global decls ind.(inductive_mind) = None ->
  (genv_of operations decls).(g_ind) ind u v args = ∅.
Proof.
  induction decls as [|[kn [cb|mib]] rest IH]; cbn; [reflexivity|..].
  - destruct (eqb_spec ind.(inductive_mind) kn); [discriminate|exact IH].
  - unfold Environment.extend_inductive_environment. cbn.
    destruct (eqb_spec ind.(inductive_mind) kn); [discriminate|exact IH].
Qed.

Lemma wf_env_no_empty_constant_of_models (Σ : global_env) :
  Σ.(retroknowledge) = Retroknowledge.empty -> wf Σ ->
  model_inductive_restrictions Σ -> Environment.axioms_valid operations Σ ->
  (forall pre kn cb rest, Σ.(declarations) = pre ++ (kn, ConstantDecl cb) :: rest ->
    env_model operations (mk_global_env Σ.(universes) rest Σ.(retroknowledge))) ->
  forall kn cb ind u args mib component,
  In (kn, ConstantDecl cb) Σ.(declarations) ->
  declared_inductive Σ ind mib component -> component.(ind_ctors) = [] ->
  cb.(cst_type) = tInd ind u args -> False.
Proof.
  intros no_retro formed restricted axioms modeled kn cb ind u args mib component declared block empty type_value.
  destruct (constant_sem Σ kn cb no_retro formed restricted axioms
    (fun pre rest => modeled pre kn cb rest) declared)
    as [pre [rest [split [v [_ [inhabited]]]]]].
  rw type_value in inhabited.
  enough (impossible : FalseS) by destruct impossible.
  destruct inhabited as [x member]. cbn in member.
  destruct (lookup_global rest ind.(inductive_mind)) as [declaration|] eqn:lookup.
  - have unique_names : NoDup (map fst Σ.(declarations))
      by exact (NoDup_on_global_decls _ _ _ _ formed.2).
    have in_rest := lookup_global_Some_if_In _ _ _ lookup.
    have in_all : In (ind.(inductive_mind), declaration) Σ.(declarations).
    { rw split. apply in_or_app. right. right. exact in_rest. }
    have same : declaration = InductiveDecl mib.
    { pose proof (lookup_global_Some_iff_In_NoDup Σ.(declarations) ind.(inductive_mind) declaration unique_names) as agreement.
      have first := proj1 agreement in_all.
      have second := proj1 (lookup_global_Some_iff_In_NoDup Σ.(declarations) ind.(inductive_mind) (InductiveDecl mib) unique_names) (proj1 block).
      congruence. }
    subst declaration.
    have prefix_declared : declared_inductive (mk_global_env Σ.(universes) rest Σ.(retroknowledge)) ind mib component
      by (split; [exact in_rest|exact (proj2 block)]).
    destruct (em_noctors operations _ (modeled pre kn cb rest split) ind mib component _ v _ _
      prefix_declared empty member) as [impossible]. exact impossible.
  - rw (g_ind_undeclared _ ind _ v _ lookup) in member.
    destruct (ZFinempty _ member).
Qed.

Context {positivity : Positivity.PositivityModelSpecification pc operations}.

(** Every accepted model instance yields consistency under the explicitly
    stated model restrictions and semantic validity of user axioms. *)
Lemma consistency_gen (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  wf_ext Σ -> model_inductive_restrictions Σ.1 ->
  Environment.axioms_valid operations Σ.1 ->
  Sort.is_propositional s = true ->
  Σ ;;; [] |- t : tProd na (Sort.super s) s (tSort s) (tRel 0) -> False.
Proof.
  intros no_retro formed restricted axioms propositional typed.
  refine (consistency_of_model Σ na s t _ formed restricted propositional typed).
  exact (env_model_wf operations Σ.1 no_retro (fst formed) restricted axioms).
Qed.

(** Specialise the propositional target without selecting checker flags. *)
Definition sprop_consistency Σ na t no_retro formed restricted axioms typed :=
  consistency_gen Σ na sSProp t no_retro formed restricted axioms eq_refl typed.

Definition prop_consistency Σ na t no_retro formed restricted axioms typed :=
  consistency_gen Σ na sProp t no_retro formed restricted axioms eq_refl typed.

Lemma empty_inductive_gen (Σ : global_env_ext) ind u args t mib component :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  wf_ext Σ -> model_inductive_restrictions Σ.1 ->
  Environment.axioms_valid operations Σ.1 ->
  declared_inductive Σ.1 ind mib component -> component.(ind_ctors) = [] ->
  Σ ;;; [] |- t : tInd ind u args -> False.
Proof.
  intros no_retro formed restricted axioms declared empty typed.
  refine (empty_inductive_of_model Σ ind u args t mib component _ formed restricted declared empty typed).
  exact (env_model_wf operations Σ.1 no_retro (fst formed) restricted axioms).
Qed.

Lemma prefix_models (Σ : global_env) :
  Σ.(retroknowledge) = Retroknowledge.empty -> wf Σ ->
  model_inductive_restrictions Σ -> Environment.axioms_valid operations Σ ->
  forall pre kn cb rest, Σ.(declarations) = pre ++ (kn, ConstantDecl cb) :: rest ->
    env_model operations (mk_global_env Σ.(universes) rest Σ.(retroknowledge)).
Proof.
  destruct Σ as [univs decls retro]. cbn.
  intros no_retro [universes formed] restricted axioms pre kn cb rest split.
  have formed' : on_global_decls (lift_typing typing) univs retro (pre ++ (kn, ConstantDecl cb) :: rest).
  { now rw -split. }
  have prefix_formed := fst (declaration_prefix univs retro pre kn (ConstantDecl cb) rest formed').
  apply (env_model_wf operations (mk_global_env univs rest retro) no_retro).
  - split; assumption.
  - unfold model_inductive_restrictions in *. cbn in *. rw split in restricted.
    apply All_app in restricted as [_ restricted]. inversion restricted. assumption.
  - intros before name declaration tail before_split empty noquot v valid.
    cbn in before_split.
    apply (axioms (pre ++ (kn, ConstantDecl cb) :: before) name declaration tail).
    + cbn. rw split before_split. rw -app_assoc. reflexivity.
    + exact empty.
    + exact noquot.
    + exact valid.
Qed.

Lemma wf_env_no_forall_P_P_gen (Σ : global_env) :
  Σ.(retroknowledge) = Retroknowledge.empty -> wf Σ ->
  model_inductive_restrictions Σ -> Environment.axioms_valid operations Σ ->
  forall kn cb na sA sB s, In (kn, ConstantDecl cb) Σ.(declarations) ->
  Sort.is_propositional s = true ->
  cb.(cst_type) = tProd na sA sB (tSort s) (tRel 0) -> False.
Proof.
  intros no_retro formed restricted axioms.
  exact (wf_env_no_forall_P_P_of_models Σ no_retro formed restricted axioms
    (prefix_models Σ no_retro formed restricted axioms)).
Qed.

Lemma wf_env_no_empty_constant_gen (Σ : global_env) :
  Σ.(retroknowledge) = Retroknowledge.empty -> wf Σ ->
  model_inductive_restrictions Σ -> Environment.axioms_valid operations Σ ->
  forall kn cb ind u args mib component,
  In (kn, ConstantDecl cb) Σ.(declarations) ->
  declared_inductive Σ ind mib component -> component.(ind_ctors) = [] ->
  cb.(cst_type) = tInd ind u args -> False.
Proof.
  intros no_retro formed restricted axioms.
  exact (wf_env_no_empty_constant_of_models Σ no_retro formed restricted axioms
    (prefix_models Σ no_retro formed restricted axioms)).
Qed.

(** With no user axioms, their semantic validity has no obligations. *)
Lemma axiom_free_axioms_valid (Σ : global_env) :
  axiom_free Σ -> Environment.axioms_valid operations Σ.
Proof.
  intros free pre kn cb rest declarations body quotient v constraints.
  unfold axiom_free in free. rw declarations in free.
  apply Forall_app in free as [_ free]. inversion free as [|declaration tail valid rest_valid]; subst.
  cbn in valid. destruct (valid quotient body).
Qed.

Lemma consistency_axiom_free (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty -> wf_ext Σ ->
  model_inductive_restrictions Σ.1 -> axiom_free Σ.1 ->
  Sort.is_propositional s = true ->
  Σ ;;; [] |- t : tProd na (Sort.super s) s (tSort s) (tRel 0) -> False.
Proof.
  intros no_retro formed restricted free.
  exact (consistency_gen Σ na s t no_retro formed restricted (axiom_free_axioms_valid Σ.1 free)).
Qed.

Lemma empty_inductive_axiom_free (Σ : global_env_ext) ind u args t mib component :
  Σ.1.(retroknowledge) = Retroknowledge.empty -> wf_ext Σ ->
  model_inductive_restrictions Σ.1 -> axiom_free Σ.1 ->
  declared_inductive Σ.1 ind mib component -> component.(ind_ctors) = [] ->
  Σ ;;; [] |- t : tInd ind u args -> False.
Proof.
  intros no_retro formed restricted free.
  exact (empty_inductive_gen Σ ind u args t mib component no_retro formed restricted
    (axiom_free_axioms_valid Σ.1 free)).
Qed.

(** The proved logical-axiom schemes are sound for every certified model;
    excluded middle and choice remain explicit semantic assumptions. *)
Lemma consistency_safe_axioms em ac
    (hem : em = true -> Axioms.em_hyp) (hac : ac = true -> Axioms.ac_hyp)
    (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty -> wf_ext Σ ->
  model_inductive_restrictions Σ.1 -> safe_axioms_decls em ac Σ.1.(declarations) ->
  Sort.is_propositional s = true ->
  Σ ;;; [] |- t : tProd na (Sort.super s) s (tSort s) (tRel 0) -> False.
Proof.
  intros no_retro formed restricted safe.
  refine (consistency_gen Σ na s t no_retro formed restricted _).
  exact (Axioms.safe_axioms_valid (pst := pst) (guard_model := guard_model)
    (positivity := positivity) operations em ac hem hac Σ.1 no_retro (fst formed) restricted safe).
Qed.

Lemma empty_inductive_safe_axioms em ac
    (hem : em = true -> Axioms.em_hyp) (hac : ac = true -> Axioms.ac_hyp)
    (Σ : global_env_ext) ind u args t mib component :
  Σ.1.(retroknowledge) = Retroknowledge.empty -> wf_ext Σ ->
  model_inductive_restrictions Σ.1 -> safe_axioms_decls em ac Σ.1.(declarations) ->
  declared_inductive Σ.1 ind mib component -> component.(ind_ctors) = [] ->
  Σ ;;; [] |- t : tInd ind u args -> False.
Proof.
  intros no_retro formed restricted safe.
  refine (empty_inductive_gen Σ ind u args t mib component no_retro formed restricted _).
  exact (Axioms.safe_axioms_valid (pst := pst) (guard_model := guard_model)
    (positivity := positivity) operations em ac hem hac Σ.1 no_retro (fst formed) restricted safe).
Qed.

Lemma wf_env_no_forall_P_P_safe_axioms em ac
    (hem : em = true -> Axioms.em_hyp) (hac : ac = true -> Axioms.ac_hyp)
    (Σ : global_env) :
  Σ.(retroknowledge) = Retroknowledge.empty -> wf Σ ->
  model_inductive_restrictions Σ -> safe_axioms_decls em ac Σ.(declarations) ->
  forall kn cb na sA sB s, In (kn, ConstantDecl cb) Σ.(declarations) ->
  Sort.is_propositional s = true ->
  cb.(cst_type) = tProd na sA sB (tSort s) (tRel 0) -> False.
Proof.
  intros no_retro formed restricted safe.
  refine (wf_env_no_forall_P_P_gen Σ no_retro formed restricted _).
  exact (Axioms.safe_axioms_valid (pst := pst) (guard_model := guard_model)
    (positivity := positivity) operations em ac hem hac Σ no_retro formed restricted safe).
Qed.

Lemma wf_env_no_empty_constant_safe_axioms em ac
    (hem : em = true -> Axioms.em_hyp) (hac : ac = true -> Axioms.ac_hyp)
    (Σ : global_env) :
  Σ.(retroknowledge) = Retroknowledge.empty -> wf Σ ->
  model_inductive_restrictions Σ -> safe_axioms_decls em ac Σ.(declarations) ->
  forall kn cb ind u args mib component, In (kn, ConstantDecl cb) Σ.(declarations) ->
  declared_inductive Σ ind mib component -> component.(ind_ctors) = [] ->
  cb.(cst_type) = tInd ind u args -> False.
Proof.
  intros no_retro formed restricted safe.
  refine (wf_env_no_empty_constant_gen Σ no_retro formed restricted _).
  exact (Axioms.safe_axioms_valid (pst := pst) (guard_model := guard_model)
    (positivity := positivity) operations em ac hem hac Σ no_retro formed restricted safe).
Qed.

End Conditions.
End ModelSemanticConsistency.
