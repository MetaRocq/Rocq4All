(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICTyping PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetTheory ConsistencySpec NestedMutualSyntaxTests NestedMvpCompileTests
  NestedMvpTarget NestedMvpInfer ModelNestedEnv ModelNestedEnvTests NestedDirectConsistency SupportedDec.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualDeclarations NestedMutualDeclarationsTests
  NestedRepeatedSpecializationTests.
From MetaRocq.Utils Require Import bytestring.

(** * Run 311: environments separating the old gate from the direct gate

    Each witness [Σ] below has [T.E.mvp_env_okb Σ.(declarations) = true]
    and [D.direct_okb Σ = false], by [vm_compute].  In both, the failing
    conjunct is [nested_env_okcb] at the source block, and inside it
    [nested_okcb] (more precisely [vblock_okb]): the container is not
    registered by [cs_ofA (valtC φ)], whose entries are only
    [nested_mutual] and [nmc_list].  [cont_okbA], [supported_declb] and
    [sprop_elim_proofsb] all hold.

    - [pftree_Σ] (question Q1(c), closed mode [mvp_nested_okb]; a
      dependent codomain under a product):
      [pfbox (P : nat -> Type0) : Type0 := mk (f : forall n : nat, P n)],
      [Tree := leaf | node (b : pfbox (fun _ : nat => Tree))].  The
      parameter is higher order and the field is a product whose codomain
      applies it to the bound variable; [pbox] (the field [P n] without
      the product) is registered.
    - [mrtree_Σ] (question Q2, capture mode [mvp_nested_cap_okb]; the
      closed mode rejects it), a container field that is a beta-redex:
      [mrbox (P : Type0) : Type0 := mrx (n m : nat) (p : (fun _ _ : nat => P) n m)],
      [Tree := leaf | node (b : mrbox Tree)].

    The Rocq kernel accepts both (module [Native]).

    Run 312: [pfbox] is now registered (the [qviewF] field view of the
    generic family container), so [pftree_Σ] is accepted by the direct
    gate and has a model ([pftree_Σ_model]); the facts above about it are
    flipped accordingly.

    Run 313: [mrbox] is now registered (the β-redex field kind [βb bkb]
    is accepted at the top level of the registration kind [regkb]), so
    [mrtree_Σ] is accepted by the direct gate and has a model
    ([mrtree_Σ_model]); the direct-gate facts about it are flipped, the
    old-gate facts are kept. *)

#[local] Existing Instance NestedMvpInfer.mvp_orc_none.

#[local] Set Warnings "-register-all".
Module Native.
  Inductive pfbox (P : nat -> Type) : Type := mk : (forall n : nat, P n) -> pfbox P.
  Inductive PTree : Type := pleaf : PTree | pnode : pfbox (fun _ : nat => PTree) -> PTree.
  Inductive mrbox (P : Type) : Type := mrx : forall n m : nat, (fun _ _ : nat => P) n m -> mrbox P.
  Inductive MTree : Type := mleaf : MTree | mnode : mrbox MTree -> MTree.
  Inductive pp2box (A : Type) : Type := pp2 : (nat -> nat -> A) -> pp2box A.
  Inductive P2Tree : Type := p2leaf : P2Tree | p2node : pp2box P2Tree -> P2Tree.
End Native.

(** Run 314 (T1): [pp2box (A : Type0) : Type0 := pp2 (f : nat -> nat -> A)],
    [Tree := leaf | node (b : pp2box Tree)].  A container field made of two
    products with closed domains: the old closed mode accepts it, the
    direct gate does not register [pp2box] (the field views [fview] and
    [pviewF] take exactly one product). *)
Definition r314_V name ctors := {| nbv_name := name; nbv_captures := []; nbv_indices := []; nbv_sort := Sort.type0;
    nbv_elimination := IntoAny; nbv_relevance := Relevant; nbv_constructors := ctors |}.
Definition r314_arg t rest := ncv_argument nm_name Sort.type0 Sort.type0 (nfv_constant t) rest.
Definition r314_pi t := tProd nm_name Sort.type0 Sort.type0 nmc_nat t.
Definition pp2box_name : kername := (MPfile [], "pp2box").
Definition pp2box_block :=
  nested_declaration_block pp2box_name Monomorphic_ctx [nmd_parameter]
    [r314_V "pp2box" [("pp2", r314_arg (r314_pi (r314_pi (tRel 2))) (ncv_result [tRel 1]))]] [].
Definition pp2tree_block :=
  nested_declaration_block nm_source Monomorphic_ctx []
    [r314_V "Tree" [("leaf", ncv_result []);
                    ("node", r314_arg (tInd (mkInd pp2box_name 0) [] [nrs_tree]) (ncv_result []))]] [].
Definition pp2box_env := (pp2box_name, InductiveDecl pp2box_block) :: nmc_mix_env.

(** Q3: on the old nested disjuncts, [mvp_source_shapeb] (a conjunct of
    [mvp_nested_block_checksb]) already gives [sprop_elim_proofsb]. *)
Lemma mvp_source_shapeb_sprop_elim md : mvp_source_shapeb md = true -> sprop_elim_proofsb md = true.
Proof.
  unfold mvp_source_shapeb, sprop_elim_proofsb.
  induction (ind_bodies md) as [|b bs IH]; cbn; [reflexivity|].
  intros h. apply andb_prop in h as [hb hbs]. apply andb_prop in hb as [hp _].
  rewrite (IH hbs). destruct (ind_sort b); cbn in hp |- *; try discriminate;
    destruct (ind_kelim b) as [[]|]; reflexivity.
Qed.

Module GateGapWitnesses (Import Z : IZFU) (Import C : ChoiceOp Z).
Module T := ModelNestedEnvTests.ModelNestedEnvTests Z C.
Module D := NestedDirectConsistency.NestedDirectConsistencyCore Z C.

Definition pftree_Σ : global_env :=
  {| universes := ContextSet.empty;
     declarations := (nm_source, InductiveDecl pftree_block) :: pfbox_env;
     retroknowledge := Retroknowledge.empty |}.

Example pftree_Σ_old_gate : T.E.mvp_env_okb pftree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.

Example pftree_Σ_closed_mode : T.E.mvp_nested_okb pfbox_env nm_source pftree_block = true.
Proof. vm_compute. reflexivity. Qed.

Example pftree_Σ_direct_gate : D.direct_okb pftree_Σ = true.
Proof. vm_compute. reflexivity. Qed.

Example pftree_Σ_cont : D.cont_okbA (D.valtC pftree_Σ.(universes).2) (Some pftree_Σ.(universes).2) pftree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.

Example pftree_Σ_nested_env : D.nested_env_okcb pftree_Σ.(universes).2 pftree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.

Example pftree_Σ_rest : D.nested_env_okcb pftree_Σ.(universes).2 pfbox_env = true.
Proof. vm_compute. reflexivity. Qed.

Example pftree_Σ_head :
  (supported_declb nm_source pftree_block, sprop_elim_proofsb pftree_block,
   plain_positivityb nm_source pftree_block, D.nested_okcb pftree_Σ.(universes).2 pfbox_env nm_source pftree_block)
  = (true, true, false, true).
Proof. vm_compute. reflexivity. Qed.

Example pftree_Σ_registered :
  map D.ce_kn (D.cs_ofA (D.valtC pftree_Σ.(universes).2) (Some pftree_Σ.(universes).2) pfbox_env)
  = [pfbox_name; nm_target; nmc_list_name].
Proof. vm_compute. reflexivity. Qed.

Example pftree_Σ_axiom_free : axiom_free pftree_Σ.
Proof. repeat constructor. Qed.

Example pftree_Σ_retro : pftree_Σ.(retroknowledge) = Retroknowledge.empty.
Proof. reflexivity. Qed.

(** Run 312: [pfbox] is registered (field view [qviewF] of the generic
    family container), so the direct gate accepts [pftree_Σ] and
    [env_model] follows from [direct_model] under [wf_ext] alone. *)
Lemma pftree_Σ_model {cf : checker_flags} univs :
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker (pftree_Σ, univs) ->
  D.env_model pftree_Σ.
Proof.
  intros h. exact (D.direct_model (pftree_Σ, univs) pftree_Σ_retro h pftree_Σ_axiom_free pftree_Σ_direct_gate).
Qed.

Definition mrtree_Σ : global_env :=
  {| universes := ContextSet.empty;
     declarations := (nm_source, InductiveDecl mrtree_block) :: mrbox_env;
     retroknowledge := Retroknowledge.empty |}.

Example mrtree_Σ_old_gate : T.E.mvp_env_okb mrtree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.

Example mrtree_Σ_capture_mode :
  (T.E.mvp_nested_okb mrbox_env nm_source mrtree_block, T.E.mvp_nested_cap_okb mrbox_env nm_source mrtree_block)
  = (false, true).
Proof. vm_compute. reflexivity. Qed.

Example mrtree_Σ_direct_gate : D.direct_okb mrtree_Σ = true.
Proof. vm_compute. reflexivity. Qed.

Example mrtree_Σ_cont : D.cont_okbA (D.valtC mrtree_Σ.(universes).2) (Some mrtree_Σ.(universes).2) mrtree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.

Example mrtree_Σ_nested_env : D.nested_env_okcb mrtree_Σ.(universes).2 mrtree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.

Example mrtree_Σ_rest : D.nested_env_okcb mrtree_Σ.(universes).2 mrbox_env = true.
Proof. vm_compute. reflexivity. Qed.

Example mrtree_Σ_head :
  (supported_declb nm_source mrtree_block, sprop_elim_proofsb mrtree_block,
   plain_positivityb nm_source mrtree_block, D.nested_okcb mrtree_Σ.(universes).2 mrbox_env nm_source mrtree_block)
  = (true, true, false, true).
Proof. vm_compute. reflexivity. Qed.

Example mrtree_Σ_registered :
  map D.ce_kn (D.cs_ofA (D.valtC mrtree_Σ.(universes).2) (Some mrtree_Σ.(universes).2) mrbox_env)
  = [mrbox_name; nm_target; nmc_list_name].
Proof. vm_compute. reflexivity. Qed.

Example mrtree_Σ_axiom_free : axiom_free mrtree_Σ.
Proof. repeat constructor. Qed.

Example mrtree_Σ_retro : mrtree_Σ.(retroknowledge) = Retroknowledge.empty.
Proof. reflexivity. Qed.

(** Run 313: [env_model] for [mrtree_Σ] from [direct_model] under [wf_ext] alone. *)
Lemma mrtree_Σ_model {cf : checker_flags} univs :
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker (mrtree_Σ, univs) ->
  D.env_model mrtree_Σ.
Proof.
  intros h. exact (D.direct_model (mrtree_Σ, univs) mrtree_Σ_retro h mrtree_Σ_axiom_free mrtree_Σ_direct_gate).
Qed.

Definition pp2tree_Σ : global_env :=
  {| universes := ContextSet.empty;
     declarations := (nm_source, InductiveDecl pp2tree_block) :: pp2box_env;
     retroknowledge := Retroknowledge.empty |}.

Example pp2tree_Σ_old_gate : T.E.mvp_env_okb pp2tree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.

Example pp2tree_Σ_closed_mode : T.E.mvp_nested_okb pp2box_env nm_source pp2tree_block = true.
Proof. vm_compute. reflexivity. Qed.

Example pp2tree_Σ_direct_gate : D.direct_okb pp2tree_Σ = false.
Proof. vm_compute. reflexivity. Qed.

Example pp2tree_Σ_cont : D.cont_okbA (D.valtC pp2tree_Σ.(universes).2) (Some pp2tree_Σ.(universes).2) pp2tree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.

Example pp2tree_Σ_rest : D.nested_env_okcb pp2tree_Σ.(universes).2 pp2box_env = true.
Proof. vm_compute. reflexivity. Qed.

Example pp2tree_Σ_head :
  (supported_declb nm_source pp2tree_block, sprop_elim_proofsb pp2tree_block,
   plain_positivityb nm_source pp2tree_block, D.nested_okcb pp2tree_Σ.(universes).2 pp2box_env nm_source pp2tree_block)
  = (true, true, false, false).
Proof. vm_compute. reflexivity. Qed.

Example pp2tree_Σ_registered :
  map D.ce_kn (D.cs_ofA (D.valtC pp2tree_Σ.(universes).2) (Some pp2tree_Σ.(universes).2) pp2box_env)
  = [nm_target; nmc_list_name].
Proof. vm_compute. reflexivity. Qed.

Example pp2tree_Σ_axiom_free : axiom_free pp2tree_Σ.
Proof. repeat constructor. Qed.

Example pp2tree_Σ_retro : pp2tree_Σ.(retroknowledge) = Retroknowledge.empty.
Proof. reflexivity. Qed.

End GateGapWitnesses.
