(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICTyping PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetTheory ConsistencySpec NestedMutualSyntaxTests NestedMvpCompileTests
  NestedMvpTarget NestedMvpInfer ModelNestedEnv ModelNestedEnvTests NestedDirectConsistency SupportedDec.
From MetaRocq.SetModel Require Import NestedMutualSyntax NestedMutualDeclarations NestedMutualDeclarationsTests
  NestedRepeatedSpecializationTests GateImplication.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.SetModel Require LeanAccTests.

(** * Run 311: environments separating the old gate from the direct gate

    Each witness [Σ] below has [T.E.mvp_env_okb Σ.(declarations) = true]
    and [D.direct_okb Σ = false], by [vm_compute].  In both, the failing
    conjunct is [nested_env_okcb] at the source block, and inside it
    [nested_okcb] (more precisely [vblock_okb]): the container is not
    registered by [cs_ofA (valtC φ)], whose entries are only
    [nested_mutual] and [nmc_list].  [cont_okbA], [supported_declb] and
    [sprop_elim_proofsb] all hold ([supported_declb] is no longer a conjunct
    of the direct gate).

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
    old-gate facts are kept.

    Run 315: [pp2box] (run 314's witness [pp2tree_Σ], two closed products)
    is now registered: [qviewF] takes a telescope of closed products.  Its
    direct-gate facts are flipped and it has a model; [pp3tree_Σ] (three
    layers) and [pqtree_Σ] (applied parameter) are accepted too.  New
    witnesses [dptree_Σ], [pb1tree_Σ], [pb2tree_Σ]: domains that are not
    closed, separating the gates (all three accepted since runs 319/328). *)

#[local] Existing Instance NestedMvpInfer.mvp_orc_none.

#[local] Set Warnings "-register-all".
Module Native.
  Inductive pfbox (P : nat -> Type) : Type := mk : (forall n : nat, P n) -> pfbox P.
  Inductive PTree : Type := pleaf : PTree | pnode : pfbox (fun _ : nat => PTree) -> PTree.
  Inductive mrbox (P : Type) : Type := mrx : forall n m : nat, (fun _ _ : nat => P) n m -> mrbox P.
  Inductive MTree : Type := mleaf : MTree | mnode : mrbox MTree -> MTree.
  Inductive pp2box (A : Type) : Type := pp2 : (nat -> nat -> A) -> pp2box A.
  Inductive P2Tree : Type := p2leaf : P2Tree | p2node : pp2box P2Tree -> P2Tree.
  Inductive vec (A : Type) : nat -> Type := vnil : vec A 0 | vcons : forall n, A -> vec A n -> vec A (S n).
  Inductive dpbox (A : Type) : Type := dp : (forall (n : nat) (v : vec nat n), A) -> dpbox A.
  Inductive DTree : Type := dleaf : DTree | dnode : dpbox DTree -> DTree.
  Inductive pb1 (B A : Type) : Type := pb1mk : (B -> A) -> pb1 B A.
  Inductive B1Tree : Type := b1leaf : B1Tree | b1node : pb1 nat B1Tree -> B1Tree.
  Inductive pb2 (B A : Type) : Type := pb2mk : (B -> nat -> A) -> pb2 B A.
  Inductive B2Tree : Type := b2leaf : B2Tree | b2node : pb2 nat B2Tree -> B2Tree.
  Inductive pc (A : Type) : Type := pcmk : forall n : nat, (vec nat n -> A) -> pc A.
  Inductive CTree : Type := cleaf : CTree | cnode : pc CTree -> CTree.
  Inductive pd (A : Type) : nat -> Type := pdmk : forall n : nat, (vec nat n -> A) -> pd A n.
  Inductive PDTree : Type := pdleaf : PDTree | pdnode : pd PDTree 0 -> PDTree.
  Inductive wb (B A : Type) : Type := wbl : A -> wb B A | wbn : (B -> wb B A) -> wb B A.
  Inductive WBTree : Type := wbleaf : WBTree | wbnode : wb nat WBTree -> WBTree.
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

(** Run 315: a container field under a telescope of closed products is
    registered (the view [qviewF] is recursive in its codomain).  Examples:
    three layers [pp3box (A : Type0) := pp3 (f : nat -> nat -> nat -> A)],
    and a once-applied higher-order parameter under two layers
    [pqbox (P : nat -> Type0) := pq (f : forall n m : nat, P m)]. *)
Definition r315_tree c args := nested_declaration_block nm_source Monomorphic_ctx []
    [r314_V "Tree" [("leaf", ncv_result []); ("node", r314_arg (tInd (mkInd c 0) [] args) (ncv_result []))]] [].
Definition pp3box_name : kername := (MPfile [], "pp3box").
Definition pp3box_block :=
  nested_declaration_block pp3box_name Monomorphic_ctx [nmd_parameter]
    [r314_V "pp3box" [("pp3", r314_arg (r314_pi (r314_pi (r314_pi (tRel 3)))) (ncv_result [tRel 1]))]] [].
Definition pp3box_env := (pp3box_name, InductiveDecl pp3box_block) :: nmc_mix_env.
Definition pp3tree_block := r315_tree pp3box_name [nrs_tree].
Definition pqbox_name : kername := (MPfile [], "pqbox").
Definition pqbox_block :=
  nested_declaration_block pqbox_name Monomorphic_ctx [pbox_param]
    [r314_V "pqbox" [("pq", r314_arg (r314_pi (r314_pi
       (tApp nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) (tRel 2) (tRel 0)))) (ncv_result [tRel 1]))]] [].
Definition pqbox_env := (pqbox_name, InductiveDecl pqbox_block) :: nmc_mix_env.
Definition pqtree_block := r315_tree pqbox_name [tLambda nm_name Sort.type0 Sort.type1 nmc_nat (tSort Sort.type0) nrs_tree].

(** Run 315: shapes the old gate accepts and the direct gate does not
    (domains that are not closed; the access bound of a product field does
    not depend on the valuation).
    (iii) a later domain depends on an earlier bound variable:
          [dpbox (A : Type0) := dp (f : forall (n : nat) (v : vec nat n), A)];
    (v)   a domain is another parameter, with one or two layers:
          [pb1 (B A : Type0) := mk (f : B -> A)],
          [pb2 (B A : Type0) := mk (f : B -> nat -> A)], used at [B := nat]. *)
Definition dpbox_name : kername := (MPfile [], "dpbox").
Definition dpbox_block :=
  nested_declaration_block dpbox_name Monomorphic_ctx [nmd_parameter]
    [r314_V "dpbox" [("dp", r314_arg (r314_pi (tProd nm_name Sort.type0 Sort.type0
       (tInd (mkInd vec_name 0) [] [nmc_nat; tRel 0]) (tRel 2))) (ncv_result [tRel 1]))]] [].
Definition dpbox_env := (dpbox_name, InductiveDecl dpbox_block) :: vec_env.
Definition dptree_block := r315_tree dpbox_name [nrs_tree].
Definition pb1_name : kername := (MPfile [], "pb1").
Definition pb1_block :=
  nested_declaration_block pb1_name Monomorphic_ctx [nmd_parameter; nmd_parameter]
    [r314_V "pb1" [("mk", r314_arg (tProd nm_name Sort.type0 Sort.type0 (tRel 1) (tRel 1)) (ncv_result [tRel 2; tRel 1]))]] [].
Definition pb1_env := (pb1_name, InductiveDecl pb1_block) :: nmc_mix_env.
Definition pb1tree_block := r315_tree pb1_name [nmc_nat; nrs_tree].
Definition pb2_name : kername := (MPfile [], "pb2").
Definition pb2_block :=
  nested_declaration_block pb2_name Monomorphic_ctx [nmd_parameter; nmd_parameter]
    [r314_V "pb2" [("mk", r314_arg (tProd nm_name Sort.type0 Sort.type0 (tRel 1) (r314_pi (tRel 2))) (ncv_result [tRel 2; tRel 1]))]] [].
Definition pb2_env := (pb2_name, InductiveDecl pb2_block) :: nmc_mix_env.
Definition pb2tree_block := r315_tree pb2_name [nmc_nat; nrs_tree].

(** Run 316: further open-domain shapes the old gate accepts and the direct
    gate does not ([setmodel/design/R316-open-domains-scoping.md]).
    (vi)   a domain mentions an earlier constructor field:
           [pc (A : Type0) := mk (n : nat) (f : vec nat n -> A)];
    (vii)  the same with the field fixed as an index:
           [pd (A : Type0) : nat -> Type0 := mk (n : nat) (f : vec nat n -> A) : pd A n],
           used at [pd Tree 0];
    (viii) a W-style field (one product over the recursive occurrence)
           whose domain is another parameter:
           [wb (B A : Type0) := wbl (a : A) | wbn (f : B -> wb B A)], used at [B := nat].
    Run 320: (vi) and (vii) are now accepted by the direct gate as well
    ([setmodel/design/R320-field-index-domains.md]); (viii) is not. *)
Definition r316_vn t := tInd (mkInd vec_name 0) [] [nmc_nat; t].
Definition pc_name : kername := (MPfile [], "pc").
Definition pc_block :=
  nested_declaration_block pc_name Monomorphic_ctx [nmd_parameter]
    [r314_V "pc" [("pcmk", r314_arg nmc_nat (r314_arg (tProd nm_name Sort.type0 Sort.type0 (r316_vn (tRel 0)) (tRel 2))
       (ncv_result [tRel 2])))]] [].
Definition pc_env := (pc_name, InductiveDecl pc_block) :: vec_env.
Definition pctree_block := r315_tree pc_name [nrs_tree].
Definition pd_name : kername := (MPfile [], "pd").
Definition pd_block :=
  nested_declaration_block pd_name Monomorphic_ctx [nmd_parameter]
    [{| nbv_name := "pd"; nbv_captures := []; nbv_indices := [idx_nat_binder]; nbv_sort := Sort.type0;
        nbv_elimination := IntoAny; nbv_relevance := Relevant;
        nbv_constructors := [("pdmk", r314_arg nmc_nat (r314_arg (tProd nm_name Sort.type0 Sort.type0 (r316_vn (tRel 0)) (tRel 2))
          (ncv_result [tRel 2; tRel 1])))] |}] [].
Definition pd_env := (pd_name, InductiveDecl pd_block) :: vec_env.
Definition pdtree_block := r315_tree pd_name [nrs_tree; idx_zero].
Definition wb_name : kername := (MPfile [], "wb").
Definition wb_block :=
  nested_declaration_block wb_name Monomorphic_ctx [nmd_parameter; nmd_parameter]
    [r314_V "wb" [("wbl", r314_arg (tRel 0) (ncv_result [tRel 2; tRel 1]));
      ("wbn", ncv_argument nm_name Sort.type0 Sort.type0
         (nfv_product nm_name Sort.type0 Sort.type0 (tRel 1) (nfv_recursive 0 [tRel 2; tRel 1])) (ncv_result [tRel 2; tRel 1]))]] [].
Definition wb_env := (wb_name, InductiveDecl wb_block) :: nmc_mix_env.
Definition wbtree_block := r315_tree wb_name [nmc_nat; nrs_tree].

(** Q3: on the old nested disjuncts, [mvp_source_shapeb] (a conjunct of
    [mvp_nested_block_checksb]) already gives [sprop_elim_proofsb]: lemma
    [GateImplication.mvp_source_shapeb_sprop_elim] (moved there in run 317). *)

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

Example pp2tree_Σ_direct_gate : D.direct_okb pp2tree_Σ = true.
Proof. vm_compute. reflexivity. Qed.

Example pp2tree_Σ_cont : D.cont_okbA (D.valtC pp2tree_Σ.(universes).2) (Some pp2tree_Σ.(universes).2) pp2tree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.

Example pp2tree_Σ_nested_env : D.nested_env_okcb pp2tree_Σ.(universes).2 pp2tree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.

Example pp2tree_Σ_rest : D.nested_env_okcb pp2tree_Σ.(universes).2 pp2box_env = true.
Proof. vm_compute. reflexivity. Qed.

Example pp2tree_Σ_head :
  (supported_declb nm_source pp2tree_block, sprop_elim_proofsb pp2tree_block,
   plain_positivityb nm_source pp2tree_block, D.nested_okcb pp2tree_Σ.(universes).2 pp2box_env nm_source pp2tree_block)
  = (true, true, false, true).
Proof. vm_compute. reflexivity. Qed.

Example pp2tree_Σ_registered :
  map D.ce_kn (D.cs_ofA (D.valtC pp2tree_Σ.(universes).2) (Some pp2tree_Σ.(universes).2) pp2box_env)
  = [pp2box_name; nm_target; nmc_list_name].
Proof. vm_compute. reflexivity. Qed.

Example pp2tree_Σ_axiom_free : axiom_free pp2tree_Σ.
Proof. repeat constructor. Qed.

Example pp2tree_Σ_retro : pp2tree_Σ.(retroknowledge) = Retroknowledge.empty.
Proof. reflexivity. Qed.

(** Run 315: [pp2box] is registered (telescope view [qviewF]); [env_model]
    for [pp2tree_Σ] from [direct_model] under [wf_ext] alone. *)
Lemma pp2tree_Σ_model {cf : checker_flags} univs :
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker (pp2tree_Σ, univs) ->
  D.env_model pp2tree_Σ.
Proof.
  intros h. exact (D.direct_model (pp2tree_Σ, univs) pp2tree_Σ_retro h pp2tree_Σ_axiom_free pp2tree_Σ_direct_gate).
Qed.

Definition r315_Σ e b : global_env :=
  {| universes := ContextSet.empty; declarations := (nm_source, InductiveDecl b) :: e;
     retroknowledge := Retroknowledge.empty |}.

(** Three layers. *)
Definition pp3tree_Σ := r315_Σ pp3box_env pp3tree_block.
Example pp3tree_Σ_old_gate : T.E.mvp_env_okb pp3tree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.
Example pp3tree_Σ_direct_gate : D.direct_okb pp3tree_Σ = true.
Proof. vm_compute. reflexivity. Qed.
Example pp3tree_Σ_registered :
  map D.ce_kn (D.cs_ofA (D.valtC pp3tree_Σ.(universes).2) (Some pp3tree_Σ.(universes).2) pp3box_env)
  = [pp3box_name; nm_target; nmc_list_name].
Proof. vm_compute. reflexivity. Qed.
Example pp3tree_Σ_axiom_free : axiom_free pp3tree_Σ.
Proof. repeat constructor. Qed.
Lemma pp3tree_Σ_model {cf : checker_flags} univs :
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker (pp3tree_Σ, univs) ->
  D.env_model pp3tree_Σ.
Proof.
  intros h. exact (D.direct_model (pp3tree_Σ, univs) eq_refl h pp3tree_Σ_axiom_free pp3tree_Σ_direct_gate).
Qed.

(** A once-applied higher-order parameter under two layers. *)
Definition pqtree_Σ := r315_Σ pqbox_env pqtree_block.
Example pqtree_Σ_old_gate : T.E.mvp_env_okb pqtree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.
Example pqtree_Σ_direct_gate : D.direct_okb pqtree_Σ = true.
Proof. vm_compute. reflexivity. Qed.

(** Run 319: [dptree_Σ] (a domain depending on an earlier binder of the
    telescope, [forall (n : nat) (v : vec nat n), A]) is accepted by the
    direct gate and has a model; its old-gate fact is kept.
    Run 328: [pb1tree_Σ] and [pb2tree_Σ] (formerly gaps: old gate true, direct
    gate false; the kernel accepts the corresponding [Native] declarations
    [pb1]/[B1Tree], [pb2]/[B2Tree]) are now accepted by the direct gate and
    have a model: the domain [B] is a parameter before the family slot, read
    by the flagged registration [reg_okbR]. *)
Definition dptree_Σ := r315_Σ dpbox_env dptree_block.
Example dptree_Σ_old_gate : T.E.mvp_env_okb dptree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.
Example dptree_Σ_direct_gate : D.direct_okb dptree_Σ = true.
Proof. vm_compute. reflexivity. Qed.
Example dptree_Σ_axiom_free : axiom_free dptree_Σ.
Proof. repeat constructor. Qed.
Lemma dptree_Σ_model {cf : checker_flags} univs :
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker (dptree_Σ, univs) ->
  D.env_model dptree_Σ.
Proof.
  intros h. exact (D.direct_model (dptree_Σ, univs) eq_refl h dptree_Σ_axiom_free dptree_Σ_direct_gate).
Qed.
Definition pb1tree_Σ := r315_Σ pb1_env pb1tree_block.
Example pb1tree_Σ_old_gate : T.E.mvp_env_okb pb1tree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.
(** Run 328: accepted by the direct gate (non-uniform container, flagged
    registration [reg_okbR]). *)
Example pb1tree_Σ_direct_gate : D.direct_okb pb1tree_Σ = true.
Proof. vm_compute. reflexivity. Qed.
Example pb1tree_Σ_axiom_free : axiom_free pb1tree_Σ.
Proof. repeat constructor. Qed.
Lemma pb1tree_Σ_model {cf : checker_flags} univs :
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker (pb1tree_Σ, univs) ->
  D.env_model pb1tree_Σ.
Proof.
  intros h. exact (D.direct_model (pb1tree_Σ, univs) eq_refl h pb1tree_Σ_axiom_free pb1tree_Σ_direct_gate).
Qed.
Definition pb2tree_Σ := r315_Σ pb2_env pb2tree_block.
Example pb2tree_Σ_old_gate : T.E.mvp_env_okb pb2tree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.
(** Run 328: accepted by the direct gate (non-uniform container, flagged
    registration [reg_okbR]). *)
Example pb2tree_Σ_direct_gate : D.direct_okb pb2tree_Σ = true.
Proof. vm_compute. reflexivity. Qed.
Example pb2tree_Σ_axiom_free : axiom_free pb2tree_Σ.
Proof. repeat constructor. Qed.
Lemma pb2tree_Σ_model {cf : checker_flags} univs :
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker (pb2tree_Σ, univs) ->
  D.env_model pb2tree_Σ.
Proof.
  intros h. exact (D.direct_model (pb2tree_Σ, univs) eq_refl h pb2tree_Σ_axiom_free pb2tree_Σ_direct_gate).
Qed.

(** Run 316; run 320: [pctree]/[pdtree] are accepted by the direct gate
    (field domains may mention earlier plain fields,
    [setmodel/design/R320-field-index-domains.md]). *)
Definition pctree_Σ := r315_Σ pc_env pctree_block.
Example pctree_Σ_old_gate : T.E.mvp_env_okb pctree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.
Example pctree_Σ_direct_gate : D.direct_okb pctree_Σ = true.
Proof. vm_compute. reflexivity. Qed.
Example pctree_Σ_axiom_free : axiom_free pctree_Σ.
Proof. repeat constructor. Qed.
Lemma pctree_Σ_model {cf : checker_flags} univs :
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker (pctree_Σ, univs) ->
  D.env_model pctree_Σ.
Proof.
  intros h. exact (D.direct_model (pctree_Σ, univs) eq_refl h pctree_Σ_axiom_free pctree_Σ_direct_gate).
Qed.
Definition pdtree_Σ := r315_Σ pd_env pdtree_block.
Example pdtree_Σ_old_gate : T.E.mvp_env_okb pdtree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.
Example pdtree_Σ_direct_gate : D.direct_okb pdtree_Σ = true.
Proof. vm_compute. reflexivity. Qed.
Example pdtree_Σ_axiom_free : axiom_free pdtree_Σ.
Proof. repeat constructor. Qed.
Lemma pdtree_Σ_model {cf : checker_flags} univs :
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker (pdtree_Σ, univs) ->
  D.env_model pdtree_Σ.
Proof.
  intros h. exact (D.direct_model (pdtree_Σ, univs) eq_refl h pdtree_Σ_axiom_free pdtree_Σ_direct_gate).
Qed.
Definition wbtree_Σ := r315_Σ wb_env wbtree_block.
Example wbtree_Σ_old_gate : T.E.mvp_env_okb wbtree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.
(** Run 328: accepted by the direct gate (non-uniform container, flagged
    registration [reg_okbR]). *)
Example wbtree_Σ_direct_gate : D.direct_okb wbtree_Σ = true.
Proof. vm_compute. reflexivity. Qed.
Example wbtree_Σ_axiom_free : axiom_free wbtree_Σ.
Proof. repeat constructor. Qed.
Lemma wbtree_Σ_model {cf : checker_flags} univs :
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker (wbtree_Σ, univs) ->
  D.env_model wbtree_Σ.
Proof.
  intros h. exact (D.direct_model (wbtree_Σ, univs) eq_refl h wbtree_Σ_axiom_free wbtree_Σ_direct_gate).
Qed.

(** * Run 317: [GateImplication.mvp_env_okb_direct_okb] on the witnesses. *)
Module G := GateImplication.GateImplication Z C.

(** Accepted: [pp2tree_Σ] (closed mode); every hypothesis by [vm_compute]. *)
Example pp2tree_Σ_reg : G.nested_reg_okb pp2tree_Σ.(universes).2 pp2tree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.

Example pp2tree_Σ_direct_via_reg : G.D.direct_okb pp2tree_Σ = true.
Proof.
  apply G.mvp_env_okb_direct_okb.
  - vm_compute. reflexivity.
  - apply G.nested_reg_okb_spec. exact pp2tree_Σ_reg.
Qed.

(** The direct gate accepts the [Acc]-shaped strict proposition of
    [tests/Inductive/LeanAccTests.v] (a plain block whose data field is
    supplied by the result index), although [sprop_elim_proofsb] fails on
    it: neither disjunct of the direct per-block check asks it any more. *)
Example accs_env_direct : G.D.direct_okb LeanAccTests.accs_env = true.
Proof. vm_compute. reflexivity. Qed.

Example accs_env_plain_envb : G.plain_envb LeanAccTests.accs_env.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.

(** Run 328: [pb1tree_Σ] (formerly rejected) is now accepted: the old gate
    and [cont_okbA] hold, [nested_reg_ok] holds (the flagged registration
    [reg_okbR] accepts the non-uniform container), and the direct gate is
    reached through [mvp_env_okb_direct_okb]. *)
Example pb1tree_Σ_old_gate_G : G.E.mvp_env_okb pb1tree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.

Example pb1tree_Σ_cont : G.D.cont_okbA (G.D.valtC pb1tree_Σ.(universes).2) (Some pb1tree_Σ.(universes).2) pb1tree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.

Example pb1tree_Σ_reg_okb : G.nested_reg_okb pb1tree_Σ.(universes).2 pb1tree_Σ.(declarations) = true.
Proof. vm_compute. reflexivity. Qed.

Example pb1tree_Σ_reg : G.nested_reg_ok pb1tree_Σ.(universes).2 pb1tree_Σ.(declarations).
Proof. apply G.nested_reg_okb_spec. exact pb1tree_Σ_reg_okb. Qed.

(** [mvp_env_okb_direct_iff] asks [supported_decl] of every block (the direct
    check no longer tests it; on a well-formed environment typing gives it). *)
Example pb1tree_Σ_supported :
  SupportedTyped.ind_decls_all SupportedSpec.supported_decl pb1tree_Σ.(declarations).
Proof.
  apply Forall_forall. intros d hd.
  assert (hb : forallb (fun d => match d.2 with
      | InductiveDecl mdecl => SupportedDec.supported_declb d.1 mdecl
      | ConstantDecl _ => true end) pb1tree_Σ.(declarations) = true)
    by (vm_compute; reflexivity).
  pose proof (proj1 (forallb_forall _ _) hb d hd) as h.
  destruct d as [kn [cb|mdecl]]; cbn in *; [exact I|].
  exact (proj1 (SupportedDec.supported_declb_spec _ _) h).
Qed.

Example pb1tree_Σ_direct_via_reg : G.D.direct_okb pb1tree_Σ = true.
Proof.
  exact (proj2 (G.mvp_env_okb_direct_iff _ pb1tree_Σ_supported pb1tree_Σ_old_gate_G) pb1tree_Σ_reg).
Qed.

(** The direct per-block check is [plain_positivityb || nested_okcb]: it does
    not depend on [supported_declb]. *)
Example direct_blockb_no_supported φ rest kn md :
  G.D.direct_blockb φ rest kn md = (SupportedDec.plain_positivityb kn md || G.D.nested_okcb φ rest kn md).
Proof. exact (G.D.direct_blockb_spec φ rest kn md). Qed.

End GateGapWitnesses.
