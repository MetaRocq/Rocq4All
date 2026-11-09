(* Distributed under the terms of the MIT license. *)
(** Core expression inverse under a concrete two-member metadata model.
    These syntax fixtures are not claims of declaration well-formedness. *)
From Stdlib Require Import List NArith.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanQuotient LeanTranslate LeanTranslateRun
 LeanNorm LeanBack LeanReadbackTerm LeanMutualTranslate LeanMutualTranslateRun
 LeanMutualTranslateRunTests LeanMutualBack LeanMutualBackTests LeanMutualReadbackTerm.
Import ListNotations.

Definition mrt_source := [XDInd ms_first;XDInd ms_second].
Definition mrt_present (key : kername) := key = mb_owner.

Ltac mrt_member :=
 match goal with member : In _ mrt_source |- _ =>
   unfold mrt_source in member; destruct member as [same|[same|impossible]];
     [inversion same; subst|inversion same;subst|contradiction]
 end.

Theorem mutual_concrete_core_inverse e t x :
 core_e e -> mutual_source_term (symbol_table mrt_source) [ms_members] [] e = IOk t ->
 Forall mrt_present (term_refs t) -> canon_expr {| ce_names := []; ce_mask := 0; ce_canon := [] |} e = Some x ->
 mutual_lean_of_term mb_G mb_be t = Some x.
Proof.
 intros core translated present canonical.
 eapply (mutual_read_source mrt_source [ms_members] mb_G mrt_present)
   with (ns := []) (m := 0%N) (env := []) (uctx := Polymorphic_ctx ([],UnivConstraintSet.empty));
   try exact core; try exact translated; try exact present; try exact canonical;
   try reflexivity.
 - intros c m member. cbn [mrt_source] in member. destruct member as [bad|[bad|bad]]; discriminate || contradiction.
 - intros i m member available bounded. mrt_member; cbn [ms_first ms_second ms_member xi_univs] in bounded;
   change (m = 0%N) in bounded; subst m; cbn [mrt_present mb_owner ms_first_name ms_second_name kn] in available;
   try discriminate; reflexivity.
 - intros i m member available. mrt_member.
   all: unfold mrt_present, mb_owner in available.
   all: apply kn_inj in available as [name same_mask]; subst m.
   all: cbn [ms_first ms_second ms_member xi_name ms_first_name ms_second_name] in name;
     try discriminate; reflexivity.
 - intros i m k ctor member available selected. mrt_member.
   all: unfold mrt_present, mb_owner in available; apply kn_inj in available as [name same_mask]; subst m.
   all: cbn [ms_first ms_second ms_member xi_name ms_first_name ms_second_name] in name;
     try discriminate.
   destruct k; discriminate.
 - intros i r m member. destruct member as [source present_rec]. mrt_member;
   cbn [ms_first ms_second ms_member xi_recs] in present_rec; contradiction.
 - intros q m member. cbn [mrt_source] in member. destruct member as [bad|[bad|bad]]; discriminate || contradiction.
 - intros i members first j m source grouped headed indexed available bounded.
   mrt_member.
   all: change (N.shiftr m 0 = 0%N) in bounded; rewrite N.shiftr_0_r in bounded; subst m.
   all: vm_compute in grouped; inversion grouped; subst members.
   all: cbn [nth_i ms_members] in headed; inversion headed; subst first.
   all: vm_compute in indexed; inversion indexed; subst j.
   all: split; [reflexivity|]; split; [reflexivity|].
   all: intros k ctor chosen; destruct k; cbn [ms_first ms_second ms_member xi_ctors nth_error] in chosen;
     try discriminate; try (apply nth_error_In in chosen; contradiction); inversion chosen; reflexivity.
Qed.

Definition mrt_expression := XLam [] (XSort LvZero)
 (XApp (XConst ms_second_name []) (XConst ms_ctor_name [])).
Definition mrt_target := tLambda
 {| binder_name := nAnon; binder_relevance := Relevant |} (tSort Sort.sSProp)
 (tApp (tInd (mkInd mb_owner 1) []) [tConstruct (mkInd mb_owner 1) 0 []]).

Example mutual_core_binder_and_constructor_roundtrip :
 mutual_lean_of_term mb_G mb_be mrt_target = Some mrt_expression.
Proof.
 eapply mutual_concrete_core_inverse with (e := mrt_expression).
 - repeat split.
 - reflexivity.
 - repeat constructor; reflexivity.
 - reflexivity.
Qed.

Example mutual_core_readback_after_relevance_annotation :
 mutual_lean_of_term mb_G mb_be
 (tLambda {| binder_name := nAnon; binder_relevance := Irrelevant |}
  (tSort Sort.sSProp)
  (tApp (tInd (mkInd mb_owner 1) []) [tConstruct (mkInd mb_owner 1) 0 []])) =
 Some mrt_expression.
Proof.
 transitivity (mutual_lean_of_term mb_G mb_be mrt_target).
 - symmetry. apply mutual_reader_annotation_metadata. reflexivity.
 - exact mutual_core_binder_and_constructor_roundtrip.
Qed.
