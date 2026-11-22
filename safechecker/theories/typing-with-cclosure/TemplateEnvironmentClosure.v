(* Distributed under the terms of the MIT license. *)
(** Raw code plus persistent environments of arbitrary closures.  [readback]
    and [values] specify the representation; reduction does not call them. *)
From MetaRocq.Utils Require Import utils ReflectEq.
From MetaRocq.Template Require Import Ast TemplateSyntaxSharing.
From MetaRocq.SafeChecker Require Import TemplateClosureEnvironment TemplateClosureRelocation.
From Stdlib Require Import List ssreflect Lia.
Import ListNotations TemplateClosureEnvironment TemplateClosureRelocation.
Module TemplateEnvironmentClosure.
Inductive closure : Type :=
| code (body:term)(environment:environment)
| variable (index:nat)
| relocated (amount cutoff:nat)(value:closure)
with environment : Type :=
| identity (offset:nat)
| captured (value:closure)(tail:environment)
| shifted (amount:nat)(tail:environment).

Fixpoint readback(c:closure):term :=
 match c with
 |code body environment=>instantiate(values environment)0 body
 |variable index=>tRel index
 |relocated amount cutoff value=>Ast.lift amount cutoff(readback value)
 end
with values(environment:environment):nat->term :=
 match environment with
 |identity offset=>fun index=>tRel(offset+index)
 |captured value tail=>extend(readback value)(values tail)
 |shifted amount tail=>fun index=>Ast.lift amount 0(values tail index)
 end.

Definition shift_environment amount environment:=match amount with
 |0=>environment
 |S _=>match environment with
   |identity offset=>identity(amount+offset)
   |shifted previous tail=>shifted(amount+previous)tail
   |_=>shifted amount environment end end.
Lemma shift_environment_exact amount environment index:
 values(shift_environment amount environment)index=Ast.lift amount 0(values environment index).
Proof.
 destruct amount;[cbn[shift_environment];symmetry;apply syntax_zero_lift|].
 destruct environment;cbn[shift_environment values Ast.lift];try reflexivity.
 - assert(Nat.leb 0(offset+index)=true)as hit by(apply Nat.leb_le;lia).
   rewrite hit;f_equal;lia.
 - symmetry;apply lift_fusion.
Qed.
Definition relocate amount cutoff c:=match amount with
 |0=>c
 |S _=>match cutoff,c with
   |0,code body environment=>code body(shift_environment amount environment)
   |0,variable index=>variable(amount+index)
   |_,_=>relocated amount cutoff c end end.
Lemma relocate_exact amount cutoff c:readback(relocate amount cutoff c)=Ast.lift amount cutoff(readback c).
Proof.
 destruct amount;[cbn[relocate];symmetry;apply syntax_zero_lift|].
 destruct cutoff;[|reflexivity].
 destruct c;cbn[relocate readback];try reflexivity.
 rewrite instantiate_lift.
 apply instantiate_ext;intro index;apply shift_environment_exact.
Qed.
Fixpoint lookup index environment:closure :=
 match environment with
 |identity offset=>variable(offset+index)
 |captured value tail=>match index with 0=>value|S index=>lookup index tail end
 |shifted amount tail=>relocate amount 0(lookup index tail)
 end.
Lemma lookup_exact index environment:readback(lookup index environment)=values environment index.
Proof.
 induction environment in index|-*;cbn[lookup values readback].
 - reflexivity.
 - destruct index;[reflexivity|apply IHenvironment].
 - rewrite relocate_exact IHenvironment;reflexivity.
Qed.
(** Atomic syntax has no relative variables. Keep it free of unused captures,
    as in the atom cases of Rocq's closure construction. *)
Definition make body environment :=match body with
 |tRel index=>lookup index environment
 |tVar _|tSort _|tConst _ _|tInd _ _|tConstruct _ _ _
 |tInt _|tFloat _|tString _|tNat _ _=>code body(identity 0)
 |_=>code body environment end.
Lemma make_exact body environment:readback(make body environment)=instantiate(values environment)0 body.
Proof.
 destruct body;try reflexivity;cbn[make instantiate];rewrite Nat.sub_0_r syntax_zero_lift;apply lookup_exact.
Qed.
Definition fresh body :=code body(identity 0).
Lemma fresh_exact body:canonical body=true->readback(fresh body)=body.
Proof. intro checked;unfold fresh;cbn[readback values];apply instantiate_identity;exact checked. Qed.
Fixpoint canonical_readback(c:closure):canonical(readback c)=true
with canonical_values(environment:environment):forall index,canonical(values environment index)=true.
Proof.
 - destruct c;cbn[readback];[apply canonical_instantiate;apply canonical_values|reflexivity|].
   rewrite canonical_lift;apply canonical_readback.
 - destruct environment;intro index;cbn[values];[reflexivity|destruct index;cbn[extend];[apply canonical_readback|apply canonical_values]|].
   rewrite canonical_lift;apply canonical_values.
Defined.
Definition bind value environment:=captured value environment.
Lemma beta_exact body argument environment:
 readback(code body(bind argument environment))=
 Ast.subst[readback argument]0(instantiate(values environment)1 body).
Proof. cbn[readback bind values];symmetry;apply instantiate_beta;apply canonical_values. Qed.
Definition under_binder environment:=captured(variable 0)(shifted 1 environment).
Lemma under_binder_exact body environment:
 readback(code body(under_binder environment))=instantiate(values environment)1 body.
Proof. cbn[readback under_binder values];apply instantiate_under. Qed.
End TemplateEnvironmentClosure.
