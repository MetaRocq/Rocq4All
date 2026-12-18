(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICSize.

(** The replay visitor descends into a case arm, the last actual of a
    method, or the result of a head beta step with a variable argument.
    Count just the syntax relevant to those three transitions. *)
Module ReplayDepth.
Set Default Goal Selector "!".

Fixpoint weight (t : term) : nat :=
  match t with
  | tLambda _ _ _ _ _ b => S (weight b)
  | tApp _ _ _ _ _ f a => S (weight f + weight a)
  | tCase _ _ _ bs => S (list_size (fun b => weight b.(bbody)) bs)
  | _ => 0
  end.

Lemma weight_var i t k : weight (subst [tRel i] k t) = weight t.
Proof.
  revert t k. fix ih 1. intros t k.
  destruct t; try reflexivity.
  - cbn [subst]. destruct (Nat.leb _ _); [|reflexivity].
    destruct (_ - _) as [|[|m]]; reflexivity.
  - cbn [subst weight]. now rw ih.
  - cbn [subst weight]. now rw ih ih.
  - cbn [subst weight]. f_equal.
    match goal with |- _ = list_size _ ?bs => induction bs as [|b bs rec] end.
    + reflexivity.
    + cbn [list_size map_branches_k List.map map_branch_k bbody] in *.
      now rw ih rec.
Qed.

Lemma weight_apps t args :
  weight (mkApps t args) = weight t + list_size (fun a => weight a.(aa_arg)) args.
Proof.
  induction args as [|[na sa sb A B a] args rec] in t |- *; cbn; [lia|].
  rw rec. cbn. lia.
Qed.

Lemma weight_beta na sa sb A B b a args i :
  a.(aa_arg) = tRel i ->
  weight (mkApps (b{0 := a.(aa_arg)}) args) <
  weight (mkApps (tLambda na sa sb A B b) (a :: args)).
Proof.
  intro h. rw !weight_apps. cbn [weight list_size].
  unfold subst1. rw h weight_var. lia.
Qed.

Definition bound (mf : mfixpoint) :=
  list_size (fun d => weight d.(dbody)) mf.

Lemma bound_member mf k d :
  nth_error mf k = Some d -> weight d.(dbody) < bound mf.
Proof. exact (nth_error_size (fun d => weight d.(dbody))). Qed.

End ReplayDepth.
