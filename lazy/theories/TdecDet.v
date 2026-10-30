(* Distributed under the terms of the MIT license. *)
(** * TdecDet.v — the ghost decoding [tdec] is deterministic

    Its constructors are syntax-directed ([td_thunk] decodes the ghost payload whatever
    the state; [td_prod] inverts on the codomain's [Ilam]).  Hoisted out of
    [ValueTreeGoodPlugX] so that [VGReduct] can use it (GF-1) without il2 changing. *)

From Stdlib Require Import List.
From IL2 Require IL ILLazyMachine ILLazyDecode.

Set Default Goal Selector "!".

Section TdecDet.
Import ILLazyMachine ILLazyDecode.

Lemma tdec_det_all :
  (forall v t, tdec v t -> forall t', tdec v t' -> t = t') /\
  (forall a t, tdec_atom a t -> forall t', tdec_atom a t' -> t = t') /\
  (forall vs ts, tdecs vs ts -> forall ts', tdecs vs ts' -> ts = ts').
Proof.
  apply tdec_mutind; intros; match goal with H : _ |- _ => inversion H; subst; clear H end;
    repeat match goal with
           | IH : forall t', tdec ?v t' -> _ = t', H : tdec ?v _ |- _ => apply IH in H; subst
           | IH : forall t', tdec_atom ?v t' -> _ = t', H : tdec_atom ?v _ |- _ => apply IH in H; subst
           | IH : forall t', tdecs ?v t' -> _ = t', H : tdecs ?v _ |- _ => apply IH in H; subst
           end; try reflexivity.
  all: try congruence.
Qed.

Lemma tdec_det v t t' : tdec v t -> tdec v t' -> t = t'.
Proof. intros H H'. exact (proj1 tdec_det_all _ _ H _ H'). Qed.

Lemma tdecs_det vs ts ts' : tdecs vs ts -> tdecs vs ts' -> ts = ts'.
Proof. intros H H'. exact (proj2 (proj2 tdec_det_all) _ _ H _ H'). Qed.

End TdecDet.
