(** * The trivial interpretation of quotients

    The set model reads Lean's quotients trivially: [Quot α r] is [α],
    [Quot.mk α r a] is [a], [Quot.lift α r β f h] is [f] and [Quot.ind] is a
    proof.  Each quotient constant denotes the abstraction, over the binders
    of its schema ([quot_type]), of the body below; [ModelGlobal.const_val]
    reads it.  [Quot.sound] is not validated by this interpretation. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.

(** [n] abstractions over the first [n] products of [T], with the
    annotations of the products, around [body]. *)
Fixpoint pi_lam (n : nat) (body T : term) : term :=
  match n, T with
  | 0, _ => body
  | S n, tProd na s1 s2 A B => tLambda na s1 s2 A B (pi_lam n body B)
  | S _, _ => tSort Sort.type0
  end.

(** The number of binders the value of a quotient constant abstracts. *)
Definition quot_arity (k : quot_kind) : nat :=
  match k with QuotType => 2 | QuotMk => 3 | QuotLift => 6 | QuotInd => 5 end.

Definition quot_anon : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.

(** The body under those binders: [α] for [Quot], [a] for [Quot.mk],
    [f q] for [Quot.lift]; the value of [Quot.ind] is a proof, whatever its
    body. *)
Definition quot_body (k : quot_kind) : term :=
  match k with
  | QuotType => tRel 1
  | QuotMk => tRel 0
  | QuotLift => tApp quot_anon Sort.type0 Sort.type0 (tRel 5) (tRel 6) (tRel 2) (tRel 0)
  | QuotInd => tRel 0
  end.

Definition quot_term (k : quot_kind) (T : term) : term := pi_lam (quot_arity k) (quot_body k) T.
