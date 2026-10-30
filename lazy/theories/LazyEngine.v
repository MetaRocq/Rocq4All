(* Distributed under the terms of the MIT license. *)
(** * LazyEngine.v — the lazy engine [reduce] (WP-B1; proofs: WP-D4)

    [reduce n Σ Γ raw] = the front end ([LazyFront.lazy_front]), the
    tree evaluator ([ILLazyMachine.whnf] over the linked global table
    [tlink], moved as is), the weak-head readback
    ([LazyReadback.trbw], then [il_to_tterm] at depth [0]).  [n] is the
    depth fuel of both the run and the global slots (both monotone:
    [ILLazyMono.whnf_mono], [tlink_mono]), and gives the front end's
    search bound, [n + 1] chunks of [closure_bound] steps consumed by
    matching on [n] ([LazyFront.closure_iter]; monotone:
    [LazyFrontOk.reduce_front_mono]).  [None]: the front end
    declined (only on untyped shapes, §2.3 of the plan), the fuel ran out
    ([is_bot]), or the decoding met no value.  Its type is
    [EngineSpec.LAZY_ENGINE.reduce]'s ([reduce_has_spec_type] below).

    The three stages are separate definitions ([reduce_front],
    [reduce_run], [reduce_readback]) so that the prototype milestone
    (WP-B2) can time them apart; [reduce] is their composition. *)

From Stdlib Require Import List.
From MetaRocq.Template Require Import Ast.
From IL2 Require Import IL ILRed ILMachine ILLazyMachine.
From MetaRocq.Lazy Require Import LazyFront LazyReadback.
Import ListNotations.

Module T := Ast.
Module E := Ast.Env.

(** The front end's search runs under [n + 1] chunks of [closure_bound]
    steps (WP-D2 run 2; by matching on [n] since WP-V7 step 1b). *)
Definition reduce_front (n : nat) (Σ : E.global_declarations) (Γ : E.context) (raw : T.term) : option lazy_prog :=
  lazy_front n Σ Γ raw.

(** The run: the global table linked at fuel [n], the goal's code
    evaluated and forced. *)
Definition reduce_run (n : nat) (P : lazy_prog) : tvalue :=
  let F := lp_F P in
  let G := tlink F (lp_mr P) gr_none hk_none (lp_gcode P) (lp_ng P) n in
  whnf F (lp_mr P) gr_none hk_none n G (lp_code P) [].

Definition reduce_readback (P : lazy_prog) (v : tvalue) : option T.term :=
  if is_bot v then None else
  match trbw v with
  | Some u => Some (il_to_tterm (lp_tb P) 0 u)
  | None => None
  end.

Definition reduce (n : nat) (Σ : E.global_declarations) (Γ : E.context) (raw : T.term) : option T.term :=
  match reduce_front n Σ Γ raw with
  | Some P => reduce_readback P (reduce_run n P)
  | None => None
  end.

(** The type of [LAZY_ENGINE.reduce] ([EngineSpec.v], Part C). *)
Definition reduce_has_spec_type :
  nat -> Ast.Env.global_declarations -> Ast.Env.context -> Ast.term -> option Ast.term := reduce.
