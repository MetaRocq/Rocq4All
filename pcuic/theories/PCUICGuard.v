(* Distributed under the terms of the MIT license. *)

(** Abstract guard interface. Typing and conversion take a [GuardChecker] parameter.
    Besides the guard, a checker gives the obligations [type_Fix] asks to be
    typed for a guarded block ([PCUICFixObligation.v]); a guard that needs
    none gives [[]]. *)
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Export PCUICFixObligation.

Inductive FixCoFix : Type := Fix | CoFix.

Class GuardChecker := {
  guard : FixCoFix -> global_env_ext -> context -> mfixpoint -> Prop ;
  (* the typing judgements [type_Fix] asks for a guarded block of fixpoints *)
  guard_obligations : global_env_ext -> mfixpoint -> list fix_obligation ;
  (* the number of abstractions of the body of a definition that the
     justification of the guard reads against the products of its type;
     [type_Fix] asks domain agreement to that depth ([domain_obligations]) *)
  guard_depth : global_env_ext -> def sort term -> nat
}.

(** The domain obligations of a block, to the depth chosen by the guard. *)
Definition domain_obligations {gc : GuardChecker} (Σ : global_env_ext) (mfix : mfixpoint)
    : list fix_obligation :=
  domain_obligations_at (guard_depth Σ) mfix.

Definition fix_guard {gc : GuardChecker} := guard Fix.
Definition cofix_guard {gc : GuardChecker} := guard CoFix.
