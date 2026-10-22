(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelSound ModelGlobal
  ModelRelBlock ConsistencySpec.

(** * Axioms in the model

    An axiom, a constant without a body, denotes [∅] ([const_of]), the
    proof of every true proposition.  It is therefore sound when [∅]
    belongs to the interpretation of its type, that is when its type is a
    proposition true in the model ([axiom_valid]). *)

Module ModelAxioms (Import Z : IZFU).
Include ModelRelBlock.ModelRelBlock Z.
Import L.

Set Default Goal Selector "!".

(** The type [T] of an axiom with universe declaration [φ], read in the
    environment [Σr] before it, is a true proposition. *)
Definition axiom_valid {cf : checker_flags} (Σr : global_env) (φ : universes_decl) (T : term) : SProp :=
  forall v, satisfies v (global_ext_constraints (Σr, φ)) ->
    ∅ ∈ interp (genv_of Σr.(declarations)) v (fun _ => ∅) T.

(** The axioms of [decls] have types satisfying [P], each read in the
    declarations before it. *)
Fixpoint axioms_ok (P : global_declarations -> term -> Prop) (decls : global_declarations) : Prop :=
  match decls with
  | [] => True
  | (_, ConstantDecl cb) :: rest => (cb.(cst_body) = None -> P rest cb.(cst_type)) /\ axioms_ok P rest
  | (_, InductiveDecl _) :: rest => axioms_ok P rest
  end.

Lemma axioms_ok_tail P kn d rest : axioms_ok P ((kn, d) :: rest) -> axioms_ok P rest.
Proof. destruct d; cbn; [intros [_ h]; exact h|exact id]. Qed.

Lemma no_axioms_ok univs retro decls :
  no_axioms (mk_global_env univs decls retro) -> axioms_ok (fun _ _ => False) decls.
Proof.
  unfold no_axioms. cbn. induction 1 as [|[kn d] rest hd _ IH]; cbn; [exact I|].
  destruct d as [cb|]; [|exact IH]. split; [|exact IH]. intros e. exact (hd e).
Qed.

Lemma safe_axioms_ok decls :
  safe_axioms_decls decls -> axioms_ok (fun rest T => safe_axiom_type rest T) decls.
Proof.
  induction decls as [|[kn [cb|mdecl]] rest IH]; cbn; [easy| |exact IH].
  intros [h1 h2]. exact (conj h1 (IH h2)).
Qed.

End ModelAxioms.
