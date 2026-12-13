(* Distributed under the terms of the MIT license. *)
(** Run 256: universe-polymorphic containers.  The REAL quoted [list] of
    the elaborated [typing] environment ([el_rest_b] of
    [NestedMvpElabTests], polymorphic with parameter sort [Type@{lvar 0}]
    and block sort [max(Set, lvar 0)]) registers as a container: the
    sort checks compare levels by [lvl_eqb] instead of syntactic
    equality of sorts. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.SetModel Require Import NestedMvpElabTests.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelNestedShape.
Local Open Scope bs_scope.

Module ModelContPolyTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedShape.ModelNestedShape Z C.
Set Default Goal Selector "!".

(** The suffix of the quoted environment that starts at a given name. *)
Fixpoint from_name (n : ident) (decls : global_declarations) : global_declarations :=
  match decls with [] => [] | (kn, d) :: rest => if kn.2 == n then decls else from_name n rest end.

(** The declaration of [list] in the quoted environment (it mentions no
    other declaration), evaluated once; [rl_env_eq] certifies the value. *)
Definition rl_env : global_declarations := Eval vm_compute in firstn 1 (from_name "list" el_rest_b).
Lemma rl_env_eq : rl_env = firstn 1 (from_name "list" el_rest_b).
Proof. vm_compute. reflexivity. Qed.
Definition rl_kn : kername := (MPfile ["Datatypes"; "Init"; "Corelib"], "list").

Definition lv0 : sort := sType (Universe.of_level (Level.lvar 0)).

(** The real [list] is polymorphic; its block sort [max(Set, lvar 0)] is
    syntactically different from its parameter sort [Type@{lvar 0}] and
    has the same level. *)
Lemma rl_poly : match rl_env with
  | (kn, InductiveDecl md) :: _ =>
      (kn == rl_kn) &&
      match md.(ind_universes) with Polymorphic_ctx _ => true | _ => false end &&
      (map decl_type md.(ind_params) == [tSort lv0]) &&
      forallb (fun i => negb (i.(ind_sort) == lv0) && lvl_eqb i.(ind_sort) lv0) md.(ind_bodies)
  | _ => false end = true.
Proof. vm_compute. reflexivity. Qed.

(** It registers, at its parameter, with no index. *)
Lemma rl_cs : map (fun c => (c.(ce_kn), c.(ce_p1), c.(ce_nq))) (cs_of rl_env) = [(rl_kn, 0, 0)].
Proof. vm_compute. reflexivity. Qed.

Lemma rl_cont : cont_okb rl_env.
Proof. vm_compute. reflexivity. Qed.

(** The semantic payoff: the real [list] is a container of the model of its
    environment (its [ccomp] at level [lvl (sub u v) (ce_s0 c)] and the
    smallness of its fibres, for every instance [u]). *)
Lemma rl_cont_ok c cs : cs_of rl_env = c :: cs -> cont_ok (genv_of rl_env) c.
Proof. intros e. pose proof (cs_env rl_env rl_cont) as h. rw e in h. exact (fst h). Qed.

End ModelContPolyTests.
