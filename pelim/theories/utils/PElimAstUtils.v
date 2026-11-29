(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PElim Require Export PElimAst.

(** Decompose an arity, retaining products and local definitions. *)
Fixpoint destArity (Γ : context) (t : term) : option (context * sort) :=
  match t with
  | tProd na sA _ A B => destArity (Γ ,, vass na sA A) B
  | tLetIn na sB b B t _ => destArity (Γ ,, vdef na sB b B) t
  | tSort s => Some (Γ, s)
  | _ => None
  end.


(** Collect annotated applications from the head outward. *)
Fixpoint decompose_app_rec (t : term) (arguments : list app_annot) : term * list app_annot :=
  match t with
  | tApp na sA sB A B function argument =>
      decompose_app_rec function (mk_app_annot na sA sB A B argument :: arguments)
  | _ => (t, arguments)
  end.

(** Recover the head and its annotated application spine. *)
Definition decompose_app (t : term) : term * list app_annot :=
  decompose_app_rec t [].
