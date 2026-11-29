(* Distributed under the terms of the MIT license. *)
From MetaRocq.PElim Require Import PElimAst.

(** Extend a renaming under one binder, preserving its bound variable. *)
Definition up_renaming (rho : nat -> nat) (i : nat) : nat :=
  match i with 0 => 0 | S j => S (rho j) end.

(** Rename free variables, preserving the closed eliminator heads. *)
Fixpoint rename (rho : nat -> nat) (t : term) : term :=
  match t with
  | tRel i => tRel (rho i)
  | tUp s s' A => tUp s s' (rename rho A)
  | tUpA T s f => tUpA (rename rho T) s (rename rho f)
  | tEvar ev args => tEvar ev (List.map (rename rho) args)
  | tLambda na sA sB T C M =>
      tLambda na sA sB (rename rho T) (rename (up_renaming rho) C) (rename (up_renaming rho) M)
  | tApp na sA sB A B u v =>
      tApp na sA sB (rename rho A) (rename (up_renaming rho) B) (rename rho u) (rename rho v)
  | tProd na sA sB A B => tProd na sA sB (rename rho A) (rename (up_renaming rho) B)
  | tLetIn na sB b t b' T =>
      tLetIn na sB (rename rho b) (rename rho t) (rename (up_renaming rho) b') (rename (up_renaming rho) T)
  | tInd ind ui args => tInd ind ui (List.map (rename rho) args)
  | tConstruct ind c ui args => tConstruct ind c ui (List.map (rename rho) args)
  | tProj p ui pars s c => tProj p ui (List.map (rename rho) pars) s (rename rho c)
  | tPrim p => tPrim (map_prim (rename rho) p)
  | x => x
  end.
