(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config UnivConstraintType Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICUnivSubst.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelContAuto ModelNestedAuto ModelContRedex ModelTupleField.

(** * A nested block's parameter read as a virtual member (run 284)

    A single-body block [μY. Θ P Y] whose parameter at position [p1] is a
    family [P : Π Ds. s] is a container in [P] when its constructors pass
    the block check with [P] read as a SECOND member of the block
    ([virtP], body 1, no constructors, type the parameter's type), joined
    with the block itself ([ModelNestJoin]).  [vmd] builds that two-body
    block.  Its constructor fields are those of the block with every
    occurrence of the parameter replaced ([vt]), and nothing else changed:

    - a full application [P a1 .. am] (every spine sort relevant) becomes
      [tInd (kn, 1) [a1; ..; am]];
    - a partial application [P a1 .. an] ([n < m]) becomes the graph of
      the remaining [m - n] arguments, [λ x(n+1) .. xm. tInd (kn, 1) [..]]
      ([vlamp]); [n = 0] (the bare parameter) is the full graph;
    - a cast [tUpA T s f] of a parameter-headed [f] is dropped (it is
      transparent in the model);
    - the parameter's own position in the block's self-occurrences is
      kept.

    No other redex is contracted (run 283's probe contracted the
    β-redexes [(λ Σ Γ j. ..) a b c] of the fields as well; they are
    accepted unreduced: design note R284).  The transform is the identity
    on terms without the parameter. *)

Definition vdoms (T : term) : list (aname * sort * term) :=
  (fix go T := match T with tProd na sA _ A B => (na, sA, A) :: go B | _ => [] end) T.

Definition vsort (md : mutual_inductive_body) : sort :=
  match md.(ind_bodies) with idecl :: _ => idecl.(ind_sort) | [] => Sort.type0 end.

(** The parameter's type. *)
Definition vptype (p1 : nat) (md : mutual_inductive_body) : term :=
  nth p1 (map decl_type (List.rev md.(ind_params))) (tRel 0).

(** The graph of the virtual member on its last [r] arguments, the first
    ones being [args]. *)
Definition vlamp kn md (PT : term) (r : nat) (args : list term) : term :=
  let ds := vdoms PT in let m := #|ds| in
  fold_right (fun '(na, sA, A) b => tLambda na sA (vsort md) A b b)
    (tInd (mkInd kn 1) (abstract_ind_instance md) (map (lift0 r) args ++ List.rev (map tRel (seq 0 r))))
    (skipn (m - r) ds).

(** Head variable and number of arguments of a relevant application spine. *)
Fixpoint shead (t : term) : option (nat * nat) :=
  match t with
  | tApp _ _ sB _ _ f _ => if Sort.is_propositional sB then None else option_map (fun '(r, n) => (r, S n)) (shead f)
  | tRel r => Some (r, 0)
  | _ => None
  end.

Definition phd (p : nat) (t : term) : bool :=
  match t with tRel r => r =? p | _ => match shead t with Some (r, _) => r =? p | None => false end end.

Section VT.
Context (kn : kername) (p1 : nat) (vlp : nat -> list term -> term) (m o : nat).

(** [k] binders below the field, the parameter is [tRel (k + o)]. *)
Fixpoint vt (k : nat) (t : term) {struct t} : term :=
  match t with
  | tRel n => if n =? k + o then vlp m [] else tRel n
  | tApp na sA sB A B f a =>
    match shead t with
    | Some (r, n) =>
      if (r =? k + o) && (n <=? m) then vlp (m - n) (vargs k f ++ [vt k a])
      else tApp na sA sB (vt k A) (vt (S k) B) (vt k f) (vt k a)
    | None => tApp na sA sB (vt k A) (vt (S k) B) (vt k f) (vt k a)
    end
  | tUpA T s f => if phd (k + o) f then vt k f else tUpA (vt k T) s (vt k f)
  | tUp s s' A => tUp s s' (vt k A)
  | tLambda na sA sB T C M => tLambda na sA sB (vt k T) (vt (S k) C) (vt (S k) M)
  | tProd na sA sB A B => tProd na sA sB (vt k A) (vt (S k) B)
  | tInd ind u args =>
    tInd ind u (if (inductive_mind ind == kn) && (inductive_ind ind == 0)
      then mapi (fun i a => if (i == p1) && (match a with tRel n => n == k + o | _ => false end) then a else vt k a) args
      else map (vt k) args)
  | tConstruct ind c u args => tConstruct ind c u (map (vt k) args)
  | x => x
  end
with vargs (k : nat) (t : term) {struct t} : list term :=
  match t with tApp _ _ _ _ _ f a => vargs k f ++ [vt k a] | _ => [] end.
End VT.

(** The field transform at depth [k] (parameters and earlier fields). *)
Definition vfld kn p1 md (k : nat) (T : term) : term :=
  let PT := vptype p1 md in
  vt kn p1 (vlamp kn md PT) #|vdoms PT| (k - S p1) 0 T.

(** The block with its parameter [p1] as the virtual member [virtP]. *)
Definition vmd kn (p1 : nat) (md : mutual_inductive_body) : mutual_inductive_body :=
  match md with
  | Build_mutual_inductive_body fin np npr pars [b] univ var =>
    match b with Build_one_inductive_body nm idx so ty tys ke ctors prj rel =>
      Build_mutual_inductive_body fin np npr pars
        [Build_one_inductive_body nm idx so ty tys ke (map (map_constructor_body np (vfld kn p1 md)) ctors) prj rel;
         Build_one_inductive_body "virtP" [] so (vptype p1 md) tys ke [] [] rel] univ var end
  | _ => md
  end.

Module ModelVirtualMember (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelTupleField.ModelTupleField Z C.

(** The field part of the block check of the virtual-member block, with
    the containers [cs] registered before it (run 283: 661/661 on
    [convSpec0] at [p1 = 2]).  The rest of [vblock_okb] ([qbody_ok],
    [qsortsb]) rejects the block: its parameters are not sorts and three
    constructors have let-in fields (design note R284). *)
Definition vmd_fields_okb kn p1 mdecl cs φ bf cdf cwalk : bool :=
  let md := vmd kn p1 mdecl in let s0 := blk_sort md in
  forallb (tfield_okb kn md cs s0 φ bf cdf cwalk (tyf0 kn md cs s0 φ bf cdf cwalk)) (allfields md).

End ModelVirtualMember.
