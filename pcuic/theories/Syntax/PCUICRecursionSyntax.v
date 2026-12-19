(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCumulativitySpec
  PCUICInductiveRenaming.
Import PCUICEnvironment.

(** Telescope operations and recursive-call abstraction shared by guards and eliminators. *)
Module RecursionSyntax.

Definition obind {A B} (o : option A) (f : A -> option B) : option B :=
  match o with Some a => f a | None => None end.

(** The check reads types as the annotation skeleton does: through the
    lifts, which only record that a type is used at a larger sort.  [strip_up]
    removes the lifts at the head of a type; [strip_up_s] also returns the
    sort of what is under them, [s] being the sort of [t]. *)
Abbreviation strip_up := PCUICCumulativitySpec.strip_up (only parsing).

Fixpoint strip_up_s (t : term) (s : sort) : term * sort :=
  match t with
  | tUp s0 _ A => strip_up_s A s0
  | _ => (t, s)
  end.

Lemma strip_up_s_fst t s : (strip_up_s t s).1 = strip_up t.
Proof. induction t in s |- *; cbn; auto. Qed.

Lemma strip_up_idem t : strip_up (strip_up t) = strip_up t.
Proof. induction t; cbn; auto. Qed.

(** The comparisons of the check with variables (the indices of the
    recursive argument, the uniform parameters of a block) read a term
    through its arity lifts as well: the erasure of a lifted variable is the
    variable (TO_REVIEW note 92). *)
Abbreviation strip_lifts := PCUICInductiveRenaming.strip_lifts (only parsing).

(** [strip_prods n t]: the [n] outermost products of [t], innermost first. *)
Fixpoint strip_prods (n : nat) (t : term) : option (context * term) :=
  match n with
  | 0 => Some ([], t)
  | S n =>
    match strip_up t with
    | tProd na sA _ A B =>
      obind (strip_prods n B) (fun '(Δ, T) => Some (Δ ++ [vass na sA A], T))
    | _ => None
    end
  end.

(** [strip_lambdas n t]: the body under the [n] outermost abstractions. *)
Fixpoint strip_lambdas (n : nat) (t : term) : option term :=
  match n, t with
  | 0, _ => Some t
  | S n, tLambda _ _ _ _ _ b => strip_lambdas n b
  | _, _ => None
  end.

(** [strip_prods_s n t s] reads the [n] outermost products, innermost first,
    and returns the remainder with its sort. For [n = 0], the remainder is [t]
    and its sort is [s]. *)
Fixpoint strip_prods_s (n : nat) (t : term) (s : sort) : option (context * term * sort) :=
  match n with
  | 0 => Some ([], t, s)
  | S n =>
    match strip_up t with
    | tProd na sA sB A B =>
      obind (strip_prods_s n B sB) (fun '(Δ, T, s') => Some (Δ ++ [vass na sA A], T, s'))
    | _ => None
    end
  end.

(** [decompose_prods] is defined in [PCUICInductiveRenaming], with the
    uniform parameters of a block below. *)
Abbreviation decompose_prods := PCUICInductiveRenaming.decompose_prods (only parsing).

(** The abstractions in front of a term, and what is under them. *)
Fixpoint peel_lambdas (t : term) : nat * term :=
  match t with
  | tLambda _ _ _ _ _ b => let '(n, c) := peel_lambdas b in (S n, c)
  | _ => (0, t)
  end.

(** The first [m] products of a type, each into a proposition. *)
Fixpoint proprods (m : nat) (t : term) : bool :=
  match m with
  | 0 => true
  | S m =>
    match strip_up t with
    | tProd _ _ s2 _ B => Sort.is_propositional s2 && proprods m B
    | _ => false
    end
  end.

(** The first [m] products of a type, each into a type. *)
Fixpoint relprods (m : nat) (t : term) : bool :=
  match m with
  | 0 => true
  | S m =>
    match strip_up t with
    | tProd _ _ s2 _ B => negb (Sort.is_propositional s2) && relprods m B
    | _ => false
    end
  end.

(** The first [m] products of a type, each into a proposition if [b], into a
    type otherwise. *)
Definition sorted_prods (b : bool) (m : nat) (t : term) : bool :=
  if b then proprods m t else relprods m t.

(** [map_option_out] on the terms of a primitive value. *)
Definition prim_mapo (f : term -> option term) (p : prim_val) : option prim_val :=
  let '(t; m) := p in
  match m in prim_model _ t return option prim_val with
  | primIntModel i => Some (primInt; primIntModel i)
  | primFloatModel x => Some (primFloat; primFloatModel x)
  | primStringModel x => Some (primString; primStringModel x)
  | primArrayModel a =>
    obind (f a.(array_type)) (fun ty => obind (f a.(array_default)) (fun d =>
    obind (map_option_out (map f a.(array_value))) (fun vs =>
      Some (primArray; primArrayModel {| array_universe := a.(array_universe);
        array_type := ty; array_default := d; array_value := vs |}))))
  end.

(** ** Replacing recursive calls

    [abstract] maps a term living in [Γ ,,, fix_context ,,, local] to one
    living in [Γ ,,, local ,,, ihs], where [local] has [nloc] binders and
    [ihs] has [nih]: the functions of the block disappear, and [call]
    decides what an occurrence of one of them, applied to the (already
    abstracted) arguments of the stack, becomes. *)
Section Abstract.
  Context (nloc nfix nih : nat)
    (call : nat (* depth *) -> nat (* definition *) -> list app_annot -> option term).

  Definition abstract_var (k i : nat) : term :=
    if i <? k then tRel i
    else if i <? k + nloc then tRel (i + nih)
    else tRel (i - nfix + nih).

  Fixpoint abstract (k : nat) (stk : list app_annot) (t : term) {struct t} : option term :=
    let ret t' := Some (mkApps t' stk) in
    let abs k := abstract k [] in
    let abs_list k l := map_option_out (map (abs k) l) in
    match t with
    | tRel i =>
      if (k + nloc <=? i) && (i <? k + nloc + nfix)
      then call k (k + nloc + nfix - 1 - i) stk
      else ret (abstract_var k i)
    | tVar _ | tSort _ | tConst _ _ | tNat _ _ => ret t
    | tUp s s' A => obind (abs k A) (fun A' => ret (tUp s s' A'))
    | tStr n p e => obind (abs k e) (fun e' => ret (tStr n p e'))
    | tUpA T s' f =>
      obind (abs k T) (fun T' => obind (abs k f) (fun f' => ret (tUpA T' s' f')))
    | tEvar ev args => obind (abs_list k args) (fun args' => ret (tEvar ev args'))
    | tPrim pr => obind (prim_mapo (abs k) pr) (fun pr' => ret (tPrim pr'))
    | tProd na sA sB A B =>
      obind (abs k A) (fun A' => obind (abs (S k) B) (fun B' =>
        ret (tProd na sA sB A' B')))
    | tLambda na sA sB A B b =>
      obind (abs k A) (fun A' => obind (abs (S k) B) (fun B' =>
      obind (abs (S k) b) (fun b' => ret (tLambda na sA sB A' B' b'))))
    | tLetIn na sB b B t T =>
      obind (abs k b) (fun b' => obind (abs k B) (fun B' =>
      obind (abs (S k) t) (fun t' => obind (abs (S k) T) (fun T' =>
        ret (tLetIn na sB b' B' t' T')))))
    | tApp na sA sB A B u v =>
      obind (abs k A) (fun A' => obind (abs (S k) B) (fun B' =>
      obind (abs k v) (fun v' =>
        abstract k (mk_app_annot na sA sB A' B' v' :: stk) u)))
    | tInd ind u args =>
      obind (abs_list k args) (fun args' => ret (tInd ind u args'))
    | tConstruct ind c u args =>
      obind (abs_list k args) (fun args' => ret (tConstruct ind c u args'))
    | tCase ci p c brs =>
      obind (abs_list k p.(pparams)) (fun pars' =>
      obind (abs_list k p.(pindices)) (fun inds' =>
      obind (abs (#|p.(pcontext)| + k) p.(preturn)) (fun ret' =>
      obind (abs k c) (fun c' =>
      obind (map_option_out (map (fun br =>
               obind (abs (#|br.(bcontext)| + k) br.(bbody)) (fun b' =>
                 Some {| bcontext := br.(bcontext); bbody := b' |})) brs)) (fun brs' =>
        ret (tCase ci {| pparams := pars'; pindices := inds'; psort := p.(psort);
                         puinst := p.(puinst); pcontext := p.(pcontext);
                         preturn := ret' |} c' brs'))))))
    | tProj pr u pars s c =>
      obind (abs_list k pars) (fun pars' => obind (abs k c) (fun c' =>
        ret (tProj pr u pars' s c')))
    | tFix mfix idx =>
      obind (map_option_out (map (fun d =>
               obind (abs k d.(dtype)) (fun ty => obind (abs (#|mfix| + k) d.(dbody)) (fun bo =>
                 Some {| dname := d.(dname); dtype := ty; dbody := bo;
                         rarg := d.(rarg); dsort := d.(dsort) |}))) mfix)) (fun mfix' =>
        ret (tFix mfix' idx))
    | tCoFix mfix idx =>
      obind (map_option_out (map (fun d =>
               obind (abs k d.(dtype)) (fun ty => obind (abs (#|mfix| + k) d.(dbody)) (fun bo =>
                 Some {| dname := d.(dname); dtype := ty; dbody := bo;
                         rarg := d.(rarg); dsort := d.(dsort) |}))) mfix)) (fun mfix' =>
        ret (tCoFix mfix' idx))
    end.
End Abstract.

(** No call is allowed. *)
Definition no_call (_ _ : nat) (_ : list app_annot) : option term := None.

End RecursionSyntax.
