(* Distributed under the terms of the MIT license. *)
(** Raw syntax of PCUIC with primitive eliminators. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Export Primitive Universes BasicAst Environment.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Export PCUICPrimitive.

Declare Scope pelim.
Delimit Scope pelim with pelim.
Open Scope pelim.

#[local] Set Primitive Projections.
(** An ordinary application stores its domain, codomain and argument. *)
Record app_annot_ {term : Type} := mk_app_annot {
  aa_name : aname ;
  aa_sdom : sort ;
  aa_scod : sort ;
  aa_dom : term ;
  aa_cod : term ;
  aa_arg : term }.
#[local] Unset Primitive Projections.
From MetaRocq.Utils Require Import MRNoConfusion.

Derive NoConfusion for app_annot_.
Arguments app_annot_ : clear implicits.
Arguments mk_app_annot {_}.

(** In [tApp na sA sB A B f a] the codomain [B] lives under ONE binder and the
    domain and the argument do not, so an operation indexed by a de Bruijn
    depth reaches an annotation at two different depths.  Universe-level
    operations do not shift, and they also have to reach the two sorts. *)
Definition map_annot_k {term term' : Type} (f : nat -> term -> term') (k : nat)
    (a : app_annot_ term) : app_annot_ term' :=
  {| aa_name := a.(aa_name); aa_sdom := a.(aa_sdom); aa_scod := a.(aa_scod);
     aa_dom := f k a.(aa_dom); aa_cod := f (S k) a.(aa_cod);
     aa_arg := f k a.(aa_arg) |}.

(** Map term annotations and their recorded sorts. *)
Definition map_annot_su {term term' : Type} (fs : sort -> sort) (f : term -> term')
    (a : app_annot_ term) : app_annot_ term' :=
  {| aa_name := a.(aa_name); aa_sdom := fs a.(aa_sdom); aa_scod := fs a.(aa_scod);
     aa_dom := f a.(aa_dom); aa_cod := f a.(aa_cod); aa_arg := f a.(aa_arg) |}.

(** Test annotations at their respective binder depths. *)
Definition test_annot_k {term : Type} (f : nat -> term -> bool) (k : nat)
    (a : app_annot_ term) : bool :=
  f k a.(aa_dom) && f (S k) a.(aa_cod) && f k a.(aa_arg).

(** Test both recorded sorts and term annotations. *)
Definition test_annot_ku {term : Type} (fs : nat -> sort -> bool) (f : nat -> term -> bool)
    (k : nat) (a : app_annot_ term) : bool :=
  fs k a.(aa_sdom) && fs k a.(aa_scod)
  && f k a.(aa_dom) && f (S k) a.(aa_cod) && f k a.(aa_arg).

#[warning="-register-all"] Inductive term :=
| tRel (n : nat)
| tVar (i : ident) (* For free variables (e.g. in a goal) *)
| tEvar (n : nat) (l : list term)
| tSort (u : sort)
| tUp (s s' : sort) (A : term)
(** Binders and ordinary applications retain PCUIC's type and sort caches.
    Their scope is part of the syntax; no typing or conversion is defined here. *)
| tProd (na : aname) (sA sB : sort) (A B : term)
| tLambda (na : aname) (sA sB : sort) (A B t : term)
  (* [tLambda na sA sB A B t] has type [tProd na sA sB A B] *)
| tLetIn (na : aname) (sB : sort) (b B t T : term)
  (* let na := b : B in t, of type [T {0 := b}] *)
| tApp (na : aname) (sA sB : sort) (A B : term) (u v : term)
  (* [tApp na sA sB A B f a] has type [B {0 := a}] *)
| tConst (k : kername) (ui : Instance.t)
(** Inductive types and constructors carry their arguments as plain terms,
    in declaration order. Future typing rules will require full application;
    the raw syntax permits arbitrary argument lists. *)
| tInd (ind : inductive) (ui : Instance.t) (args : list term)
| tConstruct (ind : inductive) (n : nat) (ui : Instance.t) (args : list term)
| tProj (p : projection) (ui : Instance.t) (params : list term)
    (s : sort) (c : term)
  (* [s] records the sort of the instantiated projection type. *)
(** An unapplied eliminator head. [s] is its elimination sort; ordinary
    annotated applications supply parameters, motives, methods and scrutinee. *)
| tElim (ind : inductive) (ui : Instance.t) (s : sort)
| tPrim (prim : prim_val term)
| tUpA (T : term) (s' : sort) (f : term)
| tNat (ind : inductive) (value : NatLit.natlit).


Abbreviation prim_val := (prim_val term).

Abbreviation tInt i := (tPrim (_; primIntModel i)) (only parsing).
Abbreviation tFloat f := (tPrim (_; primFloatModel f)) (only parsing).
Abbreviation tString s := (tPrim (_; primStringModel s)) (only parsing).

(** Ordinary application spines carry one annotation per argument. *)
Abbreviation app_annot := (app_annot_ term).

(** Build an ordinary application from its argument annotation. *)
Definition mkApp (u : app_annot) (t : term) : term :=
  tApp u.(aa_name) u.(aa_sdom) u.(aa_scod) u.(aa_dom) u.(aa_cod) t u.(aa_arg).

(** Apply an annotated argument spine from left to right. *)
Fixpoint mkApps (t : term) (us : list app_annot) : term :=
  match us with
  | nil => t
  | u :: us => mkApps (mkApp u t) us
  end.

(** Test whether the outermost node is an ordinary application. *)
(** Arity lifts (TO_REVIEW notes 87 and 88).  [arity_concl T] is the sort
    concluding the syntactic arity [T]; [arity_up T s'] replaces it by
    [tSort s'] and recomputes the product sorts stored on the way;
    [up_at T s' f] lifts [f : T] to [arity_up T s'], as [tUp] when [T] is a
    sort and as [tUpA] otherwise. *)
Fixpoint arity_concl (T : term) : option sort :=
  match T with
  | tSort s => Some s
  | tProd _ _ _ _ B => arity_concl B
  | _ => None
  end.

Fixpoint arity_up_sort (T : term) (s' : sort) : sort :=
  match T with
  | tProd _ sA _ _ B => Sort.sort_of_product sA (arity_up_sort B s')
  | _ => Sort.super s'
  end.

Fixpoint arity_up (T : term) (s' : sort) : term :=
  match T with
  | tProd na sA _ A B => tProd na sA (arity_up_sort B s') A (arity_up B s')
  | _ => tSort s'
  end.

(** [arity_relevant T]: [T] is a syntactic arity none of whose stored
    codomain sorts is propositional (TO_REVIEW note 112).  The typing rule of
    the arity lift compares the stored sorts with this test: [arity_up]
    recomputes them, never to a propositional sort, so a lift along an arity
    with a propositional stored sort would change the kind of a product. *)
Fixpoint arity_relevant (T : term) : bool :=
  match T with
  | tSort _ => true
  | tProd _ _ sB _ B => negb (Sort.is_propositional sB) && arity_relevant B
  | _ => false
  end.

Definition up_at (T : term) (s' : sort) (f : term) : term :=
  match T with
  | tSort s => tUp s s' f
  | _ => tUpA T s' f
  end.

Definition isApp (t : term) : bool :=
  match t with
  | tApp _ _ _ _ _ _ _ => true
  | _ => false
  end.

(** Test whether the outermost node is a lambda. *)
Definition isLambda (t : term) : bool :=
  match t with
  | tLambda _ _ _ _ _ _ => true
  | _ => false
  end.

(** Lifting and simultaneous substitution traverse every annotation. *)
Fixpoint lift (n k : nat) (t : term) : term :=
  match t with
  | tRel i => tRel (if Nat.leb k i then (n + i) else i)
  | tUp s s' A => tUp s s' (lift n k A)
  | tUpA T s' f => tUpA (lift n k T) s' (lift n k f)
  | tEvar ev args => tEvar ev (List.map (lift n k) args)
  | tLambda na sA sB T C M =>
      tLambda na sA sB (lift n k T) (lift n (S k) C) (lift n (S k) M)
  | tApp na sA sB A B u v =>
      tApp na sA sB (lift n k A) (lift n (S k) B) (lift n k u) (lift n k v)
  | tProd na sA sB A B => tProd na sA sB (lift n k A) (lift n (S k) B)
  | tLetIn na sB b t b' T =>
      tLetIn na sB (lift n k b) (lift n k t) (lift n (S k) b') (lift n (S k) T)
  | tInd ind ui args => tInd ind ui (List.map (lift n k) args)
  | tConstruct ind c ui args => tConstruct ind c ui (List.map (lift n k) args)
  | tProj p ui pars s c => tProj p ui (List.map (lift n k) pars) s (lift n k c)
  | tPrim p => tPrim (map_prim (lift n k) p)
  | x => x
  end.

Abbreviation lift0 n := (lift n 0).

(** Parallel substitution: it assumes that all terms in the substitution live in the
    same context. *)

Fixpoint subst (s : list term) (k : nat) (u : term) : term :=
  match u with
  | tRel n =>
    if Nat.leb k n then
      match nth_error s (n - k) with
      | Some b => lift0 k b
      | None => tRel (n - List.length s)
      end
    else tRel n
  | tUp s0 s1 A => tUp s0 s1 (subst s k A)
  | tUpA T s1 f => tUpA (subst s k T) s1 (subst s k f)
  | tEvar ev args => tEvar ev (List.map (subst s k) args)
  | tLambda na sA sB T C M =>
      tLambda na sA sB (subst s k T) (subst s (S k) C) (subst s (S k) M)
  | tApp na sA sB A B u v =>
      tApp na sA sB (subst s k A) (subst s (S k) B) (subst s k u) (subst s k v)
  | tProd na sA sB A B => tProd na sA sB (subst s k A) (subst s (S k) B)
  | tLetIn na sB b ty b' T =>
      tLetIn na sB (subst s k b) (subst s k ty) (subst s (S k) b')
        (subst s (S k) T)
  | tInd ind ui args => tInd ind ui (List.map (subst s k) args)
  | tConstruct ind c ui args => tConstruct ind c ui (List.map (subst s k) args)
  | tProj p ui pars sp c => tProj p ui (List.map (subst s k) pars) sp (subst s k c)
  | tPrim p => tPrim (map_prim (subst s k) p)
  | x => x
  end.

(** Substitutes [t1 ; .. ; tn] in u for [Rel 0; .. Rel (n-1)] *in parallel* *)
Abbreviation subst0 t := (subst t 0).
(** Substitute one term at de Bruijn index [k]. *)
Definition subst1 (t : term) (k : nat) (u : term) : term := subst [t] k u.
Abbreviation subst10 t := (subst1 t 0).
Set Warnings "-postfix-notation-not-level-1".
Notation "M { j := N }" := (subst1 N j M) (at level 10, right associativity).

(** Test whether every variable, including in caches, is below [k]. *)
Fixpoint closedn (k : nat) (t : term) : bool :=
  match t with
  | tRel i => Nat.ltb i k
  | tEvar ev args => List.forallb (closedn k) args
  | tProd _ _ _ T M => closedn k T && closedn (S k) M
  | tLambda _ _ _ T C M => closedn k T && closedn (S k) C && closedn (S k) M
  | tApp _ _ _ A B u v =>
      closedn k A && closedn (S k) B && closedn k u && closedn k v
  | tLetIn na _ b t b' T =>
      closedn k b && closedn k t && closedn (S k) b' && closedn (S k) T
  | tUp _ _ A => closedn k A
  | tUpA T _ f => closedn k T && closedn k f
  | tElim _ _ _ => true
  | tInd _ _ args => forallb (closedn k) args
  | tConstruct _ _ _ args => forallb (closedn k) args
  | tProj p _ pars _ c => forallb (closedn k) pars && closedn k c
  | tPrim p => test_prim (closedn k) p
  | _ => true
  end.

(** Test absence of variables [k] through [k + n - 1], including in caches. *)
Fixpoint noccur_between (k n : nat) (t : term) : bool :=
  match t with
  | tRel i => Nat.ltb i k || Nat.leb (k + n) i
  | tEvar ev args => List.forallb (noccur_between k n) args
  | tProd _ _ _ T M => noccur_between k n T && noccur_between (S k) n M
  | tLambda _ _ _ T C M =>
      noccur_between k n T && noccur_between (S k) n C && noccur_between (S k) n M
  | tApp _ _ _ A B u v =>
      noccur_between k n A && noccur_between (S k) n B
      && noccur_between k n u && noccur_between k n v
  | tLetIn na _ b t b' T =>
      noccur_between k n b && noccur_between k n t
      && noccur_between (S k) n b' && noccur_between (S k) n T
  | tUp _ _ A => noccur_between k n A
  | tUpA T _ f => noccur_between k n T && noccur_between k n f
  | tElim _ _ _ => true
  | tInd _ _ args => forallb (noccur_between k n) args
  | tConstruct _ _ _ args => forallb (noccur_between k n) args
  | tProj p _ pars _ c => forallb (noccur_between k n) pars && noccur_between k n c
  | tPrim p => test_prim (noccur_between k n) p
  | _ => true
  end.

(** Instantiate universe variables in terms, sorts and eliminator instances. *)
#[global]
Instance subst_instance_constr : UnivSubst term :=
  fix subst_instance_constr (u : Instance.t) (c : term) {struct c} : term :=
  match c with
  | tRel _ | tVar _ | tNat _ _ => c
  | tUp s s' A => tUp (subst_instance_sort u s) (subst_instance_sort u s') (subst_instance_constr u A)
  | tUpA T s' f => tUpA (subst_instance_constr u T) (subst_instance_sort u s') (subst_instance_constr u f)
  | tEvar ev args => tEvar ev (List.map (subst_instance_constr u) args)
  | tSort s => tSort (subst_instance_sort u s)
  | tConst c u' => tConst c (subst_instance_instance u u')
  | tElim ind ui s =>
      tElim ind (subst_instance_instance u ui) (subst_instance_sort u s)
  | tInd i u' args =>
      tInd i (subst_instance_instance u u') (List.map (subst_instance_constr u) args)
  | tConstruct ind k u' args =>
      tConstruct ind k (subst_instance_instance u u')
        (List.map (subst_instance_constr u) args)
  | tLambda na sA sB T C M =>
      tLambda na (subst_instance_sort u sA) (subst_instance_sort u sB)
        (subst_instance_constr u T) (subst_instance_constr u C)
        (subst_instance_constr u M)
  | tApp na sA sB A B f v =>
      tApp na (subst_instance_sort u sA) (subst_instance_sort u sB)
        (subst_instance_constr u A) (subst_instance_constr u B)
        (subst_instance_constr u f) (subst_instance_constr u v)
  | tProd na sA sB A B =>
      tProd na (subst_instance_sort u sA) (subst_instance_sort u sB)
        (subst_instance_constr u A) (subst_instance_constr u B)
  | tLetIn na sB b ty b' T =>
      tLetIn na (subst_instance_sort u sB)
        (subst_instance_constr u b) (subst_instance_constr u ty)
        (subst_instance_constr u b') (subst_instance_constr u T)
  | tProj p ui pars s c =>
      tProj p (subst_instance_instance u ui)
        (List.map (subst_instance_constr u) pars)
        (subst_instance_sort u s) (subst_instance_constr u c)
  | tPrim p => tPrim (mapu_prim (subst_instance_universe u) (subst_instance_constr u) p)
  end.

(** Instantiate the recorded sorts and terms of an application annotation. *)
#[global]
Instance subst_instance_annot : UnivSubst app_annot :=
  fun u => map_annot_su (subst_instance_sort u) (subst_instance_constr u).

(** Test closure over [k] universe variables, including recorded sorts. *)
Fixpoint closedu (k : nat) (t : term) : bool :=
  match t with
  | tSort s => closedu_sort k s
  | tUp s s' A => closedu_sort k s && closedu_sort k s' && closedu k A
  | tUpA T s' f => closedu k T && closedu_sort k s' && closedu k f
  | tElim _ u s => closedu_instance k u && closedu_sort k s
  | tInd _ u args => closedu_instance k u && forallb (closedu k) args
  | tConstruct _ _ u args => closedu_instance k u && forallb (closedu k) args
  | tConst _ u => closedu_instance k u
  | tRel i => true
  | tEvar ev args => forallb (closedu k) args
  | tProd _ sA sB T M =>
      closedu_sort k sA && closedu_sort k sB && closedu k T && closedu k M
  | tLambda _ sA sB T C M =>
      closedu_sort k sA && closedu_sort k sB
      && closedu k T && closedu k C && closedu k M
  | tApp _ sA sB A B u v =>
      closedu_sort k sA && closedu_sort k sB
      && closedu k A && closedu k B && closedu k u && closedu k v
  | tLetIn na sB b t b' T =>
      closedu_sort k sB
      && closedu k b && closedu k t && closedu k b' && closedu k T
  | tProj p ui pars s c =>
      closedu_instance k ui && closedu_sort k s
      && forallb (closedu k) pars && closedu k c
  | tPrim p => test_primu (closedu_universe k) (closedu k) p
  | _ => true
  end.

(** Block occurrence follows PCUIC positivity: type caches are ignored. *)
Fixpoint no_ind_occ (kn : kername) (t : term) : bool :=
  match t with
  | tRel _ | tVar _ | tSort _ | tConst _ _ => true
  | tEvar ev args => forallb (no_ind_occ kn) args
  | tProd _ _ _ A B => no_ind_occ kn A && no_ind_occ kn B
  | tLambda _ _ _ A _ t => no_ind_occ kn A && no_ind_occ kn t
  | tLetIn _ _ b B t _ =>
      no_ind_occ kn b && no_ind_occ kn B && no_ind_occ kn t
  | tApp _ _ _ _ _ u v => no_ind_occ kn u && no_ind_occ kn v
  | tNat ind _ => negb (kn == ind.(inductive_mind))
  | tUp _ _ A => no_ind_occ kn A
  | tUpA _ _ f => no_ind_occ kn f (* the arity is an annotation, as at [tApp] *)
  | tElim ind _ _ => negb (kn == ind.(inductive_mind))
  | tInd ind _ args =>
      negb (kn == ind.(inductive_mind)) && forallb (no_ind_occ kn) args
  | tConstruct ind _ _ args =>
      negb (kn == ind.(inductive_mind)) && forallb (no_ind_occ kn) args
  | tProj p _ _ _ c =>
      negb (kn == p.(proj_ind).(inductive_mind)) && no_ind_occ kn c
  | tPrim p => test_prim (no_ind_occ kn) p
  end.

(** Test every block name in computational syntax, including eliminator heads. *)
Fixpoint all_ind_occ (P : kername -> bool) (t : term) : bool :=
  match t with
  | tRel _ | tVar _ | tSort _ | tConst _ _ => true
  | tEvar ev args => forallb (all_ind_occ P) args
  | tProd _ _ _ A B => all_ind_occ P A && all_ind_occ P B
  | tLambda _ _ _ A _ t => all_ind_occ P A && all_ind_occ P t
  | tLetIn _ _ b B t _ =>
      all_ind_occ P b && all_ind_occ P B && all_ind_occ P t
  | tApp _ _ _ _ _ u v => all_ind_occ P u && all_ind_occ P v
  | tNat ind _ => P ind.(inductive_mind)
  | tUp _ _ A => all_ind_occ P A
  | tUpA _ _ f => all_ind_occ P f
  | tElim ind _ _ => P ind.(inductive_mind)
  | tInd ind _ args => P ind.(inductive_mind) && forallb (all_ind_occ P) args
  | tConstruct ind _ _ args => P ind.(inductive_mind) && forallb (all_ind_occ P) args
  | tProj p _ _ _ c => P p.(proj_ind).(inductive_mind) && all_ind_occ P c
  | tPrim p => test_prim (all_ind_occ P) p
  end.

(** Test absence of variables [k] through [k + n - 1] in computational
    syntax, following the same cache policy as [no_ind_occ]. *)
Fixpoint noccur_plain (k n : nat) (t : term) : bool :=
  match t with
  | tRel i => Nat.ltb i k || Nat.leb (k + n) i
  | tVar _ | tSort _ | tConst _ _ | tNat _ _ => true
  | tEvar ev args => forallb (noccur_plain k n) args
  | tProd _ _ _ A B => noccur_plain k n A && noccur_plain (S k) n B
  | tLambda _ _ _ A _ t => noccur_plain k n A && noccur_plain (S k) n t
  | tLetIn _ _ b B t _ =>
      noccur_plain k n b && noccur_plain k n B && noccur_plain (S k) n t
  | tApp _ _ _ _ _ u v => noccur_plain k n u && noccur_plain k n v
  | tUp _ _ A => noccur_plain k n A
  | tUpA _ _ f => noccur_plain k n f
  | tElim _ _ _ => true
  | tInd _ _ args => forallb (noccur_plain k n) args
  | tConstruct _ _ _ args => forallb (noccur_plain k n) args
  | tProj _ _ _ _ c => noccur_plain k n c
  | tPrim p => test_prim (noccur_plain k n) p
  end.

(** Adapter to the shared context and declaration definitions. *)
Module PElimTerm <: Term.

  Definition term := term.
  Definition app_annot := app_annot.
  Definition mk_app_annot := @mk_app_annot term.
  Definition aa_arg := @aa_arg term.
  Definition map_annot_k := @map_annot_k term term.
  Definition test_annot_k := @test_annot_k term.
  Definition subst_instance_annot : UnivSubst app_annot := subst_instance_annot.

  Definition tRel := tRel.
  Definition tSort := tSort.
  Definition tUp := tUp.
  Definition tUpA := tUpA.
  Definition tProd := tProd.
  Definition tLambda := tLambda.
  Definition tLetIn := tLetIn.
  Definition tInd := tInd.
  Definition tConst := tConst.
  Definition tProj := tProj.
  Definition mkApps := mkApps.

  Definition lift := lift.
  Definition subst := subst.
  Definition closedn := closedn.
  Definition noccur_between := noccur_between.
  Definition no_ind_occ := no_ind_occ.
  Definition all_ind_occ := all_ind_occ.
  Definition noccur_plain := noccur_plain.
  Definition subst_instance_constr : UnivSubst term := subst_instance.
End PElimTerm.

(** Instantiate contexts, global declarations, lookups and their syntax operations. *)
Module PElimEnvironment := Environment PElimTerm.
Export PElimEnvironment.
#[export] Remove Hints PElimTerm.subst_instance_constr : typeclass_instances.
(* Export rather than Include to avoid duplicating the functor's rewrite hints. *)
