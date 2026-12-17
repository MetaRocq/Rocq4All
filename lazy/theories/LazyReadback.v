(* Distributed under the terms of the MIT license. *)
(** * LazyReadback.v — the weak-head readback (WP-B1; facts: WP-D3)

    Two functions, both structural, neither forcing a suspension nor
    re-running the machine:

    - [trbw : tvalue -> option il]: the executable decoding of a value of
      the tree evaluator, clause by clause [ILLazyDecode.tdec]'s: a
      closure is its λ-nest closed by its environment's decodings
      ([dsubst]), a local thunk its GHOST payload closed by its ghost
      environment (whatever the state of its suspension: a thunk reads
      back as its code), a global thunk its atom, a block the saturated
      constructor spine (ghost parameters decoded in their environment,
      then the fields), a product its domain and the codomain closure's
      body, an accumulator its atom applied to its arguments.  One
      departure from [tdec], for head normality: a partial application
      ([Tpap]) of a λ-nest, or of a fixpoint already unfolded on a
      constructor (the skip bit), is decoded as the nest's remaining
      binders with the arguments bound, not as the application [tdec]
      gives (a β-redex, resp. a fix redex): it is the [ired]-reduct of
      [tdec]'s decoding by [#|args|] β-steps (and the fix unfolding),
      [pap_ok] guaranteeing the shape ([ILLazyInv.v:46-55]); WP-D3 states
      [tdec v T -> trbw v = Some u -> ired T u].  The pap under [TAfix]
      (the fixpoint up to its blocked recursive argument) stays an
      application.  [None]
      exactly when a [Tbot] is met (no value), or a product's codomain
      is not a closure (never built by the evaluator).  WP-D3 proves
      soundness as above and [trbw_mono]; the
      decoding never inspects [Thunk.force], so a value that is further
      evaluated ([tle]) reads back the same.
    - [il_to_tterm : tables -> nat -> il -> Ast.term]: the IL term back
      to Template syntax at a de Bruijn depth (il2's
      [TransPcuicFast.il_to_pcuic_fast_in], [:124], restated: Template
      branches carry names only, so no oracle and no context cache).  It
      undoes the front end's encodings: [AHyp j] at depth [d] is
      [tRel (j + d)]; the frozen alias [(ind, true)] is [ind]; the
      instance entry [(u, Some m)] splits the parameter list into
      [pparams] and [pinvert := Some] of its last [m] terms
      ([(u, None)]: [pinvert := None]); an application of [ACofix meta i]
      is the cofixpoint [tCoFix mfix i] (each component's type, and its
      body with the [#|mfix|] encoding binders removed) applied to the
      remaining arguments; n-ary application is rebuilt with [mkApps]
      (flattening); laziness markers are dropped.  An encoding atom met
      on its own (never, on the front end's output) reads back as
      [tVar "#lazy"], on which the driver answers [None]. *)

From Stdlib Require Import List Arith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast TemplateBasicAst.
From IL2 Require Import IL ILRed ILMachine ILDecode Thunk ILLazyMachine.
From MetaRocq.Lazy Require Import LazyFront.
Import ListNotations.

Module T := Ast.
Module B := TemplateBasicAst.

Local Notation "'let*' x ':=' a 'in' b" :=
  (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

(** ** 1. [trbw]: decoding a value *)

(** The body of a λ-nest under its first [k] binders. *)
Fixpoint drop_lams (k : nat) (t : il) : il :=
  match k, t with
  | S k, Ilam _ _ b => drop_lams k b
  | _, _ => t
  end.

(** The decodings of a fixpoint body's environment
    ([tfix_env_from mfix rho #|mfix|]: the components, last first, then
    [rho]), from those of [rho]. *)
Definition fix_env_dec (mfix : list (aname * il * nat * il)) (es : list il) : list il :=
  (fix go (k : nat) : list il :=
     match k with O => es | S k' => dsubst es 0 (Ifix mfix k') :: go k' end) #|mfix|.

Fixpoint trbw (v : tvalue) : option il :=
  let fix trbws (vs : list tvalue) : option (list il) :=
    match vs with
    | [] => Some []
    | v :: vs' => let* t := trbw v in let* ts := trbws vs' in Some (t :: ts)
    end in
  match v with
  | Tclos t rho => let* es := trbws rho in Some (dsubst es 0 t)
  | Tpap f args skip =>
      let* ts := trbws args in
      match f, skip with
      | Tclos t rho, false =>
          (* an under-applied λ-nest: its remaining binders, the arguments
             bound ([bind_nest]'s environment) *)
          let* es := trbws rho in
          if Nat.ltb #|args| (tnest_arity t) then Some (dsubst (List.rev ts ++ es) 0 (drop_lams #|args| t))
          else let* tf := trbw f in Some (mkIApps tf ts)
      | Tfix mfix rho i, true =>
          (* a fixpoint unfolded on a constructor ([grabrec]) whose body's
             λ-nest is under-applied *)
          let* es := trbws rho in
          match nth_error mfix i with
          | Some d =>
              if Nat.ltb (fd_rarg d) #|args| && Nat.ltb #|args| (tnest_arity (fd_body d)) then
                Some (dsubst (List.rev ts ++ fix_env_dec mfix es) 0 (drop_lams #|args| (fd_body d)))
              else let* tf := trbw f in Some (mkIApps tf ts)
          | None => let* tf := trbw f in Some (mkIApps tf ts)
          end
      | _, _ => let* tf := trbw f in Some (mkIApps tf ts)
      end
  | Tfix mfix rho i => let* es := trbws rho in Some (dsubst es 0 (Ifix mfix i))
  | Tthunk (None, p, e) _ => let* es := trbws e in Some (dsubst es 0 p)
  | Tthunk (Some g, _, _) _ => Some (Iatom g)
  | Tblock r np bt prho fs =>
      let* es := trbws prho in let* ts := trbws fs in
      Some (mkIApps (Ictor r) (map (dsubst es 0) (tblock_pars np bt) ++ ts))
  | Tprod na vA vB =>
      let* tA := trbw vA in let* tB := trbw vB in
      match tB with Ilam _ _ B' => Some (Iprod na tA B') | _ => None end
  | Taccu a args => let* ta := trbw_atom a in let* ts := trbws args in Some (mkIApps ta ts)
  | Tbot => None
  end
with trbw_atom (a : tatom) : option il :=
  let fix trbws (vs : list tvalue) : option (list il) :=
    match vs with
    | [] => Some []
    | v :: vs' => let* t := trbw v in let* ts := trbws vs' in Some (t :: ts)
    end in
  match a with
  | TAid g => Some (Iatom g)
  | TActor r => Some (Ictor r)
  | TAclos v => trbw v
  | TAlet na d A b rho => let* es := trbws rho in Some (dsubst es 0 (Ilet na d A b))
  | TAfix r fp =>
      (* the pap of the fixpoint up to its recursive argument: an
         application ([tda_fix]; the skip bit is the evaluator's) *)
      let* tr := trbw r in
      let* tfp := match fp with
                  | Tpap f args _ => let* tf := trbw f in let* ts := trbws args in Some (mkIApps tf ts)
                  | _ => trbw fp
                  end in
      Some (Iapp tfp tr)
  | TAproj p v => let* t := trbw v in Some (Iproj p t)
  | TAswitch ci pars pr v brs rho =>
      let* tv := trbw v in let* es := trbws rho in Some (switch_term es ci pars pr tv brs)
  | TAapp v => trbw v
  end.

Definition trbws : list tvalue -> option (list il) :=
  fix trbws (vs : list tvalue) : option (list il) :=
    match vs with
    | [] => Some []
    | v :: vs' => let* t := trbw v in let* ts := trbws vs' in Some (t :: ts)
    end.

(** ** 2. [il_to_tterm]: back to Template syntax *)

Definition lazy_marker : T.term := T.tVar "#lazy"%bs.

(** An atom's term at depth [d]. *)
Definition atom_term (d : nat) (a : latom) : T.term :=
  match a with
  | AHyp j => T.tRel (j + d)
  | ASort s => T.tSort s
  | AConst c u => T.tConst c u
  | AInd i u => T.tInd i u
  | ACofix _ _ | AHole => lazy_marker
  end.

(** The [k] binders of the cofix encoding, removed. *)
Fixpoint strip_lams (k : nat) (t : T.term) : T.term :=
  match k, t with
  | S k, T.tLambda _ _ b => strip_lams k b
  | _, _ => t
  end.

(** The components of an inert cofixpoint from the read-back arguments
    (type, encoded body, per component); the arguments left over. *)
Fixpoint cofix_comps (n : nat) (meta : list (aname * nat)) (args : list T.term)
  : option (B.mfixpoint T.term * list T.term) :=
  match meta, args with
  | [], _ => Some ([], args)
  | (na, ra) :: meta', ty :: body :: args' =>
      let* (ds, rest) := cofix_comps n meta' args' in
      Some ({| B.dname := na; B.dtype := ty; B.dbody := strip_lams n body; B.rarg := ra |} :: ds, rest)
  | _, _ => None
  end.

Definition cofix_term (meta : list (aname * nat)) (i : nat) (args : list T.term) : T.term :=
  match cofix_comps #|meta| meta args with
  | Some (mfix, rest) => T.mkApps (T.tCoFix mfix i) rest
  | None => T.mkApps lazy_marker args
  end.

(** The head of an application spine, read back with its arguments. *)
Definition app_term (tb : tables) (d : nat) (h : option gidx) (th : T.term) (args : list T.term) : T.term :=
  match h with
  | Some g => match tb_atom_of tb g with
              | ACofix meta i => cofix_term meta i args
              | a => T.mkApps (atom_term d a) args
              end
  | None => T.mkApps th args
  end.

Definition atom_head (t : il) : option gidx := match t with Iatom g => Some g | _ => None end.

(** The case node: the frozen alias read back, the parameter list split
    by the instance entry's [pinvert] shape. *)
Definition case_term (tb : tables) (ci : cinfo) (pars : list T.term) (pr : T.term) (c : T.term)
    (brs : list (T.branch T.term)) : T.term :=
  let '(u, o) := tb_inst_of tb (ci_inst_i ci) in
  let '(params, inv) :=
    match o with
    | Some m => let n := #|pars| - m in (firstn n pars, Some (skipn n pars))
    | None => (pars, None)
    end in
  T.tCase {| ci_ind := fst (tb_ind_of tb (ci_ind_i ci)); ci_npar := ci_npar_i ci; ci_relevance := ci_rel_i ci |}
          {| T.puinst := u; T.pparams := params; T.pcontext := ci_pnames ci; T.preturn := pr; T.pinvert := inv |}
          c brs.

Section ToTerm.
Variable tb : tables.

Fixpoint il_to_tterm (d : nat) (v : il) {struct v} : T.term :=
  match v with
  | Irel n => T.tRel n
  | Iatom g => atom_term d (tb_atom_of tb g)
  | Iprod na A B => T.tProd na (il_to_tterm d A) (il_to_tterm (S d) B)
  | Ilam na A b => T.tLambda na (il_to_tterm d A) (il_to_tterm (S d) b)
  | Ilet na b A t => T.tLetIn na (il_to_tterm d b) (il_to_tterm d A) (il_to_tterm (S d) t)
  | Iapp f a =>
      (fix spine (t : il) (acc : list T.term) {struct t} : T.term :=
         match t with
         | Iapp f' a' => spine f' (il_to_tterm d a' :: acc)
         | _ => app_term tb d (atom_head t) (il_to_tterm d t) acc
         end) f [il_to_tterm d a]
  | Ictor r => let '(i, k, u) := tb_ctor_of tb r in T.tConstruct i k u
  | Icase ci pars pr c brs =>
      case_term tb ci (map (il_to_tterm d) pars) (il_to_tterm (#|ci_pnames ci| + d) pr) (il_to_tterm d c)
        (map (fun br => {| T.bcontext := map fst (fst br); T.bbody := il_to_tterm (#|fst br| + d) (snd br) |}) brs)
  | Iproj q c => T.tProj (tb_proj_of tb q) (il_to_tterm d c)
  | Ifix mfix i =>
      T.tFix (map (fun df => let '(na, ty, ra, b) := df in
                             {| B.dname := na; B.dtype := il_to_tterm d ty;
                                B.dbody := il_to_tterm (#|mfix| + d) b; B.rarg := ra |}) mfix) i
  | Ithunk p | Iforce p => il_to_tterm d p
  end.

End ToTerm.
