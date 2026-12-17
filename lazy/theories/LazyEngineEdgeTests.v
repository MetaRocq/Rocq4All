(* Distributed under the terms of the MIT license. *)
(** * LazyEngineEdgeTests.v — the WP-B1 reviewer's edge cases (WP-B1 fix-up)

    Copied from the reviewer's [RvB1Tests.v]: partial applications
    (3-nest, mutual fixpoint through [fix_env_dec]), nested spines, the
    recursive argument out of range, projections of neutrals and thunks,
    cases under binders and on hypotheses, a let-bound parameter, a branch
    let-body that is itself a case (the level recursion), a cyclic
    environment (declined), declined hypothesis bodies, bare values, a case
    on a cofixpoint, a fixpoint whose type is a constant (pre-A2a: unfolded;
    A2a's FixRel blocks it, and updates the expected answer), and [pinvert]
    on a frozen case. *)
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.Lazy Require Import LazyEngine LazyEngineTests.
Import ListNotations.
Local Open Scope bs_scope.

(* 1. Partial application of a 3-nest to one argument: the remaining two binders. *)
Example rv_pap3 :
  red (R.mkApps (R.tLambda na B (R.tLambda na B (R.tLambda na B (R.tRel 1)))) [tru])
  = Some (R.tLambda na B (R.tLambda na B (R.tRel 1))).
Proof. vm_compute. reflexivity. Qed.

(* 2. Mutual fixpoint, unfolded on a constructor, body under-applied: the
   readback goes through fix_env_dec; g = tRel 0 at the component level. *)
Definition mfix2 : RB.mfixpoint R.term :=
  [{| RB.dname := na; RB.dtype := arrow B (arrow B B);
      RB.dbody := R.tLambda na B (R.tLambda na B (R.mkApps (R.tRel 2) [R.tRel 1])); RB.rarg := 0 |};
   {| RB.dname := nx; RB.dtype := arrow B (arrow B B);
      RB.dbody := R.tLambda na B (R.tLambda na B (R.tRel 1)); RB.rarg := 0 |}].
Example rv_mutual_fix_pap :
  red (R.mkApps (R.tFix mfix2 0) [tru]) = Some (R.tLambda na B (R.mkApps (R.tFix mfix2 1) [tru])).
Proof. vm_compute. reflexivity. Qed.
(* f tru fls = (g tru) fls? no: f x y := g x, so f tru fls = g tru = λy. tru, under-applied *)
Example rv_mutual_fix_full : red (R.mkApps (R.tFix mfix2 0) [tru; fls]) = Some (R.tLambda na B tru).
Proof. vm_compute. reflexivity. Qed.

(* 3. Nested application spine with a fixpoint head; rarg 1 is the second argument. *)
Example rv_nested_app_fix :
  red (R.tApp (R.tApp (R.tFix (fix2 1) 0) [tru]) [fls]) = Some tru.
Proof. vm_compute. reflexivity. Qed.

(* 4. rarg beyond the type's telescope (untyped: [wf_fixpoint] fails): the
   front end declines it since WP-D3 ([ifix_ok] checks the telescope). *)
Example rv_fix_rarg_far :
  red (R.mkApps (R.tFix (fix2 2) 0) [tru; fls]) = None.
Proof. vm_compute. reflexivity. Qed.

(* 5. Projection of a neutral. *)
Example rv_proj_neutral :
  red_in [RE.vass na (R.tInd record_ind [])] (R.tProj field (R.tRel 0)) = Some (R.tProj field (R.tRel 0)).
Proof. vm_compute. reflexivity. Qed.
(* A projection whose field is a thunk: forced at the top. *)
Example rv_proj_thunk : red (R.tProj field (box (R.mkApps id_ [tru]))) = Some tru.
Proof. vm_compute. reflexivity. Qed.

(* 6. A case under a binder, the parameter bound by the enclosing lambda,
   a let-bound field whose body reads that parameter. *)
Definition pbox_case (A : R.term) (scr : R.term) :=
  R.tCase {| ci_ind := pbox_ind; ci_npar := 1; ci_relevance := Relevant |}
    {| R.puinst := []; R.pparams := [A]; R.pcontext := [na]; R.preturn := R.tSort Sort.type0; R.pinvert := None |}
    scr [{| R.bcontext := [na; nx]; R.bbody := R.tRel 0 |}].
Example rv_case_param_under_lambda :
  red (R.mkApps (R.tLambda na (R.tSort Sort.type0) (pbox_case (R.tRel 0) (R.mkApps (R.tConstruct pbox_ind 0 []) [R.tRel 0; tru]))) [B])
  = Some B.
Proof. vm_compute. reflexivity. Qed.
(* 7. The same with the parameter a hypothesis of Γ. *)
Example rv_case_param_hyp :
  red_in [RE.vass na (R.tSort Sort.type0)]
    (pbox_case (R.tRel 0) (R.mkApps (R.tConstruct pbox_ind 0 []) [R.tRel 0; tru])) = Some (R.tRel 0).
Proof. vm_compute. reflexivity. Qed.
(* Branch body reading a variable bound outside the case (depth of bbody). *)
Example rv_branch_body_outer :
  red (R.mkApps (R.tLambda na B
         (R.tCase {| ci_ind := opt_ind; ci_npar := 1; ci_relevance := Relevant |}
            {| R.puinst := []; R.pparams := [B]; R.pcontext := [na]; R.preturn := B; R.pinvert := None |}
            (R.mkApps (R.tConstruct opt_ind 1 []) [B; R.tRel 0])
            [br fls; {| R.bcontext := [nx]; R.bbody := R.mkApps id_ [R.tRel 1] |}])) [tru]) = Some tru.
Proof. vm_compute. reflexivity. Qed.
(* A field that is a thunk, returned by the branch and forced at the top. *)
Example rv_field_thunk :
  red (R.tCase {| ci_ind := opt_ind; ci_npar := 1; ci_relevance := Relevant |}
         {| R.puinst := []; R.pparams := [B]; R.pcontext := [na]; R.preturn := B; R.pinvert := None |}
         (R.mkApps (R.tConstruct opt_ind 1 []) [B; R.mkApps id_ [tru]])
         [br fls; {| R.bcontext := [nx]; R.bbody := R.tRel 0 |}]) = Some tru.
Proof. vm_compute. reflexivity. Qed.

(* 8. A let-bound PARAMETER (A : Type) (Bp := A), a field x : Bp and a
   let-bound field y := Bp.  ind_npars counts assumptions (1). *)
Definition lp_ind := mkInd (MPfile [], "RvLetParam") 0.
Definition nb : aname := {| binder_name := nNamed "Bp"; binder_relevance := Relevant |}.
Definition ny : aname := {| binder_name := nNamed "y"; binder_relevance := Relevant |}.
Definition lp_block : RE.mutual_inductive_body :=
  {| RE.ind_finite := Finite; RE.ind_npars := 1;
     RE.ind_params := [RE.vdef nb (R.tRel 0) (R.tSort Sort.type0); RE.vass na (R.tSort Sort.type0)];
     RE.ind_bodies := [ind_body "LP" Sort.type0 Relevant
       [{| RE.cstr_name := "lp"; RE.cstr_args := [RE.vdef ny (R.tRel 1) (R.tRel 2); RE.vass nx (R.tRel 1)];
           RE.cstr_indices := []; RE.cstr_type := R.tProd nx (R.tRel 0) (R.tRel 3); RE.cstr_arity := 1 |}] []];
     RE.ind_universes := Monomorphic_ctx; RE.ind_variance := None |}.
(* 9. A let-bound field whose body is a CASE on the assumption field
   (branch let-bodies nest: level recursion in leaves_at/trans_at). *)
Definition nb_ind := mkInd (MPfile [], "RvNestBox") 0.
Definition nb_block : RE.mutual_inductive_body :=
  {| RE.ind_finite := Finite; RE.ind_npars := 0; RE.ind_params := [];
     RE.ind_bodies := [ind_body "NB" Sort.type0 Relevant
       [{| RE.cstr_name := "nb";
           RE.cstr_args := [RE.vdef ny (case_ (R.tRel 0) fls) B; RE.vass nx B];
           RE.cstr_indices := []; RE.cstr_type := R.tProd nx B (R.tRel 2); RE.cstr_arity := 1 |}] []];
     RE.ind_universes := Monomorphic_ctx; RE.ind_variance := None |}.
Definition cyc_a := (MPfile [], "RvCycA").
Definition cyc_b := (MPfile [], "RvCycB").
Definition env2 : RE.global_declarations :=
  (lp_ind.(inductive_mind), RE.InductiveDecl lp_block) ::
  (nb_ind.(inductive_mind), RE.InductiveDecl nb_block) ::
  (cyc_a, RE.ConstantDecl (gconst B (Some (R.tConst cyc_b [])))) ::
  (cyc_b, RE.ConstantDecl (gconst B (Some (R.tConst cyc_a [])))) :: env.
Definition red2 (t : R.term) := reduce 100 env2 [] t.

Example rv_let_param :
  red2 (R.tCase {| ci_ind := lp_ind; ci_npar := 1; ci_relevance := Relevant |}
          {| R.puinst := []; R.pparams := [B]; R.pcontext := [na]; R.preturn := R.tSort Sort.type0; R.pinvert := None |}
          (R.mkApps (R.tConstruct lp_ind 0 []) [B; tru])
          [{| R.bcontext := [ny; nx]; R.bbody := R.tRel 0 |}]) = Some B.
Proof. vm_compute. reflexivity. Qed.
(* case_ (Rel 0) fls: branches [fls; fls] -> fls whatever x; use the
   "last" branch distinct: case_inv None x last = tCase .. x [br fls; br last] *)
Example rv_nested_let_case :
  red2 (R.tCase {| ci_ind := nb_ind; ci_npar := 0; ci_relevance := Relevant |}
          {| R.puinst := []; R.pparams := []; R.pcontext := [na]; R.preturn := B; R.pinvert := None |}
          (R.mkApps (R.tConstruct nb_ind 0 []) [tru])
          [{| R.bcontext := [ny; nx]; R.bbody := R.tRel 0 |}]) = Some fls.
Proof. vm_compute. reflexivity. Qed.
(* 10. A cyclic environment is declined. *)
Example rv_cycle : red2 (R.tConst cyc_a []) = None.
Proof. vm_compute. reflexivity. Qed.
(* An acyclic use of the environment that also mentions the cyclic constants' names does not matter; a diamond: *)
Example rv_diamond : red (case_ (R.tConst alias_kn []) (R.tConst alias_kn [])) = Some tru.
Proof. vm_compute. reflexivity. Qed.
(* 11. A hypothesis body with a declined constructor. *)
Example rv_decline_hyp_body : red_in [RE.vdef na (R.tVar "x") B] (R.tRel 0) = None.
Proof. vm_compute. reflexivity. Qed.
(* 12. ζ under an application. *)
Example rv_zeta_app : red (R.tApp (R.tLetIn na id_ (arrow B B) (R.tRel 0)) [tru]) = Some tru.
Proof. vm_compute. reflexivity. Qed.
(* 13. A bare constructor and an unapplied fixpoint are values. *)
Example rv_ctor_bare : red (R.tConstruct record_ind 0 []) = Some (R.tConstruct record_ind 0 []).
Proof. vm_compute. reflexivity. Qed.
Example rv_fix_bare : red (R.tFix (fix2 0) 0) = Some (R.tFix (fix2 0) 0).
Proof. vm_compute. reflexivity. Qed.
(* 14. Case on a cofixpoint (ill-typed; not whnf_s): read back unchanged. *)
Example rv_case_cofix :
  red (case_ (R.tCoFix (stream_block tru) 0) tru) = Some (case_ (R.tCoFix (stream_block tru) 0) tru).
Proof. vm_compute. reflexivity. Qed.
(* 15. Fix whose type is a constant unfolding to a product (untypable by
   [wf_fixpoint]).  Under FixRel (WP-A2) the IL finds no binder and would
   block; since WP-D3 the front end's [iscoped] check ([ifix_ok]'s
   telescope test) declines it. *)
Definition arrow_kn := (MPfile [], "RvArrow").
Definition env3 : RE.global_declarations :=
  (arrow_kn, RE.ConstantDecl (gconst (R.tSort Sort.type0) (Some (arrow B B)))) :: env.
Definition fixc : RB.mfixpoint R.term :=
  [{| RB.dname := na; RB.dtype := R.tConst arrow_kn []; RB.dbody := R.tLambda na B (R.tRel 0); RB.rarg := 0 |}].
(* Since WP-D3 the front end declines a fixpoint whose type has no syntactic
   telescope ([ifix_ok] checks it; untyped by [wf_fixpoint]). *)
Example rv_fix_const_type :
  reduce 100 env3 [] (R.mkApps (R.tFix fixc 0) [tru]) = None.
Proof. vm_compute. reflexivity. Qed.
(* 16. Let-bound hypothesis under a binder: lift. *)
Example rv_hyp_body_under_binder :
  red_in [RE.vdef na (R.tRel 0) B; RE.vass na B]
    (R.mkApps (R.tLambda na B (R.tRel 1)) [tru]) = Some (R.tRel 1).
Proof. vm_compute. reflexivity. Qed.
(* 17. pinvert kept on a frozen case under δ of the scrutinee. *)
Example rv_frozen_pinvert :
  red (proof_case (R.tConst axiom_kn [])) = Some (proof_case (R.tConst axiom_kn [])).
Proof. vm_compute. reflexivity. Qed.

(* 18. WP-D2 run 3: a let-bound FIELD whose body matches on the field's own
   inductive with no branch (the shape [below]'s strict bound excludes;
   untypable, since a constructor's fields are typed in [arities_env],
   where the block has no eliminations).  The front end does not decline:
   a match without branches has no branch contexts to nest into. *)
Definition self_ind := mkInd (MPfile [], "RvSelf") 0.
Definition self_case (scr : R.term) (brs : list (R.branch R.term)) :=
  R.tCase {| ci_ind := self_ind; ci_npar := 0; ci_relevance := Relevant |}
    {| R.puinst := []; R.pparams := []; R.pcontext := [na]; R.preturn := B; R.pinvert := None |} scr brs.
Definition self_block : RE.mutual_inductive_body :=
  {| RE.ind_finite := Finite; RE.ind_npars := 0; RE.ind_params := [];
     RE.ind_bodies := [ind_body "Self" Sort.type0 Relevant
       [{| RE.cstr_name := "self"; RE.cstr_args := [RE.vdef ny (self_case (R.tRel 0) []) B; RE.vass nx B];
           RE.cstr_indices := []; RE.cstr_type := R.tProd nx B (R.tRel 1); RE.cstr_arity := 1 |}] []];
     RE.ind_universes := Monomorphic_ctx; RE.ind_variance := None |}.
Definition env_self : RE.global_declarations := (self_ind.(inductive_mind), RE.InductiveDecl self_block) :: env.
Example rv_self_case_field :
  reduce 100 env_self [] (self_case (R.mkApps (R.tConstruct self_ind 0 []) [tru]) [{| R.bcontext := [ny; nx]; R.bbody := R.tRel 1 |}])
  = Some tru.
Proof. vm_compute. reflexivity. Qed.
