(* Distributed under the terms of the MIT license. *)
(** * LazyEngineTests.v — [reduce] run by [vm_compute] (WP-B1)

    The shapes of [safechecker/theories/TemplateConversionTests.v] (β, ζ,
    δ, δ of a local definition, cast, ι, fix, projection, cofix under a
    projection via a test-local wrapper, the stuck singleton), on a copy
    of its environment (the driver is built after [lazy]), plus the
    front end's own encodings: branch let bodies from [cstr_args], a
    parameterised inductive, [pinvert] carriage ([None], [Some []],
    [Some _]), de Bruijn hypotheses (with and without a body, under
    binders), weak-head readback (a thunk reads back as its code), and
    the declines.  The expected answers are the weak-head normal forms
    of the driver's [template_whnf] where it has one. *)

From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.Lazy Require Import LazyEngine.
Import ListNotations.
Local Open Scope bs_scope.

Module R := Ast.
Module RE := Ast.Env.
Module RB := TemplateBasicAst.

(** ** The environment (from [TemplateConversionTests.v]) *)

Definition na : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition nx : aname := {| binder_name := nNamed "x"; binder_relevance := Relevant |}.
Definition bool_ind := mkInd (MPfile [], "DirectBool") 0.
Definition record_ind := mkInd (MPfile [], "DirectRecord") 0.
Definition stream_ind := mkInd (MPfile [], "DirectStream") 0.
Definition proof_ind := mkInd (MPfile [], "DirectProof") 0.
Definition letbox_ind := mkInd (MPfile [], "DirectLetBox") 0.
Definition opt_ind := mkInd (MPfile [], "DirectOpt") 0.
Definition pbox_ind := mkInd (MPfile [], "DirectPBox") 0.
Definition B := R.tInd bool_ind [].
Definition S_ := R.tInd stream_ind [].
Definition fls := R.tConstruct bool_ind 0 [].
Definition tru := R.tConstruct bool_ind 1 [].
Definition P_ := R.mkApps (R.tInd proof_ind []) [tru].
Definition arrow A B := R.tProd na A B.
Definition id_ := R.tLambda na B (R.tRel 0).
Definition box x := R.mkApps (R.tConstruct record_ind 0 []) [x].
Definition field := mkProjection record_ind 0 0.
Definition head := mkProjection stream_ind 0 0.
Fixpoint ctor_args arity ty : RE.context :=
  match arity, ty with
  | S n, R.tProd na A B => (ctor_args n B ++ [RE.vass na A])%list
  | _, _ => [] end.
Definition ctor name ty arity : RE.constructor_body :=
  {| RE.cstr_name := name; RE.cstr_args := ctor_args arity ty; RE.cstr_indices := [];
     RE.cstr_type := ty; RE.cstr_arity := arity |}.
Definition ind_body name s relevance ctors projs : RE.one_inductive_body :=
  {| RE.ind_name := name; RE.ind_indices := []; RE.ind_sort := s;
     RE.ind_type := R.tSort s; RE.ind_kelim := IntoAny;
     RE.ind_ctors := ctors; RE.ind_projs := projs; RE.ind_relevance := relevance |}.
Definition block finite body : RE.mutual_inductive_body :=
  {| RE.ind_finite := finite; RE.ind_npars := 0; RE.ind_params := [];
     RE.ind_bodies := [body]; RE.ind_universes := Monomorphic_ctx; RE.ind_variance := None |}.
Definition proj_body name ty : RE.projection_body :=
  {| RE.proj_name := name; RE.proj_relevance := Relevant; RE.proj_type := ty |}.
Definition axiom_kn := (MPfile [], "DirectAxiom").
Definition alias_kn := (MPfile [], "DirectAlias").
Definition double_kn := (MPfile [], "DirectDouble").
Definition gconst ty body : RE.constant_body :=
  {| RE.cst_type := ty; RE.cst_body := body; RE.cst_universes := Monomorphic_ctx; RE.cst_relevance := Relevant |}.

(** [LetBox] has one field [x : B] and a let-bound field [y := x]
    ([cstr_args] innermost first); [Opt (A : Type)] has a parameter. *)
Definition letbox_ctor : RE.constructor_body :=
  {| RE.cstr_name := "letbox"; RE.cstr_args := [RE.vdef na (R.tRel 0) B; RE.vass nx B];
     RE.cstr_indices := []; RE.cstr_type := R.tProd nx B (R.tLetIn na (R.tRel 0) B (R.tRel 2));
     RE.cstr_arity := 1 |}.
Definition opt_block : RE.mutual_inductive_body :=
  {| RE.ind_finite := Finite; RE.ind_npars := 1; RE.ind_params := [RE.vass na (R.tSort Sort.type0)];
     RE.ind_bodies := [ind_body "Opt" Sort.type0 Relevant
       [ctor "none" (R.tRel 1) 0;
        {| RE.cstr_name := "some"; RE.cstr_args := [RE.vass nx (R.tRel 0)]; RE.cstr_indices := [];
           RE.cstr_type := R.tProd nx (R.tRel 0) (R.tRel 2); RE.cstr_arity := 1 |}] []];
     RE.ind_universes := Monomorphic_ctx; RE.ind_variance := None |}.

(** [PBox (A : Type)] has a field [x : A] and a let-bound field
    [y := A], whose body mentions the parameter. *)
Definition pbox_block : RE.mutual_inductive_body :=
  {| RE.ind_finite := Finite; RE.ind_npars := 1; RE.ind_params := [RE.vass na (R.tSort Sort.type0)];
     RE.ind_bodies := [ind_body "PBox" Sort.type0 Relevant
       [{| RE.cstr_name := "pbox"; RE.cstr_args := [RE.vdef na (R.tRel 1) (R.tSort Sort.type0); RE.vass nx (R.tRel 0)];
           RE.cstr_indices := []; RE.cstr_type := R.tProd nx (R.tRel 0) (R.tRel 2); RE.cstr_arity := 1 |}] []];
     RE.ind_universes := Monomorphic_ctx; RE.ind_variance := None |}.

Definition env : RE.global_declarations :=
  [(bool_ind.(inductive_mind), RE.InductiveDecl (block Finite
     (ind_body "Bool" Sort.type0 Relevant [ctor "false" (R.tRel 0) 0; ctor "true" (R.tRel 0) 0] [])));
   (record_ind.(inductive_mind), RE.InductiveDecl (block BiFinite
     (ind_body "Box" Sort.type0 Relevant [ctor "box" (arrow B (R.tRel 1)) 1] [proj_body "field" B])));
   (stream_ind.(inductive_mind), RE.InductiveDecl (block CoFinite
     (ind_body "Stream" Sort.type0 Relevant
       [ctor "cons" (arrow B (arrow (R.tRel 1) (R.tRel 2))) 2]
       [proj_body "head" B; proj_body "tail" S_])));
   (proof_ind.(inductive_mind), RE.InductiveDecl (block Finite
     {| RE.ind_name := "Proof"; RE.ind_indices := [RE.vass na B];
        RE.ind_sort := Sort.sSProp; RE.ind_type := arrow B (R.tSort Sort.sSProp);
        RE.ind_kelim := IntoAny; RE.ind_relevance := Irrelevant;
        RE.ind_ctors := [{| RE.cstr_name := "proof"; RE.cstr_args := []; RE.cstr_indices := [tru];
          RE.cstr_type := R.mkApps (R.tRel 0) [tru]; RE.cstr_arity := 0 |}]; RE.ind_projs := [] |}));
   (letbox_ind.(inductive_mind), RE.InductiveDecl (block Finite
     (ind_body "LetBox" Sort.type0 Relevant [letbox_ctor] [])));
   (opt_ind.(inductive_mind), RE.InductiveDecl opt_block);
   (pbox_ind.(inductive_mind), RE.InductiveDecl pbox_block);
   (axiom_kn, RE.ConstantDecl (gconst B None));
   (alias_kn, RE.ConstantDecl (gconst B (Some tru)));
   (* a constant whose body mentions an older one *)
   (double_kn, RE.ConstantDecl (gconst B (Some (R.mkApps id_ [R.tConst alias_kn []]))))].

Definition red (t : R.term) := reduce 100 env [] t.
Definition red_in (Γ : RE.context) (t : R.term) := reduce 100 env Γ t.

Definition bool_ci : case_info := {| ci_ind := bool_ind; ci_npar := 0; ci_relevance := Relevant |}.
Definition pred_with (inv : option (list R.term)) : R.predicate R.term :=
  {| R.puinst := []; R.pparams := []; R.pcontext := [na]; R.preturn := B; R.pinvert := inv |}.
Definition br body : R.branch R.term := {| R.bcontext := []; R.bbody := body |}.
Definition case_inv inv c last := R.tCase bool_ci (pred_with inv) c [br fls; br last].
Definition case_ c last := case_inv None c last.
Definition fix_ body : RB.mfixpoint R.term :=
  [{| RB.dname := na; RB.dtype := arrow B B; RB.dbody := R.tLambda na B body; RB.rarg := 0 |}].
Definition stream_block hd : RB.mfixpoint R.term :=
  [{| RB.dname := na; RB.dtype := S_;
      RB.dbody := R.mkApps (R.tConstruct stream_ind 0 []) [hd; R.tRel 0]; RB.rarg := 0 |}].

(** ** β, ζ, δ, cast *)

Example lz_beta : red (R.mkApps id_ [tru]) = Some tru.
Proof. vm_compute. reflexivity. Qed.
Example lz_nested_app :
  red (R.tApp (R.tApp (R.tLambda na B id_) [fls]) [tru]) = Some tru.
Proof. vm_compute. reflexivity. Qed.
Example lz_zeta : red (R.tLetIn na tru B (R.tRel 0)) = Some tru.
Proof. vm_compute. reflexivity. Qed.
Example lz_delta : red (R.tConst alias_kn []) = Some tru.
Proof. vm_compute. reflexivity. Qed.
Example lz_delta_chain : red (R.tConst double_kn []) = Some tru.
Proof. vm_compute. reflexivity. Qed.
Example lz_opaque : red (R.tConst axiom_kn []) = Some (R.tConst axiom_kn []).
Proof. vm_compute. reflexivity. Qed.
Example lz_cast : red (R.tCast tru Cast B) = Some tru.
Proof. vm_compute. reflexivity. Qed.

(** ** De Bruijn hypotheses *)

Example lz_local_definition : red_in [RE.vdef na tru B] (R.tRel 0) = Some tru.
Proof. vm_compute. reflexivity. Qed.
Example lz_hyp_neutral : red_in [RE.vass na B] (R.mkApps id_ [R.tRel 0]) = Some (R.tRel 0).
Proof. vm_compute. reflexivity. Qed.
(** A body is lifted out of its declaration ([lift (S j) 0]): [Rel 0 :=
    Rel 0] in [[x := Rel 0; y : B]] is [Rel 1]. *)
Example lz_hyp_lift : red_in [RE.vdef na (R.tRel 0) B; RE.vass na B] (R.tRel 0) = Some (R.tRel 1).
Proof. vm_compute. reflexivity. Qed.
Example lz_hyp_under_binder :
  red_in [RE.vass na B] (R.tLambda na B (R.tRel 1)) = Some (R.tLambda na B (R.tRel 1)).
Proof. vm_compute. reflexivity. Qed.

(** ** ι, fix, projections *)

Example lz_iota : red (case_ tru tru) = Some tru.
Proof. vm_compute. reflexivity. Qed.
Example lz_iota_scrutinee : red (case_ (R.tConst alias_kn []) (R.mkApps id_ [fls])) = Some fls.
Proof. vm_compute. reflexivity. Qed.
Example lz_neutral_case :
  red_in [RE.vass na B] (case_ (R.tRel 0) tru) = Some (case_ (R.tRel 0) tru).
Proof. vm_compute. reflexivity. Qed.
(** A let-bound field: the branch [y] (innermost) is the field's value. *)
Example lz_iota_let_field :
  red (R.tCase {| ci_ind := letbox_ind; ci_npar := 0; ci_relevance := Relevant |}
         {| R.puinst := []; R.pparams := []; R.pcontext := [na]; R.preturn := B; R.pinvert := None |}
         (R.mkApps (R.tConstruct letbox_ind 0 []) [tru])
         [{| R.bcontext := [na; nx]; R.bbody := R.tRel 0 |}]) = Some tru.
Proof. vm_compute. reflexivity. Qed.
(** The same behind stored indices (the let body's parameters sit behind
    them in the IL's parameter list). *)
Example lz_iota_let_field_inv :
  red (R.tCase {| ci_ind := letbox_ind; ci_npar := 0; ci_relevance := Relevant |}
         {| R.puinst := []; R.pparams := []; R.pcontext := [na]; R.preturn := B; R.pinvert := Some [fls; fls] |}
         (R.mkApps (R.tConstruct letbox_ind 0 []) [tru])
         [{| R.bcontext := [na; nx]; R.bbody := R.tRel 0 |}]) = Some tru.
Proof. vm_compute. reflexivity. Qed.
(** A let body reading the parameter, behind one stored index:
    [match pbox B true with pbox x (y := A) => y] is [B]. *)
Example lz_iota_let_param_inv :
  red (R.tCase {| ci_ind := pbox_ind; ci_npar := 1; ci_relevance := Relevant |}
         {| R.puinst := []; R.pparams := [B]; R.pcontext := [na]; R.preturn := R.tSort Sort.type0;
            R.pinvert := Some [fls] |}
         (R.mkApps (R.tConstruct pbox_ind 0 []) [B; tru])
         [{| R.bcontext := [na; nx]; R.bbody := R.tRel 0 |}]) = Some B.
Proof. vm_compute. reflexivity. Qed.
Example lz_iota_let_param :
  red (R.tCase {| ci_ind := pbox_ind; ci_npar := 1; ci_relevance := Relevant |}
         {| R.puinst := []; R.pparams := [B]; R.pcontext := [na]; R.preturn := R.tSort Sort.type0;
            R.pinvert := None |}
         (R.mkApps (R.tConstruct pbox_ind 0 []) [B; tru])
         [{| R.bcontext := [na; nx]; R.bbody := R.tRel 0 |}]) = Some B.
Proof. vm_compute. reflexivity. Qed.
(** A parameter: [match some B true with none => false | some x => x]. *)
Example lz_iota_param :
  red (R.tCase {| ci_ind := opt_ind; ci_npar := 1; ci_relevance := Relevant |}
         {| R.puinst := []; R.pparams := [B]; R.pcontext := [na]; R.preturn := B; R.pinvert := None |}
         (R.mkApps (R.tConstruct opt_ind 1 []) [B; tru])
         [br fls; {| R.bcontext := [nx]; R.bbody := R.tRel 0 |}]) = Some tru.
Proof. vm_compute. reflexivity. Qed.
Example lz_fix : red (R.mkApps (R.tFix (fix_ (R.tRel 0)) 0) [tru]) = Some tru.
Proof. vm_compute. reflexivity. Qed.
Example lz_fix_blocked :
  red_in [RE.vass na B] (R.mkApps (R.tFix (fix_ tru) 0) [R.tRel 0])
  = Some (R.mkApps (R.tFix (fix_ tru) 0) [R.tRel 0]).
Proof. vm_compute. reflexivity. Qed.
(** Partial applications read back head-normal: a fixpoint unfolded on a
    constructor with its body's λ-nest under-applied is the remaining λ;
    one short of its recursive argument stays the application. *)
Definition fix2 (rarg : nat) : RB.mfixpoint R.term :=
  [{| RB.dname := na; RB.dtype := arrow B (arrow B B);
      RB.dbody := R.tLambda na B (R.tLambda na B (R.tRel 1)); RB.rarg := rarg |}].
Example lz_fix_unfolded_pap :
  red (R.mkApps (R.tFix (fix2 0) 0) [tru]) = Some (R.tLambda na B tru).
Proof. vm_compute. reflexivity. Qed.
Example lz_fix_short :
  red (R.mkApps (R.tFix (fix2 1) 0) [tru]) = Some (R.mkApps (R.tFix (fix2 1) 0) [tru]).
Proof. vm_compute. reflexivity. Qed.
Example lz_proj : red (R.tProj field (box tru)) = Some tru.
Proof. vm_compute. reflexivity. Qed.

(** ** Cofixpoints: inert; the projection step is the driver wrapper's *)

Definition cofix_subst (ds : RB.mfixpoint R.term) : list R.term :=
  let fix walk n := match n with 0 => [] | S k => R.tCoFix ds k :: walk k end in walk (List.length ds).
Definition unfold_cofix ds idx : option R.term :=
  option_map (fun d => R.subst0 (cofix_subst ds) d.(RB.dbody)) (nth_error ds idx).

(** The wrapper of WP-B2, test-local: a projection of a cofixpoint is
    unfolded ([cumul_cofix_proj]) and reduced again. *)
Fixpoint reduce_w (k : nat) (Γ : RE.context) (t : R.term) : option R.term :=
  match k with
  | 0 => None
  | S k =>
      match red_in Γ t with
      | Some (R.tProj pr c) =>
          let '(h, args) := decompose_app c in
          match h with
          | R.tCoFix ds idx =>
              match unfold_cofix ds idx with
              | Some body => reduce_w k Γ (R.tProj pr (R.mkApps body args))
              | None => Some (R.tProj pr c)
              end
          | _ => Some (R.tProj pr c)
          end
      | r => r
      end
  end.

Example lz_cofix_inert : red (R.tCoFix (stream_block tru) 0) = Some (R.tCoFix (stream_block tru) 0).
Proof. vm_compute. reflexivity. Qed.
Example lz_cofix_proj_stuck :
  red (R.tProj head (R.tCoFix (stream_block tru) 0)) = Some (R.tProj head (R.tCoFix (stream_block tru) 0)).
Proof. vm_compute. reflexivity. Qed.
Example lz_cofix_proj_wrapper : reduce_w 3 [] (R.tProj head (R.tCoFix (stream_block tru) 0)) = Some tru.
Proof. vm_compute. reflexivity. Qed.

(** ** The irrelevant case is frozen (the driver's singleton step) *)

Definition proof_case c :=
  R.tCase {| ci_ind := proof_ind; ci_npar := 0; ci_relevance := Relevant |}
    {| R.puinst := []; R.pparams := []; R.pcontext := [na; na]; R.preturn := B; R.pinvert := Some [tru] |}
    c [br tru].
Example lz_singleton_frozen :
  red (proof_case (R.tConstruct proof_ind 0 [])) = Some (proof_case (R.tConstruct proof_ind 0 [])).
Proof. vm_compute. reflexivity. Qed.
Example lz_singleton_frozen_hyp :
  red_in [RE.vass na P_] (proof_case (R.tRel 0)) = Some (proof_case (R.tRel 0)).
Proof. vm_compute. reflexivity. Qed.

(** ** [pinvert] carriage: [None], [Some []] and [Some _] read back as given *)

Example lz_pinvert_none : red_in [RE.vass na B] (case_inv None (R.tRel 0) tru) = Some (case_inv None (R.tRel 0) tru).
Proof. vm_compute. reflexivity. Qed.
Example lz_pinvert_nil : red_in [RE.vass na B] (case_inv (Some []) (R.tRel 0) tru) = Some (case_inv (Some []) (R.tRel 0) tru).
Proof. vm_compute. reflexivity. Qed.
Example lz_pinvert_some :
  red_in [RE.vass na B] (case_inv (Some [R.tRel 0; tru]) (R.tRel 0) tru)
  = Some (case_inv (Some [R.tRel 0; tru]) (R.tRel 0) tru).
Proof. vm_compute. reflexivity. Qed.
Example lz_pinvert_iota : red (case_inv (Some [fls]) tru (R.mkApps id_ [tru])) = Some tru.
Proof. vm_compute. reflexivity. Qed.

(** ** Weak head: no reduction under a binder or in a delayed argument *)

Example lz_lambda_whnf :
  red (R.tLambda na B (R.mkApps id_ [R.tRel 0])) = Some (R.tLambda na B (R.mkApps id_ [R.tRel 0])).
Proof. vm_compute. reflexivity. Qed.
Example lz_thunk_reads_back_as_code : red (box (R.mkApps id_ [tru])) = Some (box (R.mkApps id_ [tru])).
Proof. vm_compute. reflexivity. Qed.
Example lz_beta_closure_env :
  red (R.mkApps (R.tLambda na B (R.tLambda na B (R.tRel 1))) [R.mkApps id_ [tru]])
  = Some (R.tLambda na B (R.mkApps id_ [tru])).
Proof. vm_compute. reflexivity. Qed.

(** ** Declines and fuel *)

Example lz_decline_var : red (R.tVar "x") = None.
Proof. vm_compute. reflexivity. Qed.
Example lz_decline_inner_evar : red (R.mkApps id_ [R.tEvar 0 []]) = None.
Proof. vm_compute. reflexivity. Qed.
Example lz_no_fuel : reduce 0 env [] (R.mkApps id_ [tru]) = None.
Proof. vm_compute. reflexivity. Qed.
