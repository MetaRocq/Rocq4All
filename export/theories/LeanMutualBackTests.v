(* Distributed under the terms of the MIT license. *)
(** Reverse-reference controls. These metadata fixtures make no typing claim;
    the runtime mutual tests separately check complete Lean declarations. *)
From Stdlib Require Import List NArith.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanAst LeanQuotient LeanNorm LeanBack LeanTranslate
 LeanMutualTranslate LeanMutualNativeFix LeanMutualTranslateRunTests LeanMutualBack.
Import ListNotations.

Definition mb_owner := kn ms_first_name 0.
Definition mb_constructor : Env.constructor_body :=
 {| Env.cstr_name := show_name ms_ctor_name; Env.cstr_args := [];
    Env.cstr_indices := []; Env.cstr_type := tInd (mkInd mb_owner 1) [];
    Env.cstr_arity := 0 |}.
Definition mb_body n cs : Env.one_inductive_body :=
 {| Env.ind_name := show_name n; Env.ind_indices := []; Env.ind_sort := Sort.sSProp;
    Env.ind_type := tSort Sort.sSProp; Env.ind_kelim := IntoAny;
    Env.ind_ctors := cs; Env.ind_projs := []; Env.ind_relevance := Relevant |}.
Definition mb_block : Env.mutual_inductive_body :=
 {| Env.ind_finite := Finite; Env.ind_npars := 0; Env.ind_npars_rec := 0;
    Env.ind_params := []; Env.ind_bodies :=
     [mb_body ms_first_name []; mb_body ms_second_name [mb_constructor]];
    Env.ind_universes := Polymorphic_ctx ([], UnivConstraintSet.empty); Env.ind_variance := None |}.
Definition mb_G : benv :=
 {| bv_decls := KernameMap.add mb_owner (Env.InductiveDecl mb_block) (KernameMap.empty _);
    bv_certs := KernameMap.empty _ |}.
Definition mb_be : back_env := {| be_names := []; be_mask := 0 |}.

Example mutual_read_second_family :
 mutual_lean_of_term mb_G mb_be (tInd (mkInd mb_owner 1) []) =
 Some (XConst ms_second_name []).
Proof. reflexivity. Qed.

Example mutual_read_second_constructor :
 mutual_lean_of_term mb_G mb_be (tConstruct (mkInd mb_owner 1) 0 []) =
 Some (XConst ms_ctor_name []).
Proof. reflexivity. Qed.

Example mutual_read_missing_member :
 mutual_lean_of_term mb_G mb_be (tInd (mkInd mb_owner 2) []) = None.
Proof. reflexivity. Qed.

Example mutual_read_constructor_wrong_member :
 mutual_lean_of_term mb_G mb_be (tConstruct (mkInd mb_owner 0) 0 []) = None.
Proof. reflexivity. Qed.

Example mutual_read_missing_constructor :
 mutual_lean_of_term mb_G mb_be (tConstruct (mkInd mb_owner 1) 1 []) = None.
Proof. reflexivity. Qed.

Example mutual_read_binder_reference :
 mutual_lean_of_term mb_G mb_be
   (tLambda {| binder_name := nAnon; binder_relevance := Irrelevant |}
     (tSort Sort.sSProp) (tInd (mkInd mb_owner 1) [])) =
 Some (XLam [] (XSort LvZero) (XConst ms_second_name [])).
Proof. reflexivity. Qed.

Example mutual_read_application_reference :
 mutual_lean_of_term mb_G mb_be
   (tApp (tInd (mkInd mb_owner 1) []) [tRel 0]) =
 Some (XApp (XConst ms_second_name []) (XBVar 0)).
Proof. reflexivity. Qed.

Example mutual_read_whole_member :
 mutual_back_member mb_G mb_be mb_owner mb_block
   (mb_body ms_second_name [mb_constructor]) = Some {| xi_name := xi_name ms_second; xi_univs := []; xi_type := xi_type ms_second;
 xi_nparams := 0; xi_nindices := 0; xi_recursive := false; xi_ctors := xi_ctors ms_second; xi_recs := [] |}.
Proof. reflexivity. Qed.

Example mutual_read_whole_block :
 option_map (fun members => (map xi_name members,map xi_recursive members))
 (mutual_back_block mb_G mb_be mb_owner mb_block) = Some ([ms_first_name;ms_second_name],[false;false]).
Proof. reflexivity. Qed.

Definition mb_named_definition n body : def term :=
 {| dname := {| binder_name := nNamed (show_name n); binder_relevance := Relevant |};
    dtype := tSort Sort.sSProp; dbody := body; rarg := 0 |}.
Definition mb_recursive_group :=
 [(kn_rec ms_first_name 0,
     mb_named_definition ms_first_name
       (tLambda {| binder_name := nAnon; binder_relevance := Relevant |}
         (tSort Sort.sSProp) (tApp (tConst (kn_rec ms_second_name 0) []) [tRel 0])));
  (kn_rec ms_second_name 0,
     mb_named_definition ms_second_name (tConst (kn_rec ms_first_name 0) []))].

Example mutual_restore_reference_order :
 mutual_recursor_values_at 0 [] (native_mutual_definitions mb_recursive_group) =
 Some [tConst (kn_rec ms_second_name 0) []; tConst (kn_rec ms_first_name 0) []].
Proof. reflexivity. Qed.

Example mutual_restore_universe_mask :
 mutual_recursor_values_at 3 [] (native_mutual_definitions mb_recursive_group) =
 Some [tConst (kn_rec ms_second_name 3) []; tConst (kn_rec ms_first_name 3) []].
Proof. reflexivity. Qed.

Example mutual_restore_binder_body :
 match mutual_recursor_values_at 0 [] (native_mutual_definitions mb_recursive_group),
       nth_error (native_mutual_definitions mb_recursive_group) 0 with
 | Some values,Some d => Some (subst values 0 d.(dbody))
 | _,_ => None
 end = Some (tLambda {| binder_name := nAnon; binder_relevance := Relevant |}
    (tSort Sort.sSProp) (tApp (tConst (kn_rec ms_second_name 0) []) [tRel 0])).
Proof. reflexivity. Qed.

Example mutual_restore_rejects_anonymous :
 mutual_recursor_values_at 0 [] [mc_def mc_a] = None.
Proof. reflexivity. Qed.

Example mutual_restore_rejects_duplicate :
 mutual_recursor_values_at 0 []
   [mb_named_definition ms_first_name (tRel 0);
    mb_named_definition ms_first_name (tRel 0)] = None.
Proof. reflexivity. Qed.

Definition mb_nonrecursive : Env.mutual_inductive_body :=
 {| Env.ind_finite := BiFinite; Env.ind_npars := 0; Env.ind_npars_rec := 0;
    Env.ind_params := []; Env.ind_bodies := Env.ind_bodies mb_block;
    Env.ind_universes := Env.ind_universes mb_block; Env.ind_variance := None |}.

Example mutual_read_nonrecursive_flags :
 option_map (map xi_recursive) (mutual_back_block mb_G mb_be mb_owner mb_nonrecursive) =
 Some [false;false].
Proof. reflexivity. Qed.
