(* Distributed under the terms of the MIT license. *)
(** Raw syntax regressions only; no typing or preservation theorem is asserted. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PElim Require Import PElimEliminators.
From MetaRocq.Common Require Import BasicAst Universes Environment.
From MetaRocq.Recursion.PositivityCondition.EmptyPositivity Require Import
  EmptyPositivityEliminators EmptyPositivityPElimToPCUIC.
From MetaRocq.Recursion.Translation Require PElimToPCUIC.

Definition empty_name : kername := (MPfile ["EmptyEliminatorsTests"], "Empty").
Definition empty_ind : inductive := mkInd empty_name 0.
Definition result_name : aname := mkBindAnn (nNamed "P") Relevant.
Definition instantiated_empty_sort : sort := subst_instance_sort [] Sort.type0.
Definition value_name : aname := mkBindAnn (nNamed "x") Relevant.
Definition parameter_name : aname := mkBindAnn (nNamed "A") Relevant.
Definition index_name : aname := mkBindAnn (nNamed "i") Relevant.

(** Fixtures retain full parameter and index telescopes, including definitions. *)
Definition source_component (params indices : PElimAst.PElimEnvironment.context)
    : PElimAst.PElimEnvironment.one_inductive_body :=
  {| PElimAst.PElimEnvironment.ind_name := "Empty";
     PElimAst.PElimEnvironment.ind_indices := indices;
     PElimAst.PElimEnvironment.ind_sort := Sort.type0;
     PElimAst.PElimEnvironment.ind_type := PElimAst.PElimEnvironment.it_mkProd_or_LetIn
       (params ,,, indices) (Sort.super Sort.type0) (PElimAst.tSort Sort.type0);
     PElimAst.PElimEnvironment.ind_type_sort := PElimAst.PElimEnvironment.it_sort_of_prod
       (params ,,, indices) (Sort.super Sort.type0);
     PElimAst.PElimEnvironment.ind_kelim := Some IntoAny;
     PElimAst.PElimEnvironment.ind_ctors := [];
     PElimAst.PElimEnvironment.ind_projs := [];
     PElimAst.PElimEnvironment.ind_relevance := Relevant |}.
Definition source_block (params indices : PElimAst.PElimEnvironment.context)
    : PElimAst.PElimEnvironment.mutual_inductive_body :=
  {| PElimAst.PElimEnvironment.ind_finite := Finite;
     PElimAst.PElimEnvironment.ind_npars := PElimAst.PElimEnvironment.context_assumptions params;
     PElimAst.PElimEnvironment.ind_npars_rec := PElimAst.PElimEnvironment.context_assumptions params;
     PElimAst.PElimEnvironment.ind_params := params;
     PElimAst.PElimEnvironment.ind_bodies := [source_component params indices];
     PElimAst.PElimEnvironment.ind_universes := Monomorphic_ctx;
     PElimAst.PElimEnvironment.ind_variance := None |}.
Definition source_environment : PElimAst.PElimEnvironment.global_env_ext :=
  PElimAst.PElimEnvironment.empty_ext PElimAst.PElimEnvironment.empty_global_env.
Definition target_component : PCUICAst.PCUICEnvironment.one_inductive_body :=
  {| PCUICAst.PCUICEnvironment.ind_name := "Empty";
     PCUICAst.PCUICEnvironment.ind_indices := [];
     PCUICAst.PCUICEnvironment.ind_sort := Sort.type0;
     PCUICAst.PCUICEnvironment.ind_type := PCUICAst.tSort Sort.type0;
     PCUICAst.PCUICEnvironment.ind_type_sort := Sort.super Sort.type0;
     PCUICAst.PCUICEnvironment.ind_kelim := Some IntoAny;
     PCUICAst.PCUICEnvironment.ind_ctors := [];
     PCUICAst.PCUICEnvironment.ind_projs := [];
     PCUICAst.PCUICEnvironment.ind_relevance := Relevant |}.
Definition target_block : PCUICAst.PCUICEnvironment.mutual_inductive_body :=
  {| PCUICAst.PCUICEnvironment.ind_finite := Finite;
     PCUICAst.PCUICEnvironment.ind_npars := 0;
     PCUICAst.PCUICEnvironment.ind_npars_rec := 0;
     PCUICAst.PCUICEnvironment.ind_params := [];
     PCUICAst.PCUICEnvironment.ind_bodies := [target_component];
     PCUICAst.PCUICEnvironment.ind_universes := Monomorphic_ctx;
     PCUICAst.PCUICEnvironment.ind_variance := None |}.
Definition target_environment : PCUICAst.PCUICEnvironment.global_env_ext :=
  PCUICAst.PCUICEnvironment.empty_ext
    (PCUICAst.PCUICEnvironment.add_global_decl PCUICAst.PCUICEnvironment.empty_global_env
      (empty_name, PCUICAst.PCUICEnvironment.InductiveDecl target_block)).

(** The plain type binds the motive and returns its application to [x]. *)
Definition expected_motive_sort : sort :=
  Sort.sort_of_product instantiated_empty_sort (Sort.super Sort.type0).
Definition expected_source_motive : PElimAst.term :=
  PElimAst.tProd value_name instantiated_empty_sort (Sort.super Sort.type0)
    (PElimAst.tInd empty_ind [] []) (PElimAst.tSort Sort.type0).
Definition expected_source_result : PElimAst.term :=
  PElimAst.tApp value_name instantiated_empty_sort (Sort.super Sort.type0)
    (PElimAst.tInd empty_ind [] []) (PElimAst.tSort Sort.type0) (PElimAst.tRel 1) (PElimAst.tRel 0).
Check (eq_refl :
  generate_eliminator_type empty_positivity_induction_hypotheses source_environment (source_block [] []) empty_ind [] Sort.type0 =
  Some (PElimAst.tProd result_name expected_motive_sort
    (Sort.sort_of_product instantiated_empty_sort Sort.type0) expected_source_motive
    (PElimAst.tProd value_name instantiated_empty_sort Sort.type0
      (PElimAst.tInd empty_ind [] []) expected_source_result))).

(** The empty match uses its own fresh scrutinee in the dependent return. *)
Definition expected_target_motive : PCUICAst.term :=
  PCUICAst.tProd value_name instantiated_empty_sort (Sort.super Sort.type0)
    (PCUICAst.tInd empty_ind [] []) (PCUICAst.tSort Sort.type0).
Definition expected_target_result (position : nat) : PCUICAst.term :=
  PCUICAst.tApp value_name instantiated_empty_sort (Sort.super Sort.type0)
    (PCUICAst.tInd empty_ind [] []) (PCUICAst.tSort Sort.type0)
    (PCUICAst.tRel position) (PCUICAst.tRel 0).
Definition expected_empty_case : PCUICAst.term :=
  PCUICAst.tCase {| ci_ind := empty_ind; ci_npar := 0; ci_relevance := Relevant |}
    {| PCUICAst.pparams := []; PCUICAst.pindices := [];
       PCUICAst.psort := Sort.type0; PCUICAst.puinst := [];
       PCUICAst.pcontext := [PCUICAst.PCUICEnvironment.vass
         (mkBindAnn (nNamed "Empty") Relevant) Sort.type0 (PCUICAst.tInd empty_ind [] [])];
       PCUICAst.preturn := expected_target_result 2 |}
    (PCUICAst.tRel 0) [].
Definition expected_empty_expansion : PCUICAst.term :=
  PCUICAst.tLambda result_name expected_motive_sort
    (Sort.sort_of_product instantiated_empty_sort Sort.type0) expected_target_motive
    (PCUICAst.tProd value_name instantiated_empty_sort Sort.type0
      (PCUICAst.tInd empty_ind [] []) (expected_target_result 1))
    (PCUICAst.tLambda value_name instantiated_empty_sort Sort.type0
      (PCUICAst.tInd empty_ind [] []) (expected_target_result 1) expected_empty_case).
Check (eq_refl : translate_empty_eliminator target_environment empty_ind [] Sort.type0 =
  Some expected_empty_expansion).
Check (eq_refl :
  PElimToPCUIC.translate_term translate_empty_eliminator target_environment
    (PElimAst.tElim empty_ind [] Sort.type0) = Some expected_empty_expansion).

Definition parameter_context : PElimAst.PElimEnvironment.context :=
  [PElimAst.PElimEnvironment.vass parameter_name (Sort.super Sort.type0) (PElimAst.tSort Sort.type0)].
Definition index_context : PElimAst.PElimEnvironment.context :=
  [PElimAst.PElimEnvironment.vass index_name Sort.type0 (PElimAst.tRel 0)].
Definition parameter_let_context : PElimAst.PElimEnvironment.context :=
  PElimAst.PElimEnvironment.vdef (mkBindAnn (nNamed "B") Relevant)
    (Sort.super Sort.type0) (PElimAst.tRel 0) (PElimAst.tSort Sort.type0) :: parameter_context.
Definition index_let_context : PElimAst.PElimEnvironment.context :=
  [PElimAst.PElimEnvironment.vdef index_name Sort.type0 (PElimAst.tRel 0) (PElimAst.tRel 0)].

(** A parameter let stays outside the motives and takes no argument. *)
Check (eq_refl :
  skipn 3 (PElimEmptySignature.eliminator_context empty_ind
    (source_block parameter_let_context index_let_context)
    (source_component parameter_let_context index_let_context) [] Sort.type0) =
  subst_instance [] parameter_let_context).
Check (eq_refl :
  PElimAst.PElimEnvironment.context_assumptions
    (PElimEmptySignature.eliminator_context empty_ind (source_block parameter_let_context index_let_context)
      (source_component parameter_let_context index_let_context) [] Sort.type0) = 3).
Check (eq_refl :
  generate_eliminator_type empty_positivity_induction_hypotheses source_environment
    (source_block parameter_let_context index_let_context) empty_ind [] Sort.type0 =
  Some (PElimEmptySignature.eliminator_type empty_ind
    (source_block parameter_let_context index_let_context)
    (source_component parameter_let_context index_let_context) [] Sort.type0)).
Check (eq_refl :
  PElimEmptySignature.argument_context empty_ind
    (source_block parameter_context index_context) (source_component parameter_context index_context) [] =
  [PElimAst.PElimEnvironment.vass value_name instantiated_empty_sort
     (PElimAst.tInd empty_ind [] [PElimAst.tRel 1; PElimAst.tRel 0]);
   PElimAst.PElimEnvironment.vass index_name instantiated_empty_sort (PElimAst.tRel 0)]).

(** Invalid component and declaration lookups fail without checking typing. *)
Check (eq_refl : generate_eliminator_type empty_positivity_induction_hypotheses source_environment (source_block [] [])
  (mkInd empty_name 1) [] Sort.type0 = None).
Check (eq_refl : translate_empty_eliminator target_environment
  (mkInd empty_name 1) [] Sort.type0 = None).
Check (eq_refl : translate_empty_eliminator
  (PCUICAst.PCUICEnvironment.empty_ext PCUICAst.PCUICEnvironment.empty_global_env)
  empty_ind [] Sort.type0 = None).

Definition nonempty_source_component : PElimAst.PElimEnvironment.one_inductive_body :=
  {| PElimAst.PElimEnvironment.ind_name := "Unit";
     PElimAst.PElimEnvironment.ind_indices := [];
     PElimAst.PElimEnvironment.ind_sort := Sort.type0;
     PElimAst.PElimEnvironment.ind_type := PElimAst.tSort Sort.type0;
     PElimAst.PElimEnvironment.ind_type_sort := Sort.super Sort.type0;
     PElimAst.PElimEnvironment.ind_kelim := Some IntoAny;
     PElimAst.PElimEnvironment.ind_ctors :=
       [{| PElimAst.PElimEnvironment.cstr_name := "unit";
           PElimAst.PElimEnvironment.cstr_args := []; PElimAst.PElimEnvironment.cstr_indices := [];
           PElimAst.PElimEnvironment.cstr_type := PElimAst.tInd empty_ind [] [];
           PElimAst.PElimEnvironment.cstr_arity := 0 |}];
     PElimAst.PElimEnvironment.ind_projs := [];
     PElimAst.PElimEnvironment.ind_relevance := Relevant |}.
Definition mixed_source_block : PElimAst.PElimEnvironment.mutual_inductive_body :=
  {| PElimAst.PElimEnvironment.ind_finite := Finite;
     PElimAst.PElimEnvironment.ind_npars := 0;
     PElimAst.PElimEnvironment.ind_npars_rec := 0;
     PElimAst.PElimEnvironment.ind_params := [];
     PElimAst.PElimEnvironment.ind_bodies := [nonempty_source_component; source_component [] []];
     PElimAst.PElimEnvironment.ind_universes := Monomorphic_ctx;
     PElimAst.PElimEnvironment.ind_variance := None |}.
(** Native signatures enumerate the constructor methods of a raw mixed
    block even when an empty component is selected. *)
Check (eq_refl :
  match eliminator_signature direct_induction_hypotheses source_environment mixed_source_block
    (mkInd empty_name 1) [] Sort.type0 with
  | Some (telescope, _) => Some (PElimAst.PElimEnvironment.context_assumptions telescope)
  | None => None
  end = Some 4).

(** Target expansion also accepts parameter/index lets, retaining an empty case. *)
Fixpoint ends_in_empty_case (t : PCUICAst.term) : bool :=
  match t with
  | PCUICAst.tLambda _ _ _ _ _ body => ends_in_empty_case body
  | PCUICAst.tLetIn _ _ _ _ body _ => ends_in_empty_case body
  | PCUICAst.tCase _ _ (PCUICAst.tRel 0) [] => true
  | _ => false
  end.
Definition translated_empty_expansion (params indices : PElimAst.PElimEnvironment.context) : bool :=
  let source := PElimAst.PElimEnvironment.empty_ext
    (PElimAst.PElimEnvironment.add_global_decl PElimAst.PElimEnvironment.empty_global_env
      (empty_name, PElimAst.PElimEnvironment.InductiveDecl (source_block params indices))) in
  match PElimToPCUIC.translate_environment translate_empty_eliminator source with
  | Some target =>
      match translate_empty_eliminator target empty_ind [] Sort.type0 with
      | Some body => ends_in_empty_case body
      | None => false
      end
  | None => false
  end.
Check (eq_refl : translated_empty_expansion parameter_context index_context = true).
Check (eq_refl : translated_empty_expansion parameter_let_context index_let_context = true).

(** The two focuses use different motives and have different index counts. *)
From MetaRocq.PCUIC Require PCUICAstUtils.

Definition mutual_source_block : PElimAst.PElimEnvironment.mutual_inductive_body :=
  {| PElimAst.PElimEnvironment.ind_finite := Finite;
     PElimAst.PElimEnvironment.ind_npars := 0;
     PElimAst.PElimEnvironment.ind_npars_rec := 0;
     PElimAst.PElimEnvironment.ind_params := [];
     PElimAst.PElimEnvironment.ind_bodies :=
       [source_component [] [];
        source_component [] [PElimAst.PElimEnvironment.vass index_name
          (Sort.super Sort.type0) (PElimAst.tSort Sort.type0)]];
     PElimAst.PElimEnvironment.ind_universes := Monomorphic_ctx;
     PElimAst.PElimEnvironment.ind_variance := None |}.

Fixpoint empty_case_return_view (t : PCUICAst.term) :
    option (PCUICAst.term * list PCUICAst.term) :=
  match t with
  | PCUICAst.tLambda _ _ _ _ _ body | PCUICAst.tLetIn _ _ _ _ body _ =>
      empty_case_return_view body
  | PCUICAst.tCase _ predicate (PCUICAst.tRel 0) [] =>
      let '(head, arguments) := PCUICAstUtils.decompose_app predicate.(PCUICAst.preturn) in
      Some (head, map PCUICAst.aa_arg arguments)
  | _ => None
  end.

Example forward_rejects_completed_mutual :
  match PElimToPCUIC.translate_environment translate_empty_eliminator
    (PElimAst.PElimEnvironment.empty_ext
      (PElimAst.PElimEnvironment.add_global_decl PElimAst.PElimEnvironment.empty_global_env
        (empty_name, PElimAst.PElimEnvironment.InductiveDecl mutual_source_block))) with
  | Some Σ => translate_empty_eliminator Σ empty_ind [] Sort.type0
  | None => None
  end = None.
Proof. reflexivity. Qed.

Definition cofinite_source_block : PElimAst.PElimEnvironment.mutual_inductive_body :=
  {| PElimAst.PElimEnvironment.ind_finite := CoFinite;
     PElimAst.PElimEnvironment.ind_npars := 0;
     PElimAst.PElimEnvironment.ind_npars_rec := 0;
     PElimAst.PElimEnvironment.ind_params := [];
     PElimAst.PElimEnvironment.ind_bodies := [source_component [] []];
     PElimAst.PElimEnvironment.ind_universes := Monomorphic_ctx;
     PElimAst.PElimEnvironment.ind_variance := None |}.
Definition cofinite_target_block : PCUICAst.PCUICEnvironment.mutual_inductive_body :=
  {| PCUICAst.PCUICEnvironment.ind_finite := CoFinite;
     PCUICAst.PCUICEnvironment.ind_npars := 0;
     PCUICAst.PCUICEnvironment.ind_npars_rec := 0;
     PCUICAst.PCUICEnvironment.ind_params := [];
     PCUICAst.PCUICEnvironment.ind_bodies := [target_component];
     PCUICAst.PCUICEnvironment.ind_universes := Monomorphic_ctx;
     PCUICAst.PCUICEnvironment.ind_variance := None |}.
Definition cofinite_target_environment : PCUICAst.PCUICEnvironment.global_env_ext :=
  PCUICAst.PCUICEnvironment.empty_ext
    (PCUICAst.PCUICEnvironment.add_global_decl PCUICAst.PCUICEnvironment.empty_global_env
      (empty_name, PCUICAst.PCUICEnvironment.InductiveDecl cofinite_target_block)).
Check (eq_refl : generate_eliminator_type empty_positivity_induction_hypotheses source_environment cofinite_source_block
  empty_ind [] Sort.type0 = None).
Check (eq_refl : translate_empty_eliminator cofinite_target_environment empty_ind [] Sort.type0 = None).

From MetaRocq.Recursion.Translation Require PCUICToPElim.
From MetaRocq.Recursion.PositivityCondition.EmptyPositivity Require
  EmptyPositivityPCUICToPElim.

Local Abbreviation reverse_translate_term :=
  (PCUICToPElim.translate_term EmptyPositivityPCUICToPElim.translate_case
    EmptyPositivityPCUICToPElim.reject_recursive_block EmptyPositivityPCUICToPElim.reject_recursive_block).
Local Abbreviation reverse_translate_environment :=
  (PCUICToPElim.translate_environment EmptyPositivityPCUICToPElim.translate_case
    EmptyPositivityPCUICToPElim.reject_recursive_block EmptyPositivityPCUICToPElim.reject_recursive_block
    EmptyPositivityPCUICToPElim.admit_inductive id).

(** Read the values of the annotated applications, in application order. *)
Fixpoint application_values (t : PElimAst.term) (args : list PElimAst.term) :
    PElimAst.term * list PElimAst.term :=
  match t with
  | PElimAst.tApp _ _ _ _ _ f arg => application_values f (arg :: args)
  | _ => (t, args)
  end.

Definition reverse_empty_case (Σ : PCUICAst.PCUICEnvironment.global_env_ext)
    (focus : nat) (params indices : list PCUICAst.term) : option PElimAst.term :=
  let ind := mkInd empty_name focus in
  match PCUICAst.PCUICLookup.lookup_inductive Σ.1 ind,
        reverse_translate_environment Σ with
  | Some (mib, idecl), Some ΣE =>
      let ci := mk_case_info ind mib.(PCUICAst.PCUICEnvironment.ind_npars) Relevant in
      let p := PCUICAst.mk_predicate params indices (Sort.super Sort.type0) []
        (PCUICCases.ind_predicate_context ind mib idecl) (PCUICAst.tSort Sort.type0) in
      reverse_translate_term ΣE (PCUICAst.tCase ci p (PCUICAst.tRel 0) [])
  | _, _ => None
  end.

Example reverse_single_empty_case :
  option_map (fun t =>
    let '(head, args) := application_values t [] in (head, List.length args))
    (reverse_empty_case target_environment 0 [] []) =
  Some (PElimAst.tElim empty_ind [] (Sort.super Sort.type0), 2).
Proof. reflexivity. Qed.

Definition reverse_fixture_environment
    (mib : PElimAst.PElimEnvironment.mutual_inductive_body) :=
  PElimToPCUIC.translate_environment translate_empty_eliminator
    (PElimAst.PElimEnvironment.empty_ext
      (PElimAst.PElimEnvironment.add_global_decl PElimAst.PElimEnvironment.empty_global_env
        (empty_name, PElimAst.PElimEnvironment.InductiveDecl mib))).

Example reverse_rejects_completed_mutual :
  match reverse_fixture_environment mutual_source_block with
  | Some Σ => reverse_translate_environment Σ
  | None => None
  end = None.
Proof. reflexivity. Qed.

Example reverse_parameter_let :
  match reverse_fixture_environment (source_block parameter_let_context index_let_context) with
  | Some Σ => option_map (fun t => List.length (application_values t []).2)
      (reverse_empty_case Σ 0 [PCUICAst.tRel 1] [])
  | None => None
  end = Some 3.
Proof. reflexivity. Qed.

(** The index domain mentions [B := A] in the declaration. After supplying
    [A], the motive binds its index directly over that supplied type. *)
Example reverse_expands_parameter_let_in_motive :
  match reverse_fixture_environment (source_block parameter_let_context index_context) with
  | Some Σ =>
      match reverse_empty_case Σ 0 [PCUICAst.tRel 2] [PCUICAst.tRel 1] with
      | Some t =>
          match (application_values t []).2 with
          | [_; PElimAst.tLambda _ _ _ domain _ _; _; _] => Some domain
          | _ => None
          end
      | None => None
      end
  | None => None
  end = Some (PElimAst.tRel 2).
Proof. reflexivity. Qed.

Example reverse_rejects_fix :
  reverse_translate_term source_environment (PCUICAst.tFix [] 0) = None.
Proof. reflexivity. Qed.

Example reverse_rejects_cofix :
  reverse_translate_term source_environment (PCUICAst.tCoFix [] 0) = None.
Proof. reflexivity. Qed.

Example reverse_rejects_missing_declaration :
  reverse_translate_term source_environment
    (PCUICAst.tCase (mk_case_info empty_ind 0 Relevant)
      (PCUICAst.mk_predicate [] [] Sort.type0 [] [] (PCUICAst.tSort Sort.type0))
      (PCUICAst.tRel 0) []) = None.
Proof. reflexivity. Qed.

Definition empty_prop_component (permission : option allowed_eliminations) :
    PElimAst.PElimEnvironment.one_inductive_body :=
  {| PElimAst.PElimEnvironment.ind_name := "EmptyProp";
     PElimAst.PElimEnvironment.ind_indices := [];
     PElimAst.PElimEnvironment.ind_sort := sProp;
     PElimAst.PElimEnvironment.ind_type := PElimAst.tSort sProp;
     PElimAst.PElimEnvironment.ind_type_sort := Sort.super sProp;
     PElimAst.PElimEnvironment.ind_kelim := permission;
     PElimAst.PElimEnvironment.ind_ctors := [];
     PElimAst.PElimEnvironment.ind_projs := [];
     PElimAst.PElimEnvironment.ind_relevance := Relevant |}.

Definition empty_prop_block (first second : option allowed_eliminations) :
    PElimAst.PElimEnvironment.mutual_inductive_body :=
  {| PElimAst.PElimEnvironment.ind_finite := Finite;
     PElimAst.PElimEnvironment.ind_npars := 0;
     PElimAst.PElimEnvironment.ind_npars_rec := 0;
     PElimAst.PElimEnvironment.ind_params := [];
     PElimAst.PElimEnvironment.ind_bodies := map empty_prop_component [first; second];
     PElimAst.PElimEnvironment.ind_universes := Monomorphic_ctx;
     PElimAst.PElimEnvironment.ind_variance := None |}.

Example reverse_preserves_entirely_unfinished_block :
  match reverse_fixture_environment (empty_prop_block None None) with
  | Some Σ =>
      match reverse_translate_environment Σ with
      | Some ΣE =>
          match PElimEnvironmentTyping.PElimLookup.lookup_inductive ΣE.1 empty_ind with
          | Some (mib, _) => Some (map PElimAst.PElimEnvironment.ind_kelim
              mib.(PElimAst.PElimEnvironment.ind_bodies))
          | None => None
          end
      | None => None
      end
  | None => None
  end = Some [None; None].
Proof. reflexivity. Qed.
