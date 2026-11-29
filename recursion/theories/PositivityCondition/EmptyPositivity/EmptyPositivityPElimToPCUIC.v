(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.Utils Require Import monad_utils.
Import MRMonadNotation.
Local Open Scope monad_scope.
From MetaRocq.Common Require Import BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICCases.
From MetaRocq.Recursion.PositivityCondition.EmptyPositivity Require Import
  EmptyPositivity EmptyPositivityEliminators.


(** Expand the empty eliminator to a match under its parameters, motive,
    indices, and scrutinee. Apply the motive in the return clause. *)
Definition translate_empty_eliminator
    (Σ : PCUICAst.PCUICEnvironment.global_env_ext) (ind : inductive)
    (u : Instance.t) (s : sort) : option PCUICAst.term :=
  mlet '(mib, idecl) <- PCUICAst.PCUICLookup.lookup_inductive Σ.1 ind ;;
  if (match mib.(PCUICAst.PCUICEnvironment.ind_finite) with
      | CoFinite => false | _ => true end) &&
    empty_positivity_checker Σ ind.(inductive_mind) mib &&
    is_allowed_ind_elimination idecl.(PCUICAst.PCUICEnvironment.ind_kelim) s
  then
      let params := subst_instance u mib.(PCUICAst.PCUICEnvironment.ind_params) in
      let indices := subst_instance u idecl.(PCUICAst.PCUICEnvironment.ind_indices) in
      let arguments := PCUICEmptySignature.argument_context ind mib idecl u in
      let motive_count := #|mib.(PCUICAst.PCUICEnvironment.ind_bodies)| in
      let result := PCUICEmptySignature.result_type ind mib idecl u s in
      let predicate_context := PCUICCases.ind_predicate_context ind mib idecl in
      let predicate :=
        {| PCUICAst.pparams := PCUICAst.PCUICEnvironment.to_extended_list_k params (#|arguments| + motive_count);
           PCUICAst.pindices := PCUICAst.PCUICEnvironment.to_extended_list_k indices 1;
           PCUICAst.psort := s; PCUICAst.puinst := u;
           PCUICAst.pcontext := predicate_context;
           PCUICAst.preturn := PCUICEmptySignature.apply_motive ind mib idecl u s
             (#|predicate_context| + #|arguments|)
             (PCUICAst.PCUICEnvironment.to_extended_list predicate_context) |} in
      let body := PCUICAst.tCase
        {| ci_ind := ind; ci_npar := mib.(PCUICAst.PCUICEnvironment.ind_npars);
           ci_relevance := relevance_of_sort s |}
        predicate (PCUICAst.tRel 0) [] in
      Some (PCUICAst.PCUICEnvironment.it_mkLambda_or_LetIn
        (PCUICEmptySignature.eliminator_context ind mib idecl u s) result s body)
  else None.
