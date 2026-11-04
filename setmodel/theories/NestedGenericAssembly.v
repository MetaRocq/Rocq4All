(* Distributed under the terms of the MIT license. *)
(** Connect candidate emission to checked mutual-record assembly. Original
    constructor groups are split using source counts; copies use their original
    declaration metadata and computed capture arities. No source acceptance
    rule is changed. Success certifies layout and scope, not typing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPositivityDefault PCUICComparisonPositivity.
From MetaRocq.SetModel Require Import NestedMutualAssembly NestedSharedParameters NestedGenericCompilation
 NestedGenericLexicalCaptures NestedGenericCopyCaptures NestedGenericOpeningOrigin NestedFamilyArity
 NestedConstructorRecords NestedExpansionNumbering.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Fixpoint nested_original_assembly_candidates owner target md u start
 (bodies : list one_inductive_body) (records : list nested_recorded_constructor) :=
 match bodies with
 | [] => match records with [] => Some [] | _ => None end
 | body :: bodies =>
   let count := #|body.(ind_ctors)| in
   let ctors := firstn count records in
   if #|ctors| == count then
     match nested_original_assembly_candidates owner target md u (S start) bodies (skipn count records) with
     | Some rest => Some ({| nmfc_number := start; nmfc_source := body;
         nmfc_arity := nested_original_family_arity owner target md u body;
         nmfc_constructors := ctors |} :: rest)
     | None => None
     end
   else None
 end.
Section Copies.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner target : kername) (md : mutual_inductive_body)
 (u : Instance.t) (protected : nat -> nat -> bool).
Fixpoint nested_copy_assembly_candidates inventory
 (plans : All (generic_lexical_copy_plan Σ owner target md u protected) inventory)
 (records : list nested_recorded_copy) : option (list nested_mutual_family_candidate) :=
 match plans, records with
 | All_nil, [] => Some []
 | All_cons entry entries plan rest, record :: records =>
   let body := gco_body Σ owner md entry.2 plan.π1 in
   if (record.(nrecords_id) == entry.1) && record.(nrecords_capture_supported) &&
       (#|record.(nrecords_constructors)| == #|body.(ind_ctors)|) then
     match nested_copy_assembly_candidates entries rest records with
     | Some candidates => Some ({| nmfc_number := #|md.(ind_bodies)| + entry.1;
         nmfc_source := body; nmfc_arity := nested_planned_family_arity Σ owner target md u protected entry plan;
         nmfc_constructors := record.(nrecords_constructors) |} :: candidates)
     | None => None
     end
   else None
 | _, _ => None
 end.
Definition generic_assembly_candidates (candidate : generic_compilation_candidate Σ owner target md u protected) :=
 match nested_original_assembly_candidates owner target md u 0 md.(ind_bodies)
     (gcc_recorded_originals _ _ _ _ _ _ candidate),
   nested_copy_assembly_candidates _ (gcc_plans _ _ _ _ _ _ candidate)
     (gcc_recorded_copies _ _ _ _ _ _ candidate) with
 | Some originals, Some copies => Some (originals ++ copies)
 | _, _ => None
 end.
Definition generic_assemble_candidate (candidate : generic_compilation_candidate Σ owner target md u protected) :=
 match generic_assembly_candidates candidate with
 | Some families => nested_assemble_mutual target md.(ind_finite) md.(ind_universes) md.(ind_params) families
 | None => None
 end.
Lemma nested_original_assembly_length start bodies records candidates :
 nested_original_assembly_candidates owner target md u start bodies records = Some candidates ->
 #|candidates| = #|bodies|.
Proof.
 induction bodies as [|body bodies IH] in start, records, candidates |- *; cbn.
 - destruct records; inversion 1; reflexivity.
 - destruct (_ == _) eqn:count; [|discriminate].
   destruct (nested_original_assembly_candidates _ _ _ _ _ _ _) eqn:rest; [|discriminate].
   inversion 1; subst. cbn. f_equal. eapply IH; exact rest.
Qed.
Lemma nested_copy_assembly_length inventory plans records candidates :
 nested_copy_assembly_candidates inventory plans records = Some candidates ->
 #|candidates| = #|inventory|.
Proof.
 induction plans in records,candidates |- *; destruct records; cbn; try discriminate.
 - inversion 1; reflexivity.
 - destruct (_ && _) eqn:valid; [|discriminate].
   destruct (nested_copy_assembly_candidates _ _ _) eqn:rest; [|discriminate].
   inversion 1; subst. cbn. f_equal. eapply IHplans; exact rest.
Qed.
Theorem generic_assembly_inventory candidate families :
 generic_assembly_candidates candidate = Some families ->
 #|families| = #|md.(ind_bodies)| +
   #|nested_numbered_constructors_copies (gcc_numbered _ _ _ _ _ _ candidate)|.
Proof.
 unfold generic_assembly_candidates. destruct (nested_original_assembly_candidates _ _ _ _ _ _ _) eqn:originals; [|discriminate].
 destruct (nested_copy_assembly_candidates _ _ _) eqn:copies; [|discriminate].
 inversion 1; subst. rw length_app.
 rw (nested_original_assembly_length _ _ _ _ originals) (nested_copy_assembly_length _ _ _ _ copies).
 reflexivity.
Qed.
Theorem generic_assembled_metadata candidate output :
 generic_assemble_candidate candidate = Some output ->
 { families : list nested_mutual_family_candidate &
   (generic_assembly_candidates candidate = Some families) *
   ((output.(ind_finite) = md.(ind_finite) /\ output.(ind_universes) = md.(ind_universes) /\
     output.(ind_params) = md.(ind_params) /\ output.(ind_npars) = context_assumptions md.(ind_params)) *
    All2i (fun i family body => (family.(nmfc_number) = i /\
      nested_assembly_layout md.(ind_params) family /\
      body = nested_shared_family md.(ind_params) family.(nmfc_source) family.(nmfc_arity) family.(nmfc_constructors) /\
      nested_assembly_body_metadata md.(ind_params) target (abstract_ind_instance output) i body))
      0 families output.(ind_bodies)) }%type.
Proof.
 unfold generic_assemble_candidate. destruct (generic_assembly_candidates candidate) eqn:assembled; [|discriminate].
 intro result. exists l. split; [reflexivity|].
 eapply nested_assemble_mutual_metadata; exact result.
Qed.
Lemma nested_original_assembly_constructor_counts start bodies records candidates :
 nested_original_assembly_candidates owner target md u start bodies records = Some candidates ->
 All (fun family => #|family.(nmfc_constructors)| = #|family.(nmfc_source).(ind_ctors)|) candidates.
Proof.
 induction bodies as [|body bodies IH] in start,records,candidates |- *; cbn.
 - destruct records; inversion 1; subst; constructor.
 - destruct (_ == _) eqn:count; [|discriminate].
   destruct (nested_original_assembly_candidates _ _ _ _ _ _ _) eqn:rest; [|discriminate].
   inversion 1; subst. constructor; [cbn; now apply eqb_eq|eapply IH; exact rest].
Qed.
Lemma nested_copy_assembly_constructor_counts inventory plans records candidates :
 nested_copy_assembly_candidates inventory plans records = Some candidates ->
 All (fun family => #|family.(nmfc_constructors)| = #|family.(nmfc_source).(ind_ctors)|) candidates.
Proof.
 induction plans in records,candidates |- *; destruct records; cbn; try discriminate.
 - inversion 1; subst; constructor.
 - destruct (_ && _) eqn:valid; [|discriminate].
   destruct (nested_copy_assembly_candidates _ _ _) eqn:rest; [|discriminate].
   inversion 1; subst. move/andP: valid=> [supported count].
   constructor; [cbn; now apply eqb_eq|eapply IHplans; exact rest].
Qed.
Theorem generic_assembly_constructor_counts candidate families :
 generic_assembly_candidates candidate = Some families ->
 All (fun family => #|family.(nmfc_constructors)| = #|family.(nmfc_source).(ind_ctors)|) families.
Proof.
 unfold generic_assembly_candidates.
 destruct (nested_original_assembly_candidates _ _ _ _ _ _ _) eqn:originals; [|discriminate].
 destruct (nested_copy_assembly_candidates _ _ _) eqn:copies; [|discriminate].
 inversion 1; subst. apply All_app_inv.
 - eapply nested_original_assembly_constructor_counts; exact originals.
 - eapply nested_copy_assembly_constructor_counts; exact copies.
Qed.
Theorem generic_assembled_family_count candidate output :
 generic_assemble_candidate candidate = Some output ->
 #|output.(ind_bodies)| = #|md.(ind_bodies)| +
   #|nested_numbered_constructors_copies (gcc_numbered _ _ _ _ _ _ candidate)|.
Proof.
 intro built. destruct (generic_assembled_metadata _ _ built) as [families [assembled [meta aligned]]].
 pose proof (generic_assembly_inventory _ _ assembled) as count.
 assert (same : #|output.(ind_bodies)| = #|families|).
 { clear count assembled meta built. induction aligned; cbn; congruence. }
 now rw same count.
Qed.
End Copies.
