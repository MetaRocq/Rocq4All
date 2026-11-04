(* Distributed under the terms of the MIT license. *)
(** Assemble emitted families into a mutual declaration, restoring shared
    parameters and checking structural metadata. Failure is an encoding-layout
    obligation, not rejection by the source positivity checker. This pass does
    not infer typing, positivity, elimination bounds, or semantic preservation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICReflect PCUICClosed.
From MetaRocq.SetModel Require Import NestedSharedParameters NestedFamilyArity NestedConstructorRecords.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Record nested_mutual_family_candidate := {
 nmfc_number : nat;
 nmfc_source : one_inductive_body;
 nmfc_arity : nested_family_arity;
 nmfc_constructors : list nested_recorded_constructor
}.
Definition nested_assembly_constructor_type params target u i s cd :=
 it_mkProd_or_LetIn params (it_sort_of_prod cd.(cstr_args) s)
 (it_mkProd_or_LetIn cd.(cstr_args) s
   (tInd (mkInd target i) u (to_extended_list_k params #|cd.(cstr_args)| ++ cd.(cstr_indices)))).
Definition nested_assembly_constructor_check params target u i s nindices cd :=
 (cd.(cstr_arity) == context_assumptions cd.(cstr_args)) &&
 (cd.(cstr_type) == nested_assembly_constructor_type params target u i s cd) && closedn 0 cd.(cstr_type) && (#|cd.(cstr_indices)| == nindices).
Definition nested_assembly_body_check params target u i body :=
 (body.(ind_type) == it_mkProd_or_LetIn params
   (it_sort_of_prod body.(ind_indices) (Sort.super body.(ind_sort)))
   (it_mkProd_or_LetIn body.(ind_indices) (Sort.super body.(ind_sort)) (tSort body.(ind_sort)))) &&
 (body.(ind_type_sort) == it_sort_of_prod params
   (it_sort_of_prod body.(ind_indices) (Sort.super body.(ind_sort)))) &&
 closedn 0 body.(ind_type) &&
 forallb (nested_assembly_constructor_check params target u i body.(ind_sort) (context_assumptions body.(ind_indices))) body.(ind_ctors).
Definition nested_assembly_layout params candidate :=
 let arity := candidate.(nmfc_arity) in
 (arity.(nfamily_indices) == nested_drop_shared_context params arity.(nfamily_indices) ++ params) &&
 forallb (fun record =>
   let cd := record.(nrecord_body) in
   cd.(cstr_args) == nested_drop_shared_context params cd.(cstr_args) ++ params)
 candidate.(nmfc_constructors).
Definition nested_assemble_family params target u i candidate : option one_inductive_body :=
 let body := nested_shared_family params candidate.(nmfc_source)
   candidate.(nmfc_arity) candidate.(nmfc_constructors) in
 if (candidate.(nmfc_number) == i) && nested_assembly_layout params candidate &&
   nested_assembly_body_check params target u i body
 then Some body else None.
Fixpoint nested_assemble_families params target u start candidates :=
 match candidates with
 | [] => Some []
 | candidate :: rest =>
   match nested_assemble_family params target u start candidate,
     nested_assemble_families params target u (S start) rest with
   | Some body, Some bodies => Some (body :: bodies)
   | _, _ => None
   end
 end.
Definition nested_assemble_mutual target finite universes params candidates :=
 match nested_assemble_families params target (abstract_instance universes) 0 candidates with
 | Some bodies => Some (nested_shared_block finite universes params bodies)
 | None => None
 end.

Definition nested_assembly_body_metadata params target u i body : Prop :=
 body.(ind_type) = it_mkProd_or_LetIn params
   (it_sort_of_prod body.(ind_indices) (Sort.super body.(ind_sort)))
   (it_mkProd_or_LetIn body.(ind_indices) (Sort.super body.(ind_sort)) (tSort body.(ind_sort))) /\
 body.(ind_type_sort) = it_sort_of_prod params
   (it_sort_of_prod body.(ind_indices) (Sort.super body.(ind_sort))) /\
 closedn 0 body.(ind_type) /\
 Forall (fun cd => cd.(cstr_arity) = context_assumptions cd.(cstr_args) /\
   cd.(cstr_type) = nested_assembly_constructor_type params target u i body.(ind_sort) cd /\ closedn 0 cd.(cstr_type) /\ #|cd.(cstr_indices)| = context_assumptions body.(ind_indices))
 body.(ind_ctors).
Lemma nested_assembly_check_metadata params target u i body :
 nested_assembly_body_check params target u i body ->
 nested_assembly_body_metadata params target u i body.
Proof.
 unfold nested_assembly_body_check, nested_assembly_body_metadata.
 move/andP=> [/andP [/andP [arity sorts] scoped] constructors]. split; [now apply eqb_eq|].
 split; [now apply eqb_eq|]. split; [exact scoped|]. apply Forall_forall. intros cd present.
 apply forallb_forall with (x:=cd) in constructors; [|exact present].
 unfold nested_assembly_constructor_check in constructors.
 move/andP: constructors=> [/andP [/andP [count shape] scope] indices].
 split; [now apply eqb_eq|]. split; [now apply eqb_eq|]. split; [exact scope|now apply eqb_eq].
Qed.
Lemma nested_assemble_family_spec params target u i candidate body :
 nested_assemble_family params target u i candidate = Some body ->
 candidate.(nmfc_number) = i /\ nested_assembly_layout params candidate /\
 body = nested_shared_family params candidate.(nmfc_source) candidate.(nmfc_arity) candidate.(nmfc_constructors) /\
 nested_assembly_body_metadata params target u i body.
Proof.
 unfold nested_assemble_family. destruct (_ && _) eqn:checked; [|discriminate].
 inversion 1; subst. move/andP: checked=> [/andP [number layout] checked].
 split; [now apply eqb_eq|]. split; [exact layout|]. split; [reflexivity|].
 now apply nested_assembly_check_metadata.
Qed.
Theorem nested_assemble_families_metadata params target u candidates : forall start bodies,
 nested_assemble_families params target u start candidates = Some bodies ->
 All2i (fun i candidate body => (candidate.(nmfc_number) = i /\
   nested_assembly_layout params candidate /\
   body = nested_shared_family params candidate.(nmfc_source) candidate.(nmfc_arity) candidate.(nmfc_constructors) /\
   nested_assembly_body_metadata params target u i body)) start candidates bodies.
Proof.
 induction candidates as [|candidate rest IH]; intros start bodies; cbn.
 - inversion 1; subst. constructor.
 - destruct (nested_assemble_family _ _ _ _ _) eqn:head; [|discriminate].
   destruct (nested_assemble_families _ _ _ _ _) eqn:tail; [|discriminate].
   inversion 1; subst. constructor.
   + eapply nested_assemble_family_spec; exact head.
   + eapply IH; exact tail.
Qed.
Theorem nested_assemble_mutual_metadata target finite universes params candidates output :
 nested_assemble_mutual target finite universes params candidates = Some output ->
 ((output.(ind_finite) = finite /\ output.(ind_universes) = universes /\
 output.(ind_params) = params /\ output.(ind_npars) = context_assumptions params) *
 All2i (fun i candidate body => (candidate.(nmfc_number) = i /\
   nested_assembly_layout params candidate /\
   body = nested_shared_family params candidate.(nmfc_source) candidate.(nmfc_arity) candidate.(nmfc_constructors) /\
   nested_assembly_body_metadata params target (abstract_ind_instance output) i body))
   0 candidates output.(ind_bodies))%type.
Proof.
 unfold nested_assemble_mutual. destruct (nested_assemble_families _ _ _ _ _) eqn:built; [|discriminate].
 inversion 1; subst. split; [repeat split; reflexivity|].
 eapply nested_assemble_families_metadata; exact built.
Qed.

Lemma nested_assembly_metadata_check params target u i body :
 nested_assembly_body_metadata params target u i body ->
 nested_assembly_body_check params target u i body.
Proof.
 intros [arity [sorts [scoped constructors]]].
 unfold nested_assembly_body_check. apply/andP; split.
 - apply/andP; split; [apply/andP; split; [now rw arity eqb_refl|now rw sorts eqb_refl]|exact scoped].
 -
 apply forallb_forall. intros cd present.
 apply Forall_forall with (x:=cd) in constructors; [|exact present].
 destruct constructors as [count [shape [scope indices]]].
 unfold nested_assembly_constructor_check. apply/andP; split.
 + apply/andP; split; [apply/andP; split; [now rw count eqb_refl|now rw shape eqb_refl]|exact scope].
 + now rw indices eqb_refl.
Qed.
Definition nested_assembly_family_ready params target u i candidate :=
 candidate.(nmfc_number) = i /\ nested_assembly_layout params candidate /\
 nested_assembly_body_metadata params target u i
   (nested_shared_family params candidate.(nmfc_source) candidate.(nmfc_arity) candidate.(nmfc_constructors)).
Lemma nested_assemble_family_complete params target u i candidate :
 nested_assembly_family_ready params target u i candidate ->
 nested_assemble_family params target u i candidate = Some
   (nested_shared_family params candidate.(nmfc_source) candidate.(nmfc_arity) candidate.(nmfc_constructors)).
Proof.
 intros [number [layout metadata]]. unfold nested_assemble_family.
 rw number eqb_refl layout (nested_assembly_metadata_check _ _ _ _ _ metadata). reflexivity.
Qed.
Theorem nested_assemble_families_complete params target u start candidates :
 Alli (nested_assembly_family_ready params target u) start candidates ->
 nested_assemble_families params target u start candidates =
 Some (map (fun candidate => nested_shared_family params candidate.(nmfc_source)
   candidate.(nmfc_arity) candidate.(nmfc_constructors)) candidates).
Proof.
 induction 1; cbn; [reflexivity|]. rw (nested_assemble_family_complete _ _ _ _ _ p) IHX. reflexivity.
Qed.
Lemma nested_assemble_families_length params target u start candidates bodies :
 nested_assemble_families params target u start candidates = Some bodies -> #|bodies| = #|candidates|.
Proof.
 intro built. pose proof (nested_assemble_families_metadata _ _ _ _ _ _ built) as metadata.
 clear built. induction metadata; cbn; congruence.
Qed.
