(* Distributed under the terms of the MIT license. *)
(** Follow the finite opening certificate, retaining its certified reductions.
    No reduction search, fuel, normalization or accessibility premise. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityBinderNormalization.
From MetaRocq.SetModel Require Import NestedGenericPositivity NestedGenericExpansion NestedPositivityExpansion.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Fixpoint material_field_term owner ui f :=
 match f with
 | nef_closed t => t
 | nef_recursive i args => tInd (mkInd owner i) ui args
 | nef_active ind u args => tInd ind u args
 | nef_product na sa sb A B => tProd na sa sb A (material_field_term owner ui B)
 | nef_open ind u args _ _ => tInd ind u args
 end.
Fixpoint material_constructor_term owner ui marker u c :=
 match c with
 | nec_result args => tInd marker u args
 | nec_field na sa sb A B => tProd na sa sb (material_field_term owner ui A)
     (material_constructor_term owner ui marker u B)
 end.
Section Certificates.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
 (owner : kername) (md : mutual_inductive_body)
 (abstracts : global_env_ext -> inductive -> inductive -> mutual_inductive_body ->
   one_inductive_body -> constructor_body -> nat -> term -> Type).
Fixpoint material_field_reduction heads Γ t f
 (expanded : generic_field_expansion_using abstracts Σ owner md heads Γ t f) {struct expanded} :
 nested_binder_reduction Σ Γ t (material_field_term owner (abstract_ind_instance md) f)
with material_constructor_reduction heads Γ marker u t c
 (expanded : generic_container_expansion_using abstracts Σ owner md heads Γ marker u t c) {struct expanded} :
 nested_binder_reduction Σ Γ t (material_constructor_term owner (abstract_ind_instance md) marker u c).
Proof.
 - destruct expanded; cbn.
   + apply nbr_head. constructor.
   + apply nbr_head. constructor.
   + apply nbr_head. constructor.
   + apply nbr_product; [apply nbr_head; constructor|]. eapply material_field_reduction; eassumption.
   + eapply nbr_trans; [apply nbr_head; eapply pos_red_step; [apply pos_zeta|constructor]|].
     eapply material_field_reduction; eassumption.
   + eapply nbr_trans; [apply nbr_head; eassumption|].
     eapply material_field_reduction; eassumption.
   + apply nbr_head. constructor.
 - destruct expanded; cbn.
   + apply nbr_head. constructor.
   + apply nbr_product; [eapply material_field_reduction|eapply material_constructor_reduction]; eassumption.
   + eapply nbr_trans; [apply nbr_head; eapply pos_red_step; [apply pos_zeta|constructor]|].
     eapply material_constructor_reduction; eassumption.
   + eapply nbr_trans; [apply nbr_head; eassumption|].
     eapply material_constructor_reduction; eassumption.
Defined.
(** Expansion retains the original positivity evidence, including canonical
    indices on freshly introduced symbolic heads. *)
Fixpoint generic_expansion_field_positive heads Γ t f
 (expanded : generic_field_expansion_using abstracts Σ owner md heads Γ t f) {struct expanded} :
 generic_positive_argument_using abstracts Σ owner md heads Γ t
with generic_expansion_constructor_positive heads Γ marker u t c
 (expanded : generic_container_expansion_using abstracts Σ owner md heads Γ marker u t c) {struct expanded} :
 generic_positive_container_using abstracts Σ owner md heads Γ marker u t.
Proof.
 - destruct expanded as [heads Γ t absent | heads Γ i args body found count absent |
     heads Γ ind u args active absent | heads Γ na sA sB A B selected absent field |
     heads Γ na s b A B T selected field | heads Γ t reduct selected reduction field |
     heads Γ ind u args container body nrec marker children declared single indices zero foreign
       parameters prefix arity suffix scoped missing different fresh args_fresh constructors marker_zero].
   + now apply gpa_closed.
   + eapply gpa_recursive; [exact count|exact absent|]. split; [reflexivity|exact found].
   + now apply gpa_head.
   + apply gpa_product; [exact absent|]. now apply generic_expansion_field_positive in field.
   + apply gpa_let. now apply generic_expansion_field_positive in field.
   + eapply gpa_reduction; [exact reduction|]. now apply generic_expansion_field_positive in field.
   + destruct marker as [name index]. cbn in marker_zero. subst index.
     eapply gpa_nested; try eassumption.
     assert (convert : forall cds children,
       All2 (fun cd child => ∑ abstracted,
         abstracts Σ ind (mkInd name 0) container body cd nrec abstracted *
         generic_container_expansion_using abstracts Σ owner md ((mkInd name 0,u)::heads) Γ
           (mkInd name 0) u
           (nested_generic_constructor_instance u nrec args container body abstracted) child)
         cds children ->
       All (fun cd => ∑ abstracted,
         abstracts Σ ind (mkInd name 0) container body cd nrec abstracted *
         generic_positive_container_using abstracts Σ owner md ((mkInd name 0,u)::heads) Γ
           (mkInd name 0) u
           (nested_generic_constructor_instance u nrec args container body abstracted)) cds).
     { fix fields 3. intros cds childs certificates.
       destruct certificates as [|cd child cds childs payload rest].
       - constructor.
       - destruct payload as [abstracted [abstraction expansion]].
         constructor; [|exact (fields _ _ rest)]. exists abstracted. split; [exact abstraction|].
         now apply generic_expansion_constructor_positive in expansion. }
     exact (convert _ _ constructors).
 - destruct expanded as [heads Γ marker u args absent |
     heads Γ marker u na sA sB A B field rest domain codomain |
     heads Γ marker u na s b A B T selected tail |
     heads Γ marker u t reduct selected step tail].
   + now apply gpc_conclusion.
   + apply gpc_product; [now apply generic_expansion_field_positive in domain|
       now apply generic_expansion_constructor_positive in codomain].
   + apply gpc_let. now apply generic_expansion_constructor_positive in tail.
   + eapply gpc_reduction; [exact step|]. now apply generic_expansion_constructor_positive in tail.
Defined.
End Certificates.
