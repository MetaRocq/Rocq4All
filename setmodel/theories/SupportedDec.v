(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICReflect.
From MetaRocq.SetModel Require Import ModelAxiomDefinitions.
From MetaRocq.Recursion.Specification Require Import ModelPositivitySpecification.

(** * Deciding the side conditions of the consistency theorem

    Boolean versions of the explicit model restrictions, [axiom_free] and
    the [safe_axioms] predicates, independent of a positivity implementation. *)

Lemma forallb_Forall_iff {A} (P : A -> Prop) (p : A -> bool) l :
  (forall x, p x <-> P x) -> forallb p l <-> Forall P l.
Proof.
  intros h. symmetry. apply reflect_iff, forallbP. intros x. apply iff_reflect. symmetry. exact (h x).
Qed.

Fixpoint safe_axioms_declsb (em ac : bool) (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl cb) :: rest =>
    option_default (fun _ => true) cb.(cst_body)
      (option_default (fun _ => true) cb.(cst_quot) (safe_axiom_type em ac rest cb.(cst_type))) &&
    safe_axioms_declsb em ac rest
  | (_, InductiveDecl _) :: rest => safe_axioms_declsb em ac rest
  end.

Lemma safe_axioms_declsb_spec em ac decls : safe_axioms_declsb em ac decls <-> safe_axioms_decls em ac decls.
Proof.
  induction decls as [|[kn [cb|mdecl]] rest IH]; cbn; [easy| |exact IH].
  rw andb_and IH. destruct (cst_body cb); cbn.
  - split; intros [h1 h2]; split; try exact h2; [discriminate|reflexivity].
  - destruct (cst_quot cb); cbn; [|intuition congruence].
    split; intros [h1 h2]; split; try exact h2; [intros _ e; discriminate e|reflexivity].
Qed.

Definition safe_axiomsb (Σ : global_env) : bool := safe_axioms_declsb false false Σ.(declarations).
Definition classical_safe_axiomsb (Σ : global_env) : bool := safe_axioms_declsb true false Σ.(declarations).
Definition choice_safe_axiomsb (Σ : global_env) : bool := safe_axioms_declsb true true Σ.(declarations).

Lemma safe_axiomsb_spec Σ : safe_axiomsb Σ <-> safe_axioms Σ.
Proof. apply safe_axioms_declsb_spec. Qed.

Lemma classical_safe_axiomsb_spec Σ : classical_safe_axiomsb Σ <-> classical_safe_axioms Σ.
Proof. apply safe_axioms_declsb_spec. Qed.

Lemma choice_safe_axiomsb_spec Σ : choice_safe_axiomsb Σ <-> choice_safe_axioms Σ.
Proof. apply safe_axioms_declsb_spec. Qed.

Definition variant_ctorb (kn : kername) (cdecl : constructor_body) : bool :=
  forallb (fun d => no_ind_occ kn d.(decl_type) && option_default (no_ind_occ kn) d.(decl_body) true)
    cdecl.(cstr_args) &&
  forallb (no_ind_occ kn) cdecl.(cstr_indices).

Lemma variant_ctorb_spec kn cdecl : variant_ctorb kn cdecl <-> variant_ctor kn cdecl.
Proof.
  unfold variant_ctorb, variant_ctor. rw andb_and.
  split; intros [h1 h2]; split; try exact h2.
  all: eapply forallb_Forall_iff; [|eassumption].
  all: intros d; rw andb_and; reflexivity.
Qed.

Definition variant_declb (kn : kername) (mdecl : mutual_inductive_body) : bool :=
  forallb (fun idecl => forallb (variant_ctorb kn) idecl.(ind_ctors)) mdecl.(ind_bodies).

Lemma variant_declb_spec kn mdecl : variant_declb kn mdecl <-> variant_decl kn mdecl.
Proof.
  apply forallb_Forall_iff. intros idecl. apply forallb_Forall_iff. apply variant_ctorb_spec.
Qed.

Definition lets_no_occb (kn : kername) (cdecl : constructor_body) : bool :=
  forallb (fun d => option_default (no_ind_occ kn) d.(decl_body) true) cdecl.(cstr_args).

Lemma lets_no_occb_spec kn cdecl :
  lets_no_occb kn cdecl <->
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) cdecl.(cstr_args).
Proof. apply forallb_Forall_iff. reflexivity. Qed.

Definition prop_blockb (kn : kername) (mdecl : mutual_inductive_body) : bool :=
  forallb (fun idecl => Sort.is_propositional idecl.(ind_sort) && forallb (lets_no_occb kn) idecl.(ind_ctors))
    mdecl.(ind_bodies).

Lemma prop_blockb_spec kn mdecl : prop_blockb kn mdecl <-> prop_block kn mdecl.
Proof.
  apply forallb_Forall_iff. intros idecl. rw andb_and.
  rw (forallb_Forall_iff _ _ _ (lets_no_occb_spec kn)). reflexivity.
Qed.

Definition rel_blockb (kn : kername) (mdecl : mutual_inductive_body) : bool :=
  forallb (fun idecl =>
    negb (Sort.is_propositional idecl.(ind_sort)) &&
    forallb (fun cdecl => lets_no_occb kn cdecl && rec_args_ok kn [] (List.rev cdecl.(cstr_args)))
      idecl.(ind_ctors))
    mdecl.(ind_bodies).

Lemma rel_blockb_spec kn mdecl : rel_blockb kn mdecl <-> rel_block kn mdecl.
Proof.
  apply forallb_Forall_iff. intros idecl. rw !andb_and.
  have e1 : negb (Sort.is_propositional idecl.(ind_sort)) <-> Sort.is_propositional idecl.(ind_sort) = false
    by (destruct Sort.is_propositional; cbn; split; congruence).
  have e3 : forallb (fun cdecl => lets_no_occb kn cdecl && rec_args_ok kn [] (List.rev cdecl.(cstr_args)))
              idecl.(ind_ctors) <->
            Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true)
                                   cdecl.(cstr_args) /\
                                 rec_args_ok kn [] (List.rev cdecl.(cstr_args))) idecl.(ind_ctors).
  { apply forallb_Forall_iff. intros cdecl. rw andb_and lets_no_occb_spec. reflexivity. }
  rw e1 e3. tauto.
Qed.

Definition supported_declb (kn : kername) (mdecl : mutual_inductive_body) : bool :=
  variant_declb kn mdecl || prop_blockb kn mdecl || rel_blockb kn mdecl.

Lemma supported_declb_spec kn mdecl : supported_declb kn mdecl <-> supported_decl kn mdecl.
Proof.
  unfold supported_declb, supported_decl, is_true. rw !orb_true_iff.
  rw -(variant_declb_spec kn mdecl) -(prop_blockb_spec kn mdecl) -(rel_blockb_spec kn mdecl). tauto.
Qed.

(** A non-propositional sort is allowed exactly when the eliminations are
    [IntoAny]. *)
Definition sprop_elim_proofsb (mdecl : mutual_inductive_body) : bool :=
  forallb (fun idecl =>
    match idecl.(ind_sort), idecl.(ind_kelim) with
    | sSProp, Some IntoAny => forallb constructor_fields_are_proofs idecl.(ind_ctors)
    | _, _ => true
    end) mdecl.(ind_bodies).

Lemma sprop_elim_proofsb_spec mdecl : sprop_elim_proofsb mdecl <-> sprop_elim_proofs mdecl.
Proof.
  apply forallb_Forall_iff. intros idecl.
  have hf : forallb constructor_fields_are_proofs idecl.(ind_ctors) <->
            Forall (fun cdecl => constructor_fields_are_proofs cdecl) idecl.(ind_ctors)
    by (apply forallb_Forall_iff; reflexivity).
  destruct (ind_sort idecl) as [| |u] eqn:es; [|split; [easy|intros _; easy]|split; [easy|intros _; easy]].
  destruct (ind_kelim idecl) as [[]|] eqn:ek.
  all: split; [intros h _ s hs hal|intros h].
  all: cbn in *.
  all: first [ easy | (destruct s; cbn in *; congruence) | now apply hf
             | (apply hf; apply (h eq_refl Sort.type0); reflexivity) ].
Qed.

(** Check recursive universe agreement separately from positivity acceptance. *)
Fixpoint recursive_head_instanceb kn u (t : term) : bool :=
  match t with
  | tProd _ _ _ _ body | tLetIn _ _ _ _ body _ => recursive_head_instanceb kn u body
  | tInd ind ui _ => if eqb kn ind.(inductive_mind) then eqb ui u else true
  | _ => true
  end.

Lemma recursive_head_instanceb_spec kn u t :
  recursive_head_instanceb kn u t <-> recursive_head_instance kn u t.
Proof.
  induction t; cbn; try tauto.
  all: try solve [split; intros; trivial].
  match goal with |- context [eqb kn ?name] => destruct (eqb kn name) end;
    cbn.
  - split.
    + intros h _. now apply eqb_eq.
    + intros h. specialize (h eq_refl). subst ui. apply eqb_refl.
  - split; [intros _ h; discriminate|reflexivity].
Qed.

Definition recursive_instances_are_abstractb kn (mib : mutual_inductive_body) :=
  forallb (fun component => forallb (fun ctor => forallb (fun d =>
    match d.(decl_body) with
    | Some _ => true
    | None => recursive_head_instanceb kn (abstract_ind_instance mib) d.(decl_type)
    end) ctor.(cstr_args)) component.(ind_ctors)) mib.(ind_bodies).

Lemma all_certificate_spec {A} (p : A -> bool) (P : A -> Type) l :
  (forall x, (p x -> P x) × (P x -> p x)) ->
  (forallb p l -> All P l) × (All P l -> forallb p l).
Proof.
  intros witness. split.
  - intros accepted. apply forallb_All in accepted.
    eapply All_impl; [exact accepted|]. intros x hx. exact ((witness x).1 hx).
  - intros accepted. apply All_forallb.
    eapply All_impl; [exact accepted|]. intros x hx. exact ((witness x).2 hx).
Qed.

Lemma recursive_instances_are_abstractb_spec kn mib :
  (recursive_instances_are_abstractb kn mib -> recursive_instances_are_abstract kn mib) ×
  (recursive_instances_are_abstract kn mib -> recursive_instances_are_abstractb kn mib).
Proof.
  apply all_certificate_spec. intros component.
  apply all_certificate_spec. intros ctor.
  apply all_certificate_spec. intros [na [value|] ty s]; cbn.
  - split; [intros _ impossible; discriminate|reflexivity].
  - split.
    + intros h _. exact (proj1 (recursive_head_instanceb_spec _ _ _) h).
    + intros h. exact (proj2 (recursive_head_instanceb_spec _ _ _) (h eq_refl)).
Qed.

(** Check the declaration restrictions of the generic semantic contract. *)
Definition model_inductive_restrictionsb (Σ : global_env) : bool :=
  forallb (fun d => match d.2 with
    | InductiveDecl mib => (supported_declb d.1 mib && sprop_elim_proofsb mib) &&
        recursive_instances_are_abstractb d.1 mib
    | ConstantDecl _ => true
    end) Σ.(declarations).

Lemma model_inductive_restrictionsb_spec Σ :
  (model_inductive_restrictionsb Σ -> model_inductive_restrictions Σ) ×
  (model_inductive_restrictions Σ -> model_inductive_restrictionsb Σ).
Proof.
  apply all_certificate_spec. intros [kn [cb|mib]]; cbn.
  - split; [intros _; exact I|reflexivity].
  - split.
    + intros accepted. apply andb_and in accepted as [supported instances].
      apply andb_and in supported as [block elimination]. split.
      * split; [now apply supported_declb_spec|now apply sprop_elim_proofsb_spec].
      * exact ((recursive_instances_are_abstractb_spec kn mib).1 instances).
    + intros [[block elimination] instances]. apply andb_and. split.
      * apply andb_and. split; [now apply supported_declb_spec|now apply sprop_elim_proofsb_spec].
      * exact ((recursive_instances_are_abstractb_spec kn mib).2 instances).
Qed.

Lemma model_inductive_restrictionsP Σ :
  reflectT (model_inductive_restrictions Σ) (model_inductive_restrictionsb Σ).
Proof.
  apply equiv_reflectT; [exact (model_inductive_restrictionsb_spec Σ).2|
    exact (model_inductive_restrictionsb_spec Σ).1].
Qed.

Definition axiom_freeb (Σ : global_env) : bool :=
  forallb (fun d => match d.2 with
                    | ConstantDecl cb =>
                      option_default (fun _ => true) cb.(cst_body) (option_default (fun _ => true) cb.(cst_quot) false)
                    | InductiveDecl _ => true end)
    Σ.(declarations).

Lemma axiom_freeb_spec Σ : axiom_freeb Σ <-> axiom_free Σ.
Proof.
  apply forallb_Forall_iff. intros [kn [cb|mdecl]]; cbn; [|easy].
  destruct (cst_body cb), (cst_quot cb); cbn; intuition congruence.
Qed.

Lemma axiom_freeP Σ : reflect (axiom_free Σ) (axiom_freeb Σ).
Proof. apply iff_reflect. symmetry. apply axiom_freeb_spec. Qed.

Lemma safe_axiomsP Σ : reflect (safe_axioms Σ) (safe_axiomsb Σ).
Proof. apply iff_reflect. symmetry. apply safe_axiomsb_spec. Qed.

Lemma classical_safe_axiomsP Σ : reflect (classical_safe_axioms Σ) (classical_safe_axiomsb Σ).
Proof. apply iff_reflect. symmetry. apply classical_safe_axiomsb_spec. Qed.

Lemma choice_safe_axiomsP Σ : reflect (choice_safe_axioms Σ) (choice_safe_axiomsb Σ).
Proof. apply iff_reflect. symmetry. apply choice_safe_axiomsb_spec. Qed.
