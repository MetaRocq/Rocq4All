(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICRecursionSyntax.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInductive ModelFix
  ModelLeastFixedPoint.

(** Concrete semantic operations. Their correctness is proved separately in
    [PCUICSyntacticPositivitySemanticsCorrect]. *)
Module ModelRecursionDefinitions (Import Z : IZFU).
Include ModelFix.ModelFix Z.
Import L.
(** Require [P] for each recursive constructor field. For a field
    [children : A -> tree], this supplies [P (children a)] for every [a]
    whose application belongs to the interpreted recursive type. *)
Definition rec_ih (g : genv) (kn : kername) (u : Instance.t) (v w : valuation)
    (P : nat -> list ZFSet -> ZFSet -> SProp) (cdecl : constructor_body) (E : nat -> ZFSet) : SProp :=
  forall q dd Δd ind' u' args' s',
    nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
    PCUICRecursionSyntax.RecursionSyntax.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = kn ->
    ∀ e ∈ dsetp g w #|Δd| dd.(decl_type) (fun i => E (S q + i)),
      uncn #|Δd| dd.(decl_type) (E q) e ∈
        g.(g_ind) ind' u v (map (interp g w (tenvn #|Δd| (fun i => E (S q + i)) e)) args') ->
      P ind'.(inductive_ind) (map (interp g w (tenvn #|Δd| (fun i => E (S q + i)) e)) args')
        (uncn #|Δd| dd.(decl_type) (E q) e).

Definition rec_step := constructor_induction_step rec_ih.

(** A recursive field can bind both arguments and local definitions
    before reaching the inductive head. *)
Definition rec_ih_spine (g : genv) (kn : kername) (u : Instance.t) (v w : valuation)
    (P : nat -> list ZFSet -> ZFSet -> SProp) (cdecl : constructor_body) (E : nat -> ZFSet) : SProp :=
  forall q dd ind' u' args',
    nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
    dconcl dd.(decl_type) = tInd ind' u' args' ->
    ind'.(inductive_mind) = kn ->
    let γ := fun i => E (S q + i) in
    ∀ e ∈ dsetp_spine g w dd.(decl_type) γ,
      let args := map (interp g w (denv g w dd.(decl_type) γ e)) args' in
      let value := unc dd.(decl_type) (E q) e in
      value ∈ g.(g_ind) ind' u v args ->
      P ind'.(inductive_ind) args value.

Definition rec_step_spine := constructor_induction_step rec_ih_spine.

End ModelRecursionDefinitions.

Module PCUICSyntacticPositivitySemantics (Import Z : IZFU).
Include ModelRecursionDefinitions Z.
Include ModelLeastFixedPoint.ModelLeastFixedPoint Z.
Import L.

(** Restrict a family of values to its universe bound. *)
Section Positive.
Context (g0 : genv) (kn : kername) (bnd : nat -> ZFSet).
  Definition fib (R : fam) (j : nat) (args : list ZFSet) : ZFSet :=
    { x ϵ bnd j ∣ R j args x }.

  Definition gfam (R : fam) : genv :=
    mk_genv g0.(g_const)
      (fun ind u v args =>
         if ind.(inductive_mind) == kn
         then fib R ind.(inductive_ind) args
         else g0.(g_ind) ind u v args)
      g0.(g_ctor) g0.(g_branch).

End Positive.

Definition vfam : Type := valuation -> fam.

Definition vfam_le (R R' : vfam) : SProp := forall w, fam_le (R w) (R' w).

Definition vfam_inv (R : vfam) : SProp := forall w w', vagree w w' -> fam_le (R w) (R w').

(** The constructor operator and its least closed, universe-invariant family. *)
Section Block.
Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body).
  Definition bbnd (w : valuation) (j : nat) : ZFSet :=
    match nth_error mdecl.(ind_bodies) j with
    | Some idecl => if Sort.is_propositional idecl.(ind_sort) then oneS else 𝕍 (lvl w idecl.(ind_sort))
    | None => ∅
    end.

  Definition gV (R : vfam) : genv :=
    mk_genv g0.(g_const)
      (fun ind u v args =>
         if ind.(inductive_mind) == kn
         then fib (bbnd (subst_instance_valuation u v)) (R (subst_instance_valuation u v))
                ind.(inductive_ind) args
         else g0.(g_ind) ind u v args)
      g0.(g_ctor) g0.(g_branch).

  Definition blockΨ (R : vfam) : vfam :=
    fun w j args x =>
      match nth_error mdecl.(ind_bodies) j with
      | Some idecl =>
        (if mdecl.(ind_npars) <=? #|args| then TrueS else FalseS) ∧
        tsat (gV R) w (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ∧
        x ∈ ind_sem_v (gV R) mdecl idecl w args ∧ projs_ok idecl x
      | None => FalseS
      end.

  Definition block_lfp : vfam :=
    fun w j args x => forall R, vfam_inv R -> vfam_le (blockΨ R) R -> R w j args x.

End Block.

(** Assemble the carrier and recursive-field lifting used by the model. *)
Definition variant_ctor_b (kn : kername) (cdecl : constructor_body) : bool :=
  forallb (fun d => no_ind_occ kn d.(decl_type) && option_default (no_ind_occ kn) d.(decl_body) true)
    cdecl.(cstr_args) &&
  forallb (no_ind_occ kn) cdecl.(cstr_indices).

Definition block_noocc (kn : kername) (mdecl : mutual_inductive_body) : bool :=
  forallb (fun idecl => forallb (variant_ctor_b kn) idecl.(ind_ctors)) mdecl.(ind_bodies).

Definition block_base (g : genv) (kn : kername) (mdecl : mutual_inductive_body) : genv :=
  mk_genv g.(g_const) g.(g_ind) (ctor_of g kn mdecl) (branch_of g kn mdecl).

Definition current_inductive_carrier (g : genv) (kn : kername)
    (mdecl : mutual_inductive_body) (j : nat) (u : Instance.t)
    (v : valuation) (args : list ZFSet) : ZFSet :=
  if block_noocc kn mdecl then
    match nth_error mdecl.(ind_bodies) j with
    | Some idecl =>
      { x ϵ ind_sem g mdecl idecl u v args ∣
        pars_fit g mdecl (subst_instance_valuation u v) args ∧ projs_ok idecl x }
    | None => ∅
    end
  else fib (bbnd mdecl (subst_instance_valuation u v))
    (block_lfp (block_base g kn mdecl) kn mdecl (subst_instance_valuation u v)) j args.

Definition current_inductive_operations : InductiveModelOperations :=
  {| inductive_carrier := current_inductive_carrier;
     inductive_hypotheses := rec_ih_spine |}.

Definition ind_of (g : genv) (kn : kername) (mdecl : mutual_inductive_body) :=
  (extend_inductive_environment current_inductive_operations g kn mdecl).(g_ind).

End PCUICSyntacticPositivitySemantics.
