(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SafeChecker Require Import TemplateEnvCheck TemplateIndCheck TemplateQuoteCheck.
From MetaRocq.Template Require Import Loader.
From MetaRocq.Template Require Ast.
From MetaRocq.SetModel Require Import SetTheory.
From MetaRocq.SetModelChecker Require Import CheckerResources CheckedConsistency
  CheckedConsistencyTemplate.
From Stdlib Require ProofIrrelevance Classical_Prop.

(** * Quoted Rocq developments the consistency theorem applies to

    Each example quotes a Rocq definition recursively, adds the missing
    levels ([declare_levels]), runs the checker in [Prop] mode
    ([quoted_prop_resources]) and decides [only_supportedb] and
    [safe_axiomsb] of the environment it returns
    ([checked_consistentb]).  [checked_consistentb_sound] then gives,
    in every model of [IZFU], that no constant of that environment proves
    [forall P : Prop, P] or inhabits an empty inductive type.  With
    [classical_safe_axiomsb] instead ([checked_classical_consistentb]), the
    same holds in every model of [IZFU_EM]. *)

Definition check_prop (q : Ast.Env.global_env) : bool :=
  checked_consistentb quoted_prop_resources (declare_levels q).

Definition check_classical (q : Ast.Env.global_env) : bool :=
  checked_classical_consistentb quoted_prop_resources (declare_levels q).

(** ** Logic and arithmetic of the standard library *)

MetaRocq Quote Recursively Definition q_True := True.
MetaRocq Quote Recursively Definition q_False := False.
MetaRocq Quote Recursively Definition q_and := and.
MetaRocq Quote Recursively Definition q_or := or.
MetaRocq Quote Recursively Definition q_ex := ex.
MetaRocq Quote Recursively Definition q_eq := eq.
MetaRocq Quote Recursively Definition q_le := le.
MetaRocq Quote Recursively Definition q_nat_ind := nat_ind.
MetaRocq Quote Recursively Definition q_nat_rect := nat_rect.
MetaRocq Quote Recursively Definition q_list := list.

Example True_ok : check_prop q_True.1 = true. Proof. vm_compute. reflexivity. Qed.
Example False_ok : check_prop q_False.1 = true. Proof. vm_compute. reflexivity. Qed.
Example and_ok : check_prop q_and.1 = true. Proof. vm_compute. reflexivity. Qed.
Example or_ok : check_prop q_or.1 = true. Proof. vm_compute. reflexivity. Qed.
Example ex_ok : check_prop q_ex.1 = true. Proof. vm_compute. reflexivity. Qed.
Example eq_ok : check_prop q_eq.1 = true. Proof. vm_compute. reflexivity. Qed.
Example le_ok : check_prop q_le.1 = true. Proof. vm_compute. reflexivity. Qed.
Example nat_ind_ok : check_prop q_nat_ind.1 = true. Proof. vm_compute. reflexivity. Qed.
Example nat_rect_ok : check_prop q_nat_rect.1 = true. Proof. vm_compute. reflexivity. Qed.
Example list_ok : check_prop q_list.1 = true. Proof. vm_compute. reflexivity. Qed.

(** Without [declare_levels], the quoted [list] lacks the level of its
    parameter and sort, and the checker rejects it. *)
Example list_needs_levels :
  accepted (check_template_environment_bounded quoted_prop_resources q_list.1) = false.
Proof. vm_compute. reflexivity. Qed.

(** ** Accessibility and its recursor *)

MetaRocq Quote Recursively Definition q_Acc := Acc.
MetaRocq Quote Recursively Definition q_Acc_rect := Acc_rect.

Example Acc_ok : check_prop q_Acc.1 = true. Proof. vm_compute. reflexivity. Qed.
Example Acc_rect_ok : check_prop q_Acc_rect.1 = true. Proof. vm_compute. reflexivity. Qed.

(** An accessibility predicate with a non-uniform parameter, and recursion
    over it into [nat]. *)
Inductive AccN (n : nat) : Prop := AccN_in : (forall m, AccN m) -> AccN n.
Fixpoint AccN_f (n : nat) (a : AccN n) {struct a} : nat :=
  match a with AccN_in h => AccN_f 0 (h 0) end.

(** Recursion into [nat] over a recursive proposition. *)
Inductive T2 : bool -> Prop := c2 : (True -> T2 true) -> T2 false.
Fixpoint F2 (b : bool) (t : T2 b) {struct t} : nat :=
  match t with c2 h => S (F2 true (h I)) end.

Definition not_False : False -> False := fun x => x.

MetaRocq Quote Recursively Definition q_AccN_f := AccN_f.
MetaRocq Quote Recursively Definition q_F2 := F2.
MetaRocq Quote Recursively Definition q_not_False := not_False.

Example AccN_f_ok : check_prop q_AccN_f.1 = true. Proof. vm_compute. reflexivity. Qed.
Example F2_ok : check_prop q_F2.1 = true. Proof. vm_compute. reflexivity. Qed.
Example not_False_ok : check_prop q_not_False.1 = true. Proof. vm_compute. reflexivity. Qed.

(** ** Safe axioms

    The kernel has no cumulativity of [Prop] into [Type] ([leq_sort]), so
    the standard library's [ProofIrrelevance.proof_irrelevance], which
    applies [eq] (a parameter in [Type]) to a proposition, is rejected by
    the checker.  The whitelist recognises equality by its shape, at a
    parameter in any sort: [eqP] (a parameter in [Prop]) states proof
    irrelevance, [eqT] (a parameter in [Type@{Set+1}], where [Prop] lives)
    propositional extensionality, with the standard library's [iff]. *)

Inductive eqP (A : Prop) (x : A) : A -> Prop := eqP_refl : eqP A x x.
Inductive eqT (A : Type@{Set+1}) (x : A) : A -> Prop := eqT_refl : eqT A x x.

(** The axioms are declarations without a body, added by hand to the
    quoted environment of their types (no Rocq [Axiom] is declared). *)
Definition with_decl (q : Ast.Env.global_env) (name : ident) (cb : Ast.Env.constant_body) :
    Ast.Env.global_env :=
  {| Ast.Env.universes := q.(Ast.Env.universes);
     Ast.Env.declarations :=
       ((MPfile ["CheckerExamples"%bs], name), Ast.Env.ConstantDecl cb) :: q.(Ast.Env.declarations);
     Ast.Env.retroknowledge := q.(Ast.Env.retroknowledge) |}.

Definition axiom_body (T : Ast.term) : Ast.Env.constant_body :=
  {| Ast.Env.cst_type := T; Ast.Env.cst_body := None;
     Ast.Env.cst_universes := Monomorphic_ctx; Ast.Env.cst_relevance := Relevant |}.

(** [ax_proof_irrelevance : forall (P : Prop) (p q : P), eqP P p q], used
    by the definition [use_proof_irrelevance P p q : eqP P q p :=
    ax_proof_irrelevance P q p], whose body is quoted abstracted over the
    axiom and then instantiated with it. *)
MetaRocq Quote Recursively Definition q_pi_type := (forall (P : Prop) (p q : P), eqP P p q).
MetaRocq Quote Definition q_use_pi_type := (forall (P : Prop) (p q : P), eqP P q p).
MetaRocq Quote Definition q_use_pi_abs :=
  (fun (ax : forall (P : Prop) (p q : P), eqP P p q) (P : Prop) (p q : P) => ax P q p).

Definition use_pi_body : Ast.term :=
  match q_use_pi_abs with
  | Ast.tLambda _ _ b => Ast.subst1 (Ast.tConst (MPfile ["CheckerExamples"%bs], "ax_proof_irrelevance"%bs) []) 0 b
  | t => t
  end.

Definition use_pi_env : Ast.Env.global_env :=
  with_decl (with_decl q_pi_type.1 "ax_proof_irrelevance"%bs (axiom_body q_pi_type.2))
    "use_proof_irrelevance"%bs
    {| Ast.Env.cst_type := q_use_pi_type; Ast.Env.cst_body := Some use_pi_body;
       Ast.Env.cst_universes := Monomorphic_ctx; Ast.Env.cst_relevance := Relevant |}.

(** [ax_propext : forall P Q : Prop, (P <-> Q) -> eqT Prop P Q]. *)
MetaRocq Quote Recursively Definition q_propext_type := (forall P Q : Prop, (P <-> Q) -> eqT Prop P Q).

Definition propext_env : Ast.Env.global_env :=
  with_decl q_propext_type.1 "ax_propext"%bs (axiom_body q_propext_type.2).

MetaRocq Quote Recursively Definition q_stdlib_pi := ProofIrrelevance.proof_irrelevance.
MetaRocq Quote Recursively Definition q_classic := Classical_Prop.classic.

Example stdlib_pi_rejected :
  accepted (check_template_environment_bounded quoted_prop_resources (declare_levels q_stdlib_pi.1))
  = false.
Proof. vm_compute. reflexivity. Qed.

Example use_pi_ok : check_prop use_pi_env = true. Proof. vm_compute. reflexivity. Qed.
Example propext_ok : check_prop propext_env = true. Proof. vm_compute. reflexivity. Qed.

(** The standard library's excluded middle, [Classical_Prop.classic], is
    covered in models with excluded middle only. *)
Example classic_not_covered : check_prop q_classic.1 = false. Proof. vm_compute. reflexivity. Qed.
Example classic_ok : check_classical q_classic.1 = true. Proof. vm_compute. reflexivity. Qed.

(** ** An axiom is accepted by the checker but not covered *)

(** The environment of [False] with a declaration [ax_False : False]
    without a body, built by hand. *)
Definition ax_env : Ast.Env.global_env :=
  {| Ast.Env.universes := q_False.1.(Ast.Env.universes);
     Ast.Env.declarations :=
       ((MPfile ["CheckerExamples"%bs], "ax_False"%bs),
        Ast.Env.ConstantDecl {| Ast.Env.cst_type := q_False.2; Ast.Env.cst_body := None;
                                Ast.Env.cst_universes := Monomorphic_ctx;
                                Ast.Env.cst_relevance := Relevant |})
       :: q_False.1.(Ast.Env.declarations);
     Ast.Env.retroknowledge := q_False.1.(Ast.Env.retroknowledge) |}.

Example ax_accepted :
  accepted (check_template_environment_bounded quoted_prop_resources (declare_levels ax_env)) = true.
Proof. vm_compute. reflexivity. Qed.

Example ax_not_covered : check_prop ax_env = false.
Proof. vm_compute. reflexivity. Qed.

Example ax_not_covered_classical : check_classical ax_env = false.
Proof. vm_compute. reflexivity. Qed.

(** A declaration [ax_forall_P_P : forall P : Prop, P] without a body. *)
MetaRocq Quote Definition q_forall_P_P_type := (forall P : Prop, P).

Definition forall_P_P_env : Ast.Env.global_env :=
  {| Ast.Env.universes := q_False.1.(Ast.Env.universes);
     Ast.Env.declarations :=
       [((MPfile ["CheckerExamples"%bs], "ax_forall_P_P"%bs),
         Ast.Env.ConstantDecl {| Ast.Env.cst_type := q_forall_P_P_type; Ast.Env.cst_body := None;
                                 Ast.Env.cst_universes := Monomorphic_ctx;
                                 Ast.Env.cst_relevance := Relevant |})];
     Ast.Env.retroknowledge := q_False.1.(Ast.Env.retroknowledge) |}.

Example forall_P_P_accepted :
  accepted (check_template_environment_bounded quoted_prop_resources (declare_levels forall_P_P_env))
  = true.
Proof. vm_compute. reflexivity. Qed.

Example forall_P_P_not_covered :
  check_prop forall_P_P_env = false /\ check_classical forall_P_P_env = false.
Proof. vm_compute. split; reflexivity. Qed.

(** ** Without a guard, nothing is covered

    The theorem is about the recursor-shaped guard: at flags without a guard
    ([GuardNone]) the checker accepts non-terminating fixpoints, and
    [checked_consistentb] answers [false] whatever the resources and the
    environment. *)
Example unguarded_not_covered (res : elaboration_resources unguarded_prop_checker_flags) raw :
  checked_consistentb res raw = false /\ checked_classical_consistentb res raw = false.
Proof.
  unfold checked_consistentb, checked_classical_consistentb.
  split; destruct check_template_environment_bounded; reflexivity.
Qed.

(** [half], which the structural guard rejects, is accepted without a guard
    ([TemplateQuoteCheck]), and not covered. *)
Example half_not_covered inj norm comparison :
  accepted (check_template_environment_bounded (unguarded_resources inj norm comparison)
    quoted_half.1) = true /\
  checked_consistentb (unguarded_resources inj norm comparison) quoted_half.1 = false.
Proof.
  split; [exact (half_is_accepted_unguarded inj norm comparison)|].
  unfold checked_consistentb. destruct check_template_environment_bounded; reflexivity.
Qed.

(** ** SProp mode *)

Example nat_rect_sprop_ok : checked_consistentb quoted_resources (declare_levels q_nat_rect.1) = true.
Proof. vm_compute. reflexivity. Qed.

(** ** The shape the Template-level reading is about *)

MetaRocq Quote Definition q_forall_P_P := (forall P : Prop, P).

Example forall_P_P_shape :
  match q_forall_P_P with
  | Ast.tProd _ (Ast.tSort s) (Ast.tRel 0) => Sort.is_propositional s
  | _ => false
  end = true.
Proof. reflexivity. Qed.

(** ** The theorem at these environments, in every model of [IZFU] *)

Module CheckerExamples (Z : IZFU).
Module Import CC := CheckedConsistency.CheckedConsistency Z.
Module Import CT := CheckedConsistencyTemplate.CheckedConsistencyTemplate Z.

Definition Acc_rect_consistent := checked_consistentb_sound _ _ Acc_rect_ok.
Definition AccN_f_consistent := checked_consistentb_sound _ _ AccN_f_ok.
Definition F2_consistent := checked_consistentb_sound _ _ F2_ok.
Definition False_consistent := checked_consistentb_sound _ _ False_ok.
Definition eq_consistent := checked_consistentb_sound _ _ eq_ok.
Definition nat_rect_sprop_consistent := checked_consistentb_sound _ _ nat_rect_sprop_ok.
Definition use_pi_consistent := checked_consistentb_sound _ _ use_pi_ok.
Definition propext_consistent := checked_consistentb_sound _ _ propext_ok.


(** No input constant of the quoted [Acc_rect] development has type
    [forall P : Prop, P]. *)
Definition Acc_rect_raw_consistent := checked_consistentb_raw _ _ Acc_rect_ok.

End CheckerExamples.

(** In every model of [IZFU_EM]: the standard library's excluded middle. *)
Module CheckerExamplesEM (Z : IZFU_EM).
Module Import CC := CheckedConsistency.CheckedConsistencyEM Z.

Definition classic_consistent := checked_classical_consistentb_sound _ _ classic_ok.

End CheckerExamplesEM.
