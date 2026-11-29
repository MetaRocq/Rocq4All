(* Distributed under the terms of the MIT license. *)
(** Local formation and joint induction measures for PElim typing and conversion. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PElim Require Import PElimTyping.

(** A typed natural literal refers to a block with a zero constructor. *)
Lemma literal_nat_has_constructor Σ key md
    (view : literal_nat_rule_view key md) :
  declared_minductive Σ key md ->
  declared_constructor Σ (mkInd key 0, 0) md
    (literal_rule_body _ _ view) (literal_rule_zero _ _ view).
Proof.
  intro declared. split.
  - split; [exact declared|exact (literal_rule_body_lookup _ _ view)].
  - cbn. now rewrite (literal_rule_constructors _ _ view).
Qed.

Section SourceTyping.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).

(** Every source typing derivation carries formation of its local context. *)
Lemma typing_wf_local Σ Γ t A :
  PElimTyping.typing scheme Σ Γ t A ->
  PElimEnvTyping.All_local_env
    (PElimEnvTyping.lift_typing1 (PElimTyping.typing scheme Σ)) Γ.
Proof.
  revert Σ Γ t A. fix IH 5. destruct 1; eauto.
  all: exact (IH _ _ _ _ l.2.π2.1).
Defined.

(** The annotation of a typed arity lift has a syntactic sort conclusion. *)
Lemma typing_upA_arity_concl Σ Γ T s f U :
  PElimTyping.typing scheme Σ Γ (tUpA T s f) U ->
  ∑ conclusion, arity_concl T = Some conclusion.
Proof.
  intro typed. remember (tUpA T s f) as subject eqn:shape.
  induction typed; inversion shape; subst; eauto.
Qed.

(** A comparison also carries enough typing to form its local context. *)
Local Abbreviation typing := (PElimTyping.typing scheme).
Local Abbreviation comparison := (PElimCumulativitySpec.convSpec0 scheme typing).

Lemma cumulSpec0_wf_local Σ Γ t u A :
  comparison Σ Γ t u A ->
  PElimEnvTyping.All_local_env (PElimEnvTyping.lift_typing1 (typing Σ)) Γ.
Proof.
  revert Γ t u A. fix ih 5. destruct 1.
  all: try solve [eassumption|eapply typing_wf_local; eassumption].
  all: try solve [eapply ih; eassumption].
  all: try match goal with
    | h : PElimEnvTyping.lift_typing _ _ _ _ |- _ =>
      exact (typing_wf_local _ _ _ _ h.2.π2.1)
    end.
  all: match goal with
  | h : typing _ _ _ _ |- _ =>
    pose proof (typing_wf_local _ _ _ _ h) as formed; now inversion formed
  end.
Qed.
End SourceTyping.

Section SourceDerivationSizes.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).

Section NestedSizes.
Context (derivation_size : forall Σ Γ t A,
  PElimTyping.typing scheme Σ Γ t A -> nat).

(** Count the derivations stored in a source telescope instantiation. *)
Fixpoint ctx_inst_size {Σ Γ args Δ}
    (proof : PElimEnvTyping.ctx_inst
      (PElimTyping.typing scheme Σ) Γ args Δ) : nat :=
  match proof with
  | PElimEnvTyping.ctx_inst_nil => 0
  | PElimEnvTyping.ctx_inst_ass na s ty arg inst Δ typed_arg rest =>
      derivation_size _ _ _ _ typed_arg + ctx_inst_size rest
  | PElimEnvTyping.ctx_inst_def na s value ty inst Δ rest => S (ctx_inst_size rest)
  end.

(** Array type, default and element judgments all contribute to the measure. *)
Definition primitive_typing_hyps_size Σ Γ primitive
    (proof : PElimCumulativitySpec.primitive_typing_hyps
      (PElimTyping.typing scheme) Σ Γ primitive) : nat.
Proof.
  destruct proof.
  - exact 0.
  - exact 0.
  - exact 0.
  - exact (Nat.max (derivation_size _ _ _ _ hty)
      (Nat.max (derivation_size _ _ _ _ hdef)
        (all_size _ (fun _ proof => derivation_size _ _ _ _ proof) hvalue))).
Defined.
End NestedSizes.

(** A dependent argument comparison counts each comparison in its telescope. *)
Fixpoint cumul_ctx_inst_size {cumul : PElimAst.PElimEnvironment.context ->
    PElimAst.term -> PElimAst.term -> PElimAst.term -> Type}
    (comparison_size : forall Γ t u A, cumul Γ t u A -> nat)
    {Γ args args' Δ} (proof : PElimCumulativitySpec.conv_ctx_inst cumul Γ args args' Δ) : nat :=
  match proof with
  | PElimCumulativitySpec.conv_ctx_inst_nil => 0
  | PElimCumulativitySpec.conv_ctx_inst_ass _ _ _ _ _ _ _ _ comparison tail =>
      comparison_size _ _ _ _ comparison + cumul_ctx_inst_size comparison_size tail
  | PElimCumulativitySpec.conv_ctx_inst_def _ _ _ _ _ _ _ tail =>
      cumul_ctx_inst_size comparison_size tail
  end.

(** Array comparisons count the element type, default and pairwise elements. *)
Definition cumul_prims_size {cumul : PElimAst.PElimEnvironment.context ->
    PElimAst.term -> PElimAst.term -> PElimAst.term -> Type}
    (comparison_size : forall Γ t u A, cumul Γ t u A -> nat)
    {Re Γ primitive primitive'}
    (proof : PElimCumulativitySpec.conv_prims cumul Re Γ primitive primitive') : nat :=
  match proof with
  | PElimCumulativitySpec.conv_prims_int _ => 0
  | PElimCumulativitySpec.conv_prims_float _ => 0
  | PElimCumulativitySpec.conv_prims_string _ => 0
  | PElimCumulativitySpec.conv_prims_array _ _ _ typed_type typed_default typed_values =>
      comparison_size _ _ _ _ typed_type + comparison_size _ _ _ _ typed_default +
      all2_size _ (fun _ _ proof => comparison_size _ _ _ _ proof) typed_values
  end.

(** Typed premises and recursive comparisons both contribute to conversion size.
    Passing the typing rank keeps the definition usable in the joint induction. *)
Definition cumulSpec0_size
    (derivation_size : forall Σ Γ t A,
      PElimTyping.typing scheme Σ Γ t A -> nat)
    {Σ Γ t u A}
    (proof : PElimCumulativitySpec.convSpec0 scheme
      (PElimTyping.typing scheme) Σ Γ t u A) : nat.
Proof.
  revert Γ t u A proof. fix comparison_size 5. destruct 1.
  all: let rec collect total :=
    lazymatch goal with
    | typed : PElimTyping.typing _ _ _ _ _ |- _ =>
        apply derivation_size in typed;
        collect constr:(Nat.max typed total)
    | comparison : PElimCumulativitySpec.convSpec0 _ _ _ _ _ _ _ |- _ =>
        apply comparison_size in comparison;
        collect constr:(Nat.max comparison total)
    | local_context : PElimEnvTyping.All_local_env _ _ |- _ =>
        let rank := fresh "context_size" in
        pose (rank := PElimEnvTyping.All_local_env_size (derivation_size Σ) _ local_context);
        clearbody rank; clear local_context;
        collect constr:(Nat.max rank total)
    | binder : PElimEnvTyping.lift_typing0
        (PElimTyping.typing _ ?environment ?local_context) _ |- _ =>
        let rank := fresh "binder_size" in
        pose (rank := PElimEnvTyping.lift_typing_size (derivation_size environment local_context) _ binder);
        clearbody rank; clear binder;
        collect constr:(Nat.max rank total)
    | arguments : PElimEnvTyping.ctx_inst _ _ _ _ |- _ =>
        let rank := fresh "arguments_size" in
        pose (rank := ctx_inst_size derivation_size arguments);
        clearbody rank; clear arguments;
        collect constr:(Nat.max rank total)
    | arguments : PElimCumulativitySpec.conv_ctx_inst _ _ _ _ _ |- _ =>
        let rank := fresh "arguments_size" in
        pose (rank := cumul_ctx_inst_size (fun _ _ _ _ comparison => comparison_size _ _ _ _ comparison) arguments);
        clearbody rank; clear arguments;
        collect constr:(Nat.max rank total)
    | primitive : PElimCumulativitySpec.primitive_typing_hyps _ _ _ _ |- _ =>
        let rank := fresh "primitive_size" in
        pose (rank := primitive_typing_hyps_size derivation_size _ _ _ primitive);
        clearbody rank; clear primitive;
        collect constr:(Nat.max rank total)
    | primitive : PElimCumulativitySpec.conv_prims _ _ _ _ _ |- _ =>
        let rank := fresh "primitive_size" in
        pose (rank := cumul_prims_size (fun _ _ _ _ comparison => comparison_size _ _ _ _ comparison) primitive);
        clearbody rank; clear primitive;
        collect constr:(Nat.max rank total)
    | relevance : PElimCumulativitySpec.is_relevant _ _ _ _ |- _ =>
        destruct relevance as [relevance_sort [typed_relevance relevance_condition]];
        collect total
    | relevance : PElimCumulativitySpec.is_irrelevant _ _ _ _ |- _ =>
        destruct relevance as [relevance_sort [typed_relevance relevance_condition]];
        collect total
    | _ => exact (S total)
    end in collect constr:(0).
Defined.

(** Count checking, sorting and conversion premises, including local let values. *)
Definition typing_size {Σ Γ t A}
    (proof : PElimTyping.typing scheme Σ Γ t A) : nat.
Proof.
  revert Σ Γ t A proof. fix derivation_size 5. destruct 1.
  all: repeat match goal with
    | proof : PElimTyping.typing _ _ _ _ _ |- _ => apply derivation_size in proof
    end.
  - exact (S (PElimEnvTyping.All_local_env_size (derivation_size _) _ a)).
  - exact (S (PElimEnvTyping.All_local_env_size (derivation_size _) _ a)).
  - exact (S (Nat.max proof (PElimEnvTyping.lift_typing_size (derivation_size _ _) _ l))).
  - exact (S (Nat.max (Nat.max proof1 proof2)
      (PElimEnvTyping.lift_typing_size (derivation_size _ _) _ l))).
  - exact (S (Nat.max (Nat.max proof1 proof2)
      (PElimEnvTyping.lift_typing_size (derivation_size _ _) _ l))).
  - exact (S (Nat.max (PElimEnvTyping.lift_typing_size (derivation_size _ _) _ l)
      (Nat.max proof1 (Nat.max proof2 proof3)))).
  - exact (S (S (PElimEnvTyping.All_local_env_size (derivation_size _) _ a))).
  - match goal with inst : PElimEnvTyping.ctx_inst _ _ _ _ |- _ =>
      exact (S (S (Nat.max (PElimEnvTyping.All_local_env_size (derivation_size _) _ a)
        (ctx_inst_size derivation_size inst)))) end.
  - match goal with inst : PElimEnvTyping.ctx_inst _ _ _ _ |- _ =>
      exact (S (S (Nat.max (PElimEnvTyping.All_local_env_size (derivation_size _) _ a)
        (ctx_inst_size derivation_size inst)))) end.
  - exact (S (Nat.max (PElimEnvTyping.All_local_env_size (derivation_size _) _ a) proof)).
  - match goal with inst : PElimEnvTyping.ctx_inst _ _ _ _ |- _ =>
      exact (S (Nat.max (ctx_inst_size derivation_size inst) (Nat.max proof1 proof2))) end.
  - match goal with hypotheses : PElimCumulativitySpec.primitive_typing_hyps _ _ _ _ |- _ =>
      exact (S (Nat.max (PElimEnvTyping.All_local_env_size (derivation_size _) _ a)
        (primitive_typing_hyps_size derivation_size _ _ _ hypotheses))) end.
  - match goal with comparison : PElimCumulativitySpec.convSpec0 _ _ _ _ _ _ _ |- _ =>
      exact (S (Nat.max proof1 (Nat.max proof2 (cumulSpec0_size derivation_size comparison)))) end.
  - exact (S proof).
  - exact (S (Nat.max proof1 proof2)).
  - exact (S (Nat.max proof1 proof2)).
  - exact (S (Nat.max proof1 (Nat.max proof2 proof3))).
  - exact (S (PElimEnvTyping.All_local_env_size (derivation_size _) _ a)).
Defined.
End SourceDerivationSizes.

Section BoundedSourcePremises.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (P : PElimAst.PElimEnvironment.global_env_ext ->
  PElimAst.PElimEnvironment.context -> PElimAst.term -> PElimAst.term -> Type).

(** Every checking and sorting judgment in a bounded source binder receives
    its induction hypothesis, including an optional let value. *)
Lemma lift_typing_conj_bounded Σ Γ j
    (proof : PElimEnvTyping.lift_typing
      (PElimTyping.typing scheme) Σ Γ j) bound :
  (forall t A (derivation : PElimTyping.typing scheme Σ Γ t A),
    typing_size _ derivation < bound -> P Σ Γ t A) ->
  PElimEnvTyping.lift_typing_size
    (fun t A derivation => @typing_size cf scheme Σ Γ t A derivation) _ proof < bound ->
  PElimEnvTyping.lift_typing0
    (fun t A => PElimTyping.typing scheme Σ Γ t A × P Σ Γ t A) j.
Proof.
  intros bounded_ih size_bound.
  eapply PElimEnvTyping.lift_typing_size_impl with
    (Psize := fun t A derivation => @typing_size cf scheme Σ Γ t A derivation) (tu := proof).
  intros t A derivation smaller. split; [exact derivation|].
  apply bounded_ih with (derivation := derivation). lia.
Qed.

(** The whole local context receives conjoined induction hypotheses when its
    accumulated judgment size is below the enclosing derivation's size. *)
Lemma wf_local_conj_bounded Σ Γ
    (proof : PElimEnvTyping.All_local_env
      (PElimEnvTyping.lift_typing1 (PElimTyping.typing scheme Σ)) Γ) bound :
  (forall Γ t A (derivation : PElimTyping.typing scheme Σ Γ t A),
    typing_size _ derivation < bound -> P Σ Γ t A) ->
  PElimEnvTyping.All_local_env_size
    (fun Γ t A derivation => @typing_size cf scheme Σ Γ t A derivation) _ proof < bound ->
  PElimEnvTyping.All_local_env
    (PElimEnvTyping.lift_typing1
      (fun Γ t A => PElimTyping.typing scheme Σ Γ t A × P Σ Γ t A)) Γ.
Proof.
  intros bounded_ih size_bound. induction proof; cbn in *; constructor.
  1,3: apply IHproof; lia.
  all: match goal with head : PElimEnvTyping.lift_typing0 _ _ |- _ =>
    eapply lift_typing_conj_bounded with (proof := head) end.
  all: try exact (bounded_ih _).
  all: cbn; lia.
Qed.

(** Each typed telescope argument receives its own bounded induction result;
    let declarations carry no extra typing premise in [ctx_inst]. *)
Lemma ctx_inst_conj_bounded Σ Γ args Δ
    (proof : PElimEnvTyping.ctx_inst
      (PElimTyping.typing scheme Σ) Γ args Δ) bound :
  (forall t A (derivation : PElimTyping.typing scheme Σ Γ t A),
    typing_size _ derivation < bound -> P Σ Γ t A) ->
  ctx_inst_size _ (fun Σ Γ t A derivation => @typing_size cf scheme Σ Γ t A derivation) proof < bound ->
  PElimEnvTyping.ctx_inst
    (fun Γ t A => PElimTyping.typing scheme Σ Γ t A × P Σ Γ t A)
    Γ args Δ.
Proof.
  intros bounded_ih size_bound. induction proof; cbn in *; constructor.
  - split; [exact t0|apply bounded_ih with (derivation := t0); lia].
  - apply IHproof. lia.
  - apply IHproof. lia.
Qed.

(** Array type, default and every element receive bounded induction results. *)
Lemma primitive_typing_hyps_conj_bounded Σ Γ primitive
    (proof : PElimCumulativitySpec.primitive_typing_hyps
      (PElimTyping.typing scheme) Σ Γ primitive) bound :
  (forall t A (derivation : PElimTyping.typing scheme Σ Γ t A),
    typing_size _ derivation < bound -> P Σ Γ t A) ->
  primitive_typing_hyps_size _ (fun Σ Γ t A derivation => @typing_size cf scheme Σ Γ t A derivation) _ _ _ proof < bound ->
  PElimCumulativitySpec.primitive_typing_hyps
    (fun Σ Γ t A => PElimTyping.typing scheme Σ Γ t A × P Σ Γ t A)
    Σ Γ primitive.
Proof.
  intros bounded_ih size_bound. destruct proof; cbn in size_bound; constructor; try assumption.
  - split; [exact hty|apply bounded_ih with (derivation := hty); lia].
  - split; [exact hdef|apply bounded_ih with (derivation := hdef); lia].
  - induction hvalue as [|value values typed_value rest IH]; cbn in *; constructor.
    + split; [exact typed_value|apply bounded_ih with (derivation := typed_value); lia].
    + apply IH. lia.
Qed.
End BoundedSourcePremises.

(** The local formation proof extracted from a typing derivation is strictly
    smaller, so the same well-founded induction can translate its declarations. *)
Lemma typing_wf_local_size {cf : checker_flags}
    scheme {Σ Γ t A}
    (derivation : PElimTyping.typing scheme Σ Γ t A) :
  PElimEnvTyping.All_local_env_size
    (fun Γ t A proof => @typing_size cf scheme Σ Γ t A proof) _
    (typing_wf_local _ _ _ _ _ derivation) < typing_size _ derivation.
Proof.
  revert Σ Γ t A derivation. fix recurse 5.
  induction derivation; simpl;
    change (fun Γ t A proof => @typing_size cf scheme Σ Γ t A proof)
      with (@typing_size cf scheme Σ) in *; try lia.
  all: try lazymatch goal with
    | binder : PElimEnvTyping.lift_typing0 _ _ |- _ =>
      destruct binder as [checking [recorded_sort [sorting conditions]]];
      pose proof (recurse _ _ _ _ sorting) as smaller;
      change (fun Γ t A proof => @typing_size cf scheme Σ Γ t A proof)
        with (@typing_size cf scheme Σ) in smaller;
      unfold PElimEnvTyping.lift_sorting_size_gen in *;
      cbn -[typing_size typing_wf_local PElimEnvTyping.All_local_env_size] in *; lia
    end.
  all: match goal with
    | proof : PElimTyping.typing _ _ _ _ _ |- _ =>
      pose proof (recurse _ _ _ _ proof);
      cbn -[typing_size typing_wf_local PElimEnvTyping.All_local_env_size] in *; lia
    end.
Qed.

(** Recover a bounded binder judgment from a typing derivation under that binder. *)
Lemma typing_binder_bounded {cf : checker_flags} scheme Σ Γ decl t T
    (typed : PElimTyping.typing scheme Σ (Γ ,, decl) t T)
    (P : context -> term -> term -> Type) bound :
  (forall Γ t T (d : PElimTyping.typing scheme Σ Γ t T),
      typing_size scheme d < bound -> P Γ t T) ->
  typing_size scheme typed < bound ->
  lift_typing0 (P Γ) (j_decl_s decl (Some decl.(decl_sort))).
Proof.
  intros induction_step smaller.
  pose (formed := typing_wf_local scheme _ _ _ _ typed).
  pose proof (wf_local_conj_bounded scheme (fun _ => P) Σ _ formed bound
    induction_step (Nat.lt_trans _ _ _ (typing_wf_local_size scheme typed) smaller))
    as checked.
  pose proof (All_local_env_tip checked).2 as binder.
  destruct decl as [na [body|] A s]; cbn in *.
  all:
    eapply lift_typing_impl; [exact binder|intros ? ? pair; exact pair.2].
Qed.

Section BoundedSourceComparisons.
Context {cf : checker_flags}.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (P : PElimAst.PElimEnvironment.context ->
  PElimAst.term -> PElimAst.term -> PElimAst.term -> Type).
Context (Σ : PElimAst.PElimEnvironment.global_env_ext).

(** Conjoin the bounded comparison result to every dependent argument pair. *)
Lemma cumul_ctx_inst_conj_bounded Γ args args' Δ
    (proof : PElimCumulativitySpec.conv_ctx_inst
      (fun Γ t u A => PElimCumulativitySpec.convSpec0 scheme
        (PElimTyping.typing scheme) Σ Γ t u A)
      Γ args args' Δ) bound :
  (forall Γ t u A (comparison : PElimCumulativitySpec.convSpec0
      scheme
      (PElimTyping.typing scheme) Σ Γ t u A),
    cumulSpec0_size _ (@typing_size cf scheme) comparison < bound ->
    P Γ t u A) ->
  cumul_ctx_inst_size
    (fun Γ t u A proof => cumulSpec0_size _
      (@typing_size cf scheme) proof) proof < bound ->
  PElimCumulativitySpec.conv_ctx_inst
    (fun Γ t u A => PElimCumulativitySpec.convSpec0 scheme
      (PElimTyping.typing scheme) Σ Γ t u A × P Γ t u A)
    Γ args args' Δ.
Proof.
  intros bounded_ih size_bound. induction proof; cbn in *; constructor.
  - split; [exact c|apply bounded_ih with (comparison := c); lia].
  - apply IHproof. lia.
  - apply IHproof. lia.
Qed.

(** Conjoin the bounded comparison result to an array's type, default and values. *)
Lemma cumul_prims_conj_bounded Γ primitive primitive'
    (proof : PElimCumulativitySpec.conv_prims
      (fun Γ t u A => PElimCumulativitySpec.convSpec0 scheme
        (PElimTyping.typing scheme) Σ Γ t u A)
      (compare_universe Σ Conv) Γ primitive primitive') bound :
  (forall Γ t u A (comparison : PElimCumulativitySpec.convSpec0
      scheme
      (PElimTyping.typing scheme) Σ Γ t u A),
    cumulSpec0_size _ (@typing_size cf scheme) comparison < bound ->
    P Γ t u A) ->
  cumul_prims_size
    (fun Γ t u A proof => cumulSpec0_size _
      (@typing_size cf scheme) proof) proof < bound ->
  PElimCumulativitySpec.conv_prims
    (fun Γ t u A => PElimCumulativitySpec.convSpec0 scheme
      (PElimTyping.typing scheme) Σ Γ t u A × P Γ t u A)
    (compare_universe Σ Conv) Γ primitive primitive'.
Proof.
  intros bounded_ih size_bound. destruct proof; cbn in size_bound; constructor; try assumption.
  - split; [exact c0|apply bounded_ih with (comparison := c0); lia].
  - split; [exact c1|apply bounded_ih with (comparison := c1); lia].
  - induction a0 as [|value value' values values' compared_value tail IH]; cbn in *; constructor.
    + split; [exact compared_value|apply bounded_ih with (comparison := compared_value); lia].
    + apply IH. lia.
Qed.
End BoundedSourceComparisons.

(** Simultaneous well-founded induction exposes smaller typing and comparison
    derivations without assuming either preservation theorem in advance. *)
Lemma typing_cumulSpec0_size_ind {cf : checker_flags}
  (scheme : PElimEliminators.induction_hypothesis_scheme)
  (Σ : PElimAst.PElimEnvironment.global_env_ext)
  (Ptyping : context -> term -> term -> Type)
  (Pcumul  : context -> term -> term -> term -> Type) :

  (forall Γ t T (d : PElimTyping.typing scheme Σ Γ t T),
      (forall Γ' t' T' (d' : PElimTyping.typing scheme Σ Γ' t' T'),
          typing_size scheme d' < typing_size scheme d -> Ptyping Γ' t' T') ->
      (forall Γ'' t' u' A' (c' : PElimCumulativitySpec.convSpec0 scheme
    (PElimTyping.typing scheme) Σ Γ'' t' u' A'),
          cumulSpec0_size scheme
        (fun Σ Γ t A proof => @typing_size cf scheme Σ Γ t A proof) c' < typing_size scheme d -> Pcumul Γ'' t' u' A') ->
      Ptyping Γ t T) ->

  (forall Γ t u A (c : PElimCumulativitySpec.convSpec0 scheme
    (PElimTyping.typing scheme) Σ Γ t u A),
      (forall Γ' t' T' (d' : PElimTyping.typing scheme Σ Γ' t' T'),
          typing_size scheme d' < cumulSpec0_size scheme
        (fun Σ Γ t A proof => @typing_size cf scheme Σ Γ t A proof) c -> Ptyping Γ' t' T') ->
      (forall Γ'' t' u' A' (c' : PElimCumulativitySpec.convSpec0 scheme
    (PElimTyping.typing scheme) Σ Γ'' t' u' A'),
          cumulSpec0_size scheme
        (fun Σ Γ t A proof => @typing_size cf scheme Σ Γ t A proof) c' < cumulSpec0_size scheme
        (fun Σ Γ t A proof => @typing_size cf scheme Σ Γ t A proof) c -> Pcumul Γ'' t' u' A') ->
      Pcumul Γ t u A) ->

  (forall Γ t T, PElimTyping.typing scheme Σ Γ t T -> Ptyping Γ t T)
  × (forall Γ t u A, PElimCumulativitySpec.convSpec0 scheme
    (PElimTyping.typing scheme) Σ Γ t u A -> Pcumul Γ t u A).
Proof.
  intros IHty IHcm.
  assert (main : forall n,
    (forall Γ t T (d : PElimTyping.typing scheme Σ Γ t T), typing_size scheme d <= n -> Ptyping Γ t T)
    × (forall Γ t u A (c : PElimCumulativitySpec.convSpec0 scheme
    (PElimTyping.typing scheme) Σ Γ t u A), cumulSpec0_size scheme
        (fun Σ Γ t A proof => @typing_size cf scheme Σ Γ t A proof) c <= n -> Pcumul Γ t u A)).
  { intro n. induction n using Wf_nat.lt_wf_rect. rename X into Hrec.
    split.
    - intros Γ t T d Hd. apply (IHty Γ t T d).
      + intros Γ' t' T' d' Hlt.
        unshelve eapply (fst (Hrec (typing_size scheme d') _) _ _ _ d'); [lia|reflexivity].
      + intros Γ'' t' u' A' c' Hlt.
        unshelve eapply (snd (Hrec (cumulSpec0_size scheme
        (fun Σ Γ t A proof => @typing_size cf scheme Σ Γ t A proof) c') _) _ _ _ _ c'); [lia|reflexivity].
    - intros Γ t u A c Hc. apply (IHcm Γ t u A c).
      + intros Γ' t' T' d' Hlt.
        unshelve eapply (fst (Hrec (typing_size scheme d') _) _ _ _ d'); [lia|reflexivity].
      + intros Γ'' t' u' A' c' Hlt.
        unshelve eapply (snd (Hrec (cumulSpec0_size scheme
        (fun Σ Γ t A proof => @typing_size cf scheme Σ Γ t A proof) c') _) _ _ _ _ c'); [lia|reflexivity]. }
  split.
  - intros Γ t T d. exact (fst (main (typing_size scheme d)) _ _ _ d (le_n _)).
  - intros Γ t u A c. exact (snd (main (cumulSpec0_size scheme
        (fun Σ Γ t A proof => @typing_size cf scheme Σ Γ t A proof) c)) _ _ _ _ c (le_n _)).
Qed.
