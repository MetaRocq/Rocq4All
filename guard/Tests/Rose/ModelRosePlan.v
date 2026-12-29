(* Distributed under the terms of the MIT license. *)
(** Relate the pre-closure reduction to the two projections used by
    the closed Rose/List proof. *)
From Stdlib Require Import ssreflect Bool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.Export Require LeanQuotient.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICReflect PCUICFixObligation PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard PCUICGuardCorrectProofs.
From MetaRocq.SetModel Require Import SetTheory RecursorFamily RecursorListPlan
  ModelRecursorFamily ModelRoseGuard NestedGenericHeadCapturesTests.
Import MetaRocq.SetModel.Legacy.NestedGenericHeadCapturesTests.NestedFiniteTargetTests MetaRocq.SetModel.Legacy.NestedGenericHeadCapturesTests.NestedPolynomialOpeningTests.

Module ModelRosePlan (Z : IZFU) (C : ChoiceOp Z).
Module W := ModelRoseGuard.ModelRoseGuard Z C.
Import W RecFamily BoundMinors.
Set Default Goal Selector "!".


(** These judgments apply to any successful generation, including
    signatures outside the singleton Rose fragment. Use the same
    structural checker as the ambient model for both judgments. *)
Section Obligations.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env) (φ : universes_decl)
  (modeled : Ls.env_model Σ) (wellformed : wf Σ).
Let Σe := (Σ,φ).
Let env := Ls.genv_of Σ.(declarations).
Let R := @typing cf structural_guard_checker Σe.
Let PX := Prop_local_conj R (Ls.PtyX Σe env).

Lemma obligationsX Γ obs :
  All (on_obligation R Γ) obs -> All (on_obligation PX Γ) obs.
Proof.
  intro typed. pose proof (Ls.sound_in_typingX Σ φ Σ modeled wellformed eq_refl Γ) as sound.
  eapply All_impl; [exact typed|]. intros ob [fn prod].
  split; [exact (fn, sound _ _ fn)|exact (prod, sound _ _ prod)].
Qed.

Theorem generated_obligationsX Γ rs tys ty obs T :
  R Γ ty T -> generate rs tys ty = Some obs ->
  All (on_obligation PX Γ) obs.
Proof.
  intros sorted generated. apply obligationsX.
  exact (from_signature Σe Γ wellformed rs tys ty obs T sorted generated).
Qed.

Theorem selected_obligationsX Γ rs tys ty mask self own ds res bs element lty actuals obs T :
  R Γ ty T -> for_plan rs tys ty mask self own ds res bs element lty actuals = Some obs ->
  All (on_obligation PX Γ) obs.
Proof.
  intros sorted generated. apply obligationsX.
  exact (plan_typed Σe Γ wellformed rs tys ty mask self own ds res bs element lty actuals
    obs T sorted generated).
Qed.
End Obligations.

Section Slots.
Context (s : signature) (es : list entry) (ty : term) (Δ : context)
  (mot : #|motives s| = 2) (count : #|minors s| = 4)
  (al : aligned s ty = Some Δ).

Lemma slot_shape j m T :
  ListPlan.slot s es j = Some m ->
  has_type_at Δ (4 - S j) T = true ->
  let '(ds,res) := LeanQuotient.products (PCUICToTemplate.trans T) in
  (exists args, target 2 (j + #|ds|) res = Some (owner m,args)) /\
  #|ds| = #|fields m| + #|hypotheses m| /\
  ihs 2 (j + #|fields m|) (skipn #|fields m| ds) = Some (hypotheses m).
Proof.
  unfold ListPlan.slot, has_type_at.
  destruct (nth_error (minors s) j) as [d|] eqn:idx; [|discriminate].
  destruct (nth_error Δ _) as [q|] eqn:atq; [|discriminate].
  intros read eq. apply eqb_eq in eq. subst T.
  have lt : j < #|minors s| by apply nth_error_Some; rw idx; discriminate.
  rw -count in atq. have er := minor_erased _ _ _ _ _ al lt atq.
  rw nth_error_map idx in er. injection er as er. rw -er.
  have h := minor_spec _ _ _ _ _ read. rw mot in h.
  destruct (LeanQuotient.products _) as [ds res].
  destruct h as (args & major & rest & i & u & xs & r & t & rule &
    _ & dest & _ & _ & _ & _ & _ & _ & len & hs).
  split; [now exists args|now split].
Qed.

Context (name ih : aname) (u : sort)
  (pref : rose_prefix rose_tree npo_ind [] [] name ih u Δ = true).

(** Derive all four indices. The arity of a minor is the sum of its
    fields and induction hypotheses, independently of the rule metadata. *)
Lemma unique_slots p :
  ListPlan.identify s es (ListPlan.nil_minor p) (ListPlan.cons_minor p) = Some p ->
  p = {| ListPlan.head_motive := 0; ListPlan.list_motive := 1;
         ListPlan.nil_minor := 2; ListPlan.cons_minor := 3 |}.
Proof.
  destruct p as [h l z c]. intro found.
  destruct (ListPlan.identify_spec _ _ _ _ _ found) as
    (_ & _ & a & b & x & y & zero & step & oa & ob & _ & _ & fa & fb & ha & hb & hx & _).
  cbn [ListPlan.head_motive ListPlan.list_motive] in oa,ob,hx.
  have shape := pref. unfold rose_prefix in shape.
  apply andb_true_iff in shape as [shape leaf].
  apply andb_true_iff in shape as [shape node].
  apply andb_true_iff in shape as [cons nil].
  assert (bound : forall j m, ListPlan.slot s es j = Some m -> j < 4).
  { intros j m. unfold ListPlan.slot. rw -count. destruct (nth_error (minors s) j)
      eqn:idx; [|discriminate]. intros _. apply nth_error_Some. now rw idx. }
  cbn [ListPlan.nil_minor ListPlan.cons_minor] in step,zero.
  have bc := bound _ _ step. have bz := bound _ _ zero.
  destruct c as [|[|[|[|c]]]]; [| | | |lia].
  - destruct (slot_shape _ _ _ step leaf) as [_ [len _]]. rw fb hb in len. discriminate.
  - destruct (slot_shape _ _ _ step node) as [_ [len _]]. rw fb hb in len. discriminate.
  - destruct (slot_shape _ _ _ step nil) as [_ [len _]]. rw fb hb in len. discriminate.
  - destruct (slot_shape _ _ _ step cons) as [[args dest] [_ hyps]].
    cbn in dest. injection dest as own _. rw -ob -own.
    rw fb hb in hyps. cbn in hyps. injection hyps as ex ey.
    rw -hx -ex. destruct z as [|[|[|[|z]]]]; [| |reflexivity| |lia].
    + destruct (slot_shape _ _ _ zero leaf) as [[xs tar] _].
      cbn in tar. injection tar as eq _. lia.
    + destruct (slot_shape _ _ _ zero node) as [_ [len _]]. rw fa ha in len. discriminate.
    + destruct (slot_shape _ _ _ zero cons) as [_ [len _]]. rw fa ha in len. discriminate.
Qed.
End Slots.

Section Plan.
Context (kn : kername) (d : def sort term) (name ih : aname) (u : sort)
  (s : signature) (es : list entry) (outer : def sort term)
  (mot : #|motives s| = 2) (count : #|minors s| = 4)
  (ok : accepts kn d name ih u s [outer] = true).

Lemma accepted_prefix Δ :
  aligned s outer.(dtype) = Some Δ ->
  rose_prefix rose_tree npo_ind [] [] name ih u Δ = true.
Proof.
  intro al. have check := ok. cbn [accepts] in check.
  apply andb_true_iff in check as [_ check]. unfold rose_check in check. rw al in check.
  do 6 (apply andb_true_iff in check as [check _]).
  now apply andb_true_iff in check as [_ check].
Qed.

Theorem plan_projects rs tys mask self own ds res bs element lty actuals p Δ z c :
  read rs tys = Some (s,es) ->
  ListPlan.certify s es mask self own ds res bs element lty actuals = Some p ->
  aligned s outer.(dtype) = Some Δ ->
  nth_error Δ 1 = Some z -> nth_error Δ 0 = Some c ->
  for_plan rs tys outer.(dtype) mask self own ds res bs element lty actuals =
    Some [project Δ 1 z;project Δ 0 c].
Proof.
  intros rd cert al atz atc.
  destruct (ListPlan.certify_spec _ _ _ _ _ _ _ _ _ _ _ _ cert)
    as (h & ht & l & lt & a & b & identified & _).
  have slots := unique_slots s es _ Δ mot count al name ih u (accepted_prefix Δ al) p identified.
  unfold for_plan, selected. rw rd al cert slots.
  assert (hz : minor_at s Δ 2 = Some z) by (unfold minor_at; now rw count).
  assert (hc : minor_at s Δ 3 = Some c) by (unfold minor_at; now rw count).
  have zero := minor_present s _ Δ 2 z al ltac:(lia) hz.
  have step := minor_present s _ Δ 3 c al ltac:(lia) hc.
  cbn [ListPlan.nil_minor ListPlan.cons_minor]. now rw zero step count.
Qed.

Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env) (modeled : Ls.env_model Σ)
  (wellformed : wf Σ).
Let env := Ls.genv_of Σ.(declarations).
Let Σe := (Σ,Monomorphic_ctx).

Theorem plan_obligations Γ T rs tys mask self own ds res bs element lty actuals p :
  @typing cf structural_guard_checker Σe Γ outer.(dtype) T ->
  read rs tys = Some (s,es) ->
  ListPlan.certify s es mask self own ds res bs element lty actuals = Some p ->
  ∑ Δ z c,
    (aligned s outer.(dtype) = Some Δ ×
     nth_error Δ 1 = Some z × nth_error Δ 0 = Some c ×
     for_plan rs tys outer.(dtype) mask self own ds res bs element lty actuals =
       Some [project Δ 1 z;project Δ 0 c] ×
     All (on_obligation
       (Prop_local_conj (@typing cf structural_guard_checker Σe) (Ls.PtyX Σe env)) Γ)
       [project Δ 1 z;project Δ 0 c])%type.
Proof.
  intros ty rd cert.
  destruct (bound_list_obligations kn d name ih u s Σe Γ outer T wellformed ty ok)
    as (Δ & z & c & al & atz & atc & obs).
  exists Δ,z,c. split; [exact al|]. split; [exact atz|]. split; [exact atc|].
  split; [exact (plan_projects _ _ _ _ _ _ _ _ _ _ _ _ Δ z c rd cert al atz atc)|].
  exact (obligationsX Σ Monomorphic_ctx modeled wellformed Γ _ obs).
Qed.
End Plan.

End ModelRosePlan.
