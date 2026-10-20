(** * ILRunEnd.v — the end of a run (R5, C32: the first M2 commit)

    M2 re-runs the machine from the heap a previous run halted in (the
    readback's closures, stuck matches, fixpoints and forced thunks,
    DESIGN.md §5).  Each re-run needs [ILInv.init_ok] and [ILAcyc.heap_ok]
    of its start heap, and the readback needs the heap to grow
    ([heap_le], for [ILDecode.dval_mono]).  [il_run_end] packages what a
    halted run leaves behind: the heap grew, and it has the heap halves of
    [inv] and [ainv] (from [ILSim.sim_reaches]/[inv_step] and
    [ILAcyc.ainv_reachable]), with the result value allocated.

    [step_heap_le] (one step grows the heap: allocations, and [UPDATE]
    writing a thunk's value field) is proved here; M1 had it only inside
    the proofs of its invariants. *)

From Stdlib Require Import List Arith PArith Lia.
From IL2 Require Import IL ILRed ILMachine ILDecode ILInv ILSim ILAcyc ILStepHeap.
From IL2 Require ILSimRows.
Import ListNotations.

Set Default Goal Selector "!".

(** ** 1. One step grows the heap *)

Section Grow.

Local Definition hg (h h' : ilheap) : Prop := sh_fresh h' /\ heap_le h h'.

Local Lemma hg_refl : forall h, sh_fresh h -> hg h h.
Proof. intros h Hf. split; [exact Hf|apply sh_heap_le_refl]. Qed.

Local Lemma hg_trans : forall h1 h2 h3, hg h1 h2 -> hg h2 h3 -> hg h1 h3.
Proof. intros h1 h2 h3 [_ L1] [F3 L2]. split; [exact F3|eapply sh_heap_le_trans; eauto]. Qed.

Local Lemma hg_alloc : forall h o l h', sh_fresh h -> ih_alloc h o = (l, h') -> hg h h'.
Proof. intros h o l h' Hf E. split; [eapply sh_fresh_alloc; eauto|eapply sh_heap_le_alloc; eauto]. Qed.

Local Lemma hg_allocs : forall os h vs h', sh_fresh h -> ih_allocs h os = (vs, h') -> hg h h'.
Proof. intros os h vs h' Hf E. destruct (sh_allocs os h vs h' E Hf) as (F' & L & _). split; assumption. Qed.

Local Lemma hg_ctor_args_from : forall h n v fs h', sh_fresh h -> ctor_args_from h n v = Some (fs, h') -> hg h h'.
Proof.
  intros h n v fs h' Hf E. unfold ctor_args_from in E.
  destruct (deref h v) as [o|]; [|discriminate]. destruct o as [| | | |r pars prho fs0| |a args]; try discriminate.
  - destruct (ih_allocs _ _) as [ths h1] eqn:Ea. injection E as _ <-. eapply hg_allocs; eauto.
  - destruct a; try discriminate. injection E as _ <-. apply hg_refl; exact Hf.
Qed.

Local Lemma hg_ctor_arg : forall h i v w h', sh_fresh h -> ctor_arg h i v = Some (w, h') -> hg h h'.
Proof.
  intros h i v w h' Hf E. unfold ctor_arg in E.
  destruct (deref h v) as [o|]; [|discriminate]. destruct o as [| | | |r pars prho fs0| |a args]; try discriminate.
  - destruct (nth_error _ i).
    + destruct (ih_alloc _ _) as [l0 h1] eqn:Ea. injection E as _ <-. eapply hg_alloc; eauto.
    + destruct (nth_error _ _); [|discriminate]. injection E as _ <-. apply hg_refl; exact Hf.
  - destruct a; try discriminate. destruct (nth_error _ i); [|discriminate]. injection E as _ <-. apply hg_refl; exact Hf.
Qed.

Local Lemma hg_bind_ctx : forall parv ctx rf h sv h', sh_fresh h -> bind_ctx h parv ctx rf = (sv, h') -> hg h h'.
Proof.
  intros parv ctx; induction ctx as [|[b|] ctx IH]; intros rf h sv h' Hf E; cbn [bind_ctx] in E.
  - injection E as _ <-. apply hg_refl; exact Hf.
  - destruct (bind_ctx h parv ctx rf) as [s h1] eqn:E1. destruct (ih_alloc h1 _) as [l h2] eqn:E2.
    injection E as _ <-. pose proof (IH rf h s h1 Hf E1) as G1.
    eapply hg_trans; [exact G1|eapply hg_alloc; [exact (proj1 G1)|exact E2]].
  - destruct rf as [|a rf].
    + injection E as _ <-. apply hg_refl; exact Hf.
    + destruct (bind_ctx h parv ctx rf) as [s h1] eqn:E1. injection E as _ <-. eapply IH; eauto.
Qed.

Local Lemma force_heap : forall s v k s', il_force s v k = Some (IRunning s') -> is_heap s' = is_heap s.
Proof.
  intros s v k s' E. unfold il_force in E.
  destruct (il_read_through _ _ v) as [w|]; [|discriminate].
  destruct (deref _ w) as [[| | |tg [ov|] p rho| | | ]|]; try discriminate; injection E as <-; reflexivity.
Qed.

Local Lemma enter_heap : forall v stk ea h s', ienter v stk ea h = Some (IRunning s') -> is_heap s' = h.
Proof.
  intros v stk ea h s' E. unfold ienter in E. destruct (prologue h v) as [[code rho]|]; [|discriminate].
  injection E as <-. reflexivity.
Qed.

(** Consume the heap-producing equations in the context, recording [hg]. *)
Local Ltac grow :=
  repeat match goal with
  | E : ih_alloc ?h ?o = (?l, ?h') , Hf : sh_fresh ?h |- _ =>
      let G := fresh "G" in pose proof (hg_alloc _ _ _ _ Hf E) as G; clear E; pose proof (proj1 G)
  | E : ih_allocs ?h ?os = (?vs, ?h') , Hf : sh_fresh ?h |- _ =>
      let G := fresh "G" in pose proof (hg_allocs _ _ _ _ Hf E) as G; clear E; pose proof (proj1 G)
  | E : ctor_args_from ?h ?n ?v = Some (?fs, ?h') , Hf : sh_fresh ?h |- _ =>
      let G := fresh "G" in pose proof (hg_ctor_args_from _ _ _ _ _ Hf E) as G; clear E; pose proof (proj1 G)
  | E : ctor_arg ?h ?n ?v = Some (?fs, ?h') , Hf : sh_fresh ?h |- _ =>
      let G := fresh "G" in pose proof (hg_ctor_arg _ _ _ _ _ Hf E) as G; clear E; pose proof (proj1 G)
  | E : bind_ctx ?h ?p ?ctx ?rf = (?sv, ?h') , Hf : sh_fresh ?h |- _ =>
      let G := fresh "G" in pose proof (hg_bind_ctx _ _ _ _ _ _ Hf E) as G; clear E; pose proof (proj1 G)
  end.

Local Ltac close_hg :=
  repeat match goal with
         | G1 : hg ?a ?b, G2 : hg ?b ?c |- _ => pose proof (hg_trans _ _ _ G1 G2); clear G2
         end;
  first [ apply sh_heap_le_refl
        | match goal with G : hg ?a ?b |- heap_le ?a ?b => exact (proj2 G) end ].

Lemma step_heap_le : forall F c s s', sh_fresh (is_heap s) ->
  istep_opt F c s = Some (IRunning s') -> heap_le (is_heap s) (is_heap s').
Proof.
  intros F c [code a fn rho stk ea h] s' Hf E. cbn [is_heap] in *.
  destruct code as [|op k]; [discriminate|].
  destruct op; try (rewrite ILSimRows.istep_grabrec in E).
  all: unfold istep_opt, ILSimRows.grabrec_body in E;
       cbv beta zeta iota delta [is_stack is_ea is_heap is_accu is_env is_fn is_code] in E.
  all: repeat match goal with
         | H : il_force _ _ _ = Some (IRunning _) |- _ =>
             pose proof (force_heap _ _ _ _ H) as ?Eh; cbn [is_heap] in Eh; clear H
         | H : ienter _ _ _ _ = Some (IRunning _) |- _ =>
             pose proof (enter_heap _ _ _ _ _ H) as ?Eh; clear H
         | H : Some (IRunning _) = Some (IRunning _) |- _ => injection H as <-
         | H : None = Some _ |- _ => discriminate H
         | H : Some (IHalted _ _) = Some (IRunning _) |- _ => discriminate H
         | H : context [match ?x with _ => _ end] |- _ => let Ex := fresh "Ex" in destruct x eqn:Ex
         | H : context [if ?x then _ else _] |- _ => let Ex := fresh "Ex" in destruct x eqn:Ex
         end.
  all: cbn [is_heap] in *; subst;
       repeat match goal with H : (?x, ?y) = (?u, ?v) |- _ => injection H; intros; subst end; grow.
  all: try close_hg.
  all: try (match goal with
            | Ex : ih_get ?h ?l = Some (Othunk ?tg ?ov ?p ?e0) |- heap_le ?h (ih_set ?h ?l _) =>
                exact (sh_heap_le_set _ _ _ _ _ _ _ Ex)
            end).
Qed.

End Grow.

Lemma reaches_heap_le : forall F c glob s s', reaches F c s s' -> inv F c glob s ->
  heap_le (is_heap s) (is_heap s').
Proof.
  intros F c glob s s' R. induction R as [s|s s1 s2 Hs R IH]; intros I; [apply sh_heap_le_refl|].
  eapply sh_heap_le_trans.
  - eapply step_heap_le; [exact (wfh_fresh _ _ _ _ (inv_wfh _ _ _ _ I))|exact Hs].
  - apply IH. eapply inv_step; eauto.
Qed.

(** ** 2. The corollary (C32) *)

Lemma valloc_le : forall h h' v, heap_le h h' -> valloc h v -> valloc h' v.
Proof.
  intros h h' v L V l El G. destruct (ih_get h l) as [o|] eqn:Go; [|exact (V l El Go)].
  destruct (L l o Go) as (o' & G' & _). congruence.
Qed.

(** **The end of a run** (R5, C32): what every re-run of the readback
    starts from.  With [dvals] of the re-run's environment and [cwf] of
    its code, the conclusion is [init_ok]/[heap_ok] of the re-run. *)
Theorem il_run_end : forall F c glob t env h es fuel v h',
  init_ok F c glob t env h es -> heap_ok c h env ->
  il_run F c fuel (il_init t env h) = IStopped v h' ->
  heap_le h h' /\ wf_iheap F c glob h' /\ globals_ok F c glob h' /\ hwf c h' /\ heap_ok c h' (v :: env).
Proof.
  intros F c glob t env h es fuel v h' Hi Hok Hrun.
  destruct (sh_run_stopped _ _ _ _ _ _ Hrun) as (sf & R & Hf).
  destruct (sh_halted _ _ _ _ _ Hf) as (Eh & Ev & k & Ek). subst h' v.
  pose proof (inv_init F c glob t env h es Hi) as I0.
  destruct (sim_reaches F c glob _ _ R (dsubst es 0 t) I0) as (T' & _ & _ & If).
  { destruct Hi as (_ & _ & _ & Hes & Hc). eapply ds_eval; [exact Hes|apply (cwf_iclosed c); exact Hc|constructor]. }
  pose proof (ainv_reachable F c glob t env h es sf Hi Hok R) as A.
  pose proof (reaches_heap_le F c glob _ _ R I0) as L. cbn [is_heap il_init] in L.
  split; [exact L|].
  split; [exact (inv_wfh _ _ _ _ If)|].
  split; [exact (inv_glob _ _ _ _ If)|].
  split; [exact (inv_hwf _ _ _ _ If)|].
  destruct A as [Ah Av Aa Ao Ag _ _ _].
  split; [exact Ah|]. split; [exact Aa|]. split; [exact Ao|]. split; [exact Ag|].
  constructor.
  - unfold all_vals in Av. inversion Av; assumption.
  - destruct Hok as (_ & _ & _ & _ & Venv). eapply Forall_impl; [|exact Venv].
    intros w. apply valloc_le. exact L.
Qed.
