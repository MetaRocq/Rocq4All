(** * ILGlobals.v — the global slots: one thunk per δ-atom (DESIGN.md §0, §4)

    M1.  The linker's initial heap holds, for every atom index [g < ng],
    one object: an *unevaluated thunk* of [g]'s body (closed, empty
    environment) when [f_delta F g] — the first inspection forces it,
    [UPDATE] shares the weak value across all uses ([lazy]'s
    [Table.lookup] cache, the C VM's thunk in a global slot) — and an
    [Aid g] accumulator otherwise.  R4 (C30): the thunk is tagged with its
    slot [g] and decodes to [Iatom g] whatever its state; δ fires at its
    force.  The body's code [gcode g] may carry
    laziness markers; its [strip] is the calculus's [glob g]
    ([ILInv.globals_ok]).  Per flag set, its own table (§6: a [-[c]] run
    must not share [c]'s all-flags value). *)

From Stdlib Require Import List Arith PArith Lia.
From IL2 Require Import IL ILRed ILMachine ILDecode ILInv ILAcyc ILAcycBase.
Import ListNotations.

Set Default Goal Selector "!".

Definition link_obj (F : flags) (gcode : nat -> il) (g : nat) : ilobj :=
  if f_delta F g then Othunk (Some g) None (gcode g) [] else Oaccu (Aid g) [].

(** The configuration and the initial heap: global [g] at location [g+1]. *)
Definition link (F : flags) (mr : mreadings) (gcode : nat -> il) (ng : nat) : ilconfig * ilheap :=
  let (gs, h) := ih_allocs ih_empty (map (link_obj F gcode) (seq 0 ng)) in (mkilconfig mr gs, h).

(** The link reads [F] only through [f_delta] below [ng]. *)
Lemma link_ext : forall F F' mr gcode ng, (forall g, g < ng -> f_delta F g = f_delta F' g) ->
  link F mr gcode ng = link F' mr gcode ng.
Proof.
  intros F F' mr gcode ng H. unfold link. replace (map (link_obj F gcode) (seq 0 ng)) with (map (link_obj F' gcode) (seq 0 ng)); [reflexivity|].
  apply map_ext_in. intros g Hg. apply in_seq in Hg. unfold link_obj. rewrite (H g ltac:(lia)). reflexivity.
Qed.

(** **The linker's heap has the initial invariants**: given the δ bodies'
    code ([strip (gcode g) = glob g], scoped) and the dependency order
    ([glob_below], C24), the link heap is well formed, holds the globals,
    is scoped, and has the age ordering with the linker half
    ([glob_heap]). *)
Theorem link_ok : forall F mr gcode glob ng,
  (forall g, g < ng -> f_delta F g = true -> strip (gcode g) = glob g /\ iscoped ng 0 (gcode g) = true) ->
  glob_below F glob ->
  let (c, h) := link F mr gcode ng in
  wf_iheap F c glob h /\ globals_ok F c glob h /\ hwf c h /\ heap_ok c h [].
Proof.
  intros F mr gcode glob ng Hg Hb. unfold link.
  destruct (ih_allocs ih_empty (map (link_obj F gcode) (seq 0 ng))) as [gs h] eqn:E.
  assert (Hf0 : hfresh ih_empty) by (intros l _; apply ih_get_empty).
  destruct (ih_allocs_nth _ _ _ _ Hf0 E) as (L & N & B & R).
  pose proof (proj1 (ih_allocs_spec _ _ _ _ Hf0 E)) as Hf.
  rewrite length_map, length_seq in L.
  assert (Hobj : forall l o, ih_get h l = Some o ->
            exists g, g < ng /\ o = link_obj F gcode g /\ nth_error gs g = Some (Vblk l)).
  { intros l o G. destruct (R l o G) as [G0|(i & Ei & Evi)]; [rewrite ih_get_empty in G0; discriminate|].
    rewrite nth_error_map in Ei. destruct (nth_error (seq 0 ng) i) as [j|] eqn:Ej; [|discriminate].
    cbn in Ei. injection Ei as <-. assert (Hi : i < ng) by (rewrite <- L; apply (proj1 (nth_error_Some _ _)); congruence).
    rewrite nth_error_seq in Ej. destruct (Nat.ltb_spec i ng); [|lia]. injection Ej as <-.
    exists i. auto. }
  assert (Hslot : forall g l, nth_error gs g = Some (Vblk l) -> ih_get h l = Some (link_obj F gcode g) /\ g < ng).
  { intros g l Eg. assert (Hl : g < ng) by (rewrite <- L; apply (proj1 (nth_error_Some _ _)); congruence).
    rewrite (N g l Eg), nth_error_map, nth_error_seq. destruct (Nat.ltb_spec g ng); [|lia]. auto. }
  assert (Hl0 : forall I, lenv I [] = []) by (induction I as [|i I IH]; [reflexivity|]; destruct i; exact IH).
  assert (Hlv : forall g u, ~ In u (lvals (link_obj F gcode g))).
  { intros g u. unfold link_obj. destruct (f_delta F g); cbn [lvals latom atom_ovals]; rewrite ?Hl0; auto. }
  assert (Hov : forall g u, ~ In u (ovals (link_obj F gcode g))).
  { intros g u. unfold link_obj. destruct (f_delta F g); cbn; auto. }
  set (c := mkilconfig mr gs).
  split; [|split; [|split]].
  - constructor.
    + exact Hf.
    + intros l tg v p rho G. destruct (Hobj _ _ G) as (g & _ & Eo & _). unfold link_obj in Eo.
      destruct (f_delta F g); discriminate.
    + intros l f args G. destruct (Hobj _ _ G) as (g & _ & Eo & _). unfold link_obj in Eo.
      destruct (f_delta F g); discriminate.
  - constructor.
    + intros g Hg'. unfold ILInv.ng in Hg'. cbn in Hg'. rewrite L in Hg'.
      destruct (nth_error gs g) as [v|] eqn:Ev; [|apply nth_error_None in Ev; lia].
      destruct (B g v Ev) as (l & ->). exists l. exact Ev.
    + intros g l Es. destruct (Hslot g l Es) as (G & Hlt). unfold link_obj in G.
      destruct (f_delta F g) eqn:Ed.
      * left. split; [reflexivity|]. exists None, (gcode g). split; [exact G|]. exact (proj1 (Hg g Hlt Ed)).
      * right. split; [reflexivity|exact G].
    + intros g g' l E1 E2. destruct (Hslot g l E1) as (G1 & _). destruct (Hslot g' l E2) as (G2 & _).
      rewrite G1 in G2. injection G2 as G2. unfold link_obj in G2.
      destruct (f_delta F g), (f_delta F g'); congruence.
    + intros l g ov p rho G. destruct (Hobj _ _ G) as (g0 & _ & Eo & Es). unfold link_obj in Eo.
      destruct (f_delta F g0); [|discriminate]. injection Eo as -> _ _ _. exact Es.
  - intros l o G. destruct (Hobj _ _ G) as (g & Hlt & -> & _). unfold link_obj.
    destruct (f_delta F g) eqn:Ed; cbn; [|exact I].
    unfold cwf, ILInv.ng; cbn. rewrite L. exact (proj2 (Hg g Hlt Ed)).
  - split; [|split; [|split; [|split]]].
    + intros l o v G I. destruct (Hobj _ _ G) as (g & _ & -> & _). exfalso; exact (Hov g v I).
    + intros l tg ov p rho G u I. destruct (Hobj _ _ G) as (g & _ & Eo & _). rewrite Eo in I.
      exfalso; exact (Hlv g u I).
    + intros l o v l' G I. destruct (Hobj _ _ G) as (g & _ & -> & _). exfalso; exact (Hlv g v I).
    + intros g l Es. destruct (Hslot g l Es) as (G & Hlt). exists (link_obj F gcode g).
      split; [exact G|]. split.
      * unfold link_obj. destruct (f_delta F g) eqn:Ed; cbn; [|constructor].
        pose proof (Hb g Ed) as Hbg. rewrite <- (proj1 (Hg g Hlt Ed)), atoms_of_strip in Hbg. exact Hbg.
      * apply Forall_forall. intros u I. exfalso; exact (Hlv g u I).
    + constructor.
Qed.
