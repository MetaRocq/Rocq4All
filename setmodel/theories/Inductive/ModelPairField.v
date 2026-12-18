(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config UnivConstraintType Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICUnivSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelContAuto ModelConstSmall ModelPCUICLemmas ModelSatClos ModelNestedAuto ModelContKind ModelContRedex ModelSigView ZFLibrary ModelCaseAcc.


(** * Pair fields of a nested block (run 271, T1)

    A field of a nested block may be read through an earlier,
    non-recursive, one-constructor inductive with two parameters whose
    constructor stores one value of each parameter ([pair_view]: the shape
    of [prod]).  Such a type is the injective image of the product of its
    parameters ([pair_char], [pval]/[pdec]), so a field
    [prod[A, B]] has accessibility data assembled from the data of [A] and
    [B] ([acc_pairimg], from [AC.acc_prod] and [acc_img2]); [A] and [B] may
    be free, block fields (after at most one step), or pair fields again
    ([vb]).  A registered container whose family body is a pair field is
    accepted too ([vc_acc]).  [vblock_okb] is [block_okb] with this
    additional field class ([vfield_okb]); [vblock_ctor_mono] and
    [vblock_small] are its consequences.  The pair semantics of the earlier
    blocks is the hypothesis [hpair], given by [bf_of_pair] in the model of
    the declarations before the block. *)

Module ModelPairField (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelSigView.ModelSigView Z C.
Import L.
Module CaseA := ModelCaseAcc.ModelCaseAcc Z.
Set Default Goal Selector "!".

Definition pair_view (md : mutual_inductive_body) : option (sort * sort * one_inductive_body) :=
  match md.(ind_params), md.(ind_bodies) with
  | [pB; pA], [idecl] =>
    match pA.(decl_body), pB.(decl_body), pA.(decl_type), pB.(decl_type) with
    | None, None, tSort sA, tSort sB =>
      match idecl.(ind_indices), idecl.(ind_projs), idecl.(ind_ctors) with
      | [], [], [cdecl] =>
        match cdecl.(cstr_args), cdecl.(cstr_indices) with
        | [cb; ca], [] =>
          match ca.(decl_body), cb.(decl_body), ca.(decl_type), cb.(decl_type) with
          | None, None, tRel 1, tRel 1 =>
            if (md.(ind_npars) =? 2) && negb (Sort.is_propositional idecl.(ind_sort))
            then Some (sA, sB, idecl) else None
          | _, _, _, _ => None
          end
        | _, _ => None
        end
      | _, _, _ => None
      end
    | _, _, _, _ => None
    end
  | _, _ => None
  end.

Lemma pair_view_inv md sA sB idecl : pair_view md = Some (sA, sB, idecl) ->
  [/\ md.(ind_bodies) = [idecl], md.(ind_npars) = 2,
     exists dA dB, ptel md = [dA; dB] /\ dA.(decl_body) = None /\ dA.(decl_type) = tSort sA /\
       dB.(decl_body) = None /\ dB.(decl_type) = tSort sB,
     idecl.(ind_projs) = [] /\ Sort.is_propositional idecl.(ind_sort) = false &
     exists cdecl d1 d2, idecl.(ind_ctors) = [cdecl] /\ cdecl.(cstr_indices) = [] /\
       ctel cdecl = [d1; d2] /\ d1.(decl_body) = None /\ d1.(decl_type) = tRel 1 /\
       d2.(decl_body) = None /\ d2.(decl_type) = tRel 1].
Proof.
  unfold pair_view, ptel, ctel.
  destruct (ind_params md) as [|pB [|pA [|]]]; try discriminate.
  destruct (ind_bodies md) as [|idecl' [|]]; try discriminate.
  destruct (decl_body pA) eqn:hbA; try discriminate. destruct (decl_body pB) eqn:hbB; try discriminate.
  destruct (decl_type pA) eqn:htA; try discriminate. destruct (decl_type pB) eqn:htB; try discriminate.
  destruct (ind_indices idecl') as [|]; try discriminate.
  destruct (ind_projs idecl') as [|] eqn:hpj; try discriminate.
  destruct (ind_ctors idecl') as [|cdecl [|]] eqn:hct; try discriminate.
  destruct (cstr_args cdecl) as [|cb [|ca [|]]] eqn:hca; try discriminate.
  destruct (cstr_indices cdecl) as [|] eqn:hci; try discriminate.
  destruct (decl_body ca) eqn:hb1; try discriminate. destruct (decl_body cb) eqn:hb2; try discriminate.
  destruct (decl_type ca) eqn:ht1; try discriminate. destruct n as [|[|]]; try discriminate.
  destruct (decl_type cb) eqn:ht2; try discriminate. destruct n as [|[|]]; try discriminate.
  destruct (ind_npars md =? 2) eqn:hn; try discriminate.
  destruct (Sort.is_propositional (ind_sort idecl')) eqn:hp; cbn; try discriminate.
  intros e. injection e as <- <- <-. apply Nat.eqb_eq in hn.
  split; [reflexivity|exact hn| |split; [exact hpj|exact hp]|].
  - exists pA, pB. cbn. repeat split; assumption.
  - exists cdecl, ca, cb. cbn. rw hca. cbn. repeat split; assumption.
Qed.

Lemma pair_char g md sA sB idecl u w a b x : pair_view md = Some (sA, sB, idecl) ->
  x ∈ { x ϵ ind_sem g md idecl u w [a; b] ∣ pars_fit g md (subst_instance_valuation u w) [a; b] ∧ projs_ok idecl x } ↔
  ((a ∈ interp_sort (subst_instance_valuation u w) sA ∧ b ∈ interp_sort (subst_instance_valuation u w) sB) ∧
   exS ZFSet (fun y1 => exS ZFSet (fun y2 => y1 ∈ a ∧ y2 ∈ b ∧ x ≡ pval y1 y2))).
Proof.
  intros hv. destruct (pair_view_inv _ _ _ _ hv) as [hb hn [dA [dB [hpt [hbA [htA [hbB htB]]]]]] [hpj hp]
    [cdecl [d1 [d2 [hct [hci [hcl [hb1 [ht1 [hb2 ht2]]]]]]]]]].
  assert (hpf : pars_fit g md (subst_instance_valuation u w) [a; b] ↔
    (a ∈ interp_sort (subst_instance_valuation u w) sA ∧ b ∈ interp_sort (subst_instance_valuation u w) sB)).
  { unfold pars_fit. rw hn hpt. cbn. rw hbA hbB htA htB. cbn. split.
    - intros [_ [h1 [h2 _]]]. exact (mkAndS h1 h2).
    - intros [h1 h2]. exact (mkAndS ttS (mkAndS h1 (mkAndS h2 ttS))). }
  assert (hca : context_assumptions (cstr_args cdecl) = 2).
  { rw -(context_assumptions_rev (cstr_args cdecl)). change (context_assumptions (ctel cdecl) = 2).
    rw hcl. cbn. rw hb1 hb2. reflexivity. }
  have hsplit : [a; b] = [a; b] ++ [] by reflexivity.
  split.
  - intros hx. apply ZFincomp in hx. destruct hx as [hx [hf _]].
    split; [exact (fstS hpf hf)|].
    rw hsplit in hx. apply ind_sem_elim in hx; [|by rw hn].
    destruct hx as [k [bs [ex hfit]]]. unfold ctor_fits in hfit. rw hct in hfit.
    destruct k as [|k]; [|destruct k; destruct hfit].
    cbn in hfit. destruct hfit as [hl [hs _]].
    rw hca in hl. apply (eqS_nat_elim' _ _ _ hl). intros hl'.
    destruct bs as [|y1 [|y2 [|]]]; try discriminate.
    unfold penv in hs. rw hcl hpt in hs. cbn in hs. rw hbA hbB hb1 hb2 ht1 ht2 in hs. cbn in hs.
    destruct hs as [h1 [h2 _]].
    exists y1. exists y2. split; [exact h1|split; [exact h2|]].
    unfold ctor_val in ex. rw hp in ex. exact ex.
  - intros [hpa [y1 [y2 [h1 [h2 ex]]]]].
    apply ZFincomp. split; [|split; [exact (sndS hpf hpa)|]].
    + rw hsplit. refine (transpS (fun z => z ∈ _) (sym ex) _).
      have e := ind_sem_intro g md idecl 0 u w [a; b] [] [y1; y2] ltac:(by rw hn).
      unfold ctor_sem in e. rw hn in e. cbn in e. unfold ctor_val in e. rw hp in e. apply e.
      unfold ctor_fits. rw hct. cbn. split; [rw hca; reflexivity|split].
      * unfold penv. rw hcl hpt. cbn. rw hbA hbB hb1 hb2 ht1 ht2. cbn. exact (mkAndS h1 (mkAndS h2 ttS)).
      * unfold cindices. rw hci. reflexivity.
    + unfold projs_ok. rw hp hpj. intros [|i] pdecl hi; discriminate.
Qed.

Lemma acc_pairimg n (P : SProp) (F1 F2 F : (ZFSet -> ZFSet) -> ZFSet) A1 B1 g1 A2 B2 g2 :
  (forall X, AC.TSp n X -> forall y, y ∈ F X ↔
     (P ∧ exS ZFSet (fun y1 => exS ZFSet (fun y2 => y1 ∈ F1 X ∧ y2 ∈ F2 X ∧ y ≡ pval y1 y2)))) ->
  AC.AccR n F1 A1 B1 g1 -> AC.AccR n F2 A2 B2 g2 ->
  AC.AccR n F (AC.tsumS A1 A2) (fun y => AC.tinj (B1 (pfst (pdec y))) (B2 (psnd (pdec y))))
    (fun y p => AC.pick (pfst p) (g1 (pfst (pdec y)) (psnd p)) (g2 (psnd (pdec y)) (psnd p))).
Proof.
  intros hc h1 h2.
  refine (acc_img2 n P (fun X => F1 X ⨯ F2 X) F (fun x => pval (pfst x) (psnd x)) pdec _ _ _ _ _
    (AC.acc_prod n F1 A1 B1 g1 F2 A2 B2 g2 h1 h2)).
  - intros X hX y. split.
    + intros hy. destruct (fstS (hc X hX y) hy) as [hP [y1 [y2 [hy1 [hy2 ey]]]]].
      split; [exact hP|]. exists ⟨ y1 ; y2 ⟩. split.
      * apply (sndS (AC.in_prod _ _ _)). exists y1. split; [exact hy1|]. exists y2. split; [exact hy2|reflexivity].
      * refine (trans ey _). exact (sym (fequal2 pval (pfst_pair _ _) (psnd_pair _ _))).
    + intros [hP [x [hx ey]]]. destruct (fstS (AC.in_prod _ _ _) hx) as [a [ha [b [hb ex]]]].
      apply (sndS (hc X hX y)). split; [exact hP|]. exists a. exists b. split; [exact ha|split; [exact hb|]].
      refine (trans ey _). refine (fequal2 pval (trans (fequal pfst ex) (pfst_pair _ _)) (trans (fequal psnd ex) (psnd_pair _ _))).
  - intros X hX x hx. destruct (fstS (AC.in_prod _ _ _) hx) as [a [ha [b [hb ex]]]].
    refine (trans (pdec_pval _ _) _). refine (trans _ (sym ex)).
    exact (fequal2 (fun p q => ⟨ p ; q ⟩) (trans (fequal pfst ex) (pfst_pair _ _)) (trans (fequal psnd ex) (psnd_pair _ _))).
Qed.

Definition pairv (kn : kername) (md : mutual_inductive_body) : option (sort * sort * one_inductive_body) :=
  if block_noocc kn md then pair_view md else None.

(** The values of a pair type at [a], [b]: its parameters fit, and its
    elements are the tagged pairs of elements of [a] and [b]. *)
Definition pair_sem (Q : ZFSet) (u : Instance.t) (w : valuation) (sA sB : sort) (a b : ZFSet) : SProp :=
  forall x, x ∈ Q ↔
  ((a ∈ interp_sort (subst_instance_valuation u w) sA ∧ b ∈ interp_sort (subst_instance_valuation u w) sB) ∧
   exS ZFSet (fun y1 => exS ZFSet (fun y2 => y1 ∈ a ∧ y2 ∈ b ∧ x ≡ pval y1 y2))).

Lemma bf_of_pair decls kn md sA sB idecl u w a b : bf_of decls kn = Some md ->
  pairv kn md = Some (sA, sB, idecl) ->
  pair_sem ((genv_of decls).(g_ind) (mkInd kn 0) u w [a; b]) u w sA sB a b.
Proof.
  unfold bf_of. induction decls as [|[kn' [cb|md']] rest IH]; cbn; try discriminate.
  - destruct (kn == kn'); [discriminate|exact IH].
  - unfold ind_of. cbn. destruct (kn == kn') eqn:e; [|exact IH].
    apply eqb_eq in e. subst kn'. intros h hv. injection h as e'. subst md'.
    unfold pairv in hv. destruct (block_noocc kn md) eqn:hn; [|discriminate].
    destruct (pair_view_inv _ _ _ _ hv) as [hb _ _ _ _]. rw hb. cbn.
    intros x. exact (pair_char _ _ _ _ _ _ _ _ _ x hv).
Qed.

(** ** Levels above a universe

    The dual of [downset] ([ModelSatClos]): [upset φ u0] collects levels [l]
    with [val v u0 <= val v l] for every [v] satisfying [φ].  It starts from
    [u0] when [u0] is a single level, and a constraint [u1 <= l] ([Eq] both
    ways) with a level of [u1] already collected adds the single level [l].
    Each constraint is used once (well founded on the unused ones, no fuel).
    Used for the sorts of the parameters of a pair field, which lie above
    the block sort through a chain of constraints. *)
Definition uhit (D : LevelSet.t) (u : Universe.t) : bool :=
  existsb (fun e : LevelExpr.t => lv_in D e.1) (LevelExprSet.elements u).

Definition usingle (u : Universe.t) : list Level.t :=
  match LevelExprSet.elements u with [(l, 0)] => [l] | _ => [] end.

Definition unews (D : LevelSet.t) (c : UnivConstraint.t) : list Level.t :=
  let '(u1, ct, u2) := c in
  (if uhit D u1 then usingle u2 else []) ++
  (match ct with ConstraintType.Eq => if uhit D u2 then usingle u1 else [] | _ => [] end).

Definition ufires (D : LevelSet.t) (c : UnivConstraint.t) : bool :=
  match unews D c with [] => false | _ => true end.

Fixpoint ugo (rem : list UnivConstraint.t) (D : LevelSet.t) (acc : Acc lt #|rem|) {struct acc} : LevelSet.t :=
  let rem' := filter (fun c => negb (ufires D c)) rem in
  match lt_dec #|rem'| #|rem| with
  | left h => ugo rem' (addl D (concat (map (unews D) (filter (ufires D) rem)))) (Acc_inv acc h)
  | right _ => D
  end.

Definition upset (φ : UnivConstraintSet.t) (u0 : Universe.t) : LevelSet.t :=
  ugo (UnivConstraintSet.elements φ) (addl LevelSet.empty (usingle u0)) (lt_wf _).

(** [lvl v s0 <= lvl v s], decided by [lvl_leqcb] or through [upset]. *)
Definition upleb (φ : UnivConstraintSet.t) (s0 s : sort) : bool :=
  if lvl_leqcb φ s0 s then true else
  match s0, s with sType u0, sType u => uhit (upset φ u0) u | _, _ => false end.

Section USound.
Context (v : valuation) (u0 : Universe.t).
Let Pu (D : LevelSet.t) := forall l, LevelSet.In l D -> val v u0 <= val v l.

Lemma usingle_val u l : In l (usingle u) -> val v u <= val v l /\ val v l <= val v u.
Proof.
  unfold usingle. destruct (LevelExprSet.elements u) as [|[l' [|n]] [|]] eqn:he; cbn; try tauto.
  intros [<-|[]].
  have hin : forall e, LevelExprSet.In e u -> e = (l', 0).
  { intros e he'. have := proj1 (InA_In_eq _ _) (proj2 (LevelExprSet.elements_spec1 _ _) he').
    rw he. cbn. intuition. }
  have hl : LevelExprSet.In (l', 0) u.
  { have hA : SetoidList.InA eq (l', 0) (LevelExprSet.elements u) by (rewrite he; now constructor).
    exact (proj1 (LevelExprSet.elements_spec1 _ _) hA). }
  split.
  - apply val_ge_caract. intros e he'. rw (hin e he'). cbn. lia.
  - have := val_In_le u v _ hl. cbn. lia.
Qed.

Lemma uhit_val D u : Pu D -> uhit D u -> val v u0 <= val v u.
Proof.
  intros hD h. move/existsb_exists: h => [[l n] [hin hl]]. cbn in hl.
  apply LevelSet.mem_spec in hl.
  have hin' : LevelExprSet.In (l, n) u
    by (apply LevelExprSet.elements_spec1; apply InA_In_eq; exact hin).
  have hx : val v (l, n) = n + val v l by reflexivity.
  have h1 : val v (l, n) <= val v u := val_In_le u v (l, n) hin'.
  have h2 : val v u0 <= val v l := hD l hl.
  rewrite hx in h1. lia.
Qed.

Lemma addl_uval D ls : Pu D -> (forall l, In l ls -> val v u0 <= val v l) -> Pu (addl D ls).
Proof.
  induction ls as [|l ls IH] in D |- *; intros hD hl; [exact hD|]. cbn. apply IH.
  - intros x hx. apply LevelSet.add_spec in hx as [->|hx]; [exact (hl _ (or_introl eq_refl))|exact (hD x hx)].
  - intros x hx. exact (hl x (or_intror hx)).
Qed.

Lemma unews_val D c : Pu D -> satisfies0 v c -> forall l, In l (unews D c) -> val v u0 <= val v l.
Proof.
  intros hD hs. destruct c as [[u1 ct] u2]. cbn. intros l hl.
  apply in_app_or in hl as [hl|hl].
  - destruct (uhit D u1) eqn:h1; [|destruct hl].
    have := uhit_val D u1 hD h1. have := usingle_val u2 l hl. inversion hs; lia.
  - destruct ct; [destruct hl|]. destruct (uhit D u2) eqn:h2; [|destruct hl].
    have := uhit_val D u2 hD h2. have := usingle_val u1 l hl. inversion hs; lia.
Qed.

Lemma ugo_sound : forall rem D acc, (forall c, In c rem -> satisfies0 v c) -> Pu D -> Pu (ugo rem D acc).
Proof.
  fix IH 3. intros rem D [f] hrem hD. cbn.
  destruct (lt_dec #|filter (fun c => negb (ufires D c)) rem| #|rem|) as [h|h]; [|exact hD].
  apply IH.
  - intros c hc. apply filter_In in hc. exact (hrem c (proj1 hc)).
  - apply addl_uval; [exact hD|]. intros l hl.
    move/in_concat: hl => [ls [/in_map_iff [c [<- hc]] hl]].
    move/filter_In: hc => [hc _]. exact (unews_val D c hD (hrem c hc) l hl).
Qed.

Lemma upset_sound φ : satisfies v φ -> Pu (upset φ u0).
Proof.
  intros hs. unfold upset. apply ugo_sound.
  - intros c hc. apply hs. apply UnivConstraintSet.elements_spec1. apply InA_In_eq. exact hc.
  - apply addl_uval; [intros x hx; apply LevelSet.empty_spec in hx; destruct hx|].
    intros l hl. exact (proj1 (usingle_val u0 l hl)).
Qed.
End USound.

Lemma upleb_spec φ s0 s : upleb φ s0 s -> forall v, satisfies v φ -> lvl v s0 <= lvl v s.
Proof.
  unfold upleb. destruct (lvl_leqcb φ s0 s) eqn:h.
  - intros _. exact (lvl_leqcb_spec φ s0 s h).
  - destruct s0 as [| |u0], s as [| |u]; try discriminate. intros hu v hs.
    unfold lvl. cbn. exact (uhit_val v u0 _ u (upset_sound v u0 φ hs) hu).
Qed.

(** Run 290: [φ] with the constraints [u0 ≤ l] for the levels [l] of
    [upset φ u0] made explicit, so that [upleb] (and the level checks
    reading [φ] directly) succeed in one step instead of recomputing
    [upset] at every call ([clos_up_sat]). *)
Definition clos_up (φ : UnivConstraintSet.t) (s0 : sort) : UnivConstraintSet.t :=
  match s0 with
  | sType u0 => fold_left (fun acc l => UnivConstraintSet.add (u0, ConstraintType.Le, Universe.of_level l) acc)
      (LevelSet.elements (upset φ u0)) φ
  | _ => φ
  end.

Lemma fold_addu_sat v u0 L : forall acc, satisfies v acc -> (forall l, In l L -> val v u0 <= val v l) ->
  satisfies v (fold_left (fun acc l => UnivConstraintSet.add (u0, ConstraintType.Le, Universe.of_level l) acc) L acc).
Proof.
  induction L as [|l L IH]; intros acc ha hL; [exact ha|]. cbn.
  apply IH; [|intros x hx; exact (hL x (or_intror hx))].
  intros c hc. apply UnivConstraintSet.add_spec in hc as [->|hc]; [|exact (ha c hc)].
  constructor. rw Universe.val_make'. exact (hL l (or_introl eq_refl)).
Qed.

Lemma clos_up_sat v φ s0 : satisfies v φ -> satisfies v (clos_up φ s0).
Proof.
  intros hs. destruct s0 as [| |u0]; try exact hs. unfold clos_up.
  apply fold_addu_sat; [exact hs|]. intros l hl.
  have hl' : LevelSet.In l _ := proj1 (LevelSet.elements_spec1 _ _) (proj2 (InA_In_eq _ _) hl).
  exact (upset_sound v u0 φ hs l hl').
Qed.

(** Run 290: only the constraints derived for the block's sort [s0]:
    [l ≤ u0] for [l] in [downset φ u0] and [u0 ≤ l] for [l] in
    [upset φ u0].  Sound in every model of [φ] ([clos_der_sat]); the
    field checks scan this small set instead of the environment's. *)
Definition clos_der (φ : UnivConstraintSet.t) (s0 : sort) : UnivConstraintSet.t :=
  match s0 with
  | sType u0 =>
    fold_left (fun acc l => UnivConstraintSet.add (u0, ConstraintType.Le, Universe.of_level l) acc)
      (LevelSet.elements (upset φ u0))
      (fold_left (fun acc l => UnivConstraintSet.add (Universe.of_level l, ConstraintType.Le, u0) acc)
        (downset φ u0) UnivConstraintSet.empty)
  | _ => UnivConstraintSet.empty
  end.

Lemma clos_der_sat v φ s0 : satisfies v φ -> satisfies v (clos_der φ s0).
Proof.
  intros hs. have he : satisfies v UnivConstraintSet.empty.
  { intros c hc. apply UnivConstraintSet.empty_spec in hc. destruct hc. }
  destruct s0 as [| |u0]; try exact he. unfold clos_der.
  apply fold_addu_sat.
  - apply fold_add_sat; [exact he|]. unfold downset. intros l hl.
    have hl' : LevelSet.In l _ := proj1 (LevelSet.elements_spec1 _ _) (proj2 (InA_In_eq _ _) hl).
    refine (dgo_sound v u0 _ _ _ _ _ l hl').
    + intros c hc. apply hs. apply UnivConstraintSet.elements_spec1. apply InA_In_eq. exact hc.
    + apply addl_val; [intros x hx; apply LevelSet.empty_spec in hx; destruct hx|]. intros x hx. exact (elems_val v x u0 hx).
  - intros l hl.
    have hl' : LevelSet.In l _ := proj1 (LevelSet.elements_spec1 _ _) (proj2 (InA_In_eq _ _) hl).
    exact (upset_sound v u0 φ hs l hl').
Qed.

(** Run 280: a finite union, the shared domain of the branches of a match. *)
Fixpoint bigU (l : list ZFSet) : ZFSet := match l with [] => ∅ | x :: l => x ∪ bigU l end.

Lemma bigU_sub x l : In x l -> x ⊂ bigU l.
Proof.
  induction l as [|y l IH]; [intros []|]. cbn [In bigU]. intros [<-|h] z hz.
  - apply (sndS (inSetUnion _ _ z)). left. exact hz.
  - apply (sndS (inSetUnion _ _ z)). right. exact (IH h z hz).
Qed.

Lemma bigU_small n l : (forall x, In x l -> x ∈ 𝕍 n) -> bigU l ∈ 𝕍 n.
Proof.
  induction l as [|y l IH]; intros h; [apply empty_in_univ|]. cbn [bigU].
  apply setUnion_typing; [exact (h y (or_introl eq_refl))|]. apply IH. intros x hx. exact (h x (or_intror hx)).
Qed.

Lemma In_mapi_rec {T U} (f : nat -> T -> U) l j y : In y (mapi_rec f l j) -> exists k b, In b l /\ y = f k b.
Proof.
  revert j. induction l as [|b l IH]; intros j; [intros []|]. cbn [mapi_rec In]. intros [<-|h].
  - exists j, b. split; [left; reflexivity|reflexivity].
  - destruct (IH (S j) h) as [k [b' [h1 h2]]]. exists k, b'. split; [right; exact h1|exact h2].
Qed.

(** ** Variant fields of a block *)
Section VBlock.
Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body) (cs : list centry)
  (G : valuation -> Prop) (hGc : gclosed G) (hcs : cont_env G g0 cs) (s0 : sort)
  (φ : UnivConstraintSet.t) (bf : kername -> option mutual_inductive_body)
  (cdf : kername -> option constant_body) (cwalk : global_declarations)
  (tyf : term -> bool).

Let blk := blkb kn mdecl cs s0 φ bf cdf.
Let stp := stepP kn mdecl cs s0 φ bf cdf cwalk tyf.
Let fz := field0b kn mdecl cs s0 φ bf cdf.

Let dfb := dfreeb kn cs s0 φ bf cdf.

Definition cblkb (a : term) : bool :=
  if blk a then true else match stp fz a with Some a' => blk a' | None => false end.

(** A component of a pair field: free of the block, a block field (after at
    most one step), or a pair field again ([r], forced only when needed). *)
(** A container argument may carry an arity lift [tUpA] around the family;
    it is interpreted as the family itself ([interp_unupa]). *)
Definition upaarg (t : term) : term :=
  match strip_up t with tInd ic uc args => tInd ic uc (map unupa args) | _ => t end.

(** Run 271: an application whose head is wrapped in [tUpA] (a family
    argument substituted into a body, e.g. [conv_term] in [conv_branch]). *)
Fixpoint unhd (t : term) : term :=
  match t with
  | tApp na sA sB A B f a => tApp na sA sB A B (unhd f) a
  | tUpA _ _ f => unupa f
  | tUp s s' A => tUp s s' (unhd A)
  | _ => t
  end.

Definition cblkb' (a : term) : bool :=
  if cblkb a then true else if cblkb (upaarg a) then true else cblkb (unhd a).
Definition cpick (a : term) : term :=
  if cblkb a then a else if cblkb (upaarg a) then upaarg a else unhd a.

(** Run 275: a component whose walk reaches a block-free term. *)
Definition stfree (a : term) : bool :=
  match stp (no_ind_occ kn) a with Some _ => true | None => false end.

(** Run 277: a component whose walk reaches a block field under [tUp]
    (a parameter family applied inside a container body). *)
Definition cwk (a : term) : bool :=
  match stp (fun t => blk (strip_up t)) a with Some _ => true | None => false end.
Definition cwd (a : term) : term :=
  match stp (fun t => blk (strip_up t)) a with Some a' => strip_up a' | None => a end.

(** Run 280: a branch of a match component: a block field (after at most
    one step, or a walk reaching one under [tUp]), or a small closed type. *)
Definition brokb (b : term) : bool :=
  if no_ind_occ kn b then dfb b else if cblkb' b then true else if stfree b then false else cwk b.

(** Run 280: the match class: a match (under [tUp]) on a free scrutinee
    with free parameters and a relevant motive, whose branches are
    [brokb]. *)
Definition caseb (t : term) : bool :=
  match strip_up t with
  | tCase ci p c brs =>
    if no_ind_occ kn c then if forallb (no_ind_occ kn) p.(pparams) then
    if forallb (no_ind_occ kn) p.(pindices) then
    if negb (Sort.is_propositional p.(psort)) then forallb (fun br => brokb br.(bbody)) brs
    else false else false else false else false
  | _ => false
  end.

(** Run 280 (δ at inner positions): a component whose walk ([ModelWalk]:
    δ, β, ζ, ι) reaches the match class, e.g. [lift_typing0 P j] unfolding
    to a match on [j_term j]. *)
Definition stcase (a : term) : bool :=
  match stp caseb a with Some _ => true | None => false end.
Definition stcd (a : term) : term :=
  match stp caseb a with Some a' => a' | None => a end.

(** Run 283: an extension class of components, supplied by the stratum
    below ([ex1]: a walk reaching a registered container whose family
    body is a pair field of stratum 0). *)
Context (hg0 : genv_ok g0) (hGφ : forall w, G w -> satisfies w φ)
  (hbf : forall kn' md j idecl u w args, bf kn' = Some md ->
     nth_error md.(ind_bodies) j = Some idecl ->
     block_noocc kn' md = false \/ Sort.is_propositional idecl.(ind_sort) = true ->
     g0.(g_ind) (mkInd kn' j) u w args ⊂ bbnd md (subst_instance_valuation u w) j)
  (hbsm : forall kn' md j idecl u w args, bf kn' = Some md ->
     nth_error md.(ind_bodies) j = Some idecl -> bsmallb md idecl -> G w ->
     g0.(g_ind) (mkInd kn' j) u w args ∈ 𝕍 (lvl (subst_instance_valuation u w) idecl.(ind_sort)))
  (hcf : forall c cb u w γ, cdf c = Some cb -> cokb cb u -> no_ind_occ kn (subst_instance u cb.(cst_type)) ->
     G w -> g0.(g_const) c u w ∈ interp g0 w γ (subst_instance u cb.(cst_type)))
  (hcb : forall c cb b u w γ, cdf c = Some cb -> cokb cb u -> cb.(cst_body) = Some b ->
     no_ind_occ kn (subst_instance u b) -> g0.(g_const) c u w ≡ interp g0 w γ (subst_instance u b))
  (* run 271: the pair types of earlier blocks *)
  (hpair : forall kn' md sA sB idecl u w a b, bf kn' = Some md -> pairv kn' md = Some (sA, sB, idecl) ->
     pair_sem (g0.(g_ind) (mkInd kn' 0) u w [a; b]) u w sA sB a b)
  (* run 275: the dependent pair types of earlier blocks *)
  (hsig : forall kn' md sA s1 s2 sB idecl u w a b, bf kn' = Some md -> sigv kn' md = Some (sA, s1, s2, sB, idecl) ->
     sig_sem (g0.(g_ind) (mkInd kn' 0) u w [a; b]) u w sA s1 s2 sB a b)
  (* run 273 *)
  (hio : iota_sem bf kn g0)
  (* run 282: the type-level field check of the layer below *)
  (htyf : forall w X γ t, G w -> tyf t -> AC.TSp (lvl w s0) X -> (forall m, γ m ∈ 𝕍 (lvl w s0)) ->
     Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0)).

Section Ext.
Context {ex : term -> option term} {exsA : valuation -> term -> ZFSet}
  {exsB : valuation -> term -> (nat -> ZFSet) -> ZFSet -> ZFSet}
  {exsG : valuation -> term -> (nat -> ZFSet) -> ZFSet -> ZFSet -> ZFSet}.

Definition exb (a : term) : bool := match ex a with Some _ => true | None => false end.

Definition compb (r : unit -> bool) (a : term) : bool :=
  if no_ind_occ kn a then true else if cblkb' a then true else if stfree a then true else if cwk a then true
  else if stcase a then true else if r tt then true else exb a.

Definition sortok (u : Instance.t) (s : sort) : bool :=
  match subst_instance_sort u s with sType _ => upleb φ s0 (subst_instance_sort u s) | _ => false end.

(** The parameter sort matters only for a component mentioning the block:
    for a free component the parameter condition does not depend on [X]. *)
Definition sortokc (u : Instance.t) (s : sort) (a : term) : bool :=
  if no_ind_occ kn a then true else if sortok u s then true else stfree a.

(** Run 275: the level of a dependent product is above the block level
    (needed only when the body mentions the block). *)
Definition lvokc (u : Instance.t) (s : sort) (a : term) : bool :=
  if no_ind_occ kn a then true else if upleb φ s0 (subst_instance_sort u s) then true else stfree a.

(** Run 275: whether a registered inductive is read as a dependent pair. *)
Definition issig (ind : inductive) : bool :=
  match bf (inductive_mind ind) with
  | Some md => match pairv (inductive_mind ind) md with Some _ => false | None => true end
  | None => false
  end.

Fixpoint vb (t : term) : bool :=
  match t with
  | tUp _ _ A => vb A
  | tInd ind u [A; B] =>
    if inductive_mind ind == kn then false else
    if inductive_ind ind =? 0 then
      match bf (inductive_mind ind) with
      | Some md =>
        match pairv (inductive_mind ind) md with
        | Some (sA, sB, idecl) =>
          (* the components first; the universe checks last (run 271) *)
          if compb (fun _ => vb A) A then if compb (fun _ => vb B) B then
          if bsmallb md idecl then
          if lvl_leqcb φ (subst_instance_sort u idecl.(ind_sort)) s0 then
          if sortokc u sA A then sortokc u sB B
          else false else false else false else false else false
        | None =>
          (* run 275: a dependent pair [sigT A (λ x : A. body)] whose first
             component is free; the body is read under the binder *)
          match sigv (inductive_mind ind) md, B with
          | Some (sA, s1, s2, sB, idecl), tLambda _ _ sl A' _ body =>
            if no_ind_occ kn A then if A' == A then if negb (Sort.is_propositional sl) then
            if compb (fun _ => vb body) body then
            if bsmallb md idecl then
            if lvl_leqcb φ (subst_instance_sort u idecl.(ind_sort)) s0 then
            if sortokc u sB body then lvokc u (Sort.sort_of_product s1 s2) body
            else false else false else false else false else false else false else false
          | _, _ => false
          end
        end
      | None => false
      end
    else false
  | tCase _ _ _ _ => caseb t (* run 280 *)
  | _ => false
  end.

(** The environment of a branch, read in [g0] (the scrutinee and the
    parameters are free). *)
Definition brenv w γ (ci : case_info) (p : predicate term) (c : term) (k : nat) (br : branch term) : nat -> ZFSet :=
  ctx_env #|br.(bcontext)| (g0.(g_branch) ci.(ci_ind) k p.(puinst) w (map (interp g0 w γ) p.(pparams))
    (map (interp g0 w γ) p.(pindices)) (interp g0 w γ c)) γ.

Section W.
Context (w : valuation).
Let fAw := fA g0 kn mdecl cs G hcs s0 φ bf cdf cwalk tyf w.
Let fBw := fB g0 kn mdecl cs G hcs s0 φ bf cdf cwalk tyf w.
Let fGw := fG g0 kn mdecl cs G hcs s0 φ bf cdf cwalk tyf w.

Definition cA0 (r : ZFSet) (a : term) : ZFSet :=
  if no_ind_occ kn a then ∅ else if cblkb' a then fAw (cpick a) else if stfree a then ∅ else if cwk a then fAw (cwd a) else r.
Definition cB0 (r : ZFSet -> ZFSet) (a : term) γ : ZFSet -> ZFSet :=
  if no_ind_occ kn a then (fun _ => ∅) else if cblkb' a then fBw (cpick a) γ else if stfree a then (fun _ => ∅) else if cwk a then fBw (cwd a) γ else r.
Definition cG0 (r : ZFSet -> ZFSet -> ZFSet) (a : term) γ : ZFSet -> ZFSet -> ZFSet :=
  if no_ind_occ kn a then (fun _ _ => ∅) else if cblkb' a then fGw (cpick a) γ else if stfree a then (fun _ _ => ∅) else if cwk a then fGw (cwd a) γ else r.

Definition caseA (t : term) : ZFSet :=
  match strip_up t with tCase _ _ _ brs => bigU (map (fun br => cA0 ∅ br.(bbody)) brs) | _ => ∅ end.
Definition caseB (t : term) γ : ZFSet -> ZFSet :=
  match strip_up t with
  | tCase ci p c brs => fun y => case_sel (interp g0 w γ c)
      (mapi (fun k br => cB0 (fun _ => ∅) br.(bbody) (brenv w γ ci p c k br) y) brs)
  | _ => fun _ => ∅
  end.
Definition caseG (t : term) γ : ZFSet -> ZFSet -> ZFSet :=
  match strip_up t with
  | tCase ci p c brs => fun y q => case_sel (interp g0 w γ c)
      (mapi (fun k br => cG0 (fun _ _ => ∅) br.(bbody) (brenv w γ ci p c k br) y q) brs)
  | _ => fun _ _ => ∅
  end.

Definition exA (a : term) : ZFSet := match ex a with Some a' => exsA w a' | None => ∅ end.
Definition exB (a : term) γ : ZFSet -> ZFSet := match ex a with Some a' => exsB w a' γ | None => fun _ => ∅ end.
Definition exG (a : term) γ : ZFSet -> ZFSet -> ZFSet := match ex a with Some a' => exsG w a' γ | None => fun _ _ => ∅ end.

Definition cA (r : ZFSet) (a : term) : ZFSet := cA0 (if stcase a then caseA (stcd a) else if vb a then r else exA a) a.
Definition cB (r : ZFSet -> ZFSet) (a : term) γ : ZFSet -> ZFSet :=
  cB0 (if stcase a then caseB (stcd a) γ else if vb a then r else exB a γ) a γ.
Definition cG (r : ZFSet -> ZFSet -> ZFSet) (a : term) γ : ZFSet -> ZFSet -> ZFSet :=
  cG0 (if stcase a then caseG (stcd a) γ else if vb a then r else exG a γ) a γ.

Fixpoint vA (t : term) : ZFSet :=
  match t with
  | tUp _ _ A => vA A
  | tInd ind _ [A; B] =>
    if issig ind then match B with tLambda _ _ _ _ _ body => cA (vA body) body | _ => ∅ end
    else AC.tsumS (cA (vA A) A) (cA (vA B) B)
  | tCase _ _ _ _ => caseA t
  | _ => ∅
  end.

Fixpoint vB (t : term) (γ : nat -> ZFSet) : ZFSet -> ZFSet :=
  match t with
  | tUp _ _ A => vB A γ
  | tInd ind _ [A; B] =>
    if issig ind then
      match B with
      | tLambda _ _ _ _ _ body => fun y => cB (vB body (scons (pfst (pdec y)) γ)) body (scons (pfst (pdec y)) γ) (psnd (pdec y))
      | _ => fun _ => ∅
      end
    else fun y => AC.tinj (cB (vB A γ) A γ (pfst (pdec y))) (cB (vB B γ) B γ (psnd (pdec y)))
  | tCase _ _ _ _ => caseB t γ
  | _ => fun _ => ∅
  end.

Fixpoint vG (t : term) (γ : nat -> ZFSet) : ZFSet -> ZFSet -> ZFSet :=
  match t with
  | tUp _ _ A => vG A γ
  | tInd ind _ [A; B] =>
    if issig ind then
      match B with
      | tLambda _ _ _ _ _ body => fun y p => cG (vG body (scons (pfst (pdec y)) γ)) body (scons (pfst (pdec y)) γ) (psnd (pdec y)) p
      | _ => fun _ _ => ∅
      end
    else fun y p => AC.pick (pfst p) (cG (vG A γ) A γ (pfst (pdec y)) (psnd p))
                                      (cG (vG B γ) B γ (psnd (pdec y)) (psnd p))
  | tCase _ _ _ _ => caseG t γ
  | _ => fun _ _ => ∅
  end.
End W.

(* run 283: the extension class *)
Context
  {hexacc : forall w γ a a', G w -> ex a = Some a' ->
     AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ a) (exsA w a') (exsB w a' γ) (exsG w a' γ)}
  {hexsmall : forall w X γ a a', G w -> ex a = Some a' -> AC.TSp (lvl w s0) X ->
     Qop g0 kn mdecl w X γ a ∈ 𝕍 (lvl w s0)}
  {heA : forall w a a', G w -> ex a = Some a' -> exsA w a' ∈ 𝕍 (lvl w s0)}.

Lemma cblkb_field a : cblkb a -> field_okb kn mdecl cs s0 φ bf cdf cwalk tyf a.
Proof.
  unfold cblkb, field_okb, blk, stp, fz.
  destruct (stepP kn mdecl cs s0 φ bf cdf cwalk tyf (field0b kn mdecl cs s0 φ bf cdf) a) as [a'|].
  - intros _. by destruct (field0b kn mdecl cs s0 φ bf cdf a).
  - unfold field0b. destruct (blkb kn mdecl cs s0 φ bf cdf a); [reflexivity|discriminate].
Qed.

Lemma cblkb_small w (hw : G w) X γ a : cblkb a -> AC.TSp (lvl w s0) X -> Qop g0 kn mdecl w X γ a ∈ 𝕍 (lvl w s0).
Proof.
  unfold cblkb. intros h hX. destruct (blk a) eqn:hb.
  - exact (blkb_small g0 kn mdecl cs G hGc hcs s0 φ bf cdf hg0 hGφ hbf hbsm hcf w hw X γ a hb hX).
  - destruct (stp fz a) as [a'|] eqn:hs; [|discriminate].
    refine (sub_small _ _ _ _ (blkb_small g0 kn mdecl cs G hGc hcs s0 φ bf cdf hg0 hGφ hbf hbsm hcf w hw X γ a' h hX)).
    intros x hx. exact (fstS (stepP_in g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hio htyf w hw γ _ a a' hs X hX x hx)).
Qed.

Lemma Qop_upaarg w X γ a : Qop g0 kn mdecl w X γ (upaarg a) = Qop g0 kn mdecl w X γ a.
Proof.
  unfold upaarg. destruct (strip_up a) eqn:e; try reflexivity.
  rewrite -(Qop_up g0 kn mdecl w X γ a) e. unfold Qop. cbn [interp]. f_equal.
  lazymatch goal with
  |- map ?f (map ?g ?l) = map ?f ?l =>
    clear e; induction l as [|x l IH]; [reflexivity|]; cbn [map]; rewrite interp_unupa IH; reflexivity end.
Qed.

Lemma Qop_unhd w X γ a : Qop g0 kn mdecl w X γ (unhd a) = Qop g0 kn mdecl w X γ a.
Proof.
  unfold Qop. induction a; try reflexivity; cbn [unhd interp];
    try exact (interp_unupa _ _ _ _);
    repeat match goal with H : interp _ _ _ (unhd _) = _ |- _ => rewrite H; clear H end;
    reflexivity.
Qed.

Lemma cpick_spec a : cblkb' a -> cblkb (cpick a) /\ (forall w X γ, Qop g0 kn mdecl w X γ (cpick a) = Qop g0 kn mdecl w X γ a).
Proof.
  unfold cblkb', cpick. destruct (cblkb a) eqn:h; intros h'.
  - split; [exact h|intros; reflexivity].
  - destruct (cblkb (upaarg a)) eqn:h2.
    + split; [exact h2|intros; apply Qop_upaarg].
    + split; [exact h'|intros; apply Qop_unhd].
Qed.

Lemma cblkb'_small w (hw : G w) X γ a : cblkb' a -> AC.TSp (lvl w s0) X -> Qop g0 kn mdecl w X γ a ∈ 𝕍 (lvl w s0).
Proof.
  intros h hX. destruct (cpick_spec a h) as [h1 h2]. rewrite -(h2 w X γ). exact (cblkb_small w hw X γ _ h1 hX).
Qed.

Lemma sortok_sound u s w : satisfies w φ -> sortok u s ->
  𝕍 (lvl w s0) ⊂ interp_sort (subst_instance_valuation u w) s.
Proof.
  intros hs. unfold sortok, interp_sort. rw -subst_instance_sort_val'.
  destruct (subst_instance_sort u s) as [| |l] eqn:e; try discriminate. intros h.
  have hl := upleb_spec _ _ _ h w hs. unfold lvl in hl. cbn in hl |- *. exact (univ_le_incl hl).
Qed.

Lemma sortokc_sound u s a w : satisfies w φ -> sortokc u s a -> no_ind_occ kn a = false -> stfree a = false ->
  𝕍 (lvl w s0) ⊂ interp_sort (subst_instance_valuation u w) s.
Proof.
  intros hs h hn hf. unfold sortokc in h. rw hn in h. destruct (sortok u s) eqn:ho.
  - exact (sortok_sound u s w hs ho).
  - rw hf in h. discriminate.
Qed.

Lemma Qop_ind_ne w X γ ind u args : (inductive_mind ind == kn) = false ->
  Qop g0 kn mdecl w X γ (tInd ind u args) = g0.(g_ind) ind u w (map (Qop g0 kn mdecl w X γ) args).
Proof. intros h. unfold Qop. cbn [interp gV g_ind]. rw h. reflexivity. Qed.

Lemma Qop_tUp w X γ s s' A : Qop g0 kn mdecl w X γ (tUp s s' A) = Qop g0 kn mdecl w X γ A.
Proof. exact (eq_trans (eq_sym (Qop_up g0 kn mdecl w X γ (tUp s s' A))) (Qop_up g0 kn mdecl w X γ A)). Qed.

(** Run 280: a match on a free scrutinee, with free parameters. *)
Lemma Qop_case w X γ ci p c brs : no_ind_occ kn c -> forallb (no_ind_occ kn) p.(pparams) ->
  forallb (no_ind_occ kn) p.(pindices) ->
  Sort.is_propositional p.(psort) = false ->
  Qop g0 kn mdecl w X γ (tCase ci p c brs) ≡
  case_sel (interp g0 w γ c) (mapi (fun k br => Qop g0 kn mdecl w X (brenv w γ ci p c k br) br.(bbody)) brs).
Proof.
  intros hc hp hpi hps. unfold Qop at 1. rewrite interp_tCase hps.
  refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _ (map_free g0 kn mdecl w (RX X) γ _ hp)
                  (map_free g0 kn mdecl w (RX X) γ _ hpi) (Qop_free g0 kn mdecl w X γ c hc)) _).
  reflexivity.
Qed.

Lemma vb_ind_inv ind u A B : vb (tInd ind u [A; B]) ->
  exists md idecl, (inductive_mind ind == kn) = false /\ inductive_ind ind = 0 /\
    bf (inductive_mind ind) = Some md /\ md.(ind_bodies) = [idecl] /\
    bsmallb md idecl /\ lvl_leqcb φ (subst_instance_sort u idecl.(ind_sort)) s0 /\
    ((exists sA sB, issig ind = false /\ pairv (inductive_mind ind) md = Some (sA, sB, idecl) /\
       sortokc u sA A /\ sortokc u sB B /\ compb (fun _ => vb A) A /\ compb (fun _ => vb B) B) \/
     (exists sA s1 s2 sB, issig ind = true /\ sigv (inductive_mind ind) md = Some (sA, s1, s2, sB, idecl) /\
       no_ind_occ kn A /\
       match B with
       | tLambda _ _ sl A' _ body => A' = A /\ Sort.is_propositional sl = false /\
           compb (fun _ => vb body) body /\ sortokc u sB body /\ lvokc u (Sort.sort_of_product s1 s2) body
       | _ => False
       end)).
Proof.
  cbn [vb]. destruct (inductive_mind ind == kn) eqn:e1; [discriminate|].
  destruct (inductive_ind ind =? 0) eqn:e2; [|discriminate]. apply Nat.eqb_eq in e2.
  destruct (bf (inductive_mind ind)) as [md|] eqn:e3; [|discriminate].
  destruct (pairv (inductive_mind ind) md) as [[[sA sB] idecl]|] eqn:e4.
  - destruct (compb (fun _ => vb A) A) eqn:e9; [|discriminate].
    destruct (compb (fun _ => vb B) B) eqn:e10; [|discriminate].
    destruct (bsmallb md idecl) eqn:e5; [|discriminate].
    destruct (lvl_leqcb φ (subst_instance_sort u idecl.(ind_sort)) s0) eqn:e6; [|discriminate].
    destruct (sortokc u sA A) eqn:e7; [|discriminate]. intros e8.
    have hb : md.(ind_bodies) = [idecl].
    { unfold pairv in e4. destruct (block_noocc _ md); [|discriminate]. by destruct (pair_view_inv _ _ _ _ e4). }
    exists md, idecl. split; [reflexivity|split; [exact e2|split; [reflexivity|split; [exact hb|split; [assumption|split; [assumption|]]]]]]. left. exists sA, sB.
    split; [unfold issig; rw e3 e4; reflexivity|]. repeat split; assumption.
  - destruct (sigv (inductive_mind ind) md) as [[[[[sA s1] s2] sB] idecl]|] eqn:e5; [|discriminate].
    have hi : issig ind = true by unfold issig; rw e3 e4.
    have hb : md.(ind_bodies) = [idecl].
    { unfold sigv in e5. destruct (block_noocc _ md); [|discriminate]. by destruct (sig_view_inv _ _ _ _ _ _ e5). }
    destruct B; try discriminate.
    lazymatch goal with |- context [tLambda _ _ ?sl ?A' _ ?body] =>
      destruct (no_ind_occ kn A) eqn:hA; [|discriminate];
      destruct (eqb_spec A' A) as [eA|]; [|discriminate];
      destruct (Sort.is_propositional sl) eqn:hsl; [discriminate|]; cbn [negb];
      destruct (compb (fun _ => vb body) body) eqn:hc; [|discriminate];
      destruct (bsmallb md idecl) eqn:e6; [|discriminate];
      destruct (lvl_leqcb φ (subst_instance_sort u idecl.(ind_sort)) s0) eqn:e7; [|discriminate];
      destruct (sortokc u sB body) eqn:e8; [|discriminate]; intros e9;
      exists md, idecl; split; [reflexivity|split; [exact e2|split; [reflexivity|split; [exact hb|split; [assumption|split; [assumption|]]]]]]; right; exists sA, s1, s2, sB;
      repeat split; assumption
    end.
Qed.

Definition X0 : ZFSet -> ZFSet := fun _ => ∅.

(** Run 275: a component whose walk reaches a block-free term does not
    depend on [X]. *)
Lemma stfree_eq w (hw : G w) X γ a : stfree a -> AC.TSp (lvl w s0) X ->
  Qop g0 kn mdecl w X γ a ≡ Qop g0 kn mdecl w X0 γ a.
Proof.
  unfold stfree. destruct (stp (no_ind_occ kn) a) as [a'|] eqn:e; [|discriminate]. intros _ hX.
  have hX0 : AC.TSp (lvl w s0) X0 := fun _ => empty_in_univ _.
  have hn := stepP_P kn mdecl cs s0 φ bf cdf cwalk tyf _ _ _ e.
  have i := stepP_in g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hio htyf w hw γ _ _ _ e.
  have ef := trans (Qop_free g0 kn mdecl w X γ a' hn) (sym (Qop_free g0 kn mdecl w X0 γ a' hn)).
  apply ZFext; intros x hx.
  - destruct (i X hX x hx) as [h1 h2]. exact (h2 X0 hX0 (transpS (fun z => x ∈ z) ef h1)).
  - destruct (i X0 hX0 x hx) as [h1 h2]. exact (h2 X hX (transpS (fun z => x ∈ z) (sym ef) h1)).
Qed.

Lemma stfree_acc w (hw : G w) γ a : stfree a ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ a) ∅ (fun _ => ∅) (fun _ _ => ∅).
Proof.
  intros h. refine (AccR_ext_T _ _ _ _ _ _ _ (AC.acc_const _ (Qop g0 kn mdecl w X0 γ a))).
  intros X hX. exact (sym (stfree_eq w hw X γ a h hX)).
Qed.

Lemma cwk_spec a : cwk a -> exists a', stp (fun t => blk (strip_up t)) a = Some a' /\ cwd a = strip_up a' /\
  blk (strip_up a') = true.
Proof.
  unfold cwk, cwd. destruct (stp (fun t => blk (strip_up t)) a) as [a'|] eqn:e; [|discriminate]. intros _.
  exists a'. split; [reflexivity|split; [reflexivity|]]. exact (stepP_P kn mdecl cs s0 φ bf cdf cwalk tyf _ _ _ e).
Qed.

Lemma cwk_small w (hw : G w) X γ a : cwk a -> AC.TSp (lvl w s0) X -> Qop g0 kn mdecl w X γ a ∈ 𝕍 (lvl w s0).
Proof.
  intros h hX. destruct (cwk_spec a h) as [a' [e [_ hb]]].
  refine (sub_small _ _ _ _ _).
  1:{ intros x hx. exact (fstS (stepP_in g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hio htyf w hw γ _ a a' e X hX x hx)). }
  rewrite -(Qop_up g0 kn mdecl w X γ a').
  exact (blkb_small g0 kn mdecl cs G hGc hcs s0 φ bf cdf hg0 hGφ hbf hbsm hcf w hw X γ _ hb hX).
Qed.

Lemma cwk_field a : cwk a -> field_okb kn mdecl cs s0 φ bf cdf cwalk tyf (cwd a) = true.
Proof.
  intros h. destruct (cwk_spec a h) as [a' [_ [-> hb]]]. unfold field_okb, field0b. unfold blk in hb. rw hb. reflexivity.
Qed.

Lemma cwk_acc w (hw : G w) γ a : cwk a ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ a)
    (fA g0 kn mdecl cs G hcs s0 φ bf cdf cwalk tyf w (cwd a)) (fB g0 kn mdecl cs G hcs s0 φ bf cdf cwalk tyf w (cwd a) γ)
    (fG g0 kn mdecl cs G hcs s0 φ bf cdf cwalk tyf w (cwd a) γ).
Proof.
  intros h. have hf := cwk_field a h. destruct (cwk_spec a h) as [a' [e [ed _]]].
  refine (acc_transfer _ _ _ _ _ _ (stepP_in g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hio htyf w hw γ _ a a' e) _).
  refine (AccR_ext_T _ _ _ _ _ _ _ (field_acc g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hio htyf w hw γ _ hf)).
  intros X _. rewrite ed (Qop_up g0 kn mdecl w X γ a'). reflexivity.
Qed.


(** Run 280: the branches of a match component. *)
Lemma brok_acc w (hw : G w) γ b : brokb b ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ b) (cA0 w ∅ b) (cB0 w (fun _ => ∅) b γ) (cG0 w (fun _ _ => ∅) b γ).
Proof.
  unfold brokb, cA0, cB0, cG0. intros h. destruct (no_ind_occ kn b) eqn:hn.
  - exact (qacc_free g0 kn mdecl (lvl w s0) w γ b hn).
  - destruct (cblkb' b) eqn:hb.
    + destruct (cpick_spec b hb) as [h1 h2].
      refine (AccR_ext_T _ _ _ _ _ _ _ (field_acc g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hio htyf w hw γ _ (cblkb_field _ h1))).
      intros X _. rewrite (h2 w X γ). reflexivity.
    + destruct (stfree b) eqn:hf; [discriminate|]. rw h. exact (cwk_acc w hw γ b h).
Qed.

Lemma brok_small w (hw : G w) X γ b : brokb b -> AC.TSp (lvl w s0) X -> Qop g0 kn mdecl w X γ b ∈ 𝕍 (lvl w s0).
Proof.
  unfold brokb. intros h hX. destruct (no_ind_occ kn b) eqn:hn.
  - exact (dfreeb_small g0 kn mdecl cs G hGc hcs s0 φ bf cdf hGφ hbf hbsm hcf w hw X γ b h).
  - destruct (cblkb' b) eqn:hb; [exact (cblkb'_small w hw X γ b hb hX)|].
    destruct (stfree b); [discriminate|]. exact (cwk_small w hw X γ b h hX).
Qed.

(** Run 280: the match class is sound (via [ModelCaseAcc]). *)
Lemma case_small w (hw : G w) X γ t : caseb t -> AC.TSp (lvl w s0) X -> Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0).
Proof.
  rewrite -(Qop_up g0 kn mdecl w X γ t). unfold caseb. generalize (strip_up t) as u. intros u.
  destruct u; try discriminate.
  lazymatch goal with |- context [tCase ?a ?b ?d ?e] => rename a into ci', b into p', d into c', e into brs' end.
  intros h hX. rename ci' into ci, p' into p, c' into c, brs' into brs.
    destruct (no_ind_occ kn c) eqn:hc; [|discriminate].
    destruct (forallb (no_ind_occ kn) p.(pparams)) eqn:hp; [|discriminate].
    destruct (forallb (no_ind_occ kn) p.(pindices)) eqn:hpi; [|discriminate].
    destruct (Sort.is_propositional p.(psort)) eqn:hps; [discriminate|].
    refine (transpS (fun z => z ∈ 𝕍 (lvl w s0)) (sym (Qop_case w X γ _ p c brs hc hp hpi hps)) _).
    apply CaseA.small_case_sel_gen. intros y hy. destruct (In_mapi_rec _ _ _ _ hy) as [k [br [hin ->]]].
    exact (brok_small w hw X _ _ (proj1 (forallb_forall _ _) h br hin) hX).
Qed.

Lemma case_acc w (hw : G w) γ t : caseb t ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ t) (caseA w t) (caseB w t γ) (caseG w t γ).
Proof.
  intros h. refine (AccR_ext_T _ (fun X => Qop g0 kn mdecl w X γ (strip_up t)) _ _ _ _ _ _).
  1: { intros X _. rewrite (Qop_up g0 kn mdecl w X γ t). reflexivity. }
  revert h. unfold caseb, caseA, caseB, caseG. generalize (strip_up t) as u. intros u.
  destruct u; try discriminate.
  lazymatch goal with |- context [tCase ?a ?b ?d ?e] => rename a into ci', b into p', d into c', e into brs' end.
  intros h. rename ci' into indn, p' into p, c' into c, brs' into brs.
    destruct (no_ind_occ kn c) eqn:hc; [|discriminate].
    destruct (forallb (no_ind_occ kn) p.(pparams)) eqn:hp; [|discriminate].
    destruct (forallb (no_ind_occ kn) p.(pindices)) eqn:hpi; [|discriminate].
    destruct (Sort.is_propositional p.(psort)) eqn:hps; [discriminate|].
    refine (AccR_ext_T _ (fun X => case_sel (interp g0 w γ c)
      (mapi (fun k br => Qop g0 kn mdecl w X (brenv w γ indn p c k br) br.(bbody)) brs)) _ _ _ _
      (fun X _ => sym (Qop_case w X γ indn p c brs hc hp hpi hps)) _).
    refine (CaseA.acc_case_mapi (mk_branch [] (tRel 0)) (lvl w s0) (interp g0 w γ c) brs
      (fun k br X => Qop g0 kn mdecl w X (brenv w γ indn p c k br) br.(bbody)) _
      (fun k br => cB0 w (fun _ => ∅) br.(bbody) (brenv w γ indn p c k br))
      (fun k br => cG0 w (fun _ _ => ∅) br.(bbody) (brenv w γ indn p c k br)) _).
    intros k hk. have hin := @nth_In _ k brs (mk_branch [] (tRel 0)) hk.
    refine (AccR_weakA _ _ _ _ _ _ (bigU_sub _ _ (in_map (fun br => cA0 w ∅ br.(bbody)) _ _ hin)) _).
    exact (brok_acc w hw _ _ (proj1 (forallb_forall _ _) h _ hin)).
Qed.

Lemma stcase_spec a : stcase a -> exists a', stp caseb a = Some a' /\ stcd a = a' /\ caseb a' = true.
Proof.
  unfold stcase, stcd. destruct (stp caseb a) as [a'|] eqn:e; [|discriminate]. intros _.
  exists a'. split; [reflexivity|split; [reflexivity|]]. exact (stepP_P kn mdecl cs s0 φ bf cdf cwalk tyf _ _ _ e).
Qed.

Lemma stcase_small w (hw : G w) X γ a : stcase a -> AC.TSp (lvl w s0) X -> Qop g0 kn mdecl w X γ a ∈ 𝕍 (lvl w s0).
Proof.
  intros h hX. destruct (stcase_spec a h) as [a' [e [_ hc]]].
  refine (sub_small _ _ _ _ _).
  1:{ intros x hx. exact (fstS (stepP_in g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hio htyf w hw γ _ a a' e X hX x hx)). }
  exact (case_small w hw X γ a' hc hX).
Qed.

Lemma stcase_acc w (hw : G w) γ a : stcase a ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ a) (caseA w (stcd a)) (caseB w (stcd a) γ) (caseG w (stcd a) γ).
Proof.
  intros h. destruct (stcase_spec a h) as [a' [e [-> hc]]].
  refine (acc_transfer _ _ _ _ _ _ (stepP_in g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hio htyf w hw γ _ a a' e) _).
  exact (case_acc w hw γ a' hc).
Qed.

Lemma vb_small w (hw : G w) X γ t : vb t -> AC.TSp (lvl w s0) X -> Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0).
Proof.
  revert γ. induction t; intros γ; try discriminate.
  - cbn [vb]. intros h hX. rw Qop_tUp. exact (IHt γ h hX).
  - destruct args as [|A [|B [|]]]; try discriminate. intros h _.
    rename ui into u.
    destruct (vb_ind_inv _ _ _ _ h) as [md [idecl [e1 [e2 [e3 [hb [e5 [e6 _]]]]]]]].
    rw Qop_ind_ne //. destruct ind as [m j]. cbn in e2, e3. subst j.
    have hs := hbsm m md 0 idecl u w (map (Qop g0 kn mdecl w X γ) [A; B]) e3 ltac:(rw hb; reflexivity) e5 hw.
    refine (univ_le_incl _ _ hs). have hl := lvl_leqcb_spec _ _ _ e6 w (hGφ w hw).
    unfold lvl in hl |- *. rw subst_instance_sort_val' in hl. exact hl.
  - intros h hX. exact (case_small w hw X γ _ h hX).
Qed.

Lemma comp_par w (hw : G w) X γ a S : compb (fun _ => vb a) a ->
  (no_ind_occ kn a = false -> stfree a = false -> 𝕍 (lvl w s0) ⊂ S) ->
  AC.TSp (lvl w s0) X ->
  (Qop g0 kn mdecl w X γ a ∈ S ↔ Qop g0 kn mdecl w X0 γ a ∈ S).
Proof.
  intros hc hS hX. have hX0 : AC.TSp (lvl w s0) X0 := fun _ => empty_in_univ _.
  unfold compb in hc. destruct (no_ind_occ kn a) eqn:hn.
  - have e := trans (Qop_free g0 kn mdecl w X γ a hn) (sym (Qop_free g0 kn mdecl w X0 γ a hn)).
    split; intros h; [exact (transpS (fun z => z ∈ S) e h)|exact (transpS (fun z => z ∈ S) (sym e) h)].
  - destruct (stfree a) eqn:hf.
    + have e := stfree_eq w hw X γ a hf hX.
      split; intros h; [exact (transpS (fun z => z ∈ S) e h)|exact (transpS (fun z => z ∈ S) (sym e) h)].
    + destruct (cblkb' a) eqn:hb.
      * split; intros _; apply (hS eq_refl eq_refl); apply cblkb'_small; assumption.
      * destruct (cwk a) eqn:hk.
        -- split; intros _; apply (hS eq_refl eq_refl); apply cwk_small; assumption.
        -- destruct (stcase a) eqn:hsc.
           ++ split; intros _; apply (hS eq_refl eq_refl); apply stcase_small; assumption.
           ++ assert (hq : forall X', AC.TSp (lvl w s0) X' -> Qop g0 kn mdecl w X' γ a ∈ 𝕍 (lvl w s0)).
              { intros X' hX'. destruct (vb a) eqn:hv; [apply vb_small; assumption|].
                unfold exb in hc. destruct (ex a) as [a'|] eqn:he; [|discriminate hc]. exact (hexsmall w X' γ a a' hw he hX'). }
              split; intros _; apply (hS eq_refl eq_refl); apply hq; assumption.
Qed.

Lemma comp_acc w (hw : G w) γ a rA rB rG : compb (fun _ => vb a) a ->
  (vb a -> AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ a) rA rB rG) ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ a) (cA w rA a) (cB w rB a γ) (cG w rG a γ).
Proof.
  unfold compb, cA, cB, cG, cA0, cB0, cG0. intros hc hr. destruct (no_ind_occ kn a) eqn:hn.
  - exact (qacc_free g0 kn mdecl (lvl w s0) w γ a hn).
  - destruct (cblkb' a) eqn:hb.
    + destruct (cpick_spec a hb) as [h1 h2].
      refine (AccR_ext_T _ _ _ _ _ _ _ (field_acc g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hio htyf w hw γ _ (cblkb_field _ h1))).
      intros X _. rewrite (h2 w X γ). reflexivity.
    + destruct (stfree a) eqn:hf; [exact (stfree_acc w hw γ a hf)|].
      destruct (cwk a) eqn:hk; [exact (cwk_acc w hw γ a hk)|].
      destruct (stcase a) eqn:hsc; [exact (stcase_acc w hw γ a hsc)|].
      destruct (vb a) eqn:hv; [exact (hr eq_refl)|]. unfold exb in hc. unfold exA, exB, exG.
      destruct (ex a) as [a'|] eqn:he; [|discriminate hc]. exact (hexacc w γ a a' hw he).
Qed.

(** Run 275: a component that is not free is small, at any small [X]. *)
Lemma vcomp_small w (hw : G w) X γ a : compb (fun _ => vb a) a -> no_ind_occ kn a = false ->
  stfree a = false -> AC.TSp (lvl w s0) X -> Qop g0 kn mdecl w X γ a ∈ 𝕍 (lvl w s0).
Proof.
  unfold compb. intros hc hn hf hX. rw hn in hc. destruct (cblkb' a) eqn:hb.
  - exact (cblkb'_small w hw X γ a hb hX).
  - rw hf in hc. destruct (cwk a) eqn:hk; [exact (cwk_small w hw X γ a hk hX)|].
    destruct (stcase a) eqn:hsc; [exact (stcase_small w hw X γ a hsc hX)|].
    destruct (vb a) eqn:hv; [exact (vb_small w hw X γ a hv hX)|]. unfold exb in hc.
    destruct (ex a) as [a'|] eqn:he; [|discriminate hc]. exact (hexsmall w X γ a a' hw he hX).
Qed.

(** Run 275: the function part of a dependent pair, read at [X] or at
    [X0], is a dependent function of the same type. *)
Lemma lam_par w (hw : G w) X γ C body u s sB : compb (fun _ => vb body) body ->
  sortokc u sB body -> lvokc u s body -> AC.TSp (lvl w s0) X ->
  (lam C (fun c => Qop g0 kn mdecl w X (scons c γ) body) ∈
     setPi (lvl (subst_instance_valuation u w) s) C (fun _ => interp_sort (subst_instance_valuation u w) sB) ↔
   lam C (fun c => Qop g0 kn mdecl w X0 (scons c γ) body) ∈
     setPi (lvl (subst_instance_valuation u w) s) C (fun _ => interp_sort (subst_instance_valuation u w) sB)).
Proof.
  intros hc hsB hlv hX. have hX0 : AC.TSp (lvl w s0) X0 := fun _ => empty_in_univ _.
  destruct (no_ind_occ kn body) eqn:hn.
  - assert (e : lam C (fun c => Qop g0 kn mdecl w X (scons c γ) body) ≡ lam C (fun c => Qop g0 kn mdecl w X0 (scons c γ) body)).
    { apply lam_ext; [reflexivity|]. intros c _.
      exact (trans (Qop_free g0 kn mdecl w X (scons c γ) body hn) (sym (Qop_free g0 kn mdecl w X0 (scons c γ) body hn))). }
    split; intros h; [exact (transpS (fun z => z ∈ _) e h)|exact (transpS (fun z => z ∈ _) (sym e) h)].
  - destruct (stfree body) eqn:hf.
    { assert (e : lam C (fun c => Qop g0 kn mdecl w X (scons c γ) body) ≡ lam C (fun c => Qop g0 kn mdecl w X0 (scons c γ) body)).
      { apply lam_ext; [reflexivity|]. intros c _. exact (stfree_eq w hw X (scons c γ) body hf hX). }
      split; intros h; [exact (transpS (fun z => z ∈ _) e h)|exact (transpS (fun z => z ∈ _) (sym e) h)]. }
    have hs := hGφ w hw.
    assert (i1 : 𝕍 (lvl w s0) ⊂ interp_sort (subst_instance_valuation u w) sB ) by exact (sortokc_sound u sB body w hs hsB hn hf).
    assert (i2 : 𝕍 (lvl w s0) ⊂ 𝕍 (lvl (subst_instance_valuation u w) s)).
    { unfold lvokc in hlv. rw hn in hlv. destruct (upleb φ s0 (subst_instance_sort u s)) eqn:hl0; [|rw hf in hlv; discriminate].
      have hl := upleb_spec _ _ _ hl0 w hs.
      unfold lvl in hl |- *. rw subst_instance_sort_val' in hl. exact (univ_le_incl hl). }
    assert (hp : forall X', AC.TSp (lvl w s0) X' -> lam C (fun c => Qop g0 kn mdecl w X' (scons c γ) body) ∈
        setPi (lvl (subst_instance_valuation u w) s) C (fun _ => interp_sort (subst_instance_valuation u w) sB)).
    { intros X' hX'. apply lam_in_piV; intros c _; [apply i2|apply i1]; exact (vcomp_small w hw X' _ body hc hn hf hX'). }
    split; intros _; apply hp; assumption.
Qed.

Fixpoint vb_acc w (hw : G w) γ t {struct t} : vb t ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ t) (vA w t) (vB w t γ) (vG w t γ).
Proof.
  destruct t; try discriminate.
  1: { cbn [vb vA vB vG]. intros h. refine (AccR_ext_T _ _ _ _ _ _ _ (vb_acc w hw γ _ h)).
        intros X _. rewrite (Qop_tUp w X γ). reflexivity. }
  2: { intros h. exact (case_acc w hw γ _ h). }
  rename ui into u. destruct args as [|A [|B [|]]]; try discriminate. intros h.
  have h' := h. destruct (vb_ind_inv _ _ _ _ h') as [md [idecl [e1 [e2 [e3 [_ [_ [_ hk]]]]]]]].
  destruct hk as [[sA [sB [hi [e4 [hsA [hsB [hcA hcB]]]]]]]|[sA [s1 [s2 [sB [hi [e4 [hA hB]]]]]]]].
  - cbn [vA vB vG]. rw hi.
    refine (acc_pairimg (lvl w s0)
       (Qop g0 kn mdecl w X0 γ A ∈ interp_sort (subst_instance_valuation u w) sA ∧
        Qop g0 kn mdecl w X0 γ B ∈ interp_sort (subst_instance_valuation u w) sB)
       (fun X => Qop g0 kn mdecl w X γ A) (fun X => Qop g0 kn mdecl w X γ B) _ _ _ _ _ _ _ _
       (comp_acc w hw γ A _ _ _ hcA (vb_acc w hw γ A)) (comp_acc w hw γ B _ _ _ hcB (vb_acc w hw γ B))).
    intros X hX y. rw Qop_ind_ne //. destruct ind as [m j]. cbn in e2, e3, e4. subst j.
    cbn [map]. have hq := hpair m md sA sB idecl u w (Qop g0 kn mdecl w X γ A) (Qop g0 kn mdecl w X γ B) e3 e4 y.
    have hs := hGφ w hw.
    have pA := comp_par w hw X γ A _ hcA (sortokc_sound u sA A w hs hsA) hX.
    have pB := comp_par w hw X γ B _ hcB (sortokc_sound u sB B w hs hsB) hX.
    split.
    + intros hy. destruct (fstS hq hy) as [[ha hb] hr]. split; [split; [exact (fstS pA ha)|exact (fstS pB hb)]|]. exact hr.
    + intros [[ha hb] hr]. apply (sndS hq). split; [split; [exact (sndS pA ha)|exact (sndS pB hb)]|]. exact hr.
  - (* run 275: a dependent pair with a free first component *)
    destruct B; try (exfalso; exact hB).
    lazymatch goal with |- context [tLambda ?na ?sx ?sl ?A' ?Bt ?body] =>
      rename na into na0; rename sx into sx0; rename sl into sl0; rename A' into A1; rename Bt into Bt0; rename body into bd
    end.
    destruct hB as [eA [hsl [hcb' [hsB hlv]]]]. subst A1.
    cbn [vA vB vG]. rw hi.
    set (P := interp g0 w γ A ∈ interp_sort (subst_instance_valuation u w) sA ∧
       lam (interp g0 w γ A) (fun c => Qop g0 kn mdecl w X0 (scons c γ) bd) ∈
         setPi (lvl (subst_instance_valuation u w) (Sort.sort_of_product s1 s2)) (interp g0 w γ A)
           (fun _ => interp_sort (subst_instance_valuation u w) sB)).
    refine (acc_sigimg (lvl w s0) P
      (interp g0 w γ A) (fun c X => Qop g0 kn mdecl w X (scons c γ) bd) _ (cA w (vA w bd) bd)
      (fun c => cB w (vB w bd (scons c γ)) bd (scons c γ)) (fun c => cG w (vG w bd (scons c γ)) bd (scons c γ)) _
      (fun c _ => comp_acc w hw (scons c γ) bd _ _ _ hcb' (vb_acc w hw (scons c γ) bd))).
    intros X hX y. rw Qop_ind_ne //.
    have eL : Qop g0 kn mdecl w X γ (tLambda na0 sx0 sl0 A Bt0 bd) =
      lam (Qop g0 kn mdecl w X γ A) (fun c => Qop g0 kn mdecl w X (scons c γ) bd)
      by (unfold Qop; cbn [interp]; rw hsl; reflexivity).
    cbn [map]. rw eL.
    have eA := Qop_free g0 kn mdecl w X γ A hA.
    destruct ind as [m j]. cbn in e2, e3, e4. subst j.
    have hq := hsig m md sA s1 s2 sB idecl u w (Qop g0 kn mdecl w X γ A)
      (lam (Qop g0 kn mdecl w X γ A) (fun c => Qop g0 kn mdecl w X (scons c γ) bd)) e3 e4 y.
    have hP := lam_par w hw X γ (interp g0 w γ A) bd u (Sort.sort_of_product s1 s2) sB hcb' hsB hlv hX.
    assert (hE : forall y1, y1 ∈ interp g0 w γ A -> forall y2,
        y2 ∈ app (lam (interp g0 w γ A) (fun c => Qop g0 kn mdecl w X (scons c γ) bd)) y1 ↔
        y2 ∈ Qop g0 kn mdecl w X (scons y1 γ) bd).
    { intros y1 h1 y2. have e := app_lam (interp g0 w γ A) (fun c => Qop g0 kn mdecl w X (scons c γ) bd) y1 h1.
      split; intros hh; [exact (transpS (fun z => y2 ∈ z) e hh)|exact (transpS (fun z => y2 ∈ z) (sym e) hh)]. }
    assert (key : sig_body u w sA s1 s2 sB (interp g0 w γ A)
        (lam (interp g0 w γ A) (fun c => Qop g0 kn mdecl w X (scons c γ) bd)) y ↔
      (P ∧ exS ZFSet (fun y1 => exS ZFSet (fun y2 => y1 ∈ interp g0 w γ A ∧
         y2 ∈ Qop g0 kn mdecl w X (scons y1 γ) bd ∧ y ≡ pval y1 y2)))).
    { unfold sig_body, P. split.
      - intros [[ha hb] [y1 [y2 [h1 [h2 ey]]]]].
        split; [split; [exact ha|exact (fstS hP hb)]|].
        exists y1. exists y2. exact (mkAndS h1 (mkAndS (fstS (hE y1 h1 y2) h2) ey)).
      - intros [[ha hb] [y1 [y2 [h1 [h2 ey]]]]].
        split; [split; [exact ha|exact (sndS hP hb)]|].
        exists y1. exists y2. exact (mkAndS h1 (mkAndS (sndS (hE y1 h1 y2) h2) ey)). }
    split.
    + intros hy. apply (fstS key).
      exact (transpS (fun z => sig_body u w sA s1 s2 sB z (lam z (fun c => Qop g0 kn mdecl w X (scons c γ) bd)) y) eA (fstS hq hy)).
    + intros hy. apply (sndS hq).
      exact (transpS (fun z => sig_body u w sA s1 s2 sB z (lam z (fun c => Qop g0 kn mdecl w X (scons c γ) bd)) y) (sym eA) (sndS key hy)).
Qed.

Lemma cA0_small w (hw : G w) r a : r ∈ 𝕍 (lvl w s0) -> cA0 w r a ∈ 𝕍 (lvl w s0).
Proof.
  intros hr. unfold cA0. destruct (no_ind_occ kn a); [apply empty_in_univ|].
  destruct (cblkb' a); [|destruct (stfree a); [apply empty_in_univ|]].
  2:{ destruct (cwk a); [|exact hr]. exact (fA_small g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hGφ hbf hbsm hcf w hw (cwd a)). }
  exact (fA_small g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hGφ hbf hbsm hcf w hw (cpick a)).
Qed.

Lemma caseA_small w (hw : G w) t : caseA w t ∈ 𝕍 (lvl w s0).
Proof.
  unfold caseA. destruct (strip_up t); try apply empty_in_univ.
  apply bigU_small. intros x hx. apply in_map_iff in hx. destruct hx as [br [<- _]].
  exact (cA0_small w hw _ _ (empty_in_univ _)).
Qed.

Lemma cA_small w (hw : G w) r a : r ∈ 𝕍 (lvl w s0) -> cA w r a ∈ 𝕍 (lvl w s0).
Proof.
  intros hr. unfold cA. apply (cA0_small w hw). destruct (stcase a); [exact (caseA_small w hw _)|].
  destruct (vb a); [exact hr|]. unfold exA. destruct (ex a) as [a'|] eqn:he; [exact (heA w a a' hw he)|apply empty_in_univ].
Qed.

Fixpoint vA_small w (hw : G w) t {struct t} : vA w t ∈ 𝕍 (lvl w s0).
Proof.
  destruct t; cbn [vA]; try apply empty_in_univ.
  1: exact (vA_small w hw t).
  2: exact (caseA_small w hw _).
  destruct args as [|A [|B [|]]]; try apply empty_in_univ.
  destruct (issig ind).
  - destruct B; try apply empty_in_univ. exact (cA_small w hw _ _ (vA_small w hw _)).
  - exact (AC.tsumS_small _ _ _ (cA_small w hw _ A (vA_small w hw A)) (cA_small w hw _ B (vA_small w hw B))).
Qed.

(** Run 271: a container's family body may also reach a pair field after
    one step ([stepb]: δ with β, β, ζ), e.g. [conv_branch] in [All3]. *)
Definition vbs (b : term) : bool :=
  if vb b then true else match stp vb (strip_up b) with Some b' => vb b' | None => false end.

Definition vsA w b : ZFSet :=
  if vb b then vA w b else match stp vb (strip_up b) with Some b' => vA w b' | None => ∅ end.
Definition vsB w b γ : ZFSet -> ZFSet :=
  if vb b then vB w b γ else match stp vb (strip_up b) with Some b' => vB w b' γ | None => fun _ => ∅ end.
Definition vsG w b γ : ZFSet -> ZFSet -> ZFSet :=
  if vb b then vG w b γ else match stp vb (strip_up b) with Some b' => vG w b' γ | None => fun _ _ => ∅ end.

Lemma vbs_acc w (hw : G w) γ b : vbs b ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ b) (vsA w b) (vsB w b γ) (vsG w b γ).
Proof.
  unfold vbs, vsA, vsB, vsG. destruct (vb b) eqn:h0; [intros _; exact (vb_acc w hw γ b h0)|].
  destruct (stp vb (strip_up b)) as [b'|] eqn:e; [|discriminate]. intros h.
  refine (AccR_ext_T _ (fun X => Qop g0 kn mdecl w X γ (strip_up b)) _ _ _ _
    (fun X _ => @eq_sind ZFSet _ (fun z => z ≡ Qop g0 kn mdecl w X γ b) (eqS_refl _) _
      (eq_sym (Qop_up g0 kn mdecl w X γ b))) _).
  refine (acc_transfer _ _ _ _ _ _ _ (vb_acc w hw γ b' h)).
  exact (stepP_in g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hio htyf w hw γ _ _ _ e).
Qed.

Lemma vbs_small w (hw : G w) X γ b : vbs b -> AC.TSp (lvl w s0) X ->
  Qop g0 kn mdecl w X γ b ∈ 𝕍 (lvl w s0).
Proof.
  unfold vbs. destruct (vb b) eqn:h0; [intros _ hX; exact (vb_small w hw X γ b h0 hX)|].
  destruct (stp vb (strip_up b)) as [b'|] eqn:e; [|discriminate]. intros h hX.
  refine (@eq_sind _ _ (fun z => z ∈ 𝕍 (lvl w s0)) _ _ (Qop_up g0 kn mdecl w X γ b)).
  refine (sub_small _ _ _ _ (vb_small w hw X γ b' h hX)). intros x hx.
  exact (fstS (stepP_in g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hio htyf w hw γ _ _ _ e X hX x hx)).
Qed.

Lemma vsA_small w (hw : G w) b : vsA w b ∈ 𝕍 (lvl w s0).
Proof.
  unfold vsA. destruct (vb b); [exact (vA_small w hw b)|].
  destruct (stp vb (strip_up b)) as [b'|]; [exact (vA_small w hw b')|exact (vA_small w hw (tRel 0))].
Qed.

(** Containers whose family body is a pair field. *)
Definition vcA w (t : term) : ZFSet :=
  match t, cont_dataP g0 kn cs G hcs s0 φ bf cdf vbs t with
  | tInd ic uc args, Some (existT c co) => cu_A co ic.(inductive_ind) uc w (cq0 g0 w c args) ⨯ vsA w (cont_b c args)
  | _, _ => ∅
  end.

Definition vcB w (t : term) (γ : nat -> ZFSet) : ZFSet -> ZFSet :=
  match t, cont_dataP g0 kn cs G hcs s0 φ bf cdf vbs t with
  | tInd ic uc args, Some (existT c co) =>
    cu_compB co ic.(inductive_ind) uc w (cq0 g0 w c args) (cont_idx g0 w γ c args)
      (fun c' => vsB w (cont_b c args) (pushs (dec #|ce_doms c| c') γ))
      (fun c' => vsG w (cont_b c args) (pushs (dec #|ce_doms c| c') γ))
  | _, _ => fun _ => ∅
  end.

Definition vcG w (t : term) (γ : nat -> ZFSet) : ZFSet -> ZFSet -> ZFSet :=
  match t, cont_dataP g0 kn cs G hcs s0 φ bf cdf vbs t with
  | tInd ic uc args, Some (existT c co) =>
    cu_compG co ic.(inductive_ind) uc w (cq0 g0 w c args) (cont_idx g0 w γ c args)
      (fun c' => vsB w (cont_b c args) (pushs (dec #|ce_doms c| c') γ))
      (fun c' => vsG w (cont_b c args) (pushs (dec #|ce_doms c| c') γ))
  | _, _ => fun _ _ => ∅
  end.

Lemma vc_acc w (hw : G w) γ t : contPb kn cs s0 φ bf cdf vbs t ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ t) (vcA w t) (vcB w t γ) (vcG w t γ).
Proof.
  intros hc. refine (cont_caseP g0 kn cs G hcs s0 φ bf cdf vbs (fun t => AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ t)
    (vcA w t) (vcB w t γ) (vcG w t γ)) t hc _).
  intros j0 uc args c co bs b hl eco hst hca. cbv beta.
  have hb := contb_atP_inner _ _ _ _ _ _ _ _ _ _ _ _ _ hst hca.
  unfold vcA, vcB, vcG, cont_dataP. cbv iota beta. rw eco. cbv iota beta. unfold cont_b. rw hst.
  exact (cfb_accP g0 kn mdecl cs G hGc hcs s0 φ bf cdf hg0 hGφ hbf hbsm hcf w γ j0 uc args c co bs b vbs hw hst hca (vsA w b)
    (fun c' => vsB w b (pushs (dec #|ce_doms c| c') γ)) (fun c' => vsG w b (pushs (dec #|ce_doms c| c') γ))
    (fun c' => vbs_acc w hw _ b hb) (fun c' X hX => vbs_small w hw X _ b hb hX)).
Qed.

Lemma vc_small w (hw : G w) X γ t : contPb kn cs s0 φ bf cdf vbs t -> AC.TSp (lvl w s0) X ->
  Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0).
Proof.
  intros hc hX. refine (cont_caseP g0 kn cs G hcs s0 φ bf cdf vbs (fun t => Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0)) t hc _).
  intros j0 uc args c co bs b hl eco hst hca. have hb := contb_atP_inner _ _ _ _ _ _ _ _ _ _ _ _ _ hst hca.
  exact (cfb_smallP g0 kn mdecl cs G hGc hcs s0 φ bf cdf hg0 hGφ hbf hbsm hcf w γ j0 uc args c co bs b vbs hw hst hca
    (fun c' X hX => vbs_small w hw X _ b hb hX) X hX).
Qed.

Lemma vcA_small w (hw : G w) t : contPb kn cs s0 φ bf cdf vbs t -> vcA w t ∈ 𝕍 (lvl w s0).
Proof.
  intros hc. refine (cont_caseP g0 kn cs G hcs s0 φ bf cdf vbs (fun t => vcA w t ∈ 𝕍 (lvl w s0)) t hc _).
  intros j0 uc args c co bs b hl eco hst hca. cbv beta.
  unfold vcA, cont_dataP. cbv iota beta. rw eco. cbv iota beta. unfold cont_b. rw hst.
  apply setProd_typing; [|exact (vsA_small w hw b)].
  apply (small_cast _ _ _ (cfb_lvl kn cs G s0 φ bf cdf hGφ w j0 uc args c bs b vbs hw hst hca)).
  exact (cc_hA (cfb_cc g0 kn cs G hGc hcs s0 φ bf cdf hGφ hbf hbsm hcf w (fun _ => ∅) j0 uc args c co bs b vbs hw hst hca)).
Qed.

End Ext.

(** Run 283: two strata of the extension class.  Stratum 0 has none;
    stratum 1 accepts a component whose walk reaches a registered
    container with a stratum-0 pair-field body ([vc_acc]/[vc_small] hold
    at any [γ]). *)
Definition ex0 : term -> option term := fun _ => None.
Definition eA0 : valuation -> term -> ZFSet := fun _ _ => ∅.
Definition eB0 : valuation -> term -> (nat -> ZFSet) -> ZFSet -> ZFSet := fun _ _ _ _ => ∅.
Definition eG0 : valuation -> term -> (nat -> ZFSet) -> ZFSet -> ZFSet -> ZFSet := fun _ _ _ _ _ => ∅.

Lemma hexacc0 w γ a a' : G w -> ex0 a = Some a' ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ a) (eA0 w a') (eB0 w a' γ) (eG0 w a' γ).
Proof. discriminate. Qed.
Lemma hexsmall0 w X γ a a' : G w -> ex0 a = Some a' -> AC.TSp (lvl w s0) X -> Qop g0 kn mdecl w X γ a ∈ 𝕍 (lvl w s0).
Proof. discriminate. Qed.
Lemma heA0 w a a' : G w -> ex0 a = Some a' -> eA0 w a' ∈ 𝕍 (lvl w s0).
Proof. discriminate. Qed.

Definition ex1 (a : term) : option term := stp (contPb kn cs s0 φ bf cdf (vbs (ex:=ex0))) a.
Definition eA1 w a : ZFSet := vcA (ex:=ex0) (exsA:=eA0) w a.
Definition eB1 w a γ : ZFSet -> ZFSet := vcB (ex:=ex0) (exsB:=eB0) (exsG:=eG0) w a γ.
Definition eG1 w a γ : ZFSet -> ZFSet -> ZFSet := vcG (ex:=ex0) (exsB:=eB0) (exsG:=eG0) w a γ.

Lemma ex1_P a a' : ex1 a = Some a' -> contPb kn cs s0 φ bf cdf (vbs (ex:=ex0)) a' = true.
Proof. unfold ex1, stp. intros e. exact (stepP_P kn mdecl cs s0 φ bf cdf cwalk tyf _ _ _ e). Qed.

Lemma hexacc1 w γ a a' : G w -> ex1 a = Some a' ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ a) (eA1 w a') (eB1 w a' γ) (eG1 w a' γ).
Proof.
  intros hw e. have hc := ex1_P a a' e.
  refine (acc_transfer _ _ _ _ _ _ (stepP_in g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hio htyf w hw γ _ a a' e) _).
  exact (vc_acc (ex:=ex0) (exsA:=eA0) (exsB:=eB0) (exsG:=eG0) (hexacc:=hexacc0) (hexsmall:=hexsmall0) w hw γ a' hc).
Qed.

Lemma hexsmall1 w X γ a a' : G w -> ex1 a = Some a' -> AC.TSp (lvl w s0) X -> Qop g0 kn mdecl w X γ a ∈ 𝕍 (lvl w s0).
Proof.
  intros hw e hX. have hc := ex1_P a a' e. refine (sub_small _ _ _ _ _).
  1:{ intros x hx. exact (fstS (stepP_in g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hio htyf w hw γ _ a a' e X hX x hx)). }
  exact (vc_small (ex:=ex0) w hw X γ a' hc hX).
Qed.

Lemma heA1 w a a' : G w -> ex1 a = Some a' -> eA1 w a' ∈ 𝕍 (lvl w s0).
Proof. intros hw e. exact (vcA_small (ex:=ex0) (exsA:=eA0) (heA:=heA0) w hw a' (ex1_P a a' e)). Qed.

(** ** Fields accepted with pair data *)
Definition vf0 (t : term) : bool := if (vb (ex:=ex1)) t then true else contPb kn cs s0 φ bf cdf (vbs (ex:=ex1)) t.

(** Run 274: one walk for both field classes (the run-273 version walked
    twice, once for [field0b] and once for [vf0]). *)
Definition vP (t : term) : bool := if fz t then true else vf0 t.

Definition vfield_okb (t : term) : bool := match stp vP t with Some _ => true | None => false end.

Definition vd (t : term) : term := match stp vP t with Some t' => t' | None => t end.

Definition xA0 w t : ZFSet := if (vb (ex:=ex1)) t then (vA (ex:=ex1) (exsA:=eA1)) w t else (vcA (ex:=ex1) (exsA:=eA1)) w t.
Definition xB0 w t γ : ZFSet -> ZFSet := if (vb (ex:=ex1)) t then (vB (ex:=ex1) (exsB:=eB1)) w t γ else (vcB (ex:=ex1) (exsB:=eB1) (exsG:=eG1)) w t γ.
Definition xG0 w t γ : ZFSet -> ZFSet -> ZFSet := if (vb (ex:=ex1)) t then (vG (ex:=ex1) (exsG:=eG1)) w t γ else (vcG (ex:=ex1) (exsB:=eB1) (exsG:=eG1)) w t γ.

Definition xA w t : ZFSet := if fz (vd t) then fA g0 kn mdecl cs G hcs s0 φ bf cdf cwalk tyf w (vd t) else xA0 w (vd t).
Definition xB w t γ : ZFSet -> ZFSet :=
  if fz (vd t) then fB g0 kn mdecl cs G hcs s0 φ bf cdf cwalk tyf w (vd t) γ else xB0 w (vd t) γ.
Definition xG w t γ : ZFSet -> ZFSet -> ZFSet :=
  if fz (vd t) then fG g0 kn mdecl cs G hcs s0 φ bf cdf cwalk tyf w (vd t) γ else xG0 w (vd t) γ.

Lemma vf0_acc w (hw : G w) γ t : vf0 t ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ t) (xA0 w t) (xB0 w t γ) (xG0 w t γ).
Proof.
  unfold vf0, xA0, xB0, xG0. destruct ((vb (ex:=ex1)) t) eqn:hv; [intros _; exact ((vb_acc (ex:=ex1) (exsA:=eA1) (exsB:=eB1) (exsG:=eG1) (hexacc:=hexacc1) (hexsmall:=hexsmall1)) w hw γ t hv)|].
  exact ((vc_acc (ex:=ex1) (exsA:=eA1) (exsB:=eB1) (exsG:=eG1) (hexacc:=hexacc1) (hexsmall:=hexsmall1)) w hw γ t).
Qed.

Lemma vf0_small w (hw : G w) X γ t : vf0 t -> AC.TSp (lvl w s0) X -> Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0).
Proof.
  unfold vf0. destruct ((vb (ex:=ex1)) t) eqn:hv; [intros _ hX; exact ((vb_small (ex:=ex1)) w hw X γ t hv hX)|].
  exact ((vc_small (ex:=ex1)) w hw X γ t).
Qed.

Lemma xA0_small w (hw : G w) t : vf0 t -> xA0 w t ∈ 𝕍 (lvl w s0).
Proof.
  unfold vf0, xA0. destruct ((vb (ex:=ex1)) t) eqn:hv; [intros _; exact ((vA_small (ex:=ex1) (exsA:=eA1) (heA:=heA1)) w hw t)|]. exact ((vcA_small (ex:=ex1) (exsA:=eA1) (heA:=heA1)) w hw t).
Qed.

Lemma vd_spec t : vfield_okb t -> vP (vd t) = true /\ stp vP t = Some (vd t).
Proof.
  unfold vfield_okb, vd. destruct (stp vP t) as [t'|] eqn:hs; [|discriminate]. intros _.
  split; [exact (stepP_P kn mdecl cs s0 φ bf cdf cwalk tyf _ _ _ hs)|reflexivity].
Qed.

Lemma field0_okb u : fz u = true -> field_okb kn mdecl cs s0 φ bf cdf cwalk tyf u = true.
Proof. intros h. unfold field_okb. unfold fz in h. rw h. reflexivity. Qed.

Lemma vfield_acc w (hw : G w) γ t : vfield_okb t ->
  AC.AccR (lvl w s0) (fun X => Qop g0 kn mdecl w X γ t) (xA w t) (xB w t γ) (xG w t γ).
Proof.
  intros h. destruct (vd_spec t h) as [h0 e]. unfold xA, xB, xG.
  refine (acc_transfer _ _ _ _ _ _ (stepP_in g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hio htyf w hw γ _ t _ e) _).
  unfold vP in h0. destruct (fz (vd t)) eqn:hf.
  - exact (field_acc g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hio htyf w hw γ _ (field0_okb _ hf)).
  - exact (vf0_acc w hw γ _ h0).
Qed.

Lemma vfield_small w (hw : G w) X γ t : vfield_okb t -> AC.TSp (lvl w s0) X ->
  (forall m, γ m ∈ 𝕍 (lvl w s0)) -> Qop g0 kn mdecl w X γ t ∈ 𝕍 (lvl w s0).
Proof.
  intros h hX hγ. destruct (vd_spec t h) as [h0 e].
  refine (sub_small _ _ _ _ _).
  1:{ intros x hx. exact (fstS (stepP_in g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hio htyf w hw γ _ t _ e X hX x hx)). }
  unfold vP in h0. destruct (fz (vd t)) eqn:hf.
  - exact (field_small g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hg0 hGφ hbf hbsm hcf hcb hio htyf w hw X γ _ (field0_okb _ hf) hX hγ).
  - exact (vf0_small w hw X γ _ h0 hX).
Qed.

Lemma xA_small w (hw : G w) t : vfield_okb t -> xA w t ∈ 𝕍 (lvl w s0).
Proof.
  intros h. unfold xA. destruct (fz (vd t)) eqn:hf.
  - exact (fA_small g0 kn mdecl cs G hGc hcs s0 φ bf cdf cwalk tyf hGφ hbf hbsm hcf w hw _).
  - destruct (vd_spec t h) as [h0 _]. unfold vP in h0. rw hf in h0. exact (xA0_small w hw _ h0).
Qed.

End VBlock.
End ModelPairField.
