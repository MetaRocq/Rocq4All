(** * Dependent-pair view (run 274)

    Beside [pair_view] (ModelPairField.v): a one-constructor, two-parameter
    block [Ind (A : Type sA) (P : A -> Type sB) := c (x : A) (p : P x)],
    i.e. the shape of [sigT].  [sig_char] characterises its values as the
    tagged pairs [pval y1 y2] with [y1 ∈ a] and [y2 ∈ app b y1]. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config UnivConstraintType Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICUnivSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelContAuto ModelConstSmall ModelPCUICLemmas ModelSatClos ModelNestedAuto ModelContKind ModelContRedex.

Module ModelSigView (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelContRedex.ModelContRedex Z C.
Import L.
Set Default Goal Selector "!".

(** Moved here from ModelPairField (run 275), shared by the pair and
    dependent-pair views. *)
Lemma eqS_nat_elim' (n m : nat) (Q : SProp) : n ≡ m -> (n = m -> Q) -> Q.
Proof.
  intros e h. destruct (Nat.eq_dec n m) as [e'|ne]; [exact (h e')|].
  have hb := transpS (fun x => if Nat.eqb n x then TrueS else FalseS) e
               ltac:(cbn; rw Nat.eqb_refl; exact ttS).
  cbn in hb. destruct (Nat.eqb n m) eqn:E; [apply Nat.eqb_eq in E; exact (h E)|destruct hb].
Qed.

Definition pval (y1 y2 : ZFSet) : ZFSet := ⟨ tag 0 ; enc [y1; y2] ⟩.

Definition pdec (x : ZFSet) : ZFSet := ⟨ nth 0 (dec 2 (psnd x)) ∅ ; nth 1 (dec 2 (psnd x)) ∅ ⟩.

Lemma pdec_pval a b : pdec (pval a b) ≡ ⟨ a ; b ⟩.
Proof.
  unfold pdec, pval.
  refine (trans (fequal (fun z => ⟨ nth 0 (dec 2 z) ∅ ; nth 1 (dec 2 z) ∅ ⟩) (psnd_pair _ _)) _).
  exact (fequal (fun l => ⟨ nth 0 l ∅ ; nth 1 l ∅ ⟩) (dec_enc [a; b])).
Qed.

Lemma acc_img2 n (P : SProp) (F0 F : (ZFSet -> ZFSet) -> ZFSet) e d A B g :
  (forall X, AC.TSp n X -> forall y, y ∈ F X ↔ (P ∧ exS ZFSet (fun x => x ∈ F0 X ∧ y ≡ e x))) ->
  (forall X, AC.TSp n X -> forall x, x ∈ F0 X -> d (e x) ≡ x) ->
  AC.AccR n F0 A B g -> AC.AccR n F A (fun y => B (d y)) (fun y => g (d y)).
Proof.
  intros hc hd h X hX y hy. destruct (fstS (hc X hX y) hy) as [hP [x [hx ey]]].
  have edx : d y ≡ x := trans (fequal d ey) (hd X hX x hx).
  destruct (h X hX x hx) as [a1 [a2 a3]].
  split; [exact (transpS (fun z => B z ⊂ A) (sym edx) a1)|split].
  - exact (transpS (fun z => forall b, b ∈ B z -> AC.InT X (g z b)) (sym edx) a2).
  - intros X' hX' hb. have hb' := transpS (fun z => forall b, b ∈ B z -> AC.InT X' (g z b)) edx hb.
    apply (sndS (hc X' hX' y)). split; [exact hP|]. exists x. exact (mkAndS (a3 X' hX' hb') ey).
Qed.


(** Run 275: the image of a dependent pair whose first component ranges
    over a hole-free set [C] and whose second component is read at the
    first ([acc_sig_free] then [acc_img2]); the data of the second
    component are uniform in [A]. *)
Lemma acc_sigimg n (P : SProp) (C : ZFSet) (F2 : ZFSet -> (ZFSet -> ZFSet) -> ZFSet) (F : (ZFSet -> ZFSet) -> ZFSet)
    A (B2 : ZFSet -> ZFSet -> ZFSet) (g2 : ZFSet -> ZFSet -> ZFSet -> ZFSet) :
  (forall X, AC.TSp n X -> forall y, y ∈ F X ↔
     (P ∧ exS ZFSet (fun y1 => exS ZFSet (fun y2 => y1 ∈ C ∧ y2 ∈ F2 y1 X ∧ y ≡ pval y1 y2)))) ->
  (forall c, c ∈ C -> AC.AccR n (F2 c) A (B2 c) (g2 c)) ->
  AC.AccR n F A (fun y => B2 (pfst (pdec y)) (psnd (pdec y))) (fun y b => g2 (pfst (pdec y)) (psnd (pdec y)) b).
Proof.
  intros hc h2.
  refine (acc_img2 n P (fun X => AC.dpairs C (fun c => F2 c X)) F (fun x => pval (pfst x) (psnd x)) pdec _ _ _ _ _
    (AC.acc_sig_free n C F2 A B2 g2 h2)).
  - intros X hX y. split.
    + intros hy. destruct (fstS (hc X hX y) hy) as [hP [y1 [y2 [hy1 [hy2 ey]]]]].
      split; [exact hP|]. exists ⟨ y1 ; y2 ⟩. split.
      * exact (AC.dpairs_intro _ _ _ _ hy1 hy2).
      * refine (trans ey _). exact (sym (fequal2 pval (pfst_pair _ _) (psnd_pair _ _))).
    + intros [hP [x [hx ey]]]. destruct (AC.dpairs_eta _ _ _ hx) as [h1 [h2' _]].
      apply (sndS (hc X hX y)). split; [exact hP|]. exists (pfst x). exists (psnd x).
      exact (mkAndS h1 (mkAndS h2' ey)).
  - intros X hX x hx. destruct (AC.dpairs_eta _ _ _ hx) as [_ [_ ex]].
    exact (trans (pdec_pval _ _) (sym ex)).
Qed.

Definition sig_view (md : mutual_inductive_body) : option (sort * sort * sort * sort * one_inductive_body) :=
  match md.(ind_params), md.(ind_bodies) with
  | [pB; pA], [idecl] =>
    match pA.(decl_body), pB.(decl_body), pA.(decl_type), pB.(decl_type) with
    | None, None, tSort sA, tProd _ s1 s2 (tRel 0) (tSort sB) =>
      match idecl.(ind_indices), idecl.(ind_projs), idecl.(ind_ctors) with
      | [], [], [cdecl] =>
        match cdecl.(cstr_args), cdecl.(cstr_indices) with
        | [cb; ca], [] =>
          match ca.(decl_body), cb.(decl_body), ca.(decl_type), cb.(decl_type) with
          | None, None, tRel 1, tApp _ _ sP _ _ (tRel 1) (tRel 0) =>
            if (md.(ind_npars) =? 2) && negb (Sort.is_propositional idecl.(ind_sort))
               && negb (Sort.is_propositional s2) && negb (Sort.is_propositional sP)
            then Some (sA, s1, s2, sB, idecl) else None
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

Definition sig_body (u : Instance.t) (w : valuation) (sA s1 s2 sB : sort) (a b x : ZFSet) : SProp :=
  ((a ∈ interp_sort (subst_instance_valuation u w) sA ∧
    b ∈ setPi (lvl (subst_instance_valuation u w) (Sort.sort_of_product s1 s2)) a
          (fun _ => interp_sort (subst_instance_valuation u w) sB)) ∧
   exS ZFSet (fun y1 => exS ZFSet (fun y2 => y1 ∈ a ∧ y2 ∈ app b y1 ∧ x ≡ pval y1 y2))).

Definition sig_sem (Q : ZFSet) (u : Instance.t) (w : valuation) (sA s1 s2 sB : sort) (a b : ZFSet) : SProp :=
  forall x, x ∈ Q ↔ sig_body u w sA s1 s2 sB a b x.

Lemma sig_view_inv md sA s1 s2 sB idecl : sig_view md = Some (sA, s1, s2, sB, idecl) ->
  [/\ md.(ind_bodies) = [idecl], md.(ind_npars) = 2,
     exists dA dB na, ptel md = [dA; dB] /\ dA.(decl_body) = None /\ dA.(decl_type) = tSort sA /\
       dB.(decl_body) = None /\ dB.(decl_type) = tProd na s1 s2 (tRel 0) (tSort sB),
     [/\ idecl.(ind_projs) = [], Sort.is_propositional idecl.(ind_sort) = false &
         Sort.is_propositional s2 = false] &
     exists cdecl d1 d2 na' sa sP A' B', idecl.(ind_ctors) = [cdecl] /\ cdecl.(cstr_indices) = [] /\
       ctel cdecl = [d1; d2] /\ d1.(decl_body) = None /\ d1.(decl_type) = tRel 1 /\
       d2.(decl_body) = None /\ d2.(decl_type) = tApp na' sa sP A' B' (tRel 1) (tRel 0) /\
       Sort.is_propositional sP = false].
Proof.
  unfold sig_view, ptel, ctel.
  destruct (ind_params md) as [|pB [|pA [|]]]; try discriminate.
  destruct (ind_bodies md) as [|idecl' [|]]; try discriminate.
  destruct (decl_body pA) eqn:hbA; try discriminate. destruct (decl_body pB) eqn:hbB; try discriminate.
  destruct (decl_type pA) eqn:htA; try discriminate. destruct (decl_type pB) eqn:htB; try discriminate.
  match goal with |- context [match ?X with tRel _ => _ | _ => _ end] => destruct X eqn:hd; try discriminate end.
  all: try discriminate.
  match goal with n : nat |- context [match ?n with 0 => _ | S _ => _ end] => destruct n; try discriminate end.
  all: try discriminate.
  match goal with |- context [match ?X with tSort _ => _ | _ => _ end] => destruct X eqn:hs; try discriminate end.
  all: try discriminate.
  destruct (ind_indices idecl') as [|]; try discriminate.
  destruct (ind_projs idecl') as [|] eqn:hpj; try discriminate.
  destruct (ind_ctors idecl') as [|cdecl [|]] eqn:hct; try discriminate.
  destruct (cstr_args cdecl) as [|cb [|ca [|]]] eqn:hca; try discriminate.
  destruct (cstr_indices cdecl) as [|] eqn:hci; try discriminate.
  destruct (decl_body ca) eqn:hb1; try discriminate. destruct (decl_body cb) eqn:hb2; try discriminate.
  destruct (decl_type ca) eqn:ht1; try discriminate. destruct n as [|[|]]; try discriminate.
  destruct (decl_type cb) eqn:ht2.
  all: try (let e := fresh in intros e; discriminate e).
  match type of ht2 with _ = tApp _ _ _ _ _ ?X _ => destruct X end.
  all: try (let e := fresh in intros e; discriminate e).
  match type of ht2 with _ = tApp _ _ _ _ _ (tRel ?n) _ => destruct n as [|[|]] end.
  all: try (let e := fresh in intros e; discriminate e).
  match type of ht2 with _ = tApp _ _ _ _ _ _ ?Y => destruct Y end.
  all: try (let e := fresh in intros e; discriminate e).
  match type of ht2 with _ = tApp _ _ _ _ _ _ (tRel ?m) => destruct m end.
  all: try (let e := fresh in intros e; discriminate e).
  destruct (ind_npars md =? 2) eqn:hn; try discriminate.
  destruct (Sort.is_propositional (ind_sort idecl')) eqn:hp; cbn; try discriminate.
  match goal with |- (if ~~ ?a && ~~ ?b then _ else _) = _ -> _ =>
    destruct a eqn:hp2; destruct b eqn:hp3 end; cbn; try discriminate.
  intros e. injection e as <- <- <- <- <-. apply Nat.eqb_eq in hn.
  split; [reflexivity|exact hn| |split; assumption|].
  - eexists pA, pB, _. cbn. repeat split; try eassumption; try (rw htB; reflexivity).
  - eexists cdecl, ca, cb, _, _, _, _, _. cbn. rw hca. cbn. repeat split; try eassumption; try (rw ht2; reflexivity).
Qed.

Lemma sig_char g md sA s1 s2 sB idecl u w a b x : sig_view md = Some (sA, s1, s2, sB, idecl) ->
  x ∈ { x ϵ ind_sem g md idecl u w [a; b] ∣ pars_fit g md (subst_instance_valuation u w) [a; b] ∧ projs_ok idecl x } ↔
  sig_body u w sA s1 s2 sB a b x.
Proof.
  intros hv. destruct (sig_view_inv _ _ _ _ _ _ hv) as [hb hn [dA [dB [na [hpt [hbA [htA [hbB htB]]]]]]] [hpj hp hs2]
    [cdecl [d1 [d2 [na' [sa [sP [A' [B' [hct [hci [hcl [hb1 [ht1 [hb2 [ht2 hsP]]]]]]]]]]]]]]]].
  unfold sig_body.
  assert (hpf : pars_fit g md (subst_instance_valuation u w) [a; b] ↔
    (a ∈ interp_sort (subst_instance_valuation u w) sA ∧
     b ∈ setPi (lvl (subst_instance_valuation u w) (Sort.sort_of_product s1 s2)) a
          (fun _ => interp_sort (subst_instance_valuation u w) sB))).
  { unfold pars_fit. rw hn hpt. cbn. rw hbA hbB htA htB. cbn. rw hs2. cbn. split.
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
    unfold penv in hs. rw hcl hpt in hs. cbn in hs. rw hbA hbB hb1 hb2 ht1 ht2 in hs. cbn in hs. rw hsP in hs.
    destruct hs as [h1 [h2 _]].
    exists y1. exists y2. split; [exact h1|split; [exact h2|]].
    unfold ctor_val in ex. rw hp in ex. exact ex.
  - intros [hpa [y1 [y2 [h1 [h2 ex]]]]].
    apply ZFincomp. split; [|split; [exact (sndS hpf hpa)|]].
    + rw hsplit. refine (transpS (fun z => z ∈ _) (sym ex) _).
      have e := ind_sem_intro g md idecl 0 u w [a; b] [] [y1; y2] ltac:(by rw hn).
      unfold ctor_sem in e. rw hn in e. cbn in e. unfold ctor_val in e. rw hp in e. apply e.
      unfold ctor_fits. rw hct. cbn. split; [rw hca; reflexivity|split].
      * unfold penv. rw hcl hpt. cbn. rw hbA hbB hb1 hb2 ht1 ht2. cbn. rw hsP. exact (mkAndS h1 (mkAndS h2 ttS)).
      * unfold cindices. rw hci. reflexivity.
    + unfold projs_ok. rw hp hpj. intros [|i] pdecl hi; discriminate.
Qed.

Definition sigv (kn : kername) (md : mutual_inductive_body) :=
  if block_noocc kn md then sig_view md else None.

Lemma bf_of_sig decls kn md sA s1 s2 sB idecl u w a b : bf_of decls kn = Some md ->
  sigv kn md = Some (sA, s1, s2, sB, idecl) ->
  sig_sem ((genv_of decls).(g_ind) (mkInd kn 0) u w [a; b]) u w sA s1 s2 sB a b.
Proof.
  unfold bf_of. induction decls as [|[kn' [cb|md']] rest IH]; cbn; try discriminate.
  - destruct (kn == kn'); [discriminate|exact IH].
  - unfold ind_of. cbn. destruct (kn == kn') eqn:e; [|exact IH].
    apply eqb_eq in e. subst kn'. intros h hv. injection h as e'. subst md'.
    unfold sigv in hv. destruct (block_noocc kn md) eqn:hn; [|discriminate].
    destruct (sig_view_inv _ _ _ _ _ _ hv) as [hb _ _ _ _]. rw hb. cbn.
    intros x. exact (sig_char _ _ _ _ _ _ _ _ _ _ _ x hv).
Qed.

End ModelSigView.
