(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config UnivConstraintType Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICUnivSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ZFLibrary ModelSets ModelContAuto ModelNestedAuto ModelContRedex ModelTupleField ModelNestJoin ModelVirtualMember.

(** * The fibre transport of a nested block through its virtual member (run 287)

    For a single-body block [md] whose parameter [p1] is read as the
    virtual member of [vmd kn p1 md] ([ModelVirtualMember]), the least
    tuple of the block at the arguments [l] with [nth p1 l = lamN Ds (F ∘ enc)]
    is the least tuple of the tagged join [Θt F] ([ModelNestJoin]) at the
    code with [p1] replaced by a constant [D] ([vnest_eq]): two
    [mu_least] arguments with [vblock_id]. *)

Module ModelVirtualNest (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelVirtualMember.ModelVirtualMember Z C.
Module NJ := ModelNestJoin.ModelNestJoin Z.
Import AC.L.

(** The arguments of a code in the operator of a block have the length
    of a constructor's parameters and indices. *)
Lemma QΦ_len g0 kn md Gp w X l x ni :
  (forall j idecl cdecl, nth_error md.(ind_bodies) j = Some idecl -> In cdecl idecl.(ind_ctors) ->
     #|cdecl.(cstr_indices)| = ni) ->
  x ∈ QΦ g0 kn md Gp w X (AC.fcode 0 l) -> #|l| ≡ md.(ind_npars) + ni.
Proof.
  intros hi hx. unfold QΦ, mapi in hx. apply AC.in_union_list_mapi_inv in hx. destruct hx as [j hx].
  unfold AC.at_nth in hx. destruct (nth_error md.(ind_bodies) j) as [idecl|] eqn:hj; [|destruct hx].
  apply ZFincomp in hx. destruct hx as [hx _]. apply AC.in_tagsum in hx. destruct hx as [k hx].
  unfold AC.at_nth in hx. destruct (nth_error idecl.(ind_ctors) k) as [cdecl|] eqn:hk; [|destruct hx].
  destruct hx as [_ [hx _]]. apply ZFincomp in hx. destruct hx as [_ [he _]].
  unfold qargs in he. unfold AC.fcode in he. apply (transpS (fun s => s ≡ _) (psnd_pair _ _)) in he.
  apply (transpS (fun s => enc l ≡ enc (dec _ s)) (psnd_pair _ _)) in he.
  have e := AC.enc_inj_any _ _ he.
  rw -(hi j idecl cdecl hj (nth_error_In _ _ hk)).
  have e' := fequal (@List.length ZFSet) e. cbn in e'. rw qdec_len in e'.
  exact e'.
Qed.

Lemma lamN_ext_in Ds f f' : (forall l, inDs Ds l -> f l ≡ f' l) -> lamN Ds f ≡ lamN Ds f'.
Proof.
  induction Ds as [|D0 Ds IH] in f, f' |- *; cbn; intros h; [exact (h [] ttS)|].
  apply lam_ext; [reflexivity|]. intros a ha. apply IH. intros l hl. apply h. split; [exact ha|exact hl].
Qed.

Lemma inDs_len Ds l : inDs Ds l -> #|l| ≡ #|Ds|.
Proof.
  induction Ds as [|D0 Ds IH] in l |- *; destruct l as [|a l]; cbn; intros h; [reflexivity|destruct h|destruct h|].
  exact (fequal S (IH l (sndS h))).
Qed.

Lemma vlist_eqS_nth (l l' : list ZFSet) : #|l| = #|l'| -> (forall i, nth i l ∅ ≡ nth i l' ∅) -> l ≡ l'.
Proof.
  induction l as [|a l IH] in l' |- *; destruct l' as [|a' l']; cbn; intros hl h; try discriminate; [reflexivity|].
  exact (fequal2 (@cons ZFSet) (h 0) (IH l' ltac:(lia) (fun i => h (S i)))).
Qed.

Lemma vnth_setq_rec p1 D l k i : i < #|l| ->
  nth i (mapi_rec (fun i x => if i == p1 then D else x) l k) ∅ = if k + i == p1 then D else nth i l ∅.
Proof.
  induction l as [|a l IH] in k, i |- *; cbn; intros hi; [lia|].
  destruct i as [|i]; [now rw Nat.add_0_r|]. rw (IH (S k) i ltac:(lia)). now rw Nat.add_succ_r.
Qed.

Lemma setq_inj p1 D l l' : setq p1 D l ≡ setq p1 D l' -> nth p1 l ∅ ≡ nth p1 l' ∅ -> l ≡ l'.
Proof.
  intros e hp. have hl := nat_eqS_eq _ _ (fequal (@List.length ZFSet) e). rw !setq_len in hl.
  apply vlist_eqS_nth; [exact hl|]. intros i. destruct (Nat.lt_ge_cases i #|l|) as [hi|hi].
  - have ei := fequal (fun l => nth i l ∅) e. cbn beta in ei. unfold setq, mapi in ei.
    rw (vnth_setq_rec p1 D l 0 i hi) in ei. rw (vnth_setq_rec p1 D l' 0 i ltac:(lia)) in ei. cbn in ei.
    destruct (i == p1) eqn:hi1; [|exact ei]. apply eqb_eq in hi1. subst i. exact hp.
  - rw !nth_overflow; [lia|lia|reflexivity].
Qed.

Definition vDom (Ds : list ZFSet) (e : ZFSet) : SProp := exS (list ZFSet) (fun l => e ≡ enc l ∧ inDs Ds l).


Lemma vn_npars kn p1 md b : ind_bodies md = [b] -> ind_npars (vmd kn p1 md) = ind_npars md.
Proof. intros hb. destruct md as [? ? ? ? bodies ? ?]. cbn in hb. subst bodies. destruct b. reflexivity. Qed.

Lemma vn_shape kn p1 md b : ind_bodies md = [b] -> exists b' b'', ind_bodies (vmd kn p1 md) = [b'; b''] /\
  ind_ctors b' = map (vctor kn p1 md) (ind_ctors b) /\ ind_ctors b'' = [].
Proof.
  intros hb. destruct md as [fin np' npr pars bodies univ var]. cbn in hb. subst bodies.
  destruct b as [nm idx so ty tys ke ctors prj rel]. cbn. do 2 eexists. split; [reflexivity|split; reflexivity].
Qed.

(** Run 287 T3: the inner operator of the tagged nest, per container [F]. *)
Lemma vJt_mono DomC F Y Y' : AC.tle Y Y' -> AC.tle (NJ.Jt DomC F Y) (NJ.Jt DomC F Y').
Proof.
  intros hle c x hx. unfold NJ.Jt in *. apply AC.L.inSetUnion in hx. apply AC.L.inSetUnion.
  destruct hx as [hx|hx]; [left|right]; apply ZFincomp in hx; apply ZFincomp; destruct hx as [h1 h2];
    split; [exact (hle _ _ h1)|exact h2|exact h1|exact h2].
Qed.

Lemma vnest_inner n Ψ DomC A B g F (hacc : AC.AccC n Ψ A B g) (hA : A ∈ 𝕍 n) (hm : AC.Maps n Ψ)
  (hF : AC.TSp n F) :
  AC.Maps n (NJ.Θt Ψ DomC F) ∧ AC.Mono n (NJ.Θt Ψ DomC F) ∧ AC.TSp n (AC.mu n (NJ.Θt Ψ DomC F)).
Proof.
  split; [|split].
  - intros Y hY. exact (hm _ (NJ.Jt_small n DomC F Y hF hY)).
  - intros Y Y' hY hY' hle. apply (AC.AccC_mono n Ψ A B g hacc).
    + exact (NJ.Jt_small n DomC F Y hF hY).
    + exact (NJ.Jt_small n DomC F Y' hF hY').
    + exact (vJt_mono DomC F Y Y' hle).
  - destruct (NJ.nest_tag_acc n Ψ DomC A B g hacc hA hm) as [_ [_ [hM _]]]. exact (hM F hF).
Qed.

(** Run 287 T4 (first part): a container whose fibres are fibres of the
    tagged nest, at an index code independent of the container. *)
Lemma AccR_ext_on n F F' A B g : (forall X, AC.TSp n X -> F X ≡ F' X) ->
  AC.AccR n F A B g -> AC.AccR n F' A B g.
Proof.
  intros eF h X hX x hx. destruct (h X hX x (transpS (fun s => x ∈ s) (sym (eF X hX)) hx)) as [h1 [h2 h3]].
  split; [exact h1|split; [exact h2|]]. intros X' hX' hb. exact (transpS (fun s => x ∈ s) (eF X' hX') (h3 X' hX' hb)).
Qed.

Definition vnest_ccomp n Ψ DomC A' B' g' (C : list ZFSet -> ZFSet) (mk : (ZFSet -> ZFSet) -> list ZFSet -> list ZFSet)
  (code : list ZFSet -> ZFSet) (hA' : A' ∈ 𝕍 n)
  (hacc' : AC.AccC n (fun F => AC.mu n (NJ.Θt Ψ DomC F)) A' B' g')
  (hsm : forall F, AC.TSp n F -> AC.TSp n (AC.mu n (NJ.Θt Ψ DomC F)))
  (heq : forall F idx, AC.TSp n F -> C (mk F idx) ≡ AC.mu n (NJ.Θt Ψ DomC F) (code idx)) : ccomp n C mk :=
  {| cc_A := A'; cc_hA := hA'; cc_B := fun idx => B' (code idx); cc_g := fun idx => g' (code idx);
     cc_acc := fun idx => AccR_ext_on n _ _ _ _ _ (fun F hF => sym (heq F idx hF)) (hacc' (code idx));
     cc_small := fun F idx hF => transpS (fun s => s ∈ 𝕍 n) (sym (heq F idx hF)) (hsm F hF (code idx)) |}.

(** The same, from the access data of the operator [Ψ]
    ([NJ.nest_tag_acc]). *)
Definition vnest_ccomp_of n Ψ DomC A B g (hacc : AC.AccC n Ψ A B g) (hA : A ∈ 𝕍 n) (hm : AC.Maps n Ψ)
  (C : list ZFSet -> ZFSet) mk code
  (heq : forall F idx, AC.TSp n F -> C (mk F idx) ≡ AC.mu n (NJ.Θt Ψ DomC F) (code idx)) : ccomp n C mk :=
  vnest_ccomp n Ψ DomC _ _ _ C mk code
    (fstS (sndS (sndS (sndS (NJ.nest_tag_acc n Ψ DomC A B g hacc hA hm)))))
    (fstS (NJ.nest_tag_acc n Ψ DomC A B g hacc hA hm))
    (fun F hF => sndS (sndS (vnest_inner n Ψ DomC A B g F hacc hA hm hF))) heq.

(** Run 288: [insF] list facts. *)
Lemma insF_len p1 X idx : p1 <= #|idx| -> #|insF p1 X idx| = S #|idx|.
Proof. intros h. unfold insF. rewrite length_app length_firstn. cbn [length]. rewrite length_skipn. lia. Qed.

Lemma insF_len_lt p1 X idx : #|idx| < p1 -> #|insF p1 X idx| = S #|idx|.
Proof. intros h. unfold insF. rewrite length_app length_firstn. cbn [length]. rewrite length_skipn. lia. Qed.

Lemma nth_insF_eq p1 X idx : p1 <= #|idx| -> nth p1 (insF p1 X idx) ∅ = X.
Proof.
  intros h. unfold insF. rewrite app_nth2; rewrite length_firstn; [lia|].
  replace (p1 - Nat.min p1 #|idx|) with 0 by lia. reflexivity.
Qed.

Lemma nth_insF_ne p1 X Y idx i : p1 <= #|idx| -> i <> p1 -> nth i (insF p1 X idx) ∅ = nth i (insF p1 Y idx) ∅.
Proof.
  intros h hi. unfold insF. destruct (Nat.lt_ge_cases i p1) as [hl|hg].
  - rewrite !app_nth1; rewrite ?length_firstn; try lia. reflexivity.
  - rewrite !app_nth2; rewrite ?length_firstn; try lia.
    destruct (i - Nat.min p1 #|idx|) eqn:e; [lia|reflexivity].
Qed.

Lemma setq_insF p1 D X idx : p1 <= #|idx| -> setq p1 D (insF p1 X idx) = insF p1 D idx.
Proof.
  intros h. apply (nth_ext _ _ ∅ ∅).
  - rewrite setq_len !insF_len; lia.
  - intros i hi. rewrite setq_len insF_len in hi; [lia|].
    unfold setq, mapi. rewrite (vnth_setq_rec p1 D _ 0 i); [rewrite insF_len; lia|]. cbn [Nat.add].
    destruct (eqb_spec i p1) as [->|hne].
    + symmetry. exact (nth_insF_eq p1 D idx h).
    + exact (nth_insF_ne p1 X D idx i h hne).
Qed.

Section VNest.
Context (g0 : genv) (kn : kername) (p1 : nat) (md : mutual_inductive_body) (b : one_inductive_body)
  (hb : md.(ind_bodies) = [b]) (hp1 : p1 < md.(ind_npars)) (w : valuation) (n : nat)
  (F : ZFSet -> ZFSet) (Ds : list ZFSet) (D : ZFSet) (Gp Gp' : valuation -> list ZFSet -> SProp).

Let PT := vptype p1 md.
Let Fg := lamN Ds (fun l => F (enc l)).
Let Ψ := QΦ g0 kn (vmd kn p1 md) Gp' w.
Let Φ := QΦ g0 kn md Gp w.
Let Θ := NJ.Θt Ψ (vDom Ds) F.
Let M := AC.mu n Θ.
Let N := AC.mu n Φ.

Lemma vJt1 Y l : #|l| = #|Ds| -> NJ.Jt (vDom Ds) F Y (AC.fcode 1 l) ≡ appN Fg l.
Proof.
  intros hl. apply ZFext; intros z hz.
  - unfold NJ.Jt in hz. apply AC.L.inSetUnion in hz. destruct hz as [hz|hz].
    + apply ZFincomp in hz. destruct hz as [_ e]. unfold AC.fcode in e.
      destruct (NJ.tag10 (trans (sym (pfst_pair _ _)) e)).
    + apply ZFincomp in hz. destruct hz as [hz [_ hD]]. unfold AC.fcode in hz, hD.
      apply (transpS (fun s => z ∈ F s) (psnd_pair _ _)) in hz.
      apply (transpS (vDom Ds) (psnd_pair _ _)) in hD. destruct hD as [l' [e hin]].
      destruct (AC.enc_inj_any _ _ e).
      exact (transpS (fun s => z ∈ s) (sym (appN_lamN Ds _ l hin)) hz).
  - destruct (in_appN_lamN Ds _ l z hl hz) as [hin hz']. unfold NJ.Jt. apply AC.L.inSetUnion. right.
    apply ZFincomp. unfold AC.fcode. split; [|split].
    + exact (transpS (fun s => z ∈ F s) (sym (psnd_pair _ _)) hz').
    + exact (fequal (fun s => ⟨ tag 1 ; s ⟩) (sym (psnd_pair _ _))).
    + refine (transpS (vDom Ds) (sym (psnd_pair _ _)) _). exists l. split; [reflexivity|exact hin].
Qed.

Lemma vJt0 Y l : NJ.Jt (vDom Ds) F Y (AC.fcode 0 l) ≡ Y (AC.fcode 0 l).
Proof.
  apply ZFext; intros z hz.
  - unfold NJ.Jt in hz. apply AC.L.inSetUnion in hz. destruct hz as [hz|hz].
    + apply ZFincomp in hz. exact (fstS hz).
    + apply ZFincomp in hz. destruct hz as [_ [hc _]]. unfold AC.fcode in hc.
      have e := fequal pfst hc.
      destruct (NJ.tag10 (trans (sym (pfst_pair _ _)) (trans (sym e) (pfst_pair _ _)))).
  - unfold NJ.Jt. apply AC.L.inSetUnion. left. apply ZFincomp. split; [exact hz|]. exact (pfst_pair _ _).
Qed.
Context (hΘm : AC.Maps n Θ) (hΘo : AC.Mono n Θ) (hΘs : AC.TSp n M)
  (hΦm : AC.Maps n Φ) (hΦo : AC.Mono n Φ) (hΦs : AC.TSp n N)
  (hDl : #|Ds| = #|vdoms PT|)
  (hFb : forall l, #|l| = #|vdoms PT| ->
     appN Fg l ⊂ bbnd (vmd kn p1 md) (subst_instance_valuation (abstract_ind_instance md) w) 1)
  (hcl : forall X' A γ1 γ2, In A (map (fun '(_, _, A) => A) (vdoms PT)) ->
     interp (gV g0 kn (vmd kn p1 md) (RX X')) w γ1 A ≡ interp (gV g0 kn (vmd kn p1 md) (RX X')) w γ2 A)
  (hns : Sort.is_propositional (vsort md) = false)
  (hDs : forall X' γ', map (fun '(_, _, A) => interp (gV g0 kn (vmd kn p1 md) (RX X')) w γ' A) (vdoms PT) ≡ Ds)
  (hGp1 : forall pv, #|pv| = ind_npars md -> nth p1 pv ∅ ≡ Fg -> Gp w pv -> Gp' w (setq p1 D pv))
  (hGp2 : forall pv, #|pv| = ind_npars md -> nth p1 pv ∅ ≡ Fg -> Gp' w (setq p1 D pv) -> Gp w pv)
  (ni : nat)
  (hct : forall cdecl, In cdecl b.(ind_ctors) -> vctor_ok kn p1 md cdecl /\ #|cdecl.(cstr_indices)| = ni).

(** The two sides, each restricted to the elements of the other. *)
Definition vI (c : ZFSet) : ZFSet :=
  { x ϵ N c ∣ forall l, c ≡ AC.fcode 0 l -> nth p1 l ∅ ≡ Fg -> x ∈ M (AC.fcode 0 (setq p1 D l)) }.
Definition vI' (c : ZFSet) : ZFSet :=
  { x ϵ M c ∣ forall l, c ≡ AC.fcode 0 (setq p1 D l) -> nth p1 l ∅ ≡ Fg -> x ∈ N (AC.fcode 0 l) }.

Lemma vI_sub : AC.tle vI N.
Proof. intros c x hx. apply ZFincomp in hx. exact (fstS hx). Qed.
Lemma vI'_sub : AC.tle vI' M.
Proof. intros c x hx. apply ZFincomp in hx. exact (fstS hx). Qed.

Lemma vI_small : AC.TSp n vI.
Proof.
  intros c. apply (ZFuniv_trans _ _ (𝒫 (N c))); [apply ZFinpower; exact (vI_sub c)|exact (ZFuniv_power _ _ (hΦs c))].
Qed.
Lemma vI'_small : AC.TSp n vI'.
Proof.
  intros c. apply (ZFuniv_trans _ _ (𝒫 (M c))); [apply ZFinpower; exact (vI'_sub c)|exact (ZFuniv_power _ _ (hΘs c))].
Qed.

Lemma vI_hX l : nth p1 l ∅ ≡ Fg -> vI (AC.fcode 0 l) ≡ NJ.Jt (vDom Ds) F vI' (AC.fcode 0 (setq p1 D l)).
Proof.
  intros hF. refine (trans _ (sym (vJt0 vI' _))). apply ZFext; intros x hx.
  - apply ZFincomp in hx. destruct hx as [hxN hx]. apply ZFincomp. split; [exact (hx l (eqS_refl _) hF)|].
    intros l' e hF'. destruct (setq_inj p1 D l l' (sndS (AC.fcode_inj _ _ _ _ e)) (trans hF (sym hF'))). exact hxN.
  - apply ZFincomp in hx. destruct hx as [hxM hx]. apply ZFincomp. split; [exact (hx l (eqS_refl _) hF)|].
    intros l' e hF'. destruct (sndS (AC.fcode_inj _ _ _ _ e)). exact hxM.
Qed.

Lemma vXF l : #|l| = #|vdoms PT| -> NJ.Jt (vDom Ds) F vI' (AC.fcode 1 l) ≡ appN Fg l.
Proof. intros hl. apply vJt1. lia. Qed.

Lemma vFg γ' : Fg ≡ lamN (map (fun '(_, _, A) => interp (gV g0 kn (vmd kn p1 md) (RX (NJ.Jt (vDom Ds) F vI'))) w γ' A) (vdoms PT))
  (fun l => NJ.Jt (vDom Ds) F vI' (AC.fcode 1 l)).
Proof.
  refine (transpS (fun L => Fg ≡ lamN L _) (sym (hDs _ γ')) _). unfold Fg. apply lamN_ext_in. intros l hl.
  have hl' := nat_eqS_eq _ _ (inDs_len Ds l hl). refine (trans _ (sym (vJt1 vI' l hl'))).
  exact (sym (appN_lamN Ds _ l hl)).
Qed.

Lemma vlen l x X : x ∈ Φ X (AC.fcode 0 l) -> #|l| = ind_npars md + ni.
Proof.
  intros hx. refine (nat_eqS_eq _ _ (QΦ_len g0 kn md Gp w X l x ni _ hx)).
  intros j idecl cdecl hj hin. rw hb in hj. destruct j as [|[|j]]; cbn in hj; try discriminate.
  injection hj as <-. exact (proj2 (hct _ hin)).
Qed.

Lemma vlen' l x X : x ∈ Ψ X (AC.fcode 0 (setq p1 D l)) -> #|l| = ind_npars md + ni.
Proof.
  intros hx. destruct (vn_shape kn p1 md b hb) as [b' [b'' [hbs [hc' hc'']]]].
  assert (hci : forall j idecl cdecl, nth_error (ind_bodies (vmd kn p1 md)) j = Some idecl ->
    In cdecl (ind_ctors idecl) -> #|cstr_indices cdecl| = ni).
  { intros j idecl cdecl hj hin. rw hbs in hj. destruct j as [|[|j]]; cbn in hj.
    - injection hj as <-. rw hc' in hin. apply in_map_iff in hin. destruct hin as [c [<- hc]]. cbn.
      rw zidx_len. exact (proj2 (hct c hc)).
    - injection hj as <-. rw hc'' in hin. destruct hin.
    - destruct j; discriminate. }
  have h := nat_eqS_eq _ _ (QΦ_len g0 kn (vmd kn p1 md) Gp' w X (setq p1 D l) x ni hci hx).
  rw (setq_len p1 D l) in h. rw (vn_npars kn p1 md b hb) in h. exact h.
Qed.

Lemma vid l : #|l| = ind_npars md + ni -> nth p1 l ∅ ≡ Fg ->
  Φ vI (AC.fcode 0 l) ≡ Ψ (NJ.Jt (vDom Ds) F vI') (AC.fcode 0 (setq p1 D l)).
Proof.
  intros hl hF.
  refine (vblock_id g0 kn p1 md b hb hp1 w vI (NJ.Jt (vDom Ds) F vI') Fg D vI_hX vXF hFb (hcl _) hns vFg
    Gp Gp' hGp1 hGp2 l _ hF).
  intros c hc. split; [exact (proj1 (hct c hc))|]. rw (proj2 (hct c hc)). exact hl.
Qed.

Lemma vN_sub : AC.tle N vI.
Proof.
  apply (AC.mu_least n Φ hΦm hΦo vI vI_small). intros c x hx. apply ZFincomp. split.
  - apply (AC.mu_closed n Φ hΦm hΦs). exact (hΦo vI N vI_small hΦs vI_sub c x hx).
  - intros l e hF. destruct (sym e). have hl := vlen l x vI hx.
    have hx' := transpS (fun s => x ∈ s) (vid l hl hF) hx.
    apply (AC.mu_closed n Θ hΘm hΘs). exact (hΘo vI' M vI'_small hΘs vI'_sub _ x hx').
Qed.

Lemma vM_sub : AC.tle M vI'.
Proof.
  apply (AC.mu_least n Θ hΘm hΘo vI' vI'_small). intros c x hx. apply ZFincomp. split.
  - apply (AC.mu_closed n Θ hΘm hΘs). exact (hΘo vI' M vI'_small hΘs vI'_sub c x hx).
  - intros l e hF. destruct (sym e). have hl := vlen' l x (NJ.Jt (vDom Ds) F vI') hx.
    have hx' := transpS (fun s => x ∈ s) (sym (vid l hl hF)) hx.
    apply (AC.mu_closed n Φ hΦm hΦs). exact (hΦo vI N vI_small hΦs vI_sub _ x hx').
Qed.

(** The fibre transport. *)
Theorem vnest_eq l : nth p1 l ∅ ≡ Fg -> M (AC.fcode 0 (setq p1 D l)) ≡ N (AC.fcode 0 l).
Proof.
  intros hF. apply ZFext; intros x hx.
  - have h := vM_sub _ x hx. apply ZFincomp in h. exact (sndS h l (eqS_refl _) hF).
  - have h := vN_sub _ x hx. apply ZFincomp in h. exact (sndS h l (eqS_refl _) hF).
Qed.
(** Run 288: the equation in the form of [vnest_ccomp_of], for any [idx]. *)
Theorem vnest_heq idx :
  M (AC.fcode 0 (setq p1 D (insF p1 ∅ idx))) ≡ N (AC.fcode 0 (insF p1 Fg idx)).
Proof.
  destruct (Nat.le_gt_cases p1 #|idx|) as [h|h].
  - rewrite (setq_insF p1 D ∅ idx h) -(setq_insF p1 D Fg idx h).
    apply vnest_eq. rewrite (nth_insF_eq p1 Fg idx h). reflexivity.
  - apply ZFext; intros x hx; exfalso.
    + have hx' := AC.mu_unfold n Θ hΘm hΘo hΘs _ x hx.
      have hl := vlen' (insF p1 ∅ idx) x (NJ.Jt (vDom Ds) F M) hx'.
      rewrite insF_len_lt in hl; lia.
    + have hx' := AC.mu_unfold n Φ hΦm hΦo hΦs _ x hx.
      have hl := vlen (insF p1 Fg idx) x N hx'.
      rewrite insF_len_lt in hl; lia.
Qed.
End VNest.
End ModelVirtualNest.
