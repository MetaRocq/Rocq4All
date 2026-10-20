(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ZFLibrary.

(** * Interpretation of raw terms in a model of [IZFU]

    A term denotes a set, given a universe valuation, a set for each de Bruijn
    variable and a set for each global constant.  The interpretation is total:
    it is defined on every term, and the nodes the fragment of the model does
    not cover yet (inductives, matches, projections, fixpoints) denote [∅].
    The annotations of the syntax are what make it total: a [tLambda] records
    its domain, which is the domain of the graph it denotes, and every binder
    records the sort of its body, so that the terms whose type is a
    proposition all denote [∅], the one proof.

    Propositions denote subsets of [oneS = {∅}] and [Type@{u}] denotes the
    universe [𝕍 (val v u)].  Products into a proposition are impredicative:
    they are the subset of [oneS] that holds when every instance holds. *)

Module ModelInterp (Import Z : IZFU).
Module Import L := ZFLibrary.ZFLibrary Z.

Set Default Goal Selector "!".

(** ** Sets *)

Definition oneS : ZFSet := setSingl ∅.

Lemma in_oneS x : x ∈ oneS ↔ x ≡ ∅.
Proof. apply inSetSingl. Qed.

Lemma empty_in_oneS : ∅ ∈ oneS.
Proof. apply in_oneS. reflexivity. Qed.

Lemma oneS_unique A x y : A ⊂ oneS -> x ∈ A -> y ∈ A -> x ≡ y.
Proof.
  intros hA hx hy.
  apply hA, in_oneS in hx. apply hA, in_oneS in hy.
  exact (trans hx (sym hy)).
Qed.

Lemma oneS_in_univ n : oneS ∈ 𝕍 n.
Proof. apply setSingl_sorting, empty_in_univ. Qed.

Lemma prop_in_univ n : 𝒫 oneS ∈ 𝕍 n.
Proof. apply ZFuniv_power, oneS_in_univ. Qed.

Lemma sub_oneS_in_univ n A : A ⊂ oneS -> A ∈ 𝕍 n.
Proof.
  intros h. apply (ZFuniv_trans _ _ (𝒫 oneS)); [|apply prop_in_univ].
  now apply ZFinpower.
Qed.

Lemma empty_sub A : ∅ ⊂ A.
Proof. intros x hx. destruct (ZFinempty x hx). Qed.

Lemma empty_in_power A : ∅ ∈ 𝒫 A.
Proof. apply ZFinpower, empty_sub. Qed.

(** Kuratowski pairs are injective. *)
Lemma pair_inj a b c d : ⟨ a ; b ⟩ ≡ ⟨ c ; d ⟩ -> a ≡ c ∧ b ≡ d.
Proof.
  intros e.
  assert (ha : a ∈ (ZFpairing a c)) by (apply ZFinpairing; now left).
  assert (hc : c ∈ (ZFpairing a c)) by (apply ZFinpairing; now right).
  assert (hb : b ∈ (ZFpairing b d)) by (apply ZFinpairing; now left).
  assert (hd : d ∈ (ZFpairing b d)) by (apply ZFinpairing; now right).
  split.
  - refine (trans (sym (setPairβ1 ha hb)) _).
    refine (trans _ (setPairβ1 hc hd)).
    exact (fequal (setFstPair (ZFpairing a c) (ZFpairing b d)) e).
  - refine (trans (sym (setPairβ2 ha hb)) _).
    refine (trans _ (setPairβ2 hc hd)).
    exact (fequal (setSndPair (ZFpairing a c) (ZFpairing b d)) e).
Qed.

Lemma snd_in_union_union a b F : ⟨ a ; b ⟩ ∈ F -> b ∈ ⋃ (⋃ F).
Proof.
  intros h. apply ZFinunion. exists (ZFpairing a b). split.
  - apply ZFinunion. exists ⟨ a ; b ⟩. split; [exact h|].
    apply ZFinpairing. now right.
  - apply ZFinpairing. now right.
Qed.

(** *** Graphs of functions, given by a meta-level function *)

Definition lam (A : ZFSet) (f : ZFSet -> ZFSet) : ZFSet :=
  ZFreplacement A (fun x y => y ≡ ⟨ x ; f x ⟩).

Lemma in_lam A f p : p ∈ lam A f ↔ ∃ x ∈ A, p ≡ ⟨ x ; f x ⟩.
Proof.
  apply ZFinreplacement. intros x _. exists ⟨ x ; f x ⟩. split; [reflexivity|].
  intros y e. exact (sym e).
Qed.

Lemma pair_in_lam A f a : a ∈ A -> ⟨ a ; f a ⟩ ∈ lam A f.
Proof. intros ha. apply in_lam. exists a. now split. Qed.

(** Application of a graph, which does not need to know its codomain. *)
Definition app (F a : ZFSet) : ZFSet := ι (ZFcomp (⋃ (⋃ F)) (fun b => ⟨ a ; b ⟩ ∈ F)).

Lemma app_unique F a b :
  ⟨ a ; b ⟩ ∈ F -> (forall b', ⟨ a ; b' ⟩ ∈ F -> b' ≡ b) -> app F a ≡ b.
Proof.
  intros hb huniq.
  assert (h : app F a ∈ ZFcomp (⋃ (⋃ F)) (fun b => ⟨ a ; b ⟩ ∈ F)).
  { apply ZFindescr. exists b. split.
    - apply ZFincomp. split; [exact (snd_in_union_union _ _ _ hb)|exact hb].
    - intros b' hb'. apply ZFincomp in hb'. exact (sym (huniq b' (sndS hb'))). }
  apply ZFincomp in h. exact (huniq _ (sndS h)).
Qed.

Lemma app_lam A f a : a ∈ A -> app (lam A f) a ≡ f a.
Proof.
  intros ha. apply app_unique; [now apply pair_in_lam|].
  intros b' hb'. apply in_lam in hb'. destruct hb' as [x [hx e]].
  destruct (pair_inj _ _ _ _ e) as [e1 e2].
  refine (trans e2 _). exact (fequal f (sym e1)).
Qed.

Lemma lam_ext A A' f f' :
  A ≡ A' -> (∀ a ∈ A, f a ≡ f' a) -> lam A f ≡ lam A' f'.
Proof.
  intros eA ef. destruct eA. apply ZFext.
  - intros p hp. apply in_lam in hp. destruct hp as [x [hx e]].
    apply in_lam. exists x. split; [exact hx|].
    refine (trans e _). exact (fequal (setMkPair x) (ef x hx)).
  - intros p hp. apply in_lam in hp. destruct hp as [x [hx e]].
    apply in_lam. exists x. split; [exact hx|].
    refine (trans e _). exact (fequal (setMkPair x) (sym (ef x hx))).
Qed.

(** On a graph of a function, [app] is the library's application. *)
Lemma app_graph A B F a : F ∈ setArr A B -> a ∈ A -> app F a ≡ setAppArr A B F a.
Proof.
  intros hF ha. unfold setAppArr, funRelApp. refine (fequal ι _).
  pose proof hF as hF'. apply ZFincomp in hF'. destruct hF' as [hsub _].
  apply ZFinpower in hsub.
  apply ZFext.
  - intros b hb. apply ZFincomp in hb. destruct hb as [_ hb].
    apply ZFincomp. split; [|exact hb].
    exact (sndS (setMkPair_detyping (hsub _ hb))).
  - intros b hb. apply ZFincomp in hb. destruct hb as [_ hb].
    apply ZFincomp. split; [exact (snd_in_union_union _ _ _ hb)|exact hb].
Qed.

Lemma lam_in_arr n A f : (∀ a ∈ A, f a ∈ 𝕍 n) -> lam A f ∈ setArr A (𝕍 n).
Proof.
  intros hf. apply ZFincomp. split.
  - apply ZFinpower. intros p hp. apply in_lam in hp. destruct hp as [x [hx e]].
    refine (transpS (fun p => p ∈ setProd A (𝕍 n)) (sym e) _).
    apply setMkPair_typing; [exact hx|exact (hf x hx)].
  - intros a ha. exists (f a). split.
    + split; [exact (hf a ha)|]. exact (pair_in_lam A f a ha).
    + intros b' [_ hb']. unfold graphToRel in hb'.
      apply in_lam in hb'. destruct hb' as [x [hx e]].
      destruct (pair_inj _ _ _ _ e) as [e1 e2].
      refine (trans (fequal f e1) (sym e2)).
Qed.

(** *** Dependent products *)

Lemma lam_in_pi n A B f :
  (∀ a ∈ A, B a ∈ 𝕍 n) -> (∀ a ∈ A, f a ∈ B a) -> lam A f ∈ setPi n A B.
Proof.
  intros hB hf.
  assert (hV : ∀ a ∈ A, f a ∈ 𝕍 n).
  { intros a ha. exact (ZFuniv_trans _ _ _ (hf a ha) (hB a ha)). }
  pose proof (lam_in_arr n A f hV) as harr.
  apply ZFincomp. split; [exact harr|].
  intros a ha.
  refine (transpS (fun x => x ∈ B a) _ (hf a ha)).
  refine (trans (sym (app_lam A f a ha)) _).
  exact (app_graph _ _ _ _ harr ha).
Qed.

Lemma app_in_pi n A B F a : F ∈ setPi n A B -> a ∈ A -> app F a ∈ B a.
Proof.
  intros hF ha. apply ZFincomp in hF. destruct hF as [harr happ].
  refine (transpS (fun x => x ∈ B a) (sym (app_graph _ _ _ _ harr ha)) _).
  exact (happ a ha).
Qed.

Lemma pi_funext n A B F G :
  F ∈ setPi n A B -> G ∈ setPi n A B -> (∀ a ∈ A, app F a ≡ app G a) -> F ≡ G.
Proof.
  intros hF hG e. apply ZFincomp in hF, hG.
  destruct hF as [hF _], hG as [hG _].
  apply (setArr_funext hF hG). intros a ha.
  refine (trans (sym (app_graph _ _ _ _ hF ha)) _).
  refine (trans (e a ha) _).
  exact (app_graph _ _ _ _ hG ha).
Qed.

Lemma setPi_ext n A A' B B' :
  A ≡ A' -> (∀ a ∈ A, B a ≡ B' a) -> setPi n A B ≡ setPi n A' B'.
Proof. intros eA eB. destruct eA. now apply setPi_cong. Qed.

(** *** Impredicative products *)

Definition propPi (A : ZFSet) (B : ZFSet -> ZFSet) : ZFSet :=
  ZFcomp oneS (fun x => ∀ a ∈ A, ∅ ∈ B a).

Lemma propPi_sub A B : propPi A B ⊂ oneS.
Proof. intros x hx. apply ZFincomp in hx. exact (fstS hx). Qed.

Lemma propPi_in_prop A B : propPi A B ∈ 𝒫 oneS.
Proof. apply ZFinpower, propPi_sub. Qed.

Lemma empty_in_propPi A B : (∀ a ∈ A, ∅ ∈ B a) -> ∅ ∈ propPi A B.
Proof. intros h. apply ZFincomp. split; [exact empty_in_oneS|exact h]. Qed.

Lemma propPi_app A B x a : x ∈ propPi A B -> a ∈ A -> ∅ ∈ B a.
Proof. intros hx ha. apply ZFincomp in hx. exact (sndS hx a ha). Qed.

Lemma propPi_ext A A' B B' :
  A ≡ A' -> (∀ a ∈ A, B a ≡ B' a) -> propPi A B ≡ propPi A' B'.
Proof.
  intros eA eB. destruct eA. apply ZFext.
  - intros x hx. apply ZFincomp in hx. destruct hx as [hx h].
    apply ZFincomp. split; [exact hx|].
    intros a ha. exact (transpS (fun X => ∅ ∈ X) (eB a ha) (h a ha)).
  - intros x hx. apply ZFincomp in hx. destruct hx as [hx h].
    apply ZFincomp. split; [exact hx|].
    intros a ha. exact (transpS (fun X => ∅ ∈ X) (sym (eB a ha)) (h a ha)).
Qed.

(** A proposition has at most one element, [∅]. *)
Lemma in_prop_empty P x : P ∈ 𝒫 oneS -> x ∈ P -> x ≡ ∅.
Proof. intros hP hx. apply ZFinpower in hP. apply in_oneS. exact (hP x hx). Qed.

(** ** Universe levels *)

Definition vagree (v v' : valuation) : Prop :=
  (forall s, valuation_mono v s = valuation_mono v' s) /\
  (forall n, valuation_poly v n = valuation_poly v' n).

Lemma val_agree v v' (x : Universe.t) : vagree v v' -> val v x = val v' x.
Proof.
  intros [h1 h2]. pose proof (eq_valuation v v' h1 h2 (sType x)) as e.
  cbn in e. now injection e.
Qed.

Lemma to_csort_agree v v' s : vagree v v' -> Sort.to_csort v s = Sort.to_csort v' s.
Proof. intros [h1 h2]. now apply eq_valuation. Qed.

Lemma to_csort_super v s :
  Sort.to_csort v (Sort.super s) =
  match Sort.to_csort v s with Sort.sType n => Sort.sType (S n) | _ => Sort.sType 1 end.
Proof.
  destruct s; cbn; [reflexivity|reflexivity|].
  f_equal. rw val_succ. lia.
Qed.

Lemma to_csort_sort_of_product v s1 s2 :
  Sort.to_csort v (Sort.sort_of_product s1 s2) =
  Sort.csort_of_product (Sort.to_csort v s1) (Sort.to_csort v s2).
Proof.
  destruct s1, s2; cbn; try reflexivity.
  f_equal. apply val_sup.
Qed.

Definition interp_sort (v : valuation) (s : sort) : ZFSet :=
  match Sort.to_csort v s with
  | Sort.sType n => 𝕍 n
  | _ => 𝒫 oneS
  end.

(** The level a product's function space is formed at. *)
Definition lvl (v : valuation) (s : sort) : nat :=
  match Sort.to_csort v s with
  | Sort.sType n => n
  | _ => 0
  end.

(** ** The interpretation *)

Definition genv := kername -> Instance.t -> valuation -> ZFSet.

Definition scons (a : ZFSet) (γ : nat -> ZFSet) : nat -> ZFSet :=
  fun n => match n with 0 => a | S n => γ n end.

Fixpoint interp (g : genv) (v : valuation) (γ : nat -> ZFSet) (t : term) {struct t} : ZFSet :=
  match t with
  | tRel n => γ n
  | tSort s => interp_sort v s
  | tProd _ s1 s2 A B =>
    if Sort.is_propositional s2
    then propPi (interp g v γ A) (fun a => interp g v (scons a γ) B)
    else setPi (lvl v (Sort.sort_of_product s1 s2)) (interp g v γ A)
           (fun a => interp g v (scons a γ) B)
  | tLambda _ _ s2 A _ t =>
    if Sort.is_propositional s2 then ∅
    else lam (interp g v γ A) (fun a => interp g v (scons a γ) t)
  | tLetIn _ _ b _ t _ => interp g v (scons (interp g v γ b) γ) t
  | tApp _ _ sB _ _ u w =>
    if Sort.is_propositional sB then ∅
    else app (interp g v γ u) (interp g v γ w)
  | tConst c u => g c u v
  | _ => ∅
  end.

(** ** Dependence on the environment of variables *)

Lemma interp_ext g v t : forall γ γ',
  (forall n, γ n ≡ γ' n) -> interp g v γ t ≡ interp g v γ' t.
Proof.
  induction t; intros γ γ' e; cbn; try reflexivity.
  - apply e.
  - pose proof (IHt1 γ γ' e) as hA.
    assert (hB : forall a, interp g v (scons a γ) t2 ≡ interp g v (scons a γ') t2).
    { intros a. apply IHt2. intros [|n]; [reflexivity|apply e]. }
    destruct Sort.is_propositional.
    + apply propPi_ext; [exact hA|intros a _; apply hB].
    + apply setPi_ext; [exact hA|intros a _; apply hB].
  - destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [now apply IHt1|].
    intros a _. apply IHt3. intros [|n]; [reflexivity|apply e].
  - apply IHt3. intros [|n]; [now apply IHt1|apply e].
  - destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 γ γ' e) (IHt4 γ γ' e)).
Qed.

Lemma shiftn1_0 f : shiftn 1 f 0 = 0.
Proof. reflexivity. Qed.

Lemma shiftn1_S f n : shiftn 1 f (S n) = S (f n).
Proof. unfold shiftn. destruct (Nat.ltb_spec (S n) 1); [lia|]. now replace (S n - 1) with n by lia. Qed.

Lemma interp_rename g v f t : forall γ,
  interp g v γ (rename f t) ≡ interp g v (fun n => γ (f n)) t.
Proof.
  induction t in f |- *; intros γ; cbn; try reflexivity.
  - pose proof (IHt1 f γ) as hA.
    assert (hB : forall a, interp g v (scons a γ) (rename (shiftn 1 f) t2) ≡
                        interp g v (scons a (fun n => γ (f n))) t2).
    { intros a. refine (trans (IHt2 _ _) _). apply interp_ext.
      intros [|n]; [now rw shiftn1_0|now rw shiftn1_S]. }
    destruct Sort.is_propositional.
    + apply propPi_ext; [exact hA|intros a _; apply hB].
    + apply setPi_ext; [exact hA|intros a _; apply hB].
  - destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [now apply IHt1|].
    intros a _. refine (trans (IHt3 _ _) _). apply interp_ext.
    intros [|n]; [now rw shiftn1_0|now rw shiftn1_S].
  - refine (trans (IHt3 _ _) _). apply interp_ext.
    intros [|n]; [rw shiftn1_0; now apply IHt1|now rw shiftn1_S].
  - destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 f γ) (IHt4 f γ)).
Qed.

Lemma up1_S σ n : up 1 σ (S n) = rename (Nat.add 1) (σ n).
Proof. unfold up. destruct (Nat.leb_spec 1 (S n)); [|lia]. now replace (S n - 1) with n by lia. Qed.

Lemma interp_up1 g v σ γ a n :
  interp g v (scons a γ) (up 1 σ n) ≡ scons a (fun n => interp g v γ (σ n)) n.
Proof.
  destruct n as [|n]; [reflexivity|]. rw up1_S.
  refine (trans (interp_rename _ _ _ _ _) _). apply interp_ext.
  intros m. reflexivity.
Qed.

Lemma interp_inst g v σ t : forall γ,
  interp g v γ (inst σ t) ≡ interp g v (fun n => interp g v γ (σ n)) t.
Proof.
  induction t in σ |- *; intros γ; cbn; try reflexivity.
  - pose proof (IHt1 σ γ) as hA.
    assert (hB : forall a, interp g v (scons a γ) (inst (up 1 σ) t2) ≡
                        interp g v (scons a (fun n => interp g v γ (σ n))) t2).
    { intros a. refine (trans (IHt2 _ _) _). apply interp_ext. apply interp_up1. }
    destruct Sort.is_propositional.
    + apply propPi_ext; [exact hA|intros a _; apply hB].
    + apply setPi_ext; [exact hA|intros a _; apply hB].
  - destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [now apply IHt1|].
    intros a _. refine (trans (IHt3 _ _) _). apply interp_ext. apply interp_up1.
  - refine (trans (IHt3 _ _) _). apply interp_ext.
    intros [|n]; [unfold up; cbn; exact (IHt1 σ γ)|]. exact (interp_up1 g v σ γ (interp g v γ (inst σ t1)) (S n)).
  - destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 σ γ) (IHt4 σ γ)).
Qed.

Lemma interp_lift0 g v k t γ :
  interp g v γ (lift0 k t) ≡ interp g v (fun n => γ (k + n)) t.
Proof.
  rw lift_rename. refine (trans (interp_rename _ _ _ _ _) _).
  apply interp_ext. intros n. rw lift_renaming_spec.
  unfold shiftn, rshiftk. cbn. now rw Nat.sub_0_r.
Qed.

Lemma up0_subst_fn_S a n : up 0 (subst_fn [a]) (S n) = tRel n.
Proof.
  unfold up, subst_fn. cbn. rw !Nat.sub_0_r. destruct n; reflexivity.
Qed.

Lemma interp_subst0 g v a t γ :
  interp g v γ (t {0 := a}) ≡ interp g v (scons (interp g v γ a) γ) t.
Proof.
  rw /subst1 subst_inst_aux. refine (trans (interp_inst _ _ _ _ _) _).
  apply interp_ext. intros [|n].
  - cbn. refine (trans (interp_rename _ _ _ _ _) _). apply interp_ext.
    intros m. reflexivity.
  - rw up0_subst_fn_S. reflexivity.
Qed.

(** ** Dependence on the valuation and the constants *)

(** A global interpretation depends on the instance only through the
    values of its universes. *)
Definition genv_ok (g : genv) : SProp :=
  forall c u1 u2 v1 v2,
    (forall s, valuation_mono v1 s = valuation_mono v2 s) ->
    (forall i, val v1 (nth i u1 Universe.zero) = val v2 (nth i u2 Universe.zero)) ->
    g c u1 v1 ≡ g c u2 v2.

Lemma interp_agree g v v' t γ :
  genv_ok g -> vagree v v' -> interp g v γ t ≡ interp g v' γ t.
Proof.
  intros hg hv. induction t in γ |- *; cbn; try reflexivity.
  - unfold interp_sort. now rw (to_csort_agree v v' _ hv).
  - unfold lvl. rw (to_csort_agree v v' _ hv).
    destruct Sort.is_propositional.
    + apply propPi_ext; [apply IHt1|intros a _; apply IHt2].
    + apply setPi_ext; [apply IHt1|intros a _; apply IHt2].
  - destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [apply IHt1|intros a _; apply IHt3].
  - refine (trans (IHt3 _) _). apply interp_ext.
    intros [|n]; [apply IHt1|reflexivity].
  - destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 γ) (IHt4 γ)).
  - apply hg; [apply hv|]. intros i. now apply val_agree.
Qed.

Lemma nth_subst_instance_val u u' i v :
  val v (nth i (subst_instance u u') Universe.zero) =
  val (subst_instance_valuation u v) (nth i u' Universe.zero).
Proof.
  rw /subst_instance /subst_instance_instance.
  destruct (Nat.ltb_spec i #|u'|) as [h|h].
  - rw (nth_indep _ _ (subst_instance_universe u Universe.zero)); [now len|].
    rw map_nth. apply subst_instance_universe_val'.
  - rw !nth_overflow; [now len|lia|]. reflexivity.
Qed.

Lemma is_propositional_subst_instance u s :
  Sort.is_propositional (subst_instance_sort u s) = Sort.is_propositional s.
Proof. now destruct s. Qed.

Lemma interp_subst_instance g v u t γ :
  genv_ok g ->
  interp g v γ (subst_instance u t) ≡ interp g (subst_instance_valuation u v) γ t.
Proof.
  intros hg. induction t in γ |- *; cbn; try reflexivity.
  - unfold interp_sort. now rw subst_instance_sort_val'.
  - rw !is_propositional_subst_instance.
    unfold lvl. rw !to_csort_sort_of_product !subst_instance_sort_val'.
    destruct Sort.is_propositional.
    + apply propPi_ext; [apply IHt1|intros a _; apply IHt2].
    + apply setPi_ext; [apply IHt1|intros a _; apply IHt2].
  - rw is_propositional_subst_instance.
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [apply IHt1|intros a _; apply IHt3].
  - refine (trans (IHt3 _) _). apply interp_ext.
    intros [|n]; [apply IHt1|reflexivity].
  - rw is_propositional_subst_instance.
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 γ) (IHt4 γ)).
  - apply hg; [reflexivity|]. intros i. apply nth_subst_instance_val.
Qed.

(** ** Terms of the fragment

    [wfm P k t]: [t] is built from the nodes the interpretation covers, its
    free variables are below [k], and its constants satisfy [P].  Typing
    establishes it, see [ModelSound.v]; it is what makes the interpretation
    of a term independent of the variables above [k] and of the constants
    outside [P]. *)
Fixpoint wfm (P : kername -> Prop) (k : nat) (t : term) : Prop :=
  match t with
  | tRel n => n < k
  | tSort _ => True
  | tProd _ _ _ A B => wfm P k A /\ wfm P (S k) B
  | tLambda _ _ _ A B t => wfm P k A /\ wfm P (S k) B /\ wfm P (S k) t
  | tLetIn _ _ b B t T => wfm P k b /\ wfm P k B /\ wfm P (S k) t /\ wfm P (S k) T
  | tApp _ _ _ A B u w => wfm P k A /\ wfm P (S k) B /\ wfm P k u /\ wfm P k w
  | tConst c _ => P c
  | _ => False
  end.

Lemma wfm_impl (P Q : kername -> Prop) k t :
  (forall c, P c -> Q c) -> wfm P k t -> wfm Q k t.
Proof.
  intros hPQ. induction t in k |- *; cbn; intuition eauto.
Qed.

Lemma wfm_subst_instance P k u t : wfm P k t -> wfm P k (subst_instance u t).
Proof. induction t in k |- *; cbn; intuition eauto. Qed.

Lemma interp_closed g v k t γ γ' (P : kername -> Prop) :
  wfm P k t -> (forall n, n < k -> γ n ≡ γ' n) -> interp g v γ t ≡ interp g v γ' t.
Proof.
  induction t in k, γ, γ' |- *; cbn; intros ht e; try reflexivity; try contradiction.
  - now apply e.
  - destruct ht as [hA hB].
    assert (hB' : forall a, interp g v (scons a γ) t2 ≡ interp g v (scons a γ') t2).
    { intros a. apply (IHt2 (S k)); [exact hB|].
      intros [|n] hn; [reflexivity|apply e; lia]. }
    destruct Sort.is_propositional.
    + apply propPi_ext; [now apply (IHt1 k)|intros a _; apply hB'].
    + apply setPi_ext; [now apply (IHt1 k)|intros a _; apply hB'].
  - destruct ht as [hA [_ ht]].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [now apply (IHt1 k)|].
    intros a _. apply (IHt3 (S k)); [exact ht|].
    intros [|n] hn; [reflexivity|apply e; lia].
  - destruct ht as [hb [_ [ht _]]].
    apply (IHt3 (S k)); [exact ht|].
    intros [|n] hn; [now apply (IHt1 k)|apply e; lia].
  - destruct ht as [_ [_ [hu hw]]].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 k γ γ' hu e) (IHt4 k γ γ' hw e)).
Qed.

Lemma interp_genv g g' v k t γ (P : kername -> Prop) :
  wfm P k t -> (forall c u v, P c -> g c u v ≡ g' c u v) ->
  interp g v γ t ≡ interp g' v γ t.
Proof.
  intros ht e. induction t in k, γ, ht |- *; cbn in *; try reflexivity; try contradiction.
  - destruct ht as [hA hB].
    destruct Sort.is_propositional.
    + apply propPi_ext; [now apply (IHt1 k)|intros a _; now apply (IHt2 (S k))].
    + apply setPi_ext; [now apply (IHt1 k)|intros a _; now apply (IHt2 (S k))].
  - destruct ht as [hA [_ ht]].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [now apply (IHt1 k)|intros a _; now apply (IHt3 (S k))].
  - destruct ht as [hb [_ [ht _]]].
    refine (trans (IHt3 (S k) _ ht) _). apply interp_ext.
    intros [|n]; [now apply (IHt1 k)|reflexivity].
  - destruct ht as [_ [_ [hu hw]]].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 k γ hu) (IHt4 k γ hw)).
  - now apply e.
Qed.

End ModelInterp.
