(* Distributed under the terms of the MIT license. *)
(** * The name memo of the translator

    The translator renders a Lean name ([render_name]) and builds kernel
    names from it ([kn], [kn_rec]) for every constant occurrence.  The memo
    [nmemo] (a field of the translator state [LeanTranslate.istate]) keeps,
    for every Lean name rendered so far, its rendering and the kernel names
    built from it at each sort mask, so that
    - a name is rendered once (rendering escapes it byte by byte), and
    - equal Lean names give the same string and kernel-name values (in the
      extracted program: physically equal, so that the [==] fast path of
      the string comparison decides them).

    The memo carries its invariant ([memo_ok]: every entry is the rendering
    and the kernel names of its key), so every lookup returns the value of
    the pure function ([render_m_spec], [kn_m_spec], [kn_rec_m_spec]); the
    proof field is erased by extraction. *)
From Stdlib Require Import List NArith Orders FMapAVL FMapFacts OrdersAlt.
From MetaRocq.Utils Require Import utils bytestring MRCompare.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.Export Require Import LeanQuotient.
Import ListNotations.

(** ** Lean names as an ordered type *)

Module LeanCompOT <: UsualOrderedType.
  Definition t := lean_comp.
  Definition eq : t -> t -> Prop := @Logic.eq t.
  Definition eq_equiv : Equivalence eq := _.

  Definition compare (a b : t) : comparison :=
    match a, b with
    | NStr s, NStr s' => StringOT.compare s s'
    | NNum x, NNum y => N.compare x y
    | NStr _, NNum _ => Lt
    | NNum _, NStr _ => Gt
    end.

  Definition lt (a b : t) : Prop := compare a b = Lt.

  Global Instance lt_strorder : StrictOrder lt.
  Proof.
    constructor.
    - intros [s|x] h; unfold lt in h; cbn in h.
      + now apply (StringOT.lt_not_eq s s h).
      + now rewrite N.compare_refl in h.
    - intros [s|x] [s'|y] [s''|z]; unfold lt; cbn; try discriminate; auto.
      + apply StringOT.lt_trans.
      + rewrite !N.compare_lt_iff. apply N.lt_trans.
  Qed.

  Global Instance lt_compat : Proper (eq ==> eq ==> iff) lt.
  Proof. intros x y e z w e'. unfold eq in *. subst. reflexivity. Qed.

  Lemma compare_spec x y : CompareSpec (x = y) (lt x y) (lt y x) (compare x y).
  Proof.
    unfold lt. destruct x as [s|a], y as [s'|b]; cbn; try (now constructor).
    - destruct (StringOT.compare_spec s s') as [h|h|h]; [subst; now constructor|now constructor|].
      constructor. exact h.
    - destruct (N.compare_spec a b) as [h|h|h]; [subst; now constructor| |].
      + now constructor.
      + constructor. now apply N.compare_lt_iff.
  Qed.

  Definition eq_dec (x y : t) : {eq x y} + {~ eq x y}.
  Proof.
    destruct (compare x y) eqn:h.
    - left. destruct (compare_spec x y); congruence.
    - right. intros e. unfold eq in e. subst. destruct (compare_spec y y) as [| hl | hl]; try discriminate.
      all: now apply (StrictOrder_Irreflexive y).
    - right. intros e. unfold eq in e. subst. destruct (compare_spec y y) as [| hl | hl]; try discriminate.
      all: now apply (StrictOrder_Irreflexive y).
  Defined.
End LeanCompOT.

Module LeanNameLex := ListOrderedType LeanCompOT.

(** The lexicographic order of [ListOrderedType], with a comparison that
    stops at the first differing component. *)
Module LeanNameOT <: UsualOrderedType.
  Definition t := lean_name.
  Definition eq : t -> t -> Prop := @Logic.eq t.
  Definition eq_equiv : Equivalence eq := _.
  Definition lt := LeanNameLex.lt.
  Definition lt_strorder : StrictOrder lt := LeanNameLex.lt_strorder.
  Definition lt_compat : Proper (eq ==> eq ==> iff) lt := LeanNameLex.lt_compat.

  Fixpoint compare (a b : t) : comparison :=
    match a, b with
    | [], [] => Eq
    | [], _ :: _ => Lt
    | _ :: _, [] => Gt
    | x :: a, y :: b => match LeanCompOT.compare x y with Eq => compare a b | c => c end
    end.

  Lemma compare_lex a b : compare a b = LeanNameLex.compare a b.
  Proof.
    induction a in b |- *; destruct b; cbn; auto.
    all: rewrite IHa; now destruct LeanCompOT.compare.
  Qed.

  Lemma compare_spec x y : CompareSpec (x = y) (lt x y) (lt y x) (compare x y).
  Proof. rewrite compare_lex. apply LeanNameLex.compare_spec. Qed.

  Definition eq_dec : forall x y : t, {eq x y} + {~ eq x y} := LeanNameLex.eqb_dec.
End LeanNameOT.

Module LeanNameOTOrig := OrdersAlt.Backport_OT LeanNameOT.
Module LNameMap := FMapAVL.Make LeanNameOTOrig.
Module LNameMapFact := FMapFacts.WFacts_fun LeanNameOTOrig LNameMap.

(** ** The memo *)

(** The module paths of [kn] and [kn_rec], built once. *)
Definition lean_direct_mp : modpath := MPfile ["LeanDirect"].
Definition lean_direct_rec_mp : modpath := MPdot lean_direct_mp "Rec".

Definition masked (mp : modpath) (r : string) (mask : N) : kername := (mp, r ^ "@" ^ string_of_N mask).

Lemma kn_masked n mask : kn n mask = masked lean_direct_mp (render_name n) mask.
Proof. reflexivity. Qed.
Lemma kn_rec_masked n mask : kn_rec n mask = masked lean_direct_rec_mp (render_name n) mask.
Proof. reflexivity. Qed.

(** An entry: the rendering of its name, the kernel names [kn] and the
    recursor names [kn_rec] built so far, by mask. *)
Record name_entry : Set := { ne_ident : string; ne_kn : list (N * kername); ne_rec : list (N * kername) }.

Fixpoint kassoc (mask : N) (l : list (N * kername)) : option kername :=
  match l with
  | [] => None
  | (m, k) :: l => if N.eqb mask m then Some k else kassoc mask l
  end.

Lemma kassoc_in mask l k : kassoc mask l = Some k -> In (mask, k) l.
Proof.
  induction l as [|[m k'] l IH]; cbn; [discriminate|].
  destruct (N.eqb_spec mask m); [intros [= <-]; subst; now left|intros h; right; auto].
Qed.

Definition entry_ok (n : lean_name) (e : name_entry) : Prop :=
  ne_ident e = render_name n /\
  (forall m k, In (m, k) (ne_kn e) -> k = kn n m) /\
  (forall m k, In (m, k) (ne_rec e) -> k = kn_rec n m).

Definition memo_ok (m : LNameMap.t name_entry) : Prop :=
  forall n e, LNameMap.find n m = Some e -> entry_ok n e.

Lemma memo_ok_empty : memo_ok (LNameMap.empty _).
Proof. intros n e h. now rewrite LNameMapFact.empty_o in h. Qed.

Lemma memo_ok_add m n e : memo_ok m -> entry_ok n e -> memo_ok (LNameMap.add n e m).
Proof.
  intros hm he n' e'. rewrite LNameMapFact.add_o.
  destruct LeanNameOTOrig.eq_dec as [h|h].
  - cbv [LeanNameOTOrig.eq LeanNameOT.eq] in h. subst. now intros [= <-].
  - apply hm.
Qed.

(** *** Raw operations on the map *)

Definition render_raw (m : LNameMap.t name_entry) (n : lean_name) : string * LNameMap.t name_entry :=
  match LNameMap.find n m with
  | Some e => (ne_ident e, m)
  | None => let r := render_name n in (r, LNameMap.add n {| ne_ident := r; ne_kn := []; ne_rec := [] |} m)
  end.

(** [rec = false]: [kn]; [rec = true]: [kn_rec]. *)
Definition sel (rec : bool) (e : name_entry) : list (N * kername) := if rec then ne_rec e else ne_kn e.
Definition sel_mp (rec : bool) : modpath := if rec then lean_direct_rec_mp else lean_direct_mp.
Definition sel_kn (rec : bool) (n : lean_name) (mask : N) : kername := if rec then kn_rec n mask else kn n mask.
Definition with_sel (rec : bool) (e : name_entry) (l : list (N * kername)) : name_entry :=
  if rec then {| ne_ident := ne_ident e; ne_kn := ne_kn e; ne_rec := l |}
  else {| ne_ident := ne_ident e; ne_kn := l; ne_rec := ne_rec e |}.

Definition masked_raw (rec : bool) (m : LNameMap.t name_entry) (n : lean_name) (mask : N)
    : kername * LNameMap.t name_entry :=
  match LNameMap.find n m with
  | Some e =>
    match kassoc mask (sel rec e) with
    | Some k => (k, m)
    | None =>
      let k := masked (sel_mp rec) (ne_ident e) mask in
      (k, LNameMap.add n (with_sel rec e ((mask, k) :: sel rec e)) m)
    end
  | None =>
    let r := render_name n in
    let k := masked (sel_mp rec) r mask in
    (k, LNameMap.add n (with_sel rec {| ne_ident := r; ne_kn := []; ne_rec := [] |} [(mask, k)]) m)
  end.

Lemma sel_kn_masked rec n mask : sel_kn rec n mask = masked (sel_mp rec) (render_name n) mask.
Proof. now destruct rec. Qed.

Lemma entry_ok_sel rec n e m k : entry_ok n e -> In (m, k) (sel rec e) -> k = sel_kn rec n m.
Proof. intros (_ & h1 & h2). destruct rec; cbn; auto. Qed.

Lemma entry_ok_with_sel rec n e l : entry_ok n e -> (forall m k, In (m, k) l -> k = sel_kn rec n m) ->
  entry_ok n (with_sel rec e l).
Proof. intros (h0 & h1 & h2) hl. destruct rec; repeat split; cbn; auto. Qed.

Lemma render_raw_ok m n : memo_ok m -> memo_ok (snd (render_raw m n)).
Proof.
  intros hm. unfold render_raw. destruct LNameMap.find eqn:h; [exact hm|].
  apply memo_ok_add; [exact hm|]. repeat split; cbn; tauto.
Qed.

Lemma render_raw_spec m n : memo_ok m -> fst (render_raw m n) = render_name n.
Proof.
  intros hm. unfold render_raw. destruct LNameMap.find eqn:h; [|reflexivity].
  now destruct (hm _ _ h).
Qed.

Lemma masked_raw_ok rec m n mask : memo_ok m -> memo_ok (snd (masked_raw rec m n mask)).
Proof.
  intros hm. unfold masked_raw. destruct LNameMap.find as [e|] eqn:h.
  - destruct kassoc eqn:ha; [exact hm|]. cbn. apply memo_ok_add; [exact hm|].
    pose proof (hm _ _ h) as he. apply entry_ok_with_sel; [exact he|].
    intros m' k [[= <- <-]|hin].
    + rewrite sel_kn_masked. now destruct he as [-> _].
    + now apply (entry_ok_sel rec n e).
  - cbn. apply memo_ok_add; [exact hm|]. apply entry_ok_with_sel.
    + repeat split; cbn; tauto.
    + intros m' k [[= <- <-]|[]]. now rewrite sel_kn_masked.
Qed.

Lemma masked_raw_spec rec m n mask : memo_ok m -> fst (masked_raw rec m n mask) = sel_kn rec n mask.
Proof.
  intros hm. unfold masked_raw. destruct LNameMap.find as [e|] eqn:h.
  - pose proof (hm _ _ h) as he. destruct kassoc eqn:ha; cbn.
    + apply kassoc_in in ha. now apply (entry_ok_sel rec n e).
    + rewrite sel_kn_masked. now destruct he as [-> _].
  - cbn. now rewrite sel_kn_masked.
Qed.

(** *** The memo with its invariant *)

Record nmemo := { nm_map : LNameMap.t name_entry; nm_ok : memo_ok nm_map }.

Definition nm_empty : nmemo := {| nm_map := LNameMap.empty _; nm_ok := memo_ok_empty |}.

(** [render_name n], memoised. *)
Definition render_m (nm : nmemo) (n : lean_name) : string * nmemo :=
  let r := render_raw (nm_map nm) n in
  (fst r, {| nm_map := snd r; nm_ok := render_raw_ok (nm_map nm) n (nm_ok nm) |}).

Definition masked_m (rec : bool) (nm : nmemo) (n : lean_name) (mask : N) : kername * nmemo :=
  let r := masked_raw rec (nm_map nm) n mask in
  (fst r, {| nm_map := snd r; nm_ok := masked_raw_ok rec (nm_map nm) n mask (nm_ok nm) |}).

(** [kn n mask] and [kn_rec n mask], memoised. *)
Definition kn_m (nm : nmemo) (n : lean_name) (mask : N) : kername * nmemo := masked_m false nm n mask.
Definition kn_rec_m (nm : nmemo) (n : lean_name) (mask : N) : kername * nmemo := masked_m true nm n mask.

Lemma render_m_spec nm n : fst (render_m nm n) = render_name n.
Proof. apply render_raw_spec, nm_ok. Qed.

Lemma kn_m_spec nm n mask : fst (kn_m nm n mask) = kn n mask.
Proof. apply (masked_raw_spec false), nm_ok. Qed.

Lemma kn_rec_m_spec nm n mask : fst (kn_rec_m nm n mask) = kn_rec n mask.
Proof. apply (masked_raw_spec true), nm_ok. Qed.
