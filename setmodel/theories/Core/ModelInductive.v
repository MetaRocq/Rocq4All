(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping
  PCUICSigmaCalculus PCUICContextSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICIndexedSingleton.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelTelescope.

(** * Inductive types in the model

    An inductive type whose constructors do not mention it denotes, at given
    parameters and indices, the set of its constructors' values: a value in
    [Type] is [⟨ tag k ; enc bs ⟩], [k] the constructor and [bs] the values of
    its arguments, provided [bs] satisfies the constructor's telescope and
    the indices it determines are the given ones.  A proposition denotes the
    subset of [oneS = {∅}] that holds when such a constructor exists, and its
    constructors all denote [∅].  The declaration's terms are closed above the
    parameters, so they are interpreted in the empty environment. *)

Module ModelInductive (Import Z : IZFU).
Include ModelTelescope.ModelTelescope Z.
Import L.

Set Default Goal Selector "!".

Definition junk : nat -> ZFSet := fun _ => ∅.

Section Ind.
Context (g : genv).

(** ** The set of the assumption values a telescope admits *)

Fixpoint tset (v : valuation) (T : list context_decl) (γ : nat -> ZFSet) : ZFSet :=
  match T with
  | [] => setSingl ∅
  | d :: T =>
    match d.(decl_body) with
    | Some b => tset v T (scons (interp g v γ b) γ)
    | None =>
      ⋃ (repl (interp g v γ d.(decl_type))
           (fun a => repl (tset v T (scons a γ)) (fun e => ⟨ a ; e ⟩)))
    end
  end.

Lemma eqS_S_0 n : S n ≡ 0 -> FalseS.
Proof. intros e. exact (transpS (fun m => match m with 0 => FalseS | S _ => TrueS end) e ttS). Qed.

Lemma in_tset v T γ x :
  x ∈ tset v T γ ↔
  exS (list ZFSet) (fun bs => x ≡ enc bs ∧ #|bs| ≡ context_assumptions T ∧ tsat g v T γ bs).
Proof.
  induction T as [|d T IH] in γ, x |- *; cbn.
  - split.
    + intros h. apply inSetSingl in h. exists []. split; [exact h|split; [reflexivity|exact ttS]].
    + intros [bs [e [hl _]]]. apply inSetSingl. destruct bs; [exact e|].
      destruct (eqS_S_0 _ hl).
  - destruct decl_body as [b|]; [apply IH|]. split.
    + intros h. apply ZFinunion in h. destruct h as [y [hy hx]].
      apply in_repl in hy. destruct hy as [a [ha ey]].
      pose proof (transpS (fun Y => x ∈ Y) ey hx) as hx'.
      apply in_repl in hx'. destruct hx' as [e [he ex]].
      apply IH in he. destruct he as [bs [ee [hl hs]]].
      exists (a :: bs). split; [exact (trans ex (fequal (setMkPair a) ee))|].
      split; [exact (fequal S hl)|]. cbn. split; [exact ha|exact hs].
    + intros [[|a bs] [ex [hl hs]]]; [destruct (eqS_S_0 _ (sym hl))|].
      cbn in hs. destruct hs as [ha hs].
      apply ZFinunion. exists (repl (tset v T (scons a γ)) (fun e => ⟨ a ; e ⟩)). split.
      * apply in_repl. exists a. split; [exact ha|reflexivity].
      * apply in_repl. exists (enc bs). split; [|exact ex].
        apply IH. exists bs. split; [reflexivity|]. split; [|exact hs].
        cbn in hl. exact (fequal Nat.pred hl).
Qed.

(** ** Smallness of a telescope

    Every assumption's type is in the universe [𝕍 n], at every environment
    the telescope's earlier values reach. *)

Fixpoint tsmall (v : valuation) (n : nat) (T : list context_decl) (γ : nat -> ZFSet) : SProp :=
  match T with
  | [] => TrueS
  | d :: T =>
    match d.(decl_body) with
    | Some b => tsmall v n T (scons (interp g v γ b) γ)
    | None =>
      interp g v γ d.(decl_type) ∈ 𝕍 n ∧
      (∀ a ∈ interp g v γ d.(decl_type), tsmall v n T (scons a γ))
    end
  end.

Lemma tset_in_univ v n T γ : tsmall v n T γ -> tset v T γ ∈ 𝕍 n.
Proof.
  induction T as [|d T IH] in γ |- *; cbn.
  - intros _. apply setSingl_sorting, empty_in_univ.
  - destruct decl_body; [apply IH|]. intros [hA hT].
    assert (hrepl : ∀ a ∈ interp g v γ (decl_type d),
               repl (tset v T (scons a γ)) (fun e => ⟨ a ; e ⟩) ∈ 𝕍 n).
    { intros a ha. apply repl_in_univ; [exact (IH _ (hT a ha))|].
      intros e he. apply setMkPair_sorting.
      - exact (ZFuniv_trans _ _ _ ha hA).
      - exact (ZFuniv_trans _ _ _ he (IH _ (hT a ha))). }
    apply union_in_univ.
    + apply repl_in_univ; [exact hA|exact hrepl].
    + intros y hy. apply in_repl in hy. destruct hy as [a [ha ey]].
      exact (transpS (fun Y => Y ∈ 𝕍 n) (sym ey) (hrepl a ha)).
Qed.

(** ** Finite unions *)

Lemma in_union_list_mapi_rec {A} (f : nat -> A -> ZFSet) l k a x n :
  nth_error l k = Some a -> x ∈ f (n + k) a -> x ∈ union_list (mapi_rec f l n).
Proof.
  induction l as [|b l IH] in k, n |- *; intros hk hx; [destruct k; discriminate|].
  cbn. apply inSetUnion. destruct k as [|k]; cbn in hk.
  - injection hk as ->. left. now rw Nat.add_0_r in hx.
  - right. apply (IH k (S n) hk). now rw Nat.add_succ_r in hx.
Qed.

Lemma union_list_in_univ n l : all_in (fun x => x ∈ 𝕍 n) l -> union_list l ∈ 𝕍 n.
Proof.
  induction l as [|a l IH]; cbn; intros h; [apply empty_in_univ|].
  apply setUnion_typing; [exact (fstS h)|exact (IH (sndS h))].
Qed.

Lemma all_in_mapi_rec {A} (P : ZFSet -> SProp) (f : nat -> A -> ZFSet) l n :
  (forall k a, nth_error l k = Some a -> P (f (n + k) a)) -> all_in P (mapi_rec f l n).
Proof.
  induction l as [|b l IH] in n |- *; intros h; cbn; [exact ttS|].
  split.
  - specialize (h 0 b eq_refl). now rw Nat.add_0_r in h.
  - apply IH. intros k a hk. specialize (h (S k) a hk). now rw Nat.add_succ_r in h.
Qed.

(** ** The constructions *)

Definition ptel (mdecl : mutual_inductive_body) : list context_decl := List.rev mdecl.(ind_params).
Definition ctel (cdecl : constructor_body) : list context_decl := List.rev cdecl.(cstr_args).

Definition penv v mdecl (pv : list ZFSet) : nat -> ZFSet := tenv g v (ptel mdecl) junk pv.

Definition cindices v mdecl cdecl pv bs : list ZFSet :=
  map (interp g v (tenv g v (ctel cdecl) (penv v mdecl pv) bs)) cdecl.(cstr_indices).

Definition ctor_val (idecl : one_inductive_body) (k : nat) (bs : list ZFSet) : ZFSet :=
  if Sort.is_propositional idecl.(ind_sort) then ∅ else ⟨ tag k ; enc bs ⟩.

Definition ctor_fits v mdecl idecl pv iv (k : nat) (bs : list ZFSet) : SProp :=
  match nth_error idecl.(ind_ctors) k with
  | Some cdecl =>
    #|bs| ≡ context_assumptions cdecl.(cstr_args) ∧
    tsat g v (ctel cdecl) (penv v mdecl pv) bs ∧
    cindices v mdecl cdecl pv bs ≡ iv
  | None => FalseS
  end.

Definition is_ctor_val v mdecl idecl pv iv (x : ZFSet) : SProp :=
  exS nat (fun k => exS (list ZFSet) (fun bs =>
    x ≡ ctor_val idecl k bs ∧ ctor_fits v mdecl idecl pv iv k bs)).

Definition ind_carrier v mdecl idecl pv : ZFSet :=
  if Sort.is_propositional idecl.(ind_sort) then oneS
  else union_list (mapi (fun k cdecl =>
         repl (tset v (ctel cdecl) (penv v mdecl pv)) (fun e => ⟨ tag k ; e ⟩)) idecl.(ind_ctors)).

Definition ind_sem mdecl idecl (u : Instance.t) (v : valuation) (args : list ZFSet) : ZFSet :=
  let v' := subst_instance_valuation u v in
  let pv := firstn mdecl.(ind_npars) args in
  { x ϵ ind_carrier v' mdecl idecl pv ∣ is_ctor_val v' mdecl idecl pv (skipn mdecl.(ind_npars) args) x }.

Definition ctor_sem mdecl idecl (k : nat) (u : Instance.t) (v : valuation) (args : list ZFSet) : ZFSet :=
  ctor_val idecl k (skipn mdecl.(ind_npars) args).

Definition branch_bs (idecl : one_inductive_body) (m : nat) (cv : ZFSet) : list ZFSet :=
  if Sort.is_propositional idecl.(ind_sort) then repeat ∅ m else dec m (psnd cv).

(** The value of a field of a strict proposition, read from the index
    values [iv] of the type: the index value at the position of the result
    index that is this field ([constructor_index_position], the kernel's
    [constructor_indices_cover]) for a field with a relevant binder, and [∅]
    for a proof.  [k] is the position of the declaration in [cstr_args]. *)
Definition idx_field (idx : list term) (iv : list ZFSet) (k : nat) (d : context_decl) : ZFSet :=
  match d.(decl_name).(binder_relevance), constructor_index_position k idx with
  | Relevant, Some j => nth j iv ∅
  | _, _ => ∅
  end.

(** For a telescope, outermost first: one value for each assumption. *)
Fixpoint idx_fields_tel (idx : list term) (iv : list ZFSet) (T : list context_decl) : list ZFSet :=
  match T with
  | [] => []
  | d :: T =>
    match d.(decl_body) with
    | Some _ => idx_fields_tel idx iv T
    | None => idx_field idx iv #|T| d :: idx_fields_tel idx iv T
    end
  end.

Definition idx_fields (cdecl : constructor_body) (iv : list ZFSet) : list ZFSet :=
  idx_fields_tel cdecl.(cstr_indices) iv (ctel cdecl).

Lemma idx_fields_tel_length idx iv T : #|idx_fields_tel idx iv T| = context_assumptions T.
Proof.
  induction T as [|d T IH]; cbn; [reflexivity|].
  destruct (decl_body d); cbn; [exact IH|now rw IH].
Qed.

Lemma idx_fields_tel_ext idx iv T T' :
  map decl_body T = map decl_body T' -> map decl_name T = map decl_name T' ->
  idx_fields_tel idx iv T = idx_fields_tel idx iv T'.
Proof.
  revert T'. induction T as [|d T IH]; intros [|d' T'] hb hn; try discriminate; [reflexivity|].
  cbn in hb, hn. injection hb as hb1 hb2. injection hn as hn1 hn2.
  have el : #|T| = #|T'| by (rewrite -(length_map decl_body T) hb2 length_map; reflexivity).
  cbn. rewrite -hb1 (IH T' hb2 hn2). unfold idx_field. rewrite hn1 el. reflexivity.
Qed.

Lemma branch_fields_ext idecl idecl' cdecl cdecl' iv cv :
  idecl'.(ind_sort) = idecl.(ind_sort) ->
  cdecl'.(cstr_indices) = cdecl.(cstr_indices) ->
  map decl_body cdecl'.(cstr_args) = map decl_body cdecl.(cstr_args) ->
  map decl_name cdecl'.(cstr_args) = map decl_name cdecl.(cstr_args) ->
  context_assumptions cdecl'.(cstr_args) = context_assumptions cdecl.(cstr_args) ->
  (if Sort.is_propositional idecl'.(ind_sort)
   then (if Sort.is_sprop idecl'.(ind_sort) then idx_fields cdecl' iv
         else repeat ∅ (context_assumptions cdecl'.(cstr_args)))
   else branch_bs idecl' (context_assumptions cdecl'.(cstr_args)) cv) =
  (if Sort.is_propositional idecl.(ind_sort)
   then (if Sort.is_sprop idecl.(ind_sort) then idx_fields cdecl iv
         else repeat ∅ (context_assumptions cdecl.(cstr_args)))
   else branch_bs idecl (context_assumptions cdecl.(cstr_args)) cv).
Proof.
  intros es ei eb en ea. unfold branch_bs, idx_fields, ctel. rewrite es ei ea.
  rewrite (idx_fields_tel_ext _ iv (List.rev (cstr_args cdecl')) (List.rev (cstr_args cdecl))).
  - rewrite !map_rev. now f_equal.
  - rewrite !map_rev. now f_equal.
  - reflexivity.
Qed.

Lemma idx_fields_length cdecl iv : #|idx_fields cdecl iv| = context_assumptions cdecl.(cstr_args).
Proof. unfold idx_fields, ctel. now rw idx_fields_tel_length context_assumptions_rev. Qed.

Lemma idx_fields_tel_noidx iv T : idx_fields_tel [] iv T = repeat ∅ (context_assumptions T).
Proof.
  induction T as [|d T IH]; cbn; [reflexivity|].
  destruct (decl_body d); cbn; [exact IH|].
  rw IH. unfold idx_field. cbn. destruct (binder_relevance (decl_name d)); reflexivity.
Qed.

Lemma all_in_repeat_empty n : all_in (fun x => x ≡ ∅) (repeat ∅ n).
Proof. induction n; cbn; [exact ttS|split; [reflexivity|exact IHn]]. Qed.

Lemma idx_fields_tel_proofs idx iv T :
  forallb (fun d => match d.(decl_body) with
     | Some _ => true
     | None => match d.(decl_name).(binder_relevance) with
       | Irrelevant => true | Relevant => false end
     end) T = true ->
  idx_fields_tel idx iv T = repeat ∅ (context_assumptions T).
Proof.
  induction T as [|d T IH]; cbn; [reflexivity|].
  intros h. apply andb_true_iff in h. destruct h as [h1 h2].
  destruct (decl_body d); cbn; [exact (IH h2)|].
  rw (IH h2). unfold idx_field. destruct (binder_relevance (decl_name d)); [discriminate|reflexivity].
Qed.

(** When every field is a proof, the fields are all [∅]. *)
Lemma idx_fields_proofs cdecl iv :
  constructor_fields_are_proofs cdecl = true ->
  idx_fields cdecl iv = repeat ∅ (context_assumptions cdecl.(cstr_args)).
Proof.
  intros h. unfold idx_fields, ctel. rw idx_fields_tel_proofs.
  - unfold constructor_fields_are_proofs in h. now rw forallb_rev.
  - now rw context_assumptions_rev.
Qed.

(** The fields of the constructor of a proposition, given the index values
    of its type: read from the indices for a strict proposition
    ([Sort.sSProp]), all [∅] for [Prop]. *)
Definition prop_fields (idecl : one_inductive_body) (cdecl : constructor_body) (iv : list ZFSet)
  : list ZFSet :=
  if Sort.is_sprop idecl.(ind_sort) then idx_fields cdecl iv
  else repeat ∅ (context_assumptions cdecl.(cstr_args)).

Lemma prop_fields_length idecl cdecl iv :
  #|prop_fields idecl cdecl iv| = context_assumptions cdecl.(cstr_args).
Proof.
  unfold prop_fields. destruct Sort.is_sprop; [apply idx_fields_length|apply repeat_length].
Qed.

Lemma prop_fields_proofs idecl cdecl iv :
  constructor_fields_are_proofs cdecl = true ->
  prop_fields idecl cdecl iv = repeat ∅ (context_assumptions cdecl.(cstr_args)).
Proof.
  intros h. unfold prop_fields. destruct Sort.is_sprop; [now apply idx_fields_proofs|reflexivity].
Qed.

(** The values of the fields a branch binds, given the index values [iv] of
    the scrutinee's type and the scrutinee [cv]. *)
Lemma prop_fields_ext idecl idecl' cdecl cdecl' iv :
  idecl'.(ind_sort) = idecl.(ind_sort) ->
  cdecl'.(cstr_indices) = cdecl.(cstr_indices) ->
  map decl_body cdecl'.(cstr_args) = map decl_body cdecl.(cstr_args) ->
  map decl_name cdecl'.(cstr_args) = map decl_name cdecl.(cstr_args) ->
  context_assumptions cdecl'.(cstr_args) = context_assumptions cdecl.(cstr_args) ->
  prop_fields idecl' cdecl' iv = prop_fields idecl cdecl iv.
Proof.
  intros es ei eb en ea. unfold prop_fields, idx_fields, ctel. rewrite es ei ea.
  rewrite (idx_fields_tel_ext _ iv (List.rev (cstr_args cdecl')) (List.rev (cstr_args cdecl))).
  - rewrite !map_rev. now f_equal.
  - rewrite !map_rev. now f_equal.
  - reflexivity.
Qed.

Lemma prop_fields_nonsprop_len idecl cdecl iv bs :
  Sort.is_sprop idecl.(ind_sort) = false -> bs ≡ prop_fields idecl cdecl iv -> bs ≡ repeat ∅ #|bs|.
Proof.
  intros e h. refine (transpS (fun l => l ≡ repeat ∅ #|l|) (sym h) _).
  unfold prop_fields. rw e repeat_length. reflexivity.
Qed.

Lemma prop_fields_noidx idecl cdecl iv : cdecl.(cstr_indices) = [] ->
  prop_fields idecl cdecl iv = repeat ∅ (context_assumptions cdecl.(cstr_args)).
Proof.
  intros e. unfold prop_fields, idx_fields. rw e idx_fields_tel_noidx.
  unfold ctel. rw context_assumptions_rev. now destruct Sort.is_sprop.
Qed.

Definition branch_fields (idecl : one_inductive_body) (cdecl : constructor_body)
    (iv : list ZFSet) (cv : ZFSet) : list ZFSet :=
  if Sort.is_propositional idecl.(ind_sort) then prop_fields idecl cdecl iv
  else branch_bs idecl (context_assumptions cdecl.(cstr_args)) cv.

Lemma branch_fields_rel idecl cdecl iv cv :
  Sort.is_propositional idecl.(ind_sort) = false ->
  branch_fields idecl cdecl iv cv = branch_bs idecl (context_assumptions cdecl.(cstr_args)) cv.
Proof. intros h. unfold branch_fields. now rw h. Qed.

Lemma branch_fields_prop idecl cdecl iv cv :
  Sort.is_propositional idecl.(ind_sort) = true ->
  branch_fields idecl cdecl iv cv = prop_fields idecl cdecl iv.
Proof. intros h. unfold branch_fields. now rw h. Qed.

(** With proofs only, as before the index values were read. *)
(** For [Prop], and for a strict proposition whose fields are proofs, the
    fields do not depend on the index values. *)
Lemma prop_fields_sproofs idecl cdecl iv :
  (Sort.is_sprop idecl.(ind_sort) -> constructor_fields_are_proofs cdecl = true) ->
  prop_fields idecl cdecl iv = repeat ∅ (context_assumptions cdecl.(cstr_args)).
Proof.
  intros h. unfold prop_fields. destruct Sort.is_sprop; [|reflexivity].
  now apply idx_fields_proofs, h.
Qed.

Lemma branch_fields_proofs idecl cdecl iv cv :
  (Sort.is_propositional idecl.(ind_sort) = true -> constructor_fields_are_proofs cdecl = true) ->
  branch_fields idecl cdecl iv cv = branch_bs idecl (context_assumptions cdecl.(cstr_args)) cv.
Proof.
  intros h. unfold branch_fields, branch_bs.
  destruct (Sort.is_propositional (ind_sort idecl)); [|reflexivity].
  now apply prop_fields_proofs, h.
Qed.

(** ** The fields are determined by the indices

    [env_fields T E] reads the values of the assumptions of the telescope
    [T] back from the environment [E] it produced. *)
Fixpoint env_fields (T : list context_decl) (E : nat -> ZFSet) : list ZFSet :=
  match T with
  | [] => []
  | d :: T =>
    match d.(decl_body) with
    | Some _ => env_fields T E
    | None => E #|T| :: env_fields T E
    end
  end.

Lemma env_fields_ext T E E' : (forall i, E i ≡ E' i) -> env_fields T E ≡ env_fields T E'.
Proof.
  intros e. induction T as [|d T IH]; cbn; [reflexivity|].
  destruct (decl_body d); [exact IH|].
  exact (fequal2 (fun x y => x :: y) (e _) IH).
Qed.

Lemma env_fields_tenv v T : forall γ bs, #|bs| = context_assumptions T ->
  env_fields T (tenv g v T γ bs) ≡ bs.
Proof.
  induction T as [|d T IH]; intros γ bs hl.
  - destruct bs; [reflexivity|discriminate].
  - destruct d as [na [b|] ty]; cbn in *; [exact (IH _ _ hl)|].
    destruct bs as [|b bs]; [discriminate|].
    have hl' : #|bs| = context_assumptions T by (simpl in hl; lia).
    cbn. refine (fequal2 (fun x y => x :: y) _ (IH _ _ hl')).
    pose proof (tenv_shift g v T (scons b γ) bs 0) as h. rw Nat.add_0_r in h. exact h.
Qed.

Lemma idx_fields_tel_env idx iv T E :
  (forall k d, nth_error (List.rev T) k = Some d -> d.(decl_body) = None ->
     idx_field idx iv k d ≡ E k) ->
  idx_fields_tel idx iv T ≡ env_fields T E.
Proof.
  induction T as [|d T IH]; cbn; intros h; [reflexivity|].
  assert (hT : forall k d0, nth_error (List.rev T) k = Some d0 -> d0.(decl_body) = None ->
     idx_field idx iv k d0 ≡ E k).
  { intros k d0 hk. apply h. rw nth_error_app1; [|exact hk].
    apply nth_error_Some_length in hk. exact hk. }
  destruct (decl_body d) eqn:hb; [exact (IH hT)|].
  refine (fequal2 (fun x y => x :: y) _ (IH hT)).
  apply h; [|exact hb]. rw nth_error_app2; autorewrite with len; rw ?Nat.sub_diag; try lia; reflexivity.
Qed.

Lemma all_in_env_fields (P : ZFSet -> SProp) T E :
  all_in P (env_fields T E) ->
  forall k d, nth_error (List.rev T) k = Some d -> d.(decl_body) = None -> P (E k).
Proof.
  induction T as [|d T IH]; cbn; intros h k d0 hk hb; [destruct k; discriminate|].
  destruct (Nat.ltb_spec k #|List.rev T|) as [hlt|hge].
  - rw nth_error_app1 in hk; [exact hlt|].
    destruct (decl_body d); [exact (IH h _ _ hk hb)|exact (IH (sndS h) _ _ hk hb)].
  - rw nth_error_app2 in hk; [exact hge|].
    destruct (k - #|List.rev T|) as [|n] eqn:e; [|destruct n; discriminate].
    cbn in hk. injection hk as ->. rw hb in h. autorewrite with len in hge, e.
    replace k with #|T| by lia. exact (fstS h).
Qed.

Lemma interp_up_rel v E k t : up_rel k t -> interp g v E t = E k.
Proof. induction 1; cbn; [reflexivity|assumption|assumption]. Qed.

(** A field with a relevant binder that an index supplies is the value of
    that index. *)
Lemma idx_field_fit v mdecl cdecl pv bs iv k d :
  cindices v mdecl cdecl pv bs ≡ iv ->
  d.(decl_name).(binder_relevance) = Relevant ->
  forall j, constructor_index_position k cdecl.(cstr_indices) = Some j ->
  idx_field cdecl.(cstr_indices) iv k d ≡ tenv g v (ctel cdecl) (penv v mdecl pv) bs k.
Proof.
  intros hi hr j hj. unfold idx_field. rw hr hj.
  destruct (constructor_index_position_sound _ _ _ hj) as [t [ht hu]].
  refine (transpS (fun l => nth j l ∅ ≡ _) hi _). unfold cindices.
  rw (nth_indep _ ∅ (interp g v (tenv g v (ctel cdecl) (penv v mdecl pv) bs) (tRel 0))).
  { rw length_map. now apply nth_error_Some_length in ht. }
  rw map_nth (nth_error_nth _ _ _ ht). rw (interp_up_rel _ _ _ _ hu). reflexivity.
Qed.

(** The determination of the fields: every field that is not supplied by
    an index being [∅], the fields are those read from the indices. *)
Lemma idx_fields_det v mdecl cdecl pv bs iv :
  #|bs| = context_assumptions cdecl.(cstr_args) ->
  cindices v mdecl cdecl pv bs ≡ iv ->
  (forall k d, nth_error cdecl.(cstr_args) k = Some d -> d.(decl_body) = None ->
     match d.(decl_name).(binder_relevance), constructor_index_position k cdecl.(cstr_indices) with
     | Relevant, Some _ => TrueS
     | _, _ => tenv g v (ctel cdecl) (penv v mdecl pv) bs k ≡ ∅
     end) ->
  bs ≡ idx_fields cdecl iv.
Proof.
  intros hl hi h.
  refine (trans (sym (env_fields_tenv v (ctel cdecl) (penv v mdecl pv) bs _)) _).
  { unfold ctel. now rw context_assumptions_rev. }
  apply sym. unfold idx_fields. apply idx_fields_tel_env. intros k d hk hb.
  unfold ctel in hk. rw rev_involutive in hk. specialize (h k d hk hb).
  destruct (binder_relevance (decl_name d)) eqn:hr.
  - destruct (constructor_index_position k (cstr_indices cdecl)) as [j|] eqn:hj.
    + exact (idx_field_fit v mdecl cdecl pv bs iv k d hi hr j hj).
    + unfold idx_field. rw hr hj. exact (sym h).
  - unfold idx_field. rw hr. exact (sym h).
Qed.

(** In particular when the fields are all [∅]. *)
Lemma prop_fields_empty v mdecl idecl cdecl pv bs iv :
  #|bs| = context_assumptions cdecl.(cstr_args) ->
  cindices v mdecl cdecl pv bs ≡ iv ->
  all_in (fun x => x ≡ ∅) bs ->
  bs ≡ prop_fields idecl cdecl iv.
Proof.
  intros hl hi ha. unfold prop_fields. destruct Sort.is_sprop.
  - apply (idx_fields_det v mdecl cdecl pv bs iv hl hi). intros k d hk hb.
    assert (he : tenv g v (ctel cdecl) (penv v mdecl pv) bs k ≡ ∅).
    { refine (all_in_env_fields (fun x => x ≡ ∅) (ctel cdecl) _ _ k d _ hb).
      - refine (transpS (all_in _) (sym (env_fields_tenv v (ctel cdecl) (penv v mdecl pv) bs _)) ha).
        unfold ctel. now rw context_assumptions_rev.
      - unfold ctel. now rw rev_involutive. }
    destruct (binder_relevance (decl_name d)); [destruct constructor_index_position|]; try exact he.
    constructor.
  - revert ha. rw -hl. clear. induction bs as [|b bs IH]; cbn; intros h; [reflexivity|].
    exact (fequal2 (fun x y => x :: y) (fstS h) (IH (sndS h))).
Qed.

(** The fields selected by [R] are [∅]: a statement about the values
    alone. *)
Fixpoint irr_empty (R : context_decl -> Prop) (T : list context_decl) (bs : list ZFSet) : SProp :=
  match T with
  | [] => TrueS
  | d :: T =>
    match d.(decl_body) with
    | Some _ => irr_empty R T bs
    | None => (R d -> hd ∅ bs ≡ ∅) ∧ irr_empty R T (tl bs)
    end
  end.

Lemma irr_empty_env R T E :
  irr_empty R T (env_fields T E) ->
  forall k d, nth_error (List.rev T) k = Some d -> d.(decl_body) = None -> R d -> E k ≡ ∅.
Proof.
  induction T as [|d T IH]; cbn; intros h k d0 hk hb hr; [destruct k; discriminate|].
  destruct (Nat.ltb_spec k #|List.rev T|) as [hlt|hge].
  - rw nth_error_app1 in hk; [exact hlt|].
    destruct (decl_body d); [exact (IH h _ _ hk hb hr)|exact (IH (sndS h) _ _ hk hb hr)].
  - rw nth_error_app2 in hk; [exact hge|].
    destruct (k - #|List.rev T|) as [|n] eqn:e; [|destruct n; discriminate].
    cbn in hk. injection hk as ->. rw hb in h. autorewrite with len in hge, e.
    replace k with #|T| by lia. exact (fstS h hr).
Qed.

Lemma irr_empty_all T : forall bs, irr_empty (fun _ => True) T bs -> #|bs| = context_assumptions T ->
  all_in (fun x => x ≡ ∅) bs.
Proof.
  induction T as [|d T IH]; intros bs h hl.
  - destruct bs; [exact ttS|discriminate].
  - destruct d as [na [b|] ty]; cbn in *; [exact (IH _ h hl)|].
    destruct bs as [|b bs]; [discriminate|].
    have hl' : #|bs| = context_assumptions T by (simpl in hl; lia).
    cbn in h. split; [exact (fstS h I)|exact (IH _ (sndS h) hl')].
Qed.

(** The determination of the fields of a constructor whose data fields the
    indices supply, the others being [∅]. *)
Lemma idx_fields_cover v mdecl cdecl pv bs iv :
  #|bs| = context_assumptions cdecl.(cstr_args) ->
  cindices v mdecl cdecl pv bs ≡ iv ->
  constructor_indices_cover cdecl ->
  irr_empty (fun d => d.(decl_name).(binder_relevance) = Irrelevant) (ctel cdecl) bs ->
  bs ≡ idx_fields cdecl iv.
Proof.
  intros hl hi hc hirr. apply (idx_fields_det v mdecl cdecl pv bs iv hl hi). intros k d hk hb.
  destruct (binder_relevance (decl_name d)) eqn:hr.
  - pose proof (hc k d hk hb hr) as hex. apply constructor_index_position_complete in hex.
    destruct hex as [j ->]. constructor.
  - refine (irr_empty_env (fun d => d.(decl_name).(binder_relevance) = Irrelevant) (ctel cdecl) _ _ k d _ hb hr).
    + refine (transpS (irr_empty (fun d => d.(decl_name).(binder_relevance) = Irrelevant) (ctel cdecl)) (sym (env_fields_tenv v (ctel cdecl) (penv v mdecl pv) bs _)) hirr).
      unfold ctel. now rw context_assumptions_rev.
    + unfold ctel. now rw rev_involutive.
Qed.

Definition branch_sem mdecl idecl (k : nat) (u : Instance.t) (v : valuation)
    (pv iv : list ZFSet) (cv : ZFSet) : list ZFSet :=
  match nth_error idecl.(ind_ctors) k with
  | Some cdecl =>
    let v' := subst_instance_valuation u v in
    map (tenv g v' (ctel cdecl) (penv v' mdecl pv) (branch_fields idecl cdecl iv cv))
      (seq 0 #|cdecl.(cstr_args)|)
  | None => []
  end.

(** ** Introduction and elimination *)

Lemma ind_sem_intro mdecl idecl k u v pv iv bs :
  #|pv| = mdecl.(ind_npars) ->
  ctor_fits (subst_instance_valuation u v) mdecl idecl pv iv k bs ->
  ctor_sem mdecl idecl k u v (pv ++ bs) ∈ ind_sem mdecl idecl u v (pv ++ iv).
Proof.
  intros hpv hfit. unfold ctor_sem, ind_sem.
  rw !firstn_app_left // !skipn_all_app_eq //.
  apply ZFincomp. split.
  - unfold ind_carrier, ctor_val.
    destruct (Sort.is_propositional (ind_sort idecl)); [exact empty_in_oneS|].
    unfold ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk;
      [|destruct hfit].
    destruct hfit as [hl [hs _]].
    apply (in_union_list_mapi_rec _ _ k cdecl _ 0 hk). cbn.
    apply in_repl. exists (enc bs). split; [|reflexivity].
    apply in_tset. exists bs. split; [reflexivity|]. split; [|exact hs].
    refine (trans hl _). unfold ctel. now rw context_assumptions_rev.
  - exists k. exists bs. split; [reflexivity|exact hfit].
Qed.

Lemma ind_sem_elim mdecl idecl u v pv iv x :
  #|pv| = mdecl.(ind_npars) ->
  x ∈ ind_sem mdecl idecl u v (pv ++ iv) ->
  is_ctor_val (subst_instance_valuation u v) mdecl idecl pv iv x.
Proof.
  intros hpv hx. unfold ind_sem in hx.
  rw !firstn_app_left // !skipn_all_app_eq // in hx.
  apply ZFincomp in hx. exact (sndS hx).
Qed.

Lemma dec_ctor_val idecl k bs :
  Sort.is_propositional idecl.(ind_sort) = false ->
  branch_bs idecl #|bs| (ctor_val idecl k bs) ≡ bs.
Proof.
  intros hrel. unfold branch_bs, ctor_val. rw hrel.
  refine (trans (fequal (dec #|bs|) (psnd_pair _ _)) _). apply dec_enc.
Qed.

(** An empty constructor list denotes the empty family, independently of
    parameters, indices and the interpretation of its surrounding context. *)
Lemma ind_sem_empty mdecl idecl u v args :
 idecl.(ind_ctors) = [] -> ind_sem mdecl idecl u v args ≡ ∅.
Proof.
 intro empty. apply ZFext.
 - intros x member. unfold ind_sem in member. apply ZFincomp in member.
   destruct member as [_ [k [bs [_ fits]]]]. unfold ctor_fits in fits.
   rw empty in fits. destruct k; contradiction.
 - intros x member. destruct (ZFinempty _ member).
Qed.

End Ind.

(** What a declaration's well-formedness says of the scope of its terms. *)
Record ind_closed (P : kername -> bool) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) : Prop := {
  ic_npars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params);
  ic_params : tclosed P 0 (List.rev mdecl.(ind_params));
  ic_ctors : Forall (fun cdecl =>
    tclosed P #|mdecl.(ind_params)| (List.rev cdecl.(cstr_args)) /\
    forallb (wfm P (#|cdecl.(cstr_args)| + #|mdecl.(ind_params)|)) cdecl.(cstr_indices) /\
    #|cdecl.(cstr_indices)| = context_assumptions idecl.(ind_indices))
    idecl.(ind_ctors)
}.

(** ** Changing the interpretation of a declaration's terms

    The constructions above read the declaration's terms only through
    [interp].  Two pairs of a global interpretation and a valuation that
    interpret those terms alike therefore give the same sets: at two
    valuations that agree on the universes, or at two global interpretations
    that agree on the names the terms mention. *)

Fixpoint tagree g1 v1 g2 v2 (T : list context_decl) : SProp :=
  match T with
  | [] => TrueS
  | d :: T =>
    (forall γ, interp g1 v1 γ d.(decl_type) ≡ interp g2 v2 γ d.(decl_type)) ∧
    match d.(decl_body) with
    | Some b => (forall γ, interp g1 v1 γ b ≡ interp g2 v2 γ b) ∧ tagree g1 v1 g2 v2 T
    | None => tagree g1 v1 g2 v2 T
    end
  end.

Lemma tagree_sym g1 v1 g2 v2 T : tagree g1 v1 g2 v2 T -> tagree g2 v2 g1 v1 T.
Proof.
  induction T as [|d T IH]; cbn; [intros h; exact h|].
  destruct (decl_body d).
  - intros [h1 [h2 h3]]. split; [intros γ; exact (sym (h1 γ))|].
    split; [intros γ; exact (sym (h2 γ))|exact (IH h3)].
  - intros [h1 h2]. split; [intros γ; exact (sym (h1 γ))|exact (IH h2)].
Qed.

Lemma tenv_agree g1 v1 g2 v2 T γ γ' bs :
  tagree g1 v1 g2 v2 T -> (forall i, γ i ≡ γ' i) ->
  forall i, tenv g1 v1 T γ bs i ≡ tenv g2 v2 T γ' bs i.
Proof.
  induction T as [|d T IH] in γ, γ', bs |- *; cbn; [intros _ e; exact e|].
  destruct (decl_body d) as [b|].
  - intros [_ [hb ha]] e. apply IH; [exact ha|]. apply scons_ext; [|exact e].
    exact (trans (hb γ) (interp_ext _ _ _ _ _ e)).
  - intros [_ ha] e. apply IH; [exact ha|]. apply scons_ext; [reflexivity|exact e].
Qed.

Lemma tsat_agree g1 v1 g2 v2 T γ γ' bs :
  tagree g1 v1 g2 v2 T -> (forall i, γ i ≡ γ' i) ->
  tsat g1 v1 T γ bs -> tsat g2 v2 T γ' bs.
Proof.
  induction T as [|d T IH] in γ, γ', bs |- *; cbn; [intros _ _ h; exact h|].
  destruct (decl_body d) as [b|].
  - intros [_ [hb ha]] e. apply IH; [exact ha|]. apply scons_ext; [|exact e].
    exact (trans (hb γ) (interp_ext _ _ _ _ _ e)).
  - intros [hty ha] e [h1 h2]. split.
    + exact (transpS (fun X => _ ∈ X) (trans (hty γ) (interp_ext _ _ _ _ _ e)) h1).
    + exact (IH _ _ _ ha (scons_ext _ _ _ _ (eqS_refl _) e) h2).
Qed.

Lemma tset_agree g1 v1 g2 v2 T γ γ' :
  tagree g1 v1 g2 v2 T -> (forall i, γ i ≡ γ' i) -> tset g1 v1 T γ ≡ tset g2 v2 T γ'.
Proof.
  intros ha e. apply ZFext; intros x hx; apply in_tset in hx; apply in_tset;
    destruct hx as [bs [h1 [h2 h3]]]; exists bs; split; try exact h1; split; try exact h2.
  - exact (tsat_agree _ _ _ _ _ _ _ _ ha e h3).
  - exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ ha) (fun i => sym (e i)) h3).
Qed.

Lemma tsmall_agree g1 v1 g2 v2 n T γ γ' :
  tagree g1 v1 g2 v2 T -> (forall i, γ i ≡ γ' i) ->
  tsmall g1 v1 n T γ -> tsmall g2 v2 n T γ'.
Proof.
  induction T as [|d T IH] in γ, γ' |- *; cbn; [intros _ _ h; exact h|].
  destruct (decl_body d) as [b|].
  - intros [_ [hb ha]] e. apply IH; [exact ha|]. apply scons_ext; [|exact e].
    exact (trans (hb γ) (interp_ext _ _ _ _ _ e)).
  - intros [hty ha] e [h1 h2].
    pose proof (trans (hty γ) (interp_ext g2 v2 (decl_type d) _ _ e)) as et.
    split.
    + exact (transpS (fun X => X ∈ 𝕍 n) et h1).
    + intros a ha'. apply (IH _ _ ha (scons_ext _ _ _ _ (eqS_refl a) e)).
      apply h2. exact (transpS (fun X => a ∈ X) (sym et) ha').
Qed.

Definition ind_agree g1 v1 g2 v2 mdecl idecl : SProp :=
  tagree g1 v1 g2 v2 (ptel mdecl) ∧
  (forall k cdecl, nth_error idecl.(ind_ctors) k = Some cdecl ->
     tagree g1 v1 g2 v2 (ctel cdecl) ∧
     forall γ, map (interp g1 v1 γ) cdecl.(cstr_indices) ≡ map (interp g2 v2 γ) cdecl.(cstr_indices)).

Lemma ind_agree_sym g1 v1 g2 v2 mdecl idecl :
  ind_agree g1 v1 g2 v2 mdecl idecl -> ind_agree g2 v2 g1 v1 mdecl idecl.
Proof.
  intros [hp hc]. split; [exact (tagree_sym _ _ _ _ _ hp)|].
  intros k cdecl hk. destruct (hc k cdecl hk) as [ht hi].
  split; [exact (tagree_sym _ _ _ _ _ ht)|intros γ; exact (sym (hi γ))].
Qed.

Lemma penv_agree g1 v1 g2 v2 mdecl pv :
  tagree g1 v1 g2 v2 (ptel mdecl) -> forall i, penv g1 v1 mdecl pv i ≡ penv g2 v2 mdecl pv i.
Proof. intros h. exact (tenv_agree _ _ _ _ _ _ _ _ h (fun i => eqS_refl _)). Qed.

Lemma map_interp_env g v (E E' : nat -> ZFSet) l :
  (forall i, E i ≡ E' i) -> map (interp g v E) l ≡ map (interp g v E') l.
Proof.
  intros e. induction l as [|t l IH]; cbn; [reflexivity|].
  exact (fequal2 (fun x y => x :: y) (interp_ext _ _ _ _ _ e) IH).
Qed.

Lemma ctor_fits_agree g1 v1 g2 v2 mdecl idecl pv iv k bs :
  ind_agree g1 v1 g2 v2 mdecl idecl ->
  ctor_fits g1 v1 mdecl idecl pv iv k bs -> ctor_fits g2 v2 mdecl idecl pv iv k bs.
Proof.
  intros [hp hc]. unfold ctor_fits.
  destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|intros h; exact h].
  destruct (hc k cdecl hk) as [ht hi].
  intros [h1 [h2 h3]]. split; [exact h1|split].
  - exact (tsat_agree _ _ _ _ _ _ _ _ ht (penv_agree _ _ _ _ _ _ hp) h2).
  - refine (trans _ h3). unfold cindices. apply sym. refine (trans (hi _) _).
    apply map_interp_env.
    exact (tenv_agree _ _ _ _ _ _ _ _ ht (penv_agree _ _ _ _ _ _ hp)).
Qed.

Lemma cindices_agree g1 v1 g2 v2 mdecl idecl k cdecl pv bs :
  ind_agree g1 v1 g2 v2 mdecl idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  cindices g1 v1 mdecl cdecl pv bs ≡ cindices g2 v2 mdecl cdecl pv bs.
Proof.
  intros [hp hc] hk. destruct (hc k cdecl hk) as [ht hi].
  unfold cindices. refine (trans (hi _) _). apply map_interp_env.
  exact (tenv_agree _ _ _ _ _ _ _ _ ht (penv_agree _ _ _ _ _ _ hp)).
Qed.

Lemma is_ctor_val_agree g1 v1 g2 v2 mdecl idecl pv iv x :
  ind_agree g1 v1 g2 v2 mdecl idecl ->
  is_ctor_val g1 v1 mdecl idecl pv iv x -> is_ctor_val g2 v2 mdecl idecl pv iv x.
Proof.
  intros ha [k [bs [h1 h2]]]. exists k. exists bs.
  split; [exact h1|exact (ctor_fits_agree _ _ _ _ _ _ _ _ _ _ ha h2)].
Qed.

Lemma mapi_rec_eqS_nth {A} (f f' : nat -> A -> ZFSet) l n :
  (forall k a, nth_error l k = Some a -> f (n + k) a ≡ f' (n + k) a) ->
  mapi_rec f l n ≡ mapi_rec f' l n.
Proof.
  induction l as [|a l IH] in n |- *; intros h; cbn; [reflexivity|].
  refine (fequal2 (fun x y => x :: y) _ _).
  - specialize (h 0 a eq_refl). now rw Nat.add_0_r in h.
  - apply IH. intros k b hk. specialize (h (S k) b hk). now rw Nat.add_succ_r in h.
Qed.

Lemma ind_carrier_agree g1 v1 g2 v2 mdecl idecl pv :
  ind_agree g1 v1 g2 v2 mdecl idecl ->
  ind_carrier g1 v1 mdecl idecl pv ≡ ind_carrier g2 v2 mdecl idecl pv.
Proof.
  intros [hp hc]. unfold ind_carrier. destruct Sort.is_propositional; [reflexivity|].
  apply fequal. unfold mapi. apply mapi_rec_eqS_nth. intros k cdecl hk.
  destruct (hc k cdecl hk) as [ht _].
  exact (fequal (fun X => repl X _) (tset_agree _ _ _ _ _ _ _ ht (penv_agree _ _ _ _ _ _ hp))).
Qed.

Lemma ind_sem_agree g1 g2 mdecl idecl u1 v1 u2 v2 args :
  ind_agree g1 (subst_instance_valuation u1 v1) g2 (subst_instance_valuation u2 v2) mdecl idecl ->
  ind_sem g1 mdecl idecl u1 v1 args ≡ ind_sem g2 mdecl idecl u2 v2 args.
Proof.
  intros ha. unfold ind_sem.
  pose proof (ind_carrier_agree _ _ _ _ mdecl idecl (firstn mdecl.(ind_npars) args) ha) as hc.
  apply ZFext; intros x hx; apply ZFincomp in hx; apply ZFincomp; destruct hx as [h1 h2]; split.
  - exact (transpS (fun X => x ∈ X) hc h1).
  - exact (is_ctor_val_agree _ _ _ _ _ _ _ _ _ ha h2).
  - exact (transpS (fun X => x ∈ X) (sym hc) h1).
  - exact (is_ctor_val_agree _ _ _ _ _ _ _ _ _ (ind_agree_sym _ _ _ _ _ _ ha) h2).
Qed.

Lemma branch_sem_agree g1 g2 mdecl idecl k u1 v1 u2 v2 pv iv cv :
  ind_agree g1 (subst_instance_valuation u1 v1) g2 (subst_instance_valuation u2 v2) mdecl idecl ->
  branch_sem g1 mdecl idecl k u1 v1 pv iv cv ≡ branch_sem g2 mdecl idecl k u2 v2 pv iv cv.
Proof.
  intros [hp hc]. unfold branch_sem.
  destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|reflexivity].
  destruct (hc k cdecl hk) as [ht _].
  apply map_eqS. induction (seq 0 #|cstr_args cdecl|) as [|i l IH]; constructor; [|exact IH].
  constructor. exact (tenv_agree _ _ _ _ _ _ _ _ ht (penv_agree _ _ _ _ _ _ hp) i).
Qed.

(** *** Where agreement comes from *)

Lemma tagree_vagree g v1 v2 T : genv_ok g -> vagree v1 v2 -> tagree g v1 g v2 T.
Proof.
  intros hg hv. induction T as [|d T IH]; cbn; [exact ttS|].
  split; [intros γ; exact (interp_agree _ _ _ _ _ hg hv)|].
  destruct (decl_body d); [|exact IH].
  split; [intros γ; exact (interp_agree _ _ _ _ _ hg hv)|exact IH].
Qed.

Lemma map_interp_vagree g v1 v2 γ l :
  genv_ok g -> vagree v1 v2 -> map (interp g v1 γ) l ≡ map (interp g v2 γ) l.
Proof.
  intros hg hv. induction l as [|t l IH]; cbn; [reflexivity|].
  exact (fequal2 (fun x y => x :: y) (interp_agree _ _ _ _ _ hg hv) IH).
Qed.

Lemma ind_agree_vagree g v1 v2 mdecl idecl :
  genv_ok g -> vagree v1 v2 -> ind_agree g v1 g v2 mdecl idecl.
Proof.
  intros hg hv. split; [exact (tagree_vagree _ _ _ _ hg hv)|].
  intros k cdecl _. split; [exact (tagree_vagree _ _ _ _ hg hv)|].
  intros γ. exact (map_interp_vagree _ _ _ _ _ hg hv).
Qed.

Lemma tagree_tclosed P g1 g2 v k T :
  genv_agree P g1 g2 -> tclosed P k T -> tagree g1 v g2 v T.
Proof.
  intros hg. induction T as [|d T IH] in k |- *; cbn; [intros _; exact ttS|].
  destruct (decl_body d) as [b|]; cbn; intros h; apply andb_prop in h; destruct h as [h h3];
    apply andb_prop in h; destruct h as [h1 h2].
  - split; [intros γ; exact (interp_genv _ _ _ _ _ γ P h1 hg)|].
    split; [intros γ; exact (interp_genv _ _ _ _ _ γ P h2 hg)|exact (IH _ h3)].
  - split; [intros γ; exact (interp_genv _ _ _ _ _ γ P h1 hg)|exact (IH _ h3)].
Qed.

Lemma map_interp_genv P g1 g2 v k γ l :
  genv_agree P g1 g2 -> forallb (wfm P k) l -> map (interp g1 v γ) l ≡ map (interp g2 v γ) l.
Proof.
  intros hg. induction l as [|t l IH]; cbn; [reflexivity|].
  intros h. apply andb_prop in h. destruct h as [h1 h2].
  exact (fequal2 (fun x y => x :: y) (interp_genv _ _ _ _ _ γ P h1 hg) (IH h2)).
Qed.

Lemma ind_agree_closed P g1 g2 v mdecl idecl :
  genv_agree P g1 g2 -> ind_closed P mdecl idecl -> ind_agree g1 v g2 v mdecl idecl.
Proof.
  intros hg hcl. split; [exact (tagree_tclosed _ _ _ _ _ _ hg (ic_params _ _ _ hcl))|].
  intros k cdecl hk.
  destruct (proj1 (Forall_forall _ _) (ic_ctors _ _ _ hcl) cdecl (nth_error_In _ _ hk))
    as [ha [hi _]].
  split; [exact (tagree_tclosed _ _ _ _ _ _ hg ha)|].
  intros γ. exact (map_interp_genv _ _ _ _ _ γ _ hg hi).
Qed.

End ModelInductive.
