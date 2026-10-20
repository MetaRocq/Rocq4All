(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping
  PCUICSigmaCalculus PCUICContextSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelTelescope.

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

Definition branch_sem mdecl idecl (k : nat) (u : Instance.t) (v : valuation)
    (pv : list ZFSet) (cv : ZFSet) : list ZFSet :=
  match nth_error idecl.(ind_ctors) k with
  | Some cdecl =>
    let v' := subst_instance_valuation u v in
    map (tenv g v' (ctel cdecl) (penv v' mdecl pv)
           (branch_bs idecl (context_assumptions cdecl.(cstr_args)) cv))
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

End Ind.

(** What a declaration's well-formedness says of the scope of its terms. *)
Record ind_closed (P : kername -> bool) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) : Prop := {
  ic_npars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params);
  ic_params : tclosed P 0 (List.rev mdecl.(ind_params));
  ic_indices : tclosed P #|mdecl.(ind_params)| (List.rev idecl.(ind_indices));
  ic_ctors : Forall (fun cdecl =>
    tclosed P #|mdecl.(ind_params)| (List.rev cdecl.(cstr_args)) /\
    forallb (wfm P (#|cdecl.(cstr_args)| + #|mdecl.(ind_params)|)) cdecl.(cstr_indices) /\
    #|cdecl.(cstr_indices)| = context_assumptions idecl.(ind_indices))
    idecl.(ind_ctors)
}.

End ModelInductive.
