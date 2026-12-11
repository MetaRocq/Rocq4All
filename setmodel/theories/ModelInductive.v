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

(** A predicate on the fibers of a mutual block. *)
Definition inductive_predicate (S : Set) := nat -> list S -> S -> SProp.

(** Lift a predicate to recursive values in constructor fields, independently
    of any concrete syntax traversal. *)
Definition constructor_predicate_lifting (S : Set) :=
  semantic_global_environment S -> kername -> Instance.t -> valuation -> valuation ->
  inductive_predicate S -> constructor_body -> (nat -> S) -> SProp.

(** Shared interpretation data. Correctness is specified separately. *)
Record InductiveModelOperations (S : Set) := {
  inductive_carrier : semantic_global_environment S -> kername -> mutual_inductive_body ->
    nat -> Instance.t -> valuation -> list S -> S;
  inductive_hypotheses : constructor_predicate_lifting S
}.
Arguments inductive_carrier {S}.
Arguments inductive_hypotheses {S}.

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
Abbreviation ind_closed := ModelInductive.ind_closed.
Notation ic_npars := ModelInductive.ic_npars.
Notation ic_params := ModelInductive.ic_params.
Notation ic_ctors := ModelInductive.ic_ctors.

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

Lemma branch_sem_agree g1 g2 mdecl idecl k u1 v1 u2 v2 pv cv :
  ind_agree g1 (subst_instance_valuation u1 v1) g2 (subst_instance_valuation u2 v2) mdecl idecl ->
  branch_sem g1 mdecl idecl k u1 v1 pv cv ≡ branch_sem g2 mdecl idecl k u2 v2 pv cv.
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

Definition declared_name (Σ : global_env) (c : kername) : bool :=
  existsb (fun d => eqb d.1 c) Σ.(declarations).

Definition is_ass (d : context_decl) : bool :=
  match d.(decl_body) with None => true | Some _ => false end.

Definition asorts (Δ : context) : list sort := List.rev (map decl_sort (filter is_ass Δ)).

Definition ind_informative (idecl : one_inductive_body) : Prop :=
  idecl.(ind_ctors) <> [] \/ idecl.(ind_kelim) <> None.

Definition pars_fit (g : genv) (mdecl : mutual_inductive_body) (w : valuation)
    (args : list ZFSet) : SProp :=
  (if mdecl.(ind_npars) <=? #|args| then TrueS else FalseS) ∧
  tsat g w (ptel mdecl) junk (firstn mdecl.(ind_npars) args).

Definition projs_ok (idecl : one_inductive_body) (x : ZFSet) : SProp :=
  if Sort.is_propositional idecl.(ind_sort) then TrueS
  else forall i pdecl, nth_error idecl.(ind_projs) i = Some pdecl ->
         Sort.is_propositional pdecl.(proj_sort) -> dnth i (psnd x) ≡ ∅.

(** A block's constructors and branches denote the constructions of
    [ModelInductive] over the declarations before it. *)
Definition ctor_of (g : genv) (kn : kername) (mdecl : mutual_inductive_body) :
    inductive -> nat -> Instance.t -> valuation -> list ZFSet -> ZFSet :=
  fun ind k u v args =>
    if ind.(inductive_mind) == kn then
      match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl => ctor_sem mdecl idecl k u v args
      | None => ∅
      end
    else g.(g_ctor) ind k u v args.

Definition branch_of (g : genv) (kn : kername) (mdecl : mutual_inductive_body) :
    inductive -> nat -> Instance.t -> valuation -> list ZFSet -> ZFSet -> list ZFSet :=
  fun ind k u v pv cv =>
    if ind.(inductive_mind) == kn then
      match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
      | Some idecl => branch_sem g mdecl idecl k u v pv cv
      | None => []
      end
    else g.(g_branch) ind k u v pv cv.

(** Interpretation data use a shared record type across module inclusions. *)
Definition inductive_predicate := inductive_predicate ZFSet.
Definition constructor_predicate_lifting := constructor_predicate_lifting ZFSet.
Definition InductiveModelOperations := InductiveModelOperations ZFSet.

(** Extend a global interpretation with the chosen carriers. Constructor
    and branch encodings are shared by every positivity interpretation. *)
Definition extend_inductive_environment (operations : InductiveModelOperations)
    (g : genv) (kn : kername) (mdecl : mutual_inductive_body) : genv :=
  mk_genv g.(g_const)
    (fun ind u v args =>
      if ind.(inductive_mind) == kn then
        operations.(inductive_carrier) g kn mdecl ind.(inductive_ind) u v args
      else g.(g_ind) ind u v args)
    (ctor_of g kn mdecl) (branch_of g kn mdecl).

(** Closure under a constructor, with induction hypotheses supplied by the
    chosen lifting. This definition also accommodates fields in containers. *)
Definition constructor_induction_step (lifting : constructor_predicate_lifting)
    (g : genv) (kn : kername) (mdecl : mutual_inductive_body) (u : Instance.t)
    (v : valuation) (P : inductive_predicate) : SProp :=
  forall j idecl k cdecl pv iv bs,
    nth_error mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    #|pv| = mdecl.(ind_npars) ->
    tsat g (subst_instance_valuation u v) (ptel mdecl) junk pv ->
    ctor_fits g (subst_instance_valuation u v) mdecl idecl pv iv k bs ->
    lifting g kn u v (subst_instance_valuation u v) P cdecl
      (tenv g (subst_instance_valuation u v) (ctel cdecl)
        (penv g (subst_instance_valuation u v) mdecl pv) bs) ->
    P j (pv ++ iv) (ctor_val idecl k bs).

(** A valid lifting preserves pointwise implications between predicates. *)
Definition constructor_lifting_monotone (lifting : constructor_predicate_lifting) : SProp :=
  forall g kn u v w P Q cdecl E,
    (forall j args x, P j args x -> Q j args x) ->
    lifting g kn u v w P cdecl E -> lifting g kn u v w Q cdecl E.

(** The induction law is stated over the supplied carriers, without imposing
    a particular least-fixed-point construction or recursive-field syntax. *)
Definition inductive_model_induction (operations : InductiveModelOperations)
    (g : genv) (kn : kername) (mdecl : mutual_inductive_body)
    (u : Instance.t) (v : valuation) : SProp :=
  forall P,
    constructor_induction_step operations.(inductive_hypotheses) g kn mdecl u v P ->
    forall j args x, x ∈ g.(g_ind) (mkInd kn j) u v args -> P j args x.


(** ** Pointwise equal global interpretations *)

Definition genv_eq (g g' : genv) : SProp :=
  (forall c u v, g.(g_const) c u v ≡ g'.(g_const) c u v) ∧
  (forall ind u v args, g.(g_ind) ind u v args ≡ g'.(g_ind) ind u v args) ∧
  (forall ind k u v args, g.(g_ctor) ind k u v args ≡ g'.(g_ctor) ind k u v args) ∧
  (forall ind k u v pv cv, g.(g_branch) ind k u v pv cv ≡ g'.(g_branch) ind k u v pv cv).

Lemma map_interp_box g g' v γ l :
  All (fun t => Box (forall γ, interp g v γ t ≡ interp g' v γ t)) l ->
  map (interp g v γ) l ≡ map (interp g' v γ) l.
Proof.
  induction 1 as [|t l [h] _ IH]; [reflexivity|].
  exact (fequal2 (fun x y => x :: y) (h γ) IH).
Qed.

Lemma interp_genv_eq_box g g' v t : genv_eq g g' -> Box (forall γ, interp g v γ t ≡ interp g' v γ t).
Proof.
  intros hg.
  induction t using term_forall_list_ind; constructor; intros γ;
    destruct hg as [hc [hi [hk hb]]]; cbn in *; try reflexivity.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2].
    destruct Sort.is_propositional.
    + apply propPi_ext; [now apply IHt1|intros a _; now apply IHt2].
    + apply setPi_ext; [now apply IHt1|intros a _; now apply IHt2].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [now apply IHt1|intros a _; now apply IHt3].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3].
    refine (trans (IHt3 _) _). apply interp_ext.
    intros [|j0]; [now apply IHt1|reflexivity].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 γ) (IHt4 γ)).
  - now apply hc.
  - refine (trans (fequal (g_ind g i u v) _) (hi i u v _)).
    apply map_interp_box. exact X.
  - refine (trans (fequal (g_ctor g i n u v) _) (hk i n u v _)).
    apply map_interp_box. exact X.
  - destruct X as [hpars _]. destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    change (case_val g v γ ind p l (map (interp g v γ) (pparams p)) (interp g v γ t) ≡
            case_val g' v γ ind p l (map (interp g' v γ) (pparams p)) (interp g' v γ t)).
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + apply map_interp_box. exact hpars.
    + now apply IHt.
    + unfold case_val. apply fequal. apply mapi_eqS. solve_all.
      match goal with hb : Box _ |- _ => destruct hb as [h] end.
      constructor. intros j.
      refine (trans (h _) _). apply interp_ext.
      intros j0. unfold ctx_env. destruct (j0 <? _); [|reflexivity].
      exact (fequal (fun l => nth j0 l ∅) (hb (ci_ind ind) _ _ _ _ _)).
  - destruct IHt as [IHt].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt γ)).
  - apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact X|]. intros d [[h] _]. constructor. apply h.
    + apply nth_map_fun_ext. eapply All_impl; [exact X|]. intros d [_ [h]]. constructor. intros vals. apply h.
Qed.

Lemma tagree_trans g1 v1 g2 v2 g3 v3 T :
  tagree g1 v1 g2 v2 T -> tagree g2 v2 g3 v3 T -> tagree g1 v1 g3 v3 T.
Proof.
  induction T as [|d T IH]; cbn; [intros; exact ttS|].
  destruct (decl_body d).
  - intros [h1 [h2 h3]] [h1' [h2' h3']]. split; [intros γ; exact (trans (h1 γ) (h1' γ))|].
    split; [intros γ; exact (trans (h2 γ) (h2' γ))|exact (IH h3 h3')].
  - intros [h1 h3] [h1' h3']. split; [intros γ; exact (trans (h1 γ) (h1' γ))|exact (IH h3 h3')].
Qed.

Lemma tagree_genv_eq g g' v T : genv_eq g g' -> tagree g v g' v T.
Proof.
  intros hg. induction T as [|d T IH]; cbn; [exact ttS|].
  split; [intros γ; destruct (interp_genv_eq_box g g' v (decl_type d) hg) as [h]; exact (h γ)|].
  destruct (decl_body d) as [b|]; [|exact IH].
  split; [intros γ; destruct (interp_genv_eq_box g g' v b hg) as [h]; exact (h γ)|exact IH].
Qed.

Lemma ind_agree_genv_eq g g' v mdecl idecl : genv_eq g g' -> ind_agree g v g' v mdecl idecl.
Proof.
  intros hg. split; [exact (tagree_genv_eq _ _ _ _ hg)|].
  intros k cdecl _. split; [exact (tagree_genv_eq _ _ _ _ hg)|].
  intros γ. induction (cstr_indices cdecl) as [|t l IH]; [reflexivity|].
  destruct (interp_genv_eq_box g g' v t hg) as [h].
  exact (fequal2 (fun x y => x :: y) (h γ) IH).
Qed.

(** ** An inductive type at a valuation *)

Definition ind_sem_v (g : genv) mdecl idecl (w : valuation) (args : list ZFSet) : ZFSet :=
  let pv := firstn mdecl.(ind_npars) args in
  { x ϵ ind_carrier g w mdecl idecl pv ∣ is_ctor_val g w mdecl idecl pv (skipn mdecl.(ind_npars) args) x }.

Lemma ind_sem_v_eq g mdecl idecl u v args :
  ind_sem g mdecl idecl u v args = ind_sem_v g mdecl idecl (subst_instance_valuation u v) args.
Proof. reflexivity. Qed.

Lemma ctor_in_carrier g w mdecl idecl pv iv k bs :
  ctor_fits g w mdecl idecl pv iv k bs -> ctor_val idecl k bs ∈ ind_carrier g w mdecl idecl pv.
Proof.
  intros hfit. unfold ind_carrier, ctor_val.
  destruct (Sort.is_propositional (ind_sort idecl)); [exact empty_in_oneS|].
  unfold ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk;
    [|destruct hfit].
  destruct hfit as [hl [hs _]].
  apply (in_union_list_mapi_rec _ _ k cdecl _ 0 hk). cbn.
  apply in_repl. exists (enc bs). split; [|reflexivity].
  apply in_tset. exists bs. split; [reflexivity|]. split; [|exact hs].
  refine (trans hl _). unfold ctel. now rw context_assumptions_rev.
Qed.

Lemma in_ind_sem_v g mdecl idecl w args x :
  x ∈ ind_sem_v g mdecl idecl w args ↔
  is_ctor_val g w mdecl idecl (firstn mdecl.(ind_npars) args) (skipn mdecl.(ind_npars) args) x.
Proof.
  unfold ind_sem_v. split.
  - intros h. apply ZFincomp in h. exact (sndS h).
  - intros h. apply ZFincomp. split; [|exact h].
    destruct h as [k [bs [e hfit]]].
    exact (transpS (fun y => y ∈ _) (sym e) (ctor_in_carrier _ _ _ _ _ _ _ _ hfit)).
Qed.

Lemma map_interp_ext g v γ γ' l :
  (forall i, γ i ≡ γ' i) -> map (interp g v γ) l ≡ map (interp g v γ') l.
Proof.
  intros e. induction l as [|t l IH]; [reflexivity|].
  exact (fequal2 (fun x y => x :: y) (interp_ext g v t γ γ' e) IH).
Qed.

Lemma app_eqS_skip (a1 a2 b1 b2 : list ZFSet) :
  #|a1| = #|b1| -> a1 ++ a2 ≡ b1 ++ b2 -> a2 ≡ b2.
Proof.
  intros hl e. pose proof (fequal (skipn #|a1|) e) as e'.
  have e1 : skipn #|a1| (a1 ++ a2) = a2 by apply skipn_all_app.
  have e2 : skipn #|a1| (b1 ++ b2) = b2 by (rw hl; apply skipn_all_app).
  rw e1 e2 in e'. exact e'.
Qed.


End ModelInductive.
