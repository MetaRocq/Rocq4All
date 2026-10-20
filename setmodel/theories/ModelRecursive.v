(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping
  PCUICSigmaCalculus PCUICLiftSubst PCUICCtxInst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelTelescope
  ModelInductive ModelCase ModelSound.

(** * Recursive inductive types in the model

    A block whose constructors mention it denotes the least fixed point of
    the operator that sends an interpretation of the block's types to the
    sets of constructor values their telescopes admit under it.  The fixed
    point is taken impredicatively over predicates on (valuation, body,
    arguments, value), so no set of all arguments is needed; a fibre is cut
    out of a bound by comprehension.  The operator is monotone because the
    block occurs strictly positively in the types of its constructors. *)

Module ModelRecursive (Import Z : IZFU).
Include ModelSound.ModelSound Z.
Import L.

Set Default Goal Selector "!".

(** ** Least fixed points of monotone operators on families *)

Definition fam : Type := valuation -> nat -> list ZFSet -> ZFSet -> SProp.

Definition fam_le (R R' : fam) : SProp := forall w j args x, R w j args x -> R' w j args x.

Section Lfp.
  Context (Φ : fam -> fam).

  Definition lfp_fam : fam :=
    fun w j args x => forall R : fam, fam_le (Φ R) R -> R w j args x.

  Lemma lfp_least R : fam_le (Φ R) R -> fam_le lfp_fam R.
  Proof. intros hR w j args x h. exact (h R hR). Qed.

  Context (hmono : forall R R', fam_le R R' -> fam_le (Φ R) (Φ R')).

  Lemma lfp_closed : fam_le (Φ lfp_fam) lfp_fam.
  Proof.
    intros w j args x h R hR. apply hR.
    exact (hmono lfp_fam R (lfp_least R hR) w j args x h).
  Qed.

  Lemma lfp_unfold : fam_le lfp_fam (Φ lfp_fam).
  Proof.
    apply lfp_least. apply hmono. exact lfp_closed.
  Qed.

  (** Induction: a predicate closed under the operator, given the least
      fixed point at the recursive positions, holds of the fixed point. *)
  Lemma lfp_ind (P : fam) :
    fam_le (Φ (fun w j args x => lfp_fam w j args x ∧ P w j args x)) P ->
    fam_le lfp_fam P.
  Proof.
    intros hP.
    assert (h : fam_le lfp_fam (fun w j args x => lfp_fam w j args x ∧ P w j args x)).
    { apply lfp_least. intros w j args x hx. split.
      - apply lfp_closed. refine (hmono _ _ _ w j args x hx). intros ? ? ? ? [h _]; exact h.
      - exact (hP w j args x hx). }
    intros w j args x hx. exact (sndS (h w j args x hx)).
  Qed.
End Lfp.

(** ** Positive occurrences are monotone

    The genv a block's constructors are interpreted in, with the block's
    types read off a family [R].  Everything else is the genv [g0]. *)

Section Positive.
  Context (g0 : genv) (kn : kername) (bnd : valuation -> nat -> ZFSet).

  Definition fib (R : fam) (w : valuation) (j : nat) (args : list ZFSet) : ZFSet :=
    { x ϵ bnd w j ∣ R w j args x }.

  Definition gfam (R : fam) : genv :=
    mk_genv g0.(g_const)
      (fun ind u v args =>
         if ind.(inductive_mind) == kn
         then fib R (subst_instance_valuation u v) ind.(inductive_ind) args
         else g0.(g_ind) ind u v args)
      g0.(g_ctor) g0.(g_branch).

  Lemma fib_mono R R' w j args : fam_le R R' -> fib R w j args ⊂ fib R' w j args.
  Proof.
    intros hR x hx. apply ZFincomp in hx. destruct hx as [hb hx].
    apply ZFincomp. split; [exact hb|exact (hR w j args x hx)].
  Qed.

  Lemma gfam_agree R R' : genv_agree (fun c => negb (kn == c)) (gfam R) (gfam R').
  Proof.
    have fr : forall c, negb (kn == c) -> (c == kn) = false.
    { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
    split; [|split; [|split]]; intros *; cbn; try (intros; reflexivity).
    intros h. now rw (fr _ h).
  Qed.

  Lemma interp_gfam_noocc R R' v γ t :
    no_ind_occ kn t -> interp (gfam R) v γ t ≡ interp (gfam R') v γ t.
  Proof.
    intros h. apply (interp_genv_noocc (gfam R) (gfam R') v t γ kn); [|exact (gfam_agree R R')|exact h].
    intros; reflexivity.
  Qed.

  Lemma map_interp_gfam_noocc R R' v γ l :
    All (fun t => no_ind_occ kn t) l -> map (interp (gfam R) v γ) l ≡ map (interp (gfam R') v γ) l.
  Proof.
    induction 1 as [|t l ht _ IH]; [reflexivity|].
    exact (fequal2 (fun x y => x :: y) (interp_gfam_noocc R R' v γ t ht) IH).
  Qed.

  Lemma no_block_occ_noocc Γ t : is_true (no_block_occ kn Γ t) -> no_ind_occ kn t.
  Proof. unfold no_block_occ. intros h. rtoProp. assumption. Qed.

  (** A strictly positive argument type grows with the family. *)
  Lemma pos_arg_mono mdecl Γ t :
    positive_cstr_arg kn mdecl Γ t ->
    forall R R', fam_le R R' -> forall v γ, interp (gfam R) v γ t ⊂ interp (gfam R') v γ t.
  Proof.
    induction 1 as [Γ ty hty|Γ l ind idecl hl hall hat|Γ na s b ty ty' T _ IH|Γ na sA sB ty ty' hty _ IH];
      intros R R' hR v γ x hx.
    - refine (transpS (fun X => x ∈ X) (interp_gfam_noocc R R' v γ ty _) hx).
      exact (no_block_occ_noocc _ _ hty).
    - destruct hat as [hkn _]. cbn in hx |- *. rw hkn eqb_refl in hx |- *.
      apply (fib_mono R R' _ _ _ hR).
      refine (transpS (fun a => x ∈ fib R _ _ a) (map_interp_gfam_noocc R R' v γ l _) hx).
      eapply All_impl; [exact hall|]. intros t ht. exact (no_block_occ_noocc _ _ ht).
    - cbn in hx |- *.
      refine (transpS (fun X => x ∈ X) (interp_subst0 _ _ _ _ _) _).
      apply (IH R R' hR v γ).
      exact (transpS (fun X => x ∈ X) (sym (interp_subst0 _ _ _ _ _)) hx).
    - have hA := interp_gfam_noocc R R' v γ ty (no_block_occ_noocc _ _ hty).
      cbn in hx |- *. destruct (Sort.is_propositional sB).
      + apply ZFincomp in hx. destruct hx as [h1 h2]. apply ZFincomp. split; [exact h1|].
        intros a ha. apply (IH R R' hR v (scons a γ)).
        exact (h2 a (transpS (fun X => a ∈ X) (sym hA) ha)).
      + apply ZFincomp in hx. destruct hx as [h1 h2]. apply ZFincomp. split.
        * exact (transpS (fun X => x ∈ X ⇒ 𝕍 _) hA h1).
        * intros a ha. have ha' := transpS (fun X => a ∈ X) (sym hA) ha.
          refine (transpS (fun X => setAppArr X (𝕍 _) x a ∈ _) hA _).
          exact (IH R R' hR v (scons a γ) _ (h2 a ha')).
  Qed.
End Positive.

(** ** Positivity of a telescope

    The positivity of a constructor's type, read off as a telescope: every
    assumption's type is strictly positive once the [let]s before it are
    substituted, and so is the conclusion. *)

Inductive postel (kn : kername) (mdecl : mutual_inductive_body) (i : nat) :
    list context_decl -> term -> Type :=
| pt_nil Γ t : positive_cstr kn mdecl i Γ t -> postel kn mdecl i [] t
| pt_ass Γ d T t : d.(decl_body) = None -> positive_cstr_arg kn mdecl Γ d.(decl_type) ->
    postel kn mdecl i T t -> postel kn mdecl i (d :: T) t
| pt_def d b T t : d.(decl_body) = Some b ->
    postel kn mdecl i (subst_telescope [b] 0 T) (subst [b] #|T| t) -> postel kn mdecl i (d :: T) t.

Lemma postel_of kn mdecl i n : forall Γ Δ s t, #|Δ| = n ->
  positive_cstr kn mdecl i Γ (it_mkProd_or_LetIn Δ s t) -> postel kn mdecl i (List.rev Δ) t.
Proof.
  induction n as [n IH] using (well_founded_induction_type Wf_nat.lt_wf). intros Γ Δ s t hn h.
  destruct Δ as [|d Δ'] using rev_ind; [exact (pt_nil _ _ _ Γ t h)|].
  rw List.rev_app_distr. cbn [List.rev app].
  rw it_mkProd_or_LetIn_app in h. cbn in h. unfold mkProd_or_LetIn in h.
  rw length_app in hn. cbn in hn.
  destruct (decl_body d) as [b|] eqn:hb.
  - inversion h as [| ? ? ? ? ? ? h' |]; subst.
    rw subst_it_mkProd_or_LetIn in h'. cbn in h'.
    apply (pt_def _ _ _ d b); [exact hb|].
    rw subst_telescope_subst_context List.length_rev. rw Nat.add_0_r in h'.
    exact (IH #|Δ'| ltac:(lia) Γ _ _ _ (subst_context_length _ _ _) h').
  - inversion h as [| | ? ? ? ? ? ha h']; subst.
    exact (pt_ass _ _ _ _ _ _ _ hb ha (IH #|Δ'| ltac:(lia) _ Δ' _ t eq_refl h')).
Qed.

Section PosSem.
  Context (g0 : genv) (kn : kername) (bnd : valuation -> nat -> ZFSet).
  Context (mdecl : mutual_inductive_body) (i : nat).

  Lemma subst_env0 g v b E : forall n, subst_env g v [b] 0 E n ≡ scons (interp g v E b) E n.
  Proof.
    intros n. refine (trans (subst_env_single g v b 0 E n) _). refine (trans (ins_0 _ _ n) _).
    apply scons_ext; [|intros; reflexivity]. apply interp_ext. intros m. reflexivity.
  Qed.

  Lemma tsat_subst_tel g v b T E bs :
    tsat g v (subst_telescope [b] 0 T) E bs ↔ tsat g v T (scons (interp g v E b) E) bs.
  Proof.
    have e : subst_telescope [b] 0 T = map_tel (fun j => subst [b] (j + 0)) T by reflexivity.
    rw e. refine (bi_trans (fstS (map_tel_sem g v _ T _ _ bs (sem_shift_subst g v [b] 0 E))) _).
    split; apply tsat_ext; intros n; [|apply sym]; apply subst_env0.
  Qed.

  (** The values of the conclusion's arguments, past the [let]s substituted
      away, are the same as before. *)
  Lemma interp_subst_tel_concl g v b T E bs t :
    interp g v (tenv g v (subst_telescope [b] 0 T) E bs) (subst [b] #|T| t) ≡
    interp g v (tenv g v T (scons (interp g v E b) E) bs) t.
  Proof.
    have e : subst_telescope [b] 0 T = map_tel (fun j => subst [b] (j + 0)) T by reflexivity.
    refine (trans (interp_subst g v _ _ _ _) _). apply interp_ext. intros m.
    unfold subst_env. destruct (Nat.ltb_spec m #|T|) as [hm|hm].
    - rw e. refine (trans (sndS (map_tel_sem g v _ T _ _ bs (sem_shift_subst g v [b] 0 E)) m hm) _).
      apply tenv_ext. apply subst_env0.
    - cbn [length]. destruct (Nat.ltb_spec (m - #|T|) 1) as [h1|h1].
      + replace m with (#|T| + 0) by lia. replace (#|T| + 0 - #|T|) with 0 by lia.
        refine (trans _ (sym (tenv_shift g v T _ bs 0))). cbn.
        apply interp_ext. intros n.
        have hl : #|subst_telescope [b] 0 T| = #|T| by (rw e; unfold map_tel; now rw mapi_length).
        rw -hl. exact (tenv_shift g v _ E bs n).
      + replace m with (#|T| + S (m - #|T| - 1)) by lia.
        refine (trans _ (sym (tenv_shift g v T _ bs _))). cbn.
        replace (#|T| + S (m - #|T| - 1) - 1) with (#|T| + (m - #|T| - 1)) by lia.
        have hl : #|subst_telescope [b] 0 T| = #|T| by (rw e; unfold map_tel; now rw mapi_length).
        rw -{1}hl. exact (tenv_shift g v _ E bs _).
  Qed.

  Lemma postel_mono T t :
    postel kn mdecl i T t -> forall ind u l, t = tInd ind u l ->
    forall R R', fam_le R R' -> forall v γ bs,
      (tsat (gfam g0 kn bnd R) v T γ bs -> tsat (gfam g0 kn bnd R') v T γ bs) ∧
      map (interp (gfam g0 kn bnd R) v (tenv (gfam g0 kn bnd R) v T γ bs)) l ≡
      map (interp (gfam g0 kn bnd R') v (tenv (gfam g0 kn bnd R') v T γ bs)) l.
  Proof.
    induction 1 as [Γ t hp|Γ d T t hb ha _ IH|d b T t hb _ IH];
      intros ind u l -> R R' hR v γ bs.
    - split; [easy|]. cbn.
      inversion hp as [l' hl| |]; subst.
      apply map_interp_gfam_noocc.
      eapply All_impl; [exact hl|]. intros t ht. exact (no_block_occ_noocc _ _ _ ht).
    - cbn. rw hb. destruct (IH ind u l eq_refl R R' hR v (scons (hd ∅ bs) γ) (tl bs)) as [h1 h2].
      split; [|exact h2]. intros [hx hs]. split; [|exact (h1 hs)].
      exact (pos_arg_mono g0 kn bnd mdecl Γ _ ha R R' hR v γ _ hx).
    - cbn. rw hb.
      destruct (IH ind u (map (subst [b] #|T|) l) eq_refl R R' hR v γ bs) as [h1 h2]. split.
      + intros h. apply (tsat_subst_tel _ v b T γ bs).
        apply h1. apply (tsat_subst_tel _ v b T γ bs). exact h.
      + assert (hc : forall g, map (interp g v (tenv g v (subst_telescope [b] 0 T) γ bs))
                                 (map (subst [b] #|T|) l) ≡
                            map (interp g v (tenv g v T (scons (interp g v γ b) γ) bs)) l).
        { intros g. rw map_map. clear h1 h2 IH. induction l as [|t l IHl]; [reflexivity|].
          exact (fequal2 (fun x y => x :: y) (interp_subst_tel_concl _ _ _ _ _ _ _) IHl). }
        exact (trans (sym (hc _)) (trans h2 (hc _))).
  Qed.
End PosSem.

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

(** ** The operator of a block

    At a valuation, body [j] of the block holds at [args] the constructor
    values its telescopes admit when the block is read off [R], provided the
    parameters among [args] fit the parameters' telescope.  The values are
    cut out of [𝕍 n] for a type in [Type@{n}], and out of [oneS] for a
    proposition. *)

Section Block.
  Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body).

  Definition bbnd (w : valuation) (j : nat) : ZFSet :=
    match nth_error mdecl.(ind_bodies) j with
    | Some idecl => if Sort.is_propositional idecl.(ind_sort) then oneS else 𝕍 (lvl w idecl.(ind_sort))
    | None => ∅
    end.

  Abbreviation gR R := (gfam g0 kn bbnd R).

  Definition blockΦ (R : fam) : fam :=
    fun w j args x =>
      match nth_error mdecl.(ind_bodies) j with
      | Some idecl =>
        (if mdecl.(ind_npars) <=? #|args| then TrueS else FalseS) ∧
        tsat (gR R) w (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ∧
        x ∈ ind_sem_v (gR R) mdecl idecl w args
      | None => FalseS
      end.

  Definition block_lfp : fam := lfp_fam blockΦ.

  Context (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params)).
  Context (hpar : forall R R' w, tagree (gR R) w (gR R') w (ptel mdecl)).
  Context (hpos : forall j idecl k cdecl, nth_error mdecl.(ind_bodies) j = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    postel kn mdecl j (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl j cdecl)).

  Lemma ctor_fits_mono R R' w j idecl pv iv k bs :
    fam_le R R' -> nth_error mdecl.(ind_bodies) j = Some idecl ->
    #|pv| = mdecl.(ind_npars) ->
    tsat (gR R) w (ptel mdecl) junk pv ->
    ctor_fits (gR R) w mdecl idecl pv iv k bs -> ctor_fits (gR R') w mdecl idecl pv iv k bs.
  Proof.
    intros hR hj hpv hp hfit. unfold ctor_fits in hfit |- *.
    destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|destruct hfit].
    destruct hfit as [hl [hs hi]].
    have hca : context_assumptions (ptel mdecl) = #|pv|
      by (unfold ptel; rw context_assumptions_rev; lia).
    have hskip : skipn (context_assumptions (ptel mdecl)) (pv ++ bs) = bs
      by (rw hca; apply skipn_all_app).
    assert (htot : tsat (gR R) w (ptel mdecl ++ ctel cdecl) junk (pv ++ bs)).
    { apply tsat_app. split.
      - exact (sndS (tsat_args_app_iff _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca)) hp).
      - rw hskip. refine (tsat_ext _ _ _ _ _ _ _ hs). intros n.
        unfold penv. apply sym. exact (tenv_args_app _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca) n). }
    destruct (postel_mono g0 kn bbnd mdecl j _ _ (hpos j idecl k cdecl hj hk) _ _ _ eq_refl
                R R' hR w junk (pv ++ bs)) as [hm he].
    pose proof (hm htot) as htot'. apply tsat_app in htot'. destruct htot' as [hp' hs'].
    rw hskip in hs'.
    assert (hpe : forall n, tenv (gR R') w (ptel mdecl) junk (pv ++ bs) n ≡ penv (gR R') w mdecl pv n).
    { intros n. unfold penv. exact (tenv_args_app _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca) n). }
    split; [exact hl|split].
    - exact (tsat_ext _ _ _ _ _ _ hpe hs').
    - refine (trans _ hi). unfold cindices.
      assert (hen : forall g n, tenv g w (ptel mdecl ++ ctel cdecl) junk (pv ++ bs) n ≡
                             tenv g w (ctel cdecl) (penv g w mdecl pv) bs n).
      { intros g n. refine (trans (tenv_app _ _ _ _ _ _ n) _). rw hskip.
        apply tenv_ext. intros m. unfold penv. exact (tenv_args_app _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca) m). }
      unfold cstr_concl in he. rw !map_app in he.
      unshelve epose proof (app_eqS_skip _ _ _ _ _ he) as he'; [now rw !length_map|].
      refine (trans (map_interp_ext _ _ _ _ _ (fun n => sym (hen (gR R') n))) _).
      refine (trans (sym he') _).
      exact (map_interp_ext _ _ _ _ _ (hen (gR R))).
  Qed.

  Lemma blockΦ_mono R R' : fam_le R R' -> fam_le (blockΦ R) (blockΦ R').
  Proof.
    intros hR w j args x. unfold blockΦ.
    destruct (nth_error (ind_bodies mdecl) j) as [idecl|] eqn:hj; [|intros h; exact h].
    intros [hle [hp hx]]. split; [exact hle|split].
    - exact (tsat_agree _ _ _ _ _ _ _ _ (hpar R R' w) (fun _ => eqS_refl _) hp).
    - apply in_ind_sem_v in hx. apply in_ind_sem_v.
      destruct hx as [k [bs [e hfit]]]. exists k. exists bs. split; [exact e|].
      destruct (Nat.leb_spec mdecl.(ind_npars) #|args|) as [hl|hl]; [|destruct hle].
      apply (ctor_fits_mono R R' w j idecl _ _ k bs hR hj); [rw length_firstn; lia|exact hp|exact hfit].
  Qed.

  Abbreviation gL := (gR block_lfp).

  (** The fixed point equation: where the parameters fit and the constructor
      values are within the bound, a type of the block is the set of the
      constructor values its telescopes admit, read in the block itself. *)
  Lemma fib_lfp w j idecl args :
    nth_error mdecl.(ind_bodies) j = Some idecl -> mdecl.(ind_npars) <= #|args| ->
    tsat gL w (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ->
    ind_sem_v gL mdecl idecl w args ⊂ bbnd w j ->
    fib bbnd block_lfp w j args ≡ ind_sem_v gL mdecl idecl w args.
  Proof.
    intros hj hle hp hb. apply ZFext.
    - intros x hx. apply ZFincomp in hx. destruct hx as [_ hx].
      pose proof (lfp_unfold blockΦ blockΦ_mono w j args x hx) as h.
      unfold blockΦ in h. rw hj in h. exact (sndS (sndS h)).
    - intros x hx. apply ZFincomp. split; [exact (hb x hx)|].
      apply (lfp_closed blockΦ blockΦ_mono). unfold blockΦ. rw hj.
      split; [|split; [exact hp|exact hx]].
      destruct (Nat.leb_spec mdecl.(ind_npars) #|args|); [exact ttS|lia].
  Qed.

  Lemma ind_sem_v_prop_sub g w j idecl args :
    nth_error mdecl.(ind_bodies) j = Some idecl ->
    Sort.is_propositional idecl.(ind_sort) ->
    ind_sem_v g mdecl idecl w args ⊂ bbnd w j.
  Proof.
    intros hj hprop x hx. unfold bbnd. rw hj hprop.
    apply ZFincomp in hx. destruct hx as [hx _]. unfold ind_carrier in hx. now rw hprop in hx.
  Qed.

  (** A nonempty fibre has parameters that fit. *)
  Lemma fib_lfp_params w j idecl args x :
    nth_error mdecl.(ind_bodies) j = Some idecl ->
    x ∈ fib bbnd block_lfp w j args ->
    (if mdecl.(ind_npars) <=? #|args| then TrueS else FalseS) ∧
    tsat gL w (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ∧
    x ∈ ind_sem_v gL mdecl idecl w args.
  Proof.
    intros hj hx. apply ZFincomp in hx. destruct hx as [_ hx].
    pose proof (lfp_unfold blockΦ blockΦ_mono w j args x hx) as h.
    unfold blockΦ in h. rw hj in h. exact h.
  Qed.
End Block.

End ModelRecursive.
