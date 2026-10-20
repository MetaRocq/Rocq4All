(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWeakeningEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelSound ModelRecursive
  ConsistencySpec.

(** * The interpretation of a global environment

    A constant denotes its body, interpreted in the environment before it, at
    the valuation its universe instance determines.  By induction on a
    well-formed environment with no inductives and no axioms, this
    interpretation satisfies the two hypotheses [model_sound] asks of it,
    so every typing derivation in the environment is sound. *)

Module ModelGlobal (Import Z : IZFU).
Include ModelRecursive.ModelRecursive Z.
Import L.

Set Default Goal Selector "!".

Definition const_of (g : genv) (kn : kername) (cb : constant_body) :
    kername -> Instance.t -> valuation -> ZFSet :=
  fun c u v =>
    if c == kn then
      match cb.(cst_body) with
      | Some b => interp g (subst_instance_valuation u v) (fun _ => ∅) b
      | None => ∅
      end
    else g.(g_const) c u v.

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

(** Whether a block's constructors mention it nowhere. *)
Definition variant_ctor_b (kn : kername) (cdecl : constructor_body) : bool :=
  forallb (fun d => no_ind_occ kn d.(decl_type) && option_default (no_ind_occ kn) d.(decl_body) true)
    cdecl.(cstr_args) &&
  forallb (no_ind_occ kn) cdecl.(cstr_indices).

Definition block_noocc (kn : kername) (mdecl : mutual_inductive_body) : bool :=
  forallb (fun idecl => forallb (variant_ctor_b kn) idecl.(ind_ctors)) mdecl.(ind_bodies).

Lemma variant_ctor_b_spec kn cdecl : variant_ctor_b kn cdecl -> variant_ctor kn cdecl.
Proof.
  unfold variant_ctor_b, variant_ctor. intros h. rtoProp. split; [|assumption].
  apply Forall_forall. intros d hd. eapply forallb_forall in H; [|exact hd]. rtoProp. now split.
Qed.

Lemma variant_ctor_b_complete kn cdecl : variant_ctor kn cdecl -> variant_ctor_b kn cdecl.
Proof.
  unfold variant_ctor_b, variant_ctor. intros [h1 h2]. rtoProp. split; [|exact h2].
  apply forallb_forall. intros d hd. eapply Forall_forall in h1; [|exact hd].
  destruct h1 as [ha hb]. now rw ha hb.
Qed.

Lemma variant_block_noocc kn mdecl : variant_decl kn mdecl -> block_noocc kn mdecl = true.
Proof.
  intros [_ h]. unfold block_noocc. apply forallb_forall. intros idecl hin.
  eapply Forall_forall in h; [|exact hin]. destruct h as [_ h].
  apply forallb_forall. intros cdecl hc. apply variant_ctor_b_complete.
  eapply Forall_forall in h; [|exact hc]. exact h.
Qed.

Lemma block_noocc_ctors kn mdecl i idecl :
  block_noocc kn mdecl = true -> nth_error mdecl.(ind_bodies) i = Some idecl ->
  Forall (variant_ctor kn) idecl.(ind_ctors).
Proof.
  intros h hn. unfold block_noocc in h. eapply forallb_forall in h; [|exact (nth_error_In _ _ hn)].
  apply Forall_forall. intros cdecl hc. apply variant_ctor_b_spec.
  eapply forallb_forall in h; [|exact hc]. exact h.
Qed.

(** The declarations before a block, with the block's constructors and
    branches: what its least fixed point is taken over. *)
Definition block_base (g : genv) (kn : kername) (mdecl : mutual_inductive_body) : genv :=
  mk_genv g.(g_const) g.(g_ind) (ctor_of g kn mdecl) (branch_of g kn mdecl).

(** A block's inductive types: a variant's are the sets of its constructors'
    values; a recursive block's are the fibres of its least fixed point. *)
Definition ind_of (g : genv) (kn : kername) (mdecl : mutual_inductive_body) :
    inductive -> Instance.t -> valuation -> list ZFSet -> ZFSet :=
  fun ind u v args =>
    if ind.(inductive_mind) == kn then
      if block_noocc kn mdecl then
        match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
        | Some idecl => ind_sem g mdecl idecl u v args
        | None => ∅
        end
      else fib (bbnd mdecl (subst_instance_valuation u v))
             (block_lfp (block_base g kn mdecl) kn mdecl (subst_instance_valuation u v))
             ind.(inductive_ind) args
    else g.(g_ind) ind u v args.

Fixpoint genv_of (decls : global_declarations) : genv :=
  match decls with
  | [] => mk_genv (fun _ _ _ => ∅) (fun _ _ _ _ => ∅) (fun _ _ _ _ _ => ∅) (fun _ _ _ _ _ _ => [])
  | (kn, ConstantDecl cb) :: rest =>
    let g := genv_of rest in
    mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | (kn, InductiveDecl mdecl) :: rest =>
    let g := genv_of rest in
    mk_genv g.(g_const) (ind_of g kn mdecl) (ctor_of g kn mdecl) (branch_of g kn mdecl)
  end.

Lemma vagree_sym v v' : vagree v v' -> vagree v' v.
Proof. intros [h1 h2]. split; intros; [now rw h1|now rw h2]. Qed.

Lemma vagree_inst u1 u2 v1 v2 :
  inst_agree u1 u2 v1 v2 -> vagree (subst_instance_valuation u1 v1) (subst_instance_valuation u2 v2).
Proof. intros [hm hp]. split; [exact hm|intros n; exact (hp n)]. Qed.

Lemma block_base_ok g kn mdecl : genv_ok g -> genv_ok (block_base g kn mdecl).
Proof.
  intros hg. pose proof hg as hg'. destruct hg' as [hc [hi [hk hb]]].
  split; [exact hc|split; [exact hi|split]].
  - intros ind k u1 u2 v1 v2 args [hm hp]. cbn. unfold ctor_of.
    destruct (inductive_mind ind == kn); [|now apply hk; split].
    destruct nth_error; reflexivity.
  - intros ind k u1 u2 v1 v2 pv cv [hm hp]. cbn. unfold branch_of.
    destruct (inductive_mind ind == kn); [|now apply hb; split].
    destruct nth_error; [|reflexivity].
    apply branch_sem_agree, ind_agree_vagree; [exact hg|]. split; [exact hm|exact hp].
Qed.

Lemma genv_of_ok decls : genv_ok (genv_of decls).
Proof.
  induction decls as [|[kn [cb|mdecl]] rest IH]; cbn.
  - split; [|split; [|split]]; intros; reflexivity.
  - pose proof IH as IH'. destruct IH' as [hc [hi [hk hb]]].
    split; [|split; [|split]]; [|exact hi|exact hk|exact hb].
    intros c u1 u2 v1 v2 [hm hp]. unfold const_of. cbn.
    destruct (c == kn); [|now apply hc; split].
    destruct cst_body; [|reflexivity].
    apply interp_agree; [exact IH|]. split; [exact hm|exact hp].
  - have hbase := block_base_ok _ kn mdecl IH.
    pose proof hbase as hbase'. destruct hbase' as [hc [_ [hk hb]]].
    pose proof IH as IH'. destruct IH' as [_ [hi _]].
    split; [exact hc|split; [|split; [exact hk|exact hb]]].
    intros ind u1 u2 v1 v2 args hu. unfold ind_of. cbn.
    destruct (inductive_mind ind == kn); [|now apply hi].
    destruct block_noocc.
    + destruct nth_error; [|reflexivity].
      apply ind_sem_agree, ind_agree_vagree; [exact IH|]. exact (vagree_inst _ _ _ _ hu).
    + exact (fib_vagree mdecl _ _ _ _ args (block_lfp_inv _ kn mdecl) (vagree_inst _ _ _ _ hu)).
Qed.

(** A recursive block's global interpretation is the one its least fixed
    point is read in. *)
Lemma genv_of_rec kn mdecl rest :
  block_noocc kn mdecl = false ->
  genv_of ((kn, InductiveDecl mdecl) :: rest) =
  gV (block_base (genv_of rest) kn mdecl) kn mdecl (block_lfp (block_base (genv_of rest) kn mdecl) kn mdecl).
Proof. intros h. cbn. unfold ind_of, gV, block_base. now rw h. Qed.
Lemma genv_of_fresh kn d rest c u v :
  c <> kn -> (genv_of ((kn, d) :: rest)).(g_const) c u v = (genv_of rest).(g_const) c u v.
Proof.
  intros hc. destruct d; cbn; [|reflexivity].
  unfold const_of. destruct (eqb_spec c kn); [contradiction|reflexivity].
Qed.

Lemma genv_of_head kn cb rest u v :
  (genv_of ((kn, ConstantDecl cb) :: rest)).(g_const) kn u v =
  match cb.(cst_body) with
  | Some b => interp (genv_of rest) (subst_instance_valuation u v) (fun _ => ∅) b
  | None => ∅
  end.
Proof. cbn. unfold const_of. now rw eqb_refl. Qed.

Lemma declared_name_fresh univs retro kn rest c :
  fresh_global kn rest -> declared_name (mk_global_env univs rest retro) c -> c <> kn.
Proof.
  intros hfresh hc ->. unfold declared_name in hc. cbn in hc.
  apply existsb_exists in hc. destruct hc as [[c d] [hin e]]. cbn in e.
  apply eqb_eq in e. subst c.
  unfold fresh_global in hfresh. rw Forall_forall in hfresh.
  exact (hfresh _ hin eq_refl).
Qed.

(** The interpretation of the declarations before a fresh one agrees with
    the extended one on the names declared before it. *)
Lemma genv_agree_fresh univs retro kn d rest :
  fresh_global kn rest ->
  genv_agree (declared_name (mk_global_env univs rest retro)) (genv_of ((kn, d) :: rest)) (genv_of rest).
Proof.
  intros hfresh.
  have fr : forall c, declared_name (mk_global_env univs rest retro) c -> (c == kn) = false.
  { intros c hc. destruct (eqb_spec c kn) as [e|]; [|reflexivity].
    exfalso. exact (declared_name_fresh univs retro kn rest c hfresh hc e). }
  destruct d as [cb|mdecl]; (split; [|split; [|split]]); cbn; try (intros; reflexivity).
  - intros c u v hc. unfold const_of. now rw (fr c hc).
  - intros ind u v args hc. unfold ind_of. now rw (fr _ hc).
  - intros ind k u v args hc. unfold ctor_of. now rw (fr _ hc).
  - intros ind k u v pv cv hc. unfold branch_of. now rw (fr _ hc).
Qed.

(** The interpretation of a term over the declarations before a fresh one
    does not see it. *)
Lemma interp_genv_fresh univs retro kn d rest v γ k t :
  fresh_global kn rest ->
  wfm (declared_name (mk_global_env univs rest retro)) k t ->
  interp (genv_of ((kn, d) :: rest)) v γ t ≡ interp (genv_of rest) v γ t.
Proof.
  intros hfresh ht. exact (interp_genv _ _ _ k _ _ _ ht (genv_agree_fresh univs retro kn d rest hfresh)).
Qed.

Lemma declared_cons_inv univs retro kn d rest c cb :
  fresh_global kn rest ->
  declared_constant (mk_global_env univs ((kn, d) :: rest) retro) c cb ->
  (c = kn /\ d = ConstantDecl cb) \/
  (c <> kn /\ declared_constant (mk_global_env univs rest retro) c cb).
Proof.
  intros hfresh [e|hin].
  - left. injection e as -> ->. now split.
  - right. split; [|exact hin].
    intros ->. unfold fresh_global in hfresh. rw Forall_forall in hfresh.
    exact (hfresh _ hin eq_refl).
Qed.

Lemma declared_name_cons univs retro kn d rest c :
  declared_name (mk_global_env univs rest retro) c ->
  declared_name (mk_global_env univs ((kn, d) :: rest) retro) c.
Proof. unfold declared_name. cbn. intros ->. now rw orb_true_r. Qed.

(** ** Telescopes all of whose types satisfy a property *)

Section Tall.
Context (g : genv) (v : valuation).

Fixpoint tall (Q : ZFSet -> SProp) (T : list context_decl) (γ : nat -> ZFSet) : SProp :=
  match T with
  | [] => TrueS
  | d :: T =>
    match d.(decl_body) with
    | Some b => tall Q T (scons (interp g v γ b) γ)
    | None => Q (interp g v γ d.(decl_type)) ∧
              (∀ a ∈ interp g v γ d.(decl_type), tall Q T (scons a γ))
    end
  end.

Lemma tall_app Q T1 T2 γ :
  tall Q T1 γ -> (forall bs, tsat g v T1 γ bs -> tall Q T2 (tenv g v T1 γ bs)) ->
  tall Q (T1 ++ T2) γ.
Proof.
  induction T1 as [|[na [b|] ty s] T1 IH] in γ |- *; cbn.
  - intros _ h. exact (h [] ttS).
  - intros h1 h2. exact (IH _ h1 h2).
  - intros [hq h1] h2. split; [exact hq|]. intros a ha.
    apply (IH _ (h1 a ha)). intros bs hbs. apply (h2 (a :: bs)). cbn.
    split; [exact ha|exact hbs].
Qed.

Lemma tall_tsmall n T γ : tall (fun X => X ∈ 𝕍 n) T γ -> tsmall g v n T γ.
Proof.
  induction T as [|[na [b|] ty s] T IH] in γ |- *; cbn; [intros h; exact h|apply IH|].
  intros [h1 h2]. split; [exact h1|]. intros a ha. exact (IH _ (h2 a ha)).
Qed.

Lemma tall_empty T γ bs :
  tall (fun X => X ∈ 𝒫 oneS) T γ -> tsat g v T γ bs -> #|bs| = context_assumptions T ->
  all_in (fun x => x ≡ ∅) bs.
Proof.
  induction T as [|[na [b|] ty s] T IH] in γ, bs |- *; cbn.
  - intros _ _ hl. destruct bs; [exact ttS|discriminate].
  - exact (IH _ _).
  - intros [hq h] hs hl. destruct bs as [|a bs]; [discriminate|]. cbn in hs, hl.
    destruct hs as [ha hs]. split.
    + exact (in_prop_empty _ _ hq ha).
    + exact (IH _ _ (h a ha) hs ltac:(lia)).
Qed.

End Tall.

Lemma tclosed_app P k T1 T2 :
  tclosed P k (T1 ++ T2) = tclosed P k T1 && tclosed P (#|T1| + k) T2.
Proof.
  induction T1 as [|d T1 IH] in k |- *; cbn; [reflexivity|].
  rw IH Nat.add_succ_r. now rw !andb_assoc.
Qed.

Lemma genv_agree_sym P g1 g2 : genv_agree P g1 g2 -> genv_agree P g2 g1.
Proof.
  intros [hc [hi [hk hb]]]. split; [|split; [|split]]; intros; apply sym.
  - now apply hc. - now apply hi. - now apply hk. - now apply hb.
Qed.

Lemma sat_ctx_genv P g1 g2 v γ Γ :
  genv_agree P g1 g2 -> tclosed P 0 (List.rev Γ) -> sat_ctx g1 v γ Γ -> sat_ctx g2 v γ Γ.
Proof.
  intros hg. induction Γ as [|[na [b|] ty s] Γ IH] in γ |- *; cbn; [intros _ h; exact h| |];
    rw tclosed_app List.length_rev Nat.add_0_r; cbn; intros h;
    apply andb_prop in h as [h1 h2]; apply andb_prop in h2 as [h2 _].
  - apply andb_prop in h2 as [hty hb].
    intros [hs [hm hbv]]. split; [exact (IH _ h1 hs)|]. split.
    + exact (transpS (fun X => _ ∈ X) (interp_genv _ _ _ _ _ _ P hty hg) hm).
    + exact (trans hbv (interp_genv _ _ _ _ _ _ P hb hg)).
  - apply andb_prop in h2 as [hty _].
    intros [hs [hm hbv]]. split; [exact (IH _ h1 hs)|]. split; [|exact hbv].
    exact (transpS (fun X => _ ∈ X) (interp_genv _ _ _ _ _ _ P hty hg) hm).
Qed.

Lemma tagree_noocc g1 g2 v kn T :
  (forall c u v, g1.(g_const) c u v ≡ g2.(g_const) c u v) ->
  genv_agree (fun c => negb (kn == c)) g1 g2 ->
  Forall (fun d => no_ind_occ kn d.(decl_type) /\ option_default (no_ind_occ kn) d.(decl_body) true) T ->
  tagree g1 v g2 v T.
Proof.
  intros hc hg. induction 1 as [|[na [b|] ty s] T [hty hb] _ IH]; cbn in *; [exact ttS| |].
  - split; [intros γ; exact (interp_genv_noocc _ _ _ _ γ kn hc hg hty)|].
    split; [intros γ; exact (interp_genv_noocc _ _ _ _ γ kn hc hg hb)|exact IH].
  - split; [intros γ; exact (interp_genv_noocc _ _ _ _ γ kn hc hg hty)|exact IH].
Qed.

Lemma map_interp_noocc g1 g2 v kn γ l :
  (forall c u v, g1.(g_const) c u v ≡ g2.(g_const) c u v) ->
  genv_agree (fun c => negb (kn == c)) g1 g2 ->
  forallb (no_ind_occ kn) l -> map (interp g1 v γ) l ≡ map (interp g2 v γ) l.
Proof.
  intros hc hg. induction l as [|t l IH]; cbn; [reflexivity|].
  intros h. apply andb_prop in h as [h1 h2].
  exact (fequal2 (fun x y => x :: y) (interp_genv_noocc _ _ _ _ γ kn hc hg h1) (IH h2)).
Qed.

Lemma ind_agree_noocc P g1 g2 v kn mdecl idecl :
  genv_agree P g1 g2 -> tclosed P 0 (List.rev mdecl.(ind_params)) ->
  (forall c u v, g1.(g_const) c u v ≡ g2.(g_const) c u v) ->
  genv_agree (fun c => negb (kn == c)) g1 g2 ->
  Forall (variant_ctor kn) idecl.(ind_ctors) ->
  ind_agree g1 v g2 v mdecl idecl.
Proof.
  intros hP hp hc hg hv. split; [exact (tagree_tclosed _ _ _ _ _ _ hP hp)|].
  intros k cdecl hk.
  destruct (proj1 (Forall_forall _ _) hv cdecl (nth_error_In _ _ hk)) as [ha hi].
  split.
  - apply (tagree_noocc _ _ _ kn _ hc hg). unfold ctel. now apply Forall_rev.
  - intros γ. exact (map_interp_noocc _ _ _ _ _ _ hc hg hi).
Qed.

(** The interpretations of two declarations under the same name agree
    elsewhere, and so do the extended and the original environment. *)
Lemma genv_agree_other kn d rest :
  genv_agree (fun c => negb (kn == c)) (genv_of ((kn, d) :: rest)) (genv_of rest).
Proof.
  have fr : forall c, negb (kn == c) -> (c == kn) = false.
  { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
  destruct d as [cb|mdecl]; (split; [|split; [|split]]); cbn; try (intros; reflexivity).
  - intros c u v hc. unfold const_of. now rw (fr c hc).
  - intros ind u v args hc. unfold ind_of. now rw (fr _ hc).
  - intros ind k u v args hc. unfold ctor_of. now rw (fr _ hc).
  - intros ind k u v pv cv hc. unfold branch_of. now rw (fr _ hc).
Qed.

Lemma genv_agree_trans P g1 g2 g3 :
  genv_agree P g1 g2 -> genv_agree P g2 g3 -> genv_agree P g1 g3.
Proof.
  intros [hc [hi [hk hb]]] [hc' [hi' [hk' hb']]]. split; [|split; [|split]]; intros.
  - eapply trans; [now apply hc|now apply hc'].
  - eapply trans; [now apply hi|now apply hi'].
  - eapply trans; [now apply hk|now apply hk'].
  - eapply trans; [now apply hb|now apply hb'].
Qed.

(** ** Contexts that a declaration's well-formedness types *)

Section SortsCtx.
Context {cf : checker_flags} (Σ : global_env_ext) (g : genv).
Context (hsnd : forall Γ t T, Σ ;;; Γ |- t : T -> Pty Σ g Γ t T).

Lemma sorts_ctx_sat Γ Δ us :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us ->
  forall v E, satisfies v (global_ext_constraints Σ) ->
  sat_ctx g v (fun n => E (#|Δ| + n)) Γ -> sat_ass g v E Δ -> sat_ctx g v E (Δ ++ Γ).
Proof.
  induction Δ as [|[na [b|] ty s] Δ IH] in us |- *; cbn.
  - intros _ v E _ h _. exact h.
  - intros [hΔ hj] v E hv hΓ [hs hb].
    have hrest := IH _ hΔ v (fun n => E (S n)) hv hΓ hs.
    split; [exact hrest|].
    destruct (lift_sort hj) as [_ hbt]. destruct (hsnd _ _ _ hbt) as [_ [hm]].
    pose proof (hm v _ hv hrest) as hmv.
    split; [exact (transpS (fun x => x ∈ _) (sym hb) hmv)|exact hb].
  - destruct us as [|u us]; [intros []|].
    intros [hΔ _] v E hv hΓ [hs hm].
    split; [exact (IH _ hΔ v _ hv hΓ hs)|split; [exact hm|exact ttS]].
Qed.

Lemma sorts_ctx_tall Q Γ Δ us :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us ->
  forall v, satisfies v (global_ext_constraints Σ) ->
  (forall s, In s us -> forall X, X ∈ interp_sort v s -> Q X) ->
  forall γ, sat_ctx g v γ Γ -> tall g v Q (List.rev Δ) γ.
Proof.
  induction Δ as [|[na [b|] ty s] Δ IH] in us |- *; cbn [List.rev].
  - intros _ v _ _ γ _. exact ttS.
  - intros [hΔ _] v hv hq γ hγ. apply tall_app; [exact (IH _ hΔ v hv hq γ hγ)|].
    intros bs _. cbn. exact ttS.
  - destruct us as [|u us]; [intros []|].
    intros [hΔ [hj e]] v hv hq γ hγ.
    apply tall_app; [exact (IH _ hΔ v hv (fun s hs => hq s (or_intror hs)) γ hγ)|].
    intros bs hbs. cbn. split; [|intros a _; exact ttS].
    set (E := tenv g v (List.rev Δ) γ bs).
    assert (hsh : sat_ctx g v (fun n => E (#|Δ| + n)) Γ).
    { apply (sat_ctx_ext g v Γ γ); [|exact hγ]. intros i. apply sym. unfold E.
      have e' := tenv_shift g v (List.rev Δ) γ bs i. rw List.length_rev in e'. exact e'. }
    have hsat := sorts_ctx_sat Γ Δ us hΔ v E hv hsh (tsat_sat_ass g v Δ γ bs hbs).
    destruct (lift_sort hj) as [hty _]. destruct (hsnd _ _ _ hty) as [_ [hm]].
    pose proof (hm v E hv hsat) as hX. rw interp_tSort in hX.
    exact (hq s (or_introl (eq_sym e)) _ hX).
Qed.

Lemma wfl_tclosed Γ :
  All_local_env (lift_typing typing Σ) Γ -> tclosed (declared_name Σ.1) 0 (List.rev Γ).
Proof.
  induction 1 as [|Γ na s t hΓ IH hj|Γ na s b t hΓ IH hj]; cbn; [reflexivity| |];
    rw tclosed_app IH List.length_rev Nat.add_0_r; cbn.
  - destruct (lift_sort hj) as [hty _]. destruct (hsnd _ _ _ hty) as [hw _]. now rw hw.
  - destruct (lift_sort hj) as [hty hb].
    destruct (hsnd _ _ _ hty) as [hw _]. destruct (hsnd _ _ _ hb) as [hw' _]. now rw hw hw'.
Qed.

Lemma sorts_tclosed Γ Δ us :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us ->
  tclosed (declared_name Σ.1) #|Γ| (List.rev Δ).
Proof.
  induction Δ as [|[na [b|] ty s] Δ IH] in us |- *; cbn [List.rev]; [reflexivity| |].
  - intros [hΔ hj]. rw tclosed_app (IH _ hΔ) List.length_rev. cbn.
    destruct (lift_sort hj) as [hty hb].
    destruct (hsnd _ _ _ hty) as [hw _]. destruct (hsnd _ _ _ hb) as [hw' _].
    cbn in hw, hw'. rw app_context_length in hw hw'. now rw hw hw'.
  - destruct us as [|u us]; [intros []|]. intros [hΔ [hj _]].
    rw tclosed_app (IH _ hΔ) List.length_rev. cbn.
    destruct (lift_sort hj) as [hty _]. destruct (hsnd _ _ _ hty) as [hw _].
    cbn in hw. rw app_context_length in hw. now rw hw.
Qed.

End SortsCtx.

Lemma ctx_inst_forallb {Q : context -> term -> term -> Type} (p : term -> bool) Γ l T :
  ctx_inst Q Γ l T -> (forall t U, Q Γ t U -> p t) -> forallb p l.
Proof.
  induction 1 as [|na s t i inst Δ h _ IH|na s b t inst Δ _ IH]; intros hp; cbn;
    [reflexivity| |exact (IH hp)].
  now rw (hp _ _ h) (IH hp).
Qed.

(** Singleton elimination: a proposition that eliminates into a non
    propositional sort has at most one constructor, whose arguments are all
    propositions. *)
Lemma singleton_elim (Σ : global_env_ext) kelim cunivs fin (sort s : Sort.t) :
  check_ind_sorts Σ kelim cunivs fin sort ->
  Sort.is_propositional sort -> Sort.is_propositional s = false ->
  is_allowed_ind_elimination kelim s ->
  cunivs = [] \/ exists ss, cunivs = [ss] /\ forallb Sort.is_propositional ss.
Proof.
  intros [_ hm] hp hs ha.
  destruct kelim as [a|]; [|discriminate ha].
  destruct a; cbn in ha; [destruct s; discriminate|rw hs in ha; discriminate|].
  destruct sort; try discriminate hp; cbn in hm.
  - destruct cunivs as [|ss [|? ?]]; cbn in hm; [now left| |discriminate].
    destruct (forallb Sort.is_sprop ss) eqn:e; [|discriminate].
    right. exists ss. split; [reflexivity|]. revert e. apply forallb_impl.
    intros x _. now destruct x.
  - destruct cunivs as [|ss [|? ?]]; cbn in hm; [now left| |discriminate].
    destruct (forallb Sort.is_propositional ss) eqn:e; [|discriminate].
    right. exists ss. now split.
Qed.

Lemma no_axioms_tail univs retro kn d rest :
  no_axioms (mk_global_env univs ((kn, d) :: rest) retro) ->
  no_axioms (mk_global_env univs rest retro).
Proof. intros h. now inversion h. Qed.

Lemma declared_minductive_cons_inv univs retro kn d rest c m :
  fresh_global kn rest ->
  declared_minductive (mk_global_env univs ((kn, d) :: rest) retro) c m ->
  (c = kn /\ d = InductiveDecl m) \/
  (c <> kn /\ declared_minductive (mk_global_env univs rest retro) c m).
Proof.
  intros hfresh [e|hin].
  - left. injection e as -> ->. now split.
  - right. split; [|exact hin].
    intros ->. unfold fresh_global in hfresh. rw Forall_forall in hfresh.
    exact (hfresh _ hin eq_refl).
Qed.

Lemma tclosed_impl (P Q : kername -> bool) k T :
  (forall c, P c -> Q c) -> tclosed P k T -> tclosed Q k T.
Proof.
  intros h. induction T as [|d T IH] in k |- *; cbn; [easy|].
  intros hd. apply andb_prop in hd as [hd h3]. apply andb_prop in hd as [h1 h2].
  rw (wfm_impl _ _ _ _ h h1) (IH _ h3).
  destruct (decl_body d); cbn in *; [now rw (wfm_impl _ _ _ _ h h2)|reflexivity].
Qed.

Lemma ind_closed_impl (P Q : kername -> bool) mdecl idecl :
  (forall c, P c -> Q c) -> ind_closed P mdecl idecl -> ind_closed Q mdecl idecl.
Proof.
  intros h [h1 h2 h3]. split; [exact h1|exact (tclosed_impl _ _ _ _ h h2)|].
  eapply Forall_impl; [exact h3|]. intros cdecl [ha [hi hl]].
  split; [exact (tclosed_impl _ _ _ _ h ha)|split; [|exact hl]].
  eapply forallb_impl; [|exact hi]. intros t _. now apply wfm_impl.
Qed.

Lemma finite_wf_fixpoint {cf : checker_flags} (Σ : global_env_ext) mfix :
  (forall kn mib, declared_minductive Σ kn mib -> mib.(ind_finite) <> Finite) ->
  wf_fixpoint Σ mfix -> False.
Proof.
  intros h. unfold wf_fixpoint, wf_fixpoint_gen.
  destruct forallb; cbn; [|discriminate].
  destruct map_option_out as [[|ind inds]|]; try discriminate.
  unfold check_recursivity_kind.
  destruct lookup_env as [[|mib]|] eqn:e; rw ?andb_false_r; try discriminate.
  apply lookup_global_Some_if_In in e. intros hc.
  rtoProp. apply (h _ _ e).
  match goal with H : context [ind_finite mib] |- _ => revert H end.
  destruct (ind_finite mib); cbn; easy.
Qed.

(** What an inductive block, checked against the environment [Σr] before
    it, provides: its terms are in scope, its constructors' arguments are
    small when the type is not a proposition, its eliminations are those of
    a singleton when it is, and its relevance is that of a proposition when
    it is irrelevant. *)
Record block_ok {cf : checker_flags} (Σr : global_env) (kn : kername)
    (mdecl : mutual_inductive_body) : Type := {
  bo_udecl : on_udecl Σr.(universes) mdecl.(ind_universes);
  bo_params : tclosed (declared_name Σr) 0 (List.rev mdecl.(ind_params));
  bo_closed : forall i idecl, nth_error mdecl.(ind_bodies) i = Some idecl ->
    ind_closed (fun c => (kn == c) || declared_name Σr c) mdecl idecl;
  bo_small : forall i idecl k cdecl v pv, nth_error mdecl.(ind_bodies) i = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (genv_of Σr.(declarations)) v (ptel mdecl) junk pv ->
    Box (tsmall (genv_of Σr.(declarations)) v (lvl v idecl.(ind_sort)) (ctel cdecl)
           (penv (genv_of Σr.(declarations)) v mdecl pv));
  bo_single_ctors : forall i idecl (s : sort) k cdecl, nth_error mdecl.(ind_bodies) i = Some idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0;
  bo_single_args : forall i idecl (s : sort) cdecl v pv bs,
    nth_error mdecl.(ind_bodies) i = Some idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (genv_of Σr.(declarations)) v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat (genv_of Σr.(declarations)) v (ctel cdecl) (penv (genv_of Σr.(declarations)) v mdecl pv) bs ->
    Box (all_in (fun x => x ≡ ∅) bs);
  bo_irr : forall i idecl, nth_error mdecl.(ind_bodies) i = Some idecl ->
    idecl.(ind_relevance) = Irrelevant -> Sort.is_propositional idecl.(ind_sort)
}.

(** What a declaration, checked against the environment before it, provides:
    a definition's body inhabits its type, an inductive block is a variant
    and satisfies [block_ok]. *)
Definition decl_ok {cf : checker_flags} (Σr : global_env) (kn : kername) (d : global_decl) : Type :=
  match d with
  | ConstantDecl cb =>
    on_udecl Σr.(universes) cb.(cst_universes) ×
    ∑ b, (cb.(cst_body) = Some b) ×
      wfm (declared_name Σr) 0 cb.(cst_type) × wfm (declared_name Σr) 0 b ×
      Box (forall v, satisfies v (global_ext_constraints (Σr, cst_universes cb)) ->
             interp (genv_of Σr.(declarations)) v (fun _ => ∅) b ∈
             interp (genv_of Σr.(declarations)) v (fun _ => ∅) cb.(cst_type))
  | InductiveDecl mdecl => variant_decl kn mdecl × block_ok Σr kn mdecl
  end.

(** What the environment's interpretation provides: for every constant, the
    syntactic invariant of its type and body, the membership of its value in
    its type and the equation with its body; for every inductive, everything
    [model_sound] assumes of it. *)
Record env_model {cf : checker_flags} (Σ : global_env) : Type := {
  em_wfm : forall c cb, declared_constant Σ c cb ->
    wfm (declared_name Σ) 0 cb.(cst_type) /\
    forall b, cb.(cst_body) = Some b -> wfm (declared_name Σ) 0 b;
  em_type : forall φ c cb u v γ,
    declared_constant Σ c cb -> consistent_instance_ext (Σ, φ) cb.(cst_universes) u ->
    satisfies v (global_ext_constraints (Σ, φ)) ->
    Box ((genv_of Σ.(declarations)).(g_const) c u v ∈
         interp (genv_of Σ.(declarations)) v γ (subst_instance u cb.(cst_type)));
  em_body : forall c cb b u v γ,
    declared_constant Σ c cb -> cb.(cst_body) = Some b ->
    Box ((genv_of Σ.(declarations)).(g_const) c u v ≡
         interp (genv_of Σ.(declarations)) v γ (subst_instance u b));
  em_ind : forall ind mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl ->
    pars_fit (genv_of Σ.(declarations)) mdecl (subst_instance_valuation u v) args ∨
      exS ZFSet (fun x => x ∈ (genv_of Σ.(declarations)).(g_ind) ind u v args) ->
    Box ((genv_of Σ.(declarations)).(g_ind) ind u v args ≡
         ind_sem (genv_of Σ.(declarations)) mdecl idecl u v args);
  em_empty : forall ind mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    ~ ind_informative idecl ->
    pars_fit (genv_of Σ.(declarations)) mdecl (subst_instance_valuation u v) args ->
    Box ((genv_of Σ.(declarations)).(g_ind) ind u v args ∈
         interp_sort v (subst_instance_sort u idecl.(ind_sort)));
  em_noctors : forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_ctors) = [] ->
    x ∈ (genv_of Σ.(declarations)).(g_ind) ind u v args -> Box FalseS;
  em_ctor : forall ind k mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    Box ((genv_of Σ.(declarations)).(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args);
  em_branch : forall ind k mdecl idecl u v pv cv, declared_inductive Σ ind mdecl idecl ->
    Box ((genv_of Σ.(declarations)).(g_branch) ind k u v pv cv ≡
         branch_sem (genv_of Σ.(declarations)) mdecl idecl k u v pv cv);
  em_closed : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    ind_closed (declared_name Σ) mdecl idecl;
  em_udecl : forall kn mdecl, declared_minductive Σ kn mdecl ->
    on_udecl Σ.(universes) mdecl.(ind_universes);
  em_small : forall ind mdecl idecl k cdecl v pv,
    declared_inductive Σ ind mdecl idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (genv_of Σ.(declarations)) v (ptel mdecl) junk pv ->
    Box (tsmall (genv_of Σ.(declarations)) v (lvl v idecl.(ind_sort)) (ctel cdecl)
           (penv (genv_of Σ.(declarations)) v mdecl pv));
  em_single_ctors : forall ind mdecl idecl (s : sort) k cdecl,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0;
  em_single_args : forall ind mdecl idecl (s : sort) cdecl v pv bs,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (genv_of Σ.(declarations)) v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat (genv_of Σ.(declarations)) v (ctel cdecl) (penv (genv_of Σ.(declarations)) v mdecl pv) bs ->
    Box (all_in (fun x => x ≡ ∅) bs);
  em_irr : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_relevance) = Irrelevant -> Sort.is_propositional idecl.(ind_sort);
  em_noproj : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_projs) = [];
  em_finite : forall kn mdecl, declared_minductive Σ kn mdecl -> mdecl.(ind_finite) <> Finite
}.

(** The valuation a declaration is interpreted at satisfies the constraints
    of the declaration's universe declaration.  Only the environment's
    universes matter, so any well-formed environment with the same ones
    serves. *)
Lemma instance_valuation_satisfies {cf : checker_flags} (Σ Σ0 : global_env) φ univs u v :
  wf Σ0 -> Σ0.(universes) = Σ.(universes) -> on_udecl Σ.(universes) univs ->
  consistent_instance_ext (Σ, φ) univs u ->
  satisfies v (global_ext_constraints (Σ, φ)) ->
  satisfies (subst_instance_valuation u v) (global_ext_constraints (Σ, univs)).
Proof.
  destruct Σ as [univs0 decls retro], Σ0 as [univs1 decls0 retro0]; cbn.
  intros wfΣ -> hud hu hv.
  change (satisfies (subst_instance_valuation u v)
            (global_ext_constraints (mk_global_env univs0 decls0 retro0, univs))).
  eapply satisfies_subst_instance; [|exact hv].
  eapply (consistent_instance_valid_constraints (mk_global_env univs0 decls0 retro0)); [|exact hu].
  split; [exact wfΣ|].
  destruct univs as [|ctx]; [intros x hx; cbn in hx; ucsets|].
  now apply on_udecl_on_udecl_prop.
Qed.

(** A type without constructors is empty, so it is in its sort. *)
Lemma ind_sem_noctors_sorted g mdecl idecl u v args :
  idecl.(ind_ctors) = [] ->
  ind_sem g mdecl idecl u v args ∈ interp_sort v (subst_instance_sort u idecl.(ind_sort)).
Proof.
  intros hc. unfold ind_sem.
  destruct (Sort.is_propositional (ind_sort idecl)) eqn:hprop.
  - rw interp_sort_prop; [now rw is_propositional_subst_instance|].
    apply ZFinpower. intros x hx. apply ZFincomp in hx. destruct hx as [hx _].
    unfold ind_carrier in hx. now rw hprop in hx.
  - rw interp_sort_relevant; [now rw is_propositional_subst_instance|].
    assert (e : { x ϵ ind_carrier g (subst_instance_valuation u v) mdecl idecl
                    (firstn (ind_npars mdecl) args) ∣
                  is_ctor_val g (subst_instance_valuation u v) mdecl idecl
                    (firstn (ind_npars mdecl) args) (skipn (ind_npars mdecl) args) x } ≡ ∅).
    { apply ZFext; intros x hx; [|destruct (ZFinempty x hx)].
      apply ZFincomp in hx. destruct hx as [_ [k [bs [_ hfit]]]].
      unfold ctor_fits in hfit. rw hc in hfit. destruct k; destruct hfit. }
    refine (transpS (fun X => X ∈ _) (sym e) _). apply empty_in_univ.
Qed.

Lemma sound_in {cf : checker_flags} (Σ : global_env) φ (Σ0 : global_env) :
  env_model Σ -> wf Σ0 -> Σ0.(universes) = Σ.(universes) ->
  (forall Γ t T, (Σ, φ) ;;; Γ |- t : T -> Pty (Σ, φ) (genv_of Σ.(declarations)) Γ t T) ×
  (forall Γ pb t u A, cumulSpec0 typing (Σ, φ) Γ pb t u A ->
     Pcm (Σ, φ) (genv_of Σ.(declarations)) Γ pb t u A).
Proof.
  intros hm wf0 e. apply model_sound.
  - apply genv_of_ok.
  - intros c cb u v γ hc hu hv. destruct (em_type _ hm φ c cb u v γ hc hu hv) as [h]. exact h.
  - intros c cb b u v γ hc hb. destruct (em_body _ hm c cb b u v γ hc hb) as [h]. exact h.
  - intros ind mdecl idecl u v args hd hinf hpre.
    destruct (em_ind _ hm ind mdecl idecl u v args hd hinf hpre) as [h]. exact h.
  - intros ind mdecl idecl u v args hd hni _ _ hpf.
    destruct (em_empty _ hm ind mdecl idecl u v args hd hni hpf) as [h]. exact h.
  - intros. destruct (em_ctor _ hm ind k mdecl idecl u v args ltac:(assumption)) as [h]. exact h.
  - intros. destruct (em_branch _ hm ind k mdecl idecl u v pv cv ltac:(assumption)) as [h]. exact h.
  - exact (em_closed _ hm).
  - intros ind mdecl idecl k cdecl u v pv hd hk hu hv hps hpv hf.
    have hv' := instance_valuation_satisfies Σ Σ0 φ _ u v wf0 e (em_udecl _ hm _ _ (proj1 hd)) hu hv.
    destruct (em_small _ hm ind mdecl idecl k cdecl _ pv hd hk hv' hps hpv hf) as [h]. exact h.
  - exact (em_single_ctors _ hm).
  - intros ind mdecl idecl s cdecl u v pv bs hd hip hs hel hk hu hv hpv hf hbl hbs.
    have hv' := instance_valuation_satisfies Σ Σ0 φ _ u v wf0 e (em_udecl _ hm _ _ (proj1 hd)) hu hv.
    destruct (em_single_args _ hm ind mdecl idecl s cdecl _ pv bs hd hip hs hel hk hv' hpv hf hbl hbs)
      as [h].
    exact h.
  - exact (em_irr _ hm).
  - exact (em_noproj _ hm).
  - intros mfix h. exact (finite_wf_fixpoint (Σ, φ) mfix (em_finite _ hm) h).
Qed.

Lemma neq_negb (x y : kername) : x <> y -> negb (y == x).
Proof. intros h. destruct (eqb_spec y x); [congruence|reflexivity]. Qed.

(** Extending a modelled environment by a declaration that checks against it. *)
Theorem env_model_cons {cf : checker_flags} univs retro kn d rest (Σ0 : global_env) :
  wf Σ0 -> Σ0.(universes) = univs -> fresh_global kn rest ->
  env_model (mk_global_env univs rest retro) ->
  decl_ok (mk_global_env univs rest retro) kn d ->
  env_model (mk_global_env univs ((kn, d) :: rest) retro).
Proof.
  intros wf0 e0 hfresh IH hdecl.
  pose proof (genv_agree_sym _ _ _ (genv_agree_fresh univs retro kn d rest hfresh)) as hgf.
  pose proof (genv_agree_sym _ _ _ (genv_agree_other kn d rest)) as hgo.
  assert (hagree : forall ind m idecl v,
    declared_inductive (mk_global_env univs ((kn, d) :: rest) retro) ind m idecl ->
    ind_agree (genv_of rest) v (genv_of ((kn, d) :: rest)) v m idecl).
  { intros ind m idecl v [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
    - destruct hdecl as [[_ hv] bo].
      apply (ind_agree_noocc (declared_name (mk_global_env univs rest retro)) _ _ v kn m idecl hgf
               (bo_params _ _ _ bo) (fun c u v => eqS_refl _) hgo).
      exact (proj2 (proj1 (Forall_forall _ _) hv idecl (nth_error_In _ _ hn))).
    - exact (ind_agree_closed _ _ _ v m idecl hgf (em_closed _ IH ind m idecl (conj hdm' hn))). }
  constructor.
  - intros c cb hc.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [_ [b [hb [hwty [hwb _]]]]].
      split; [exact (wfm_impl _ _ _ _ (declared_name_cons _ _ _ _ _) hwty)|].
      intros b' e. rw hb in e. injection e as <-.
      exact (wfm_impl _ _ _ _ (declared_name_cons _ _ _ _ _) hwb).
    + destruct (em_wfm _ IH c cb hc') as [h1 h2]. split.
      * exact (wfm_impl _ _ _ _ (declared_name_cons _ _ _ _ _) h1).
      * intros b hb. exact (wfm_impl _ _ _ _ (declared_name_cons _ _ _ _ _) (h2 b hb)).
  - intros φ c cb u v γ hc hcu hv. constructor.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [hud [b [hb [hwty [_ [hsem]]]]]].
      rw genv_of_head hb.
      have hv' := instance_valuation_satisfies (mk_global_env univs ((kn, ConstantDecl cb) :: rest) retro)
                    Σ0 φ (cst_universes cb) u v wf0 e0 hud hcu hv.
      refine (transpS (fun X => _ ∈ X) _ (hsem _ hv')).
      refine (trans _ (sym (interp_subst_instance _ _ _ _ _ (genv_of_ok _)))).
      refine (trans _ (sym (interp_genv_fresh univs retro kn _ rest _ γ 0 _ hfresh hwty))).
      apply (interp_closed _ _ 0 _ _ _ _ hwty). intros n hn. lia.
    + destruct (em_type _ IH φ c cb u v γ hc' hcu hv) as [h].
      rw genv_of_fresh; [exact hne|].
      destruct (em_wfm _ IH c cb hc') as [hwty _].
      refine (transpS (fun X => _ ∈ X) _ h).
      refine (trans (interp_subst_instance _ _ _ _ _ (genv_of_ok _)) _).
      refine (trans _ (sym (interp_subst_instance _ _ _ _ _ (genv_of_ok _)))).
      exact (sym (interp_genv_fresh univs retro kn d rest _ γ 0 _ hfresh hwty)).
  - intros c cb b u v γ hc hb. constructor.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [_ [b' [hb' [_ [hwb _]]]]]. rw hb in hb'. injection hb' as <-.
      rw genv_of_head hb.
      refine (trans _ (sym (interp_subst_instance _ _ _ _ _ (genv_of_ok _)))).
      refine (trans _ (sym (interp_genv_fresh univs retro kn _ rest _ γ 0 _ hfresh hwb))).
      apply (interp_closed _ _ 0 _ _ _ _ hwb). intros n hn. lia.
    + destruct (em_body _ IH c cb b u v γ hc' hb) as [h].
      rw genv_of_fresh; [exact hne|].
      destruct (em_wfm _ IH c cb hc') as [_ hwb].
      refine (trans h _).
      refine (trans (interp_subst_instance _ _ _ _ _ (genv_of_ok _)) _).
      refine (trans _ (sym (interp_subst_instance _ _ _ _ _ (genv_of_ok _)))).
      exact (sym (interp_genv_fresh univs retro kn d rest _ γ 0 _ hfresh (hwb b hb))).
  - intros ind m idecl u v args hd hinf hpre. constructor.
    refine (trans _ (ind_sem_agree _ _ _ _ _ _ _ _ _ (hagree ind m idecl _ hd))).
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + destruct hdecl as [hv _]. cbn. unfold ind_of. rw em eqb_refl (variant_block_noocc _ _ hv) hn.
      reflexivity.
    + destruct (genv_agree_other kn d rest) as [_ [hi _]].
      refine (trans (hi ind u v args (neq_negb _ _ hne)) _).
      assert (hpre' : pars_fit (genv_of rest) m (subst_instance_valuation u v) args ∨
                      exS ZFSet (fun x => x ∈ (genv_of rest).(g_ind) ind u v args)).
      { destruct hpre as [[hle hp]|[x hx]].
        - left. split; [exact hle|].
          exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS (hagree ind m idecl _ hd)))
                   (fun _ => eqS_refl _) hp).
        - right. exists x. exact (transpS (fun X => x ∈ X) (hi ind u v args (neq_negb _ _ hne)) hx). }
      destruct (em_ind _ IH ind m idecl u v args (conj hdm' hn) hinf hpre') as [h]. exact h.
  - intros ind m idecl u v args hd hni hpf. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + destruct hdecl as [hv _]. cbn. unfold ind_of. rw em eqb_refl (variant_block_noocc _ _ hv) hn.
      apply ind_sem_noctors_sorted. destruct (ind_ctors idecl) eqn:hce; [reflexivity|].
      exfalso. apply hni. left. rw hce. discriminate.
    + destruct (genv_agree_other kn d rest) as [_ [hi _]].
      refine (transpS (fun X => X ∈ _) (sym (hi ind u v args (neq_negb _ _ hne))) _).
      assert (hpf' : pars_fit (genv_of rest) m (subst_instance_valuation u v) args).
      { destruct hpf as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS (hagree ind m idecl _ hd)))
                 (fun _ => eqS_refl _) hp). }
      destruct (em_empty _ IH ind m idecl u v args (conj hdm' hn) hni hpf') as [h]. exact h.
  - intros ind m idecl u v args x hd hc hx. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + destruct hdecl as [hv _]. cbn in hx. unfold ind_of in hx.
      rw em eqb_refl (variant_block_noocc _ _ hv) hn in hx.
      unfold ind_sem in hx. apply ZFincomp in hx. destruct (sndS hx) as [k [bs [_ hf]]].
      unfold ctor_fits in hf. rw hc in hf. destruct k; destruct hf.
    + destruct (genv_agree_other kn d rest) as [_ [hi _]].
      have hx' := transpS (fun X => x ∈ X) (hi ind u v args (neq_negb _ _ hne)) hx.
      destruct (em_noctors _ IH ind m idecl u v args x (conj hdm' hn) hc hx') as [h]. exact h.
  - intros ind k m idecl u v args [hdm hn]. constructor.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + cbn. try unfold ctor_of. rw em eqb_refl hn. reflexivity.
    + destruct (genv_agree_other kn d rest) as [_ [_ [hk _]]].
      refine (trans (hk ind k u v args (neq_negb _ _ hne)) _).
      destruct (em_ctor _ IH ind k m idecl u v args (conj hdm' hn)) as [h]. exact h.
  - intros ind k m idecl u v pv cv hd. constructor.
    refine (trans _ (branch_sem_agree _ _ _ _ _ _ _ _ _ _ _ (hagree ind m idecl _ hd))).
    destruct hd as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + cbn. try unfold branch_of. rw em eqb_refl hn. reflexivity.
    + destruct (genv_agree_other kn d rest) as [_ [_ [_ hb]]].
      refine (trans (hb ind k u v pv cv (neq_negb _ _ hne)) _).
      destruct (em_branch _ IH ind k m idecl u v pv cv (conj hdm' hn)) as [h]. exact h.
  - intros ind m idecl [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
    + destruct hdecl as [_ bo]. exact (ind_closed_impl _ _ _ _ (fun c h => h) (bo_closed _ _ _ bo _ _ hn)).
    + exact (ind_closed_impl _ _ _ _ (declared_name_cons _ _ _ _ _)
               (em_closed _ IH ind m idecl (conj hdm' hn))).
  - intros kn' m hdm.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
    + destruct hdecl as [_ bo]. exact (bo_udecl _ _ _ bo).
    + exact (em_udecl _ IH _ _ hdm').
  - intros ind m idecl k cdecl v pv hd hk hv hps hpv hf. constructor.
    destruct (hagree ind m idecl v hd) as [hp hc]. destruct (hc k cdecl hk) as [ht _].
    pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
    assert (hr : Box (tsmall (genv_of rest) v (lvl v (ind_sort idecl)) (ctel cdecl)
                        (penv (genv_of rest) v m pv))).
    { destruct hd as [hdm hn].
      destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
      - destruct hdecl as [_ bo]. exact (bo_small _ _ _ bo _ _ _ _ v pv hn hk hv hps hpv hfr).
      - exact (em_small _ IH ind m idecl k cdecl v pv (conj hdm' hn) hk hv hps hpv hfr). }
    destruct hr as [hr].
    exact (tsmall_agree _ _ _ _ _ _ _ _ ht (penv_agree _ _ _ _ _ _ hp) hr).
  - intros ind m idecl s k cdecl [hdm hn] hip hs hel hk.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
    + destruct hdecl as [_ bo]. exact (bo_single_ctors _ _ _ bo _ _ _ _ _ hn hip hs hel hk).
    + exact (em_single_ctors _ IH ind m idecl s k cdecl (conj hdm' hn) hip hs hel hk).
  - intros ind m idecl s cdecl v pv bs hd hip hs hel hk hv hpv hf hbl hbs. constructor.
    destruct (hagree ind m idecl v hd) as [hp hc]. destruct (hc 0 cdecl hk) as [ht _].
    pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
    pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ ht)
                  (fun i => sym (penv_agree _ _ _ _ _ _ hp i)) hbs) as hbr.
    assert (hr : Box (all_in (fun x => x ≡ ∅) bs)).
    { destruct hd as [hdm hn].
      destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
      - destruct hdecl as [_ bo].
        exact (bo_single_args _ _ _ bo _ _ _ _ v pv bs hn hip hs hel hk hv hpv hfr hbl hbr).
      - exact (em_single_args _ IH ind m idecl s cdecl v pv bs (conj hdm' hn) hip hs hel hk hv hpv
                 hfr hbl hbr). }
    destruct hr as [hr]. exact hr.
  - intros ind m idecl [hdm hn] hirr.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
    + destruct hdecl as [_ bo]. exact (bo_irr _ _ _ bo _ _ hn hirr).
    + exact (em_irr _ IH ind m idecl (conj hdm' hn) hirr).
  - intros ind m idecl [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
    + destruct hdecl as [[_ hv] _]. exact (proj1 (proj1 (Forall_forall _ _) hv idecl (nth_error_In _ _ hn))).
    + exact (em_noproj _ IH ind m idecl (conj hdm' hn)).
  - intros kn' m hdm.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
    + destruct hdecl as [[hfin _] _]. exact hfin.
    + exact (em_finite _ IH _ _ hdm').
Qed.

Lemma or_right (kn c : kername) (b : bool) : b -> (kn == c) || b.
Proof. intros ->. now rw orb_true_r. Qed.

Lemma params_sat {cf : checker_flags} (Σ : global_env_ext) g
    (hsnd : forall Γ t T, Σ ;;; Γ |- t : T -> Pty Σ g Γ t T) Γ v bs :
  All_local_env (lift_typing typing Σ) Γ -> satisfies v (global_ext_constraints Σ) ->
  tsat g v (List.rev Γ) junk bs -> sat_ctx g v (tenv g v (List.rev Γ) junk bs) Γ.
Proof.
  intros hΓ hv hs.
  assert (hw : All_local_env (lift_typing1 (fun Δ t T => (Σ ;;; Δ |- t : T) × Pty Σ g Δ t T)) ([] ,,, Γ)).
  { rw app_context_nil_l. eapply All_local_env_impl; [exact hΓ|]. intros Δ j hj.
    eapply lift_typing_impl; [exact hj|]. intros t T h. exact (h, hsnd _ _ _ h). }
  destruct (wfl_sat Σ g [] Γ hw) as [h].
  pose proof (h v _ hv ttS (tsat_sat_ass g v Γ junk bs hs)) as hc. rw app_nil_r in hc. exact hc.
Qed.

Lemma variant_arities kn mdecl : variant_decl kn mdecl -> variant_decl kn (arities_decl mdecl).
Proof.
  intros [hf _]. split; [exact hf|]. apply Forall_forall. intros x hx. cbn in hx.
  apply in_map_iff in hx as [y [<- _]]. cbn. split; [reflexivity|constructor].
Qed.

(** The arities of a block, which its constructors are checked against. *)
Lemma block_ok_arities {cf : checker_flags} univs retro kn mdecl rest :
  wf (mk_global_env univs rest retro) ->
  env_model (mk_global_env univs rest retro) ->
  on_udecl univs mdecl.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl ->
  block_ok (mk_global_env univs rest retro) kn (arities_decl mdecl).
Proof.
  intros wfr IH hud hoi.
  destruct (sound_in _ (ind_universes mdecl) _ IH wfr eq_refl) as [snd _].
  have hp := wfl_tclosed _ _ snd _ (onParams hoi).
  split.
  - exact hud.
  - exact hp.
  - intros i idecl hn. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i) as [idecl0|]; [|discriminate]. cbn in hn. injection hn as <-.
    split; [exact (eq_sym (onNpars hoi))|exact (tclosed_impl _ _ _ _ (fun c h => or_right kn c _ h) hp)|].
    constructor.
  - intros i idecl k cdecl v pv hn hk. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-. destruct k; cbn in hk; discriminate.
  - intros i idecl s k cdecl hn _ _ _ hk. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-. destruct k; cbn in hk; discriminate.
  - intros i idecl s cdecl v pv bs hn _ _ _ hk. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-. cbn in hk; discriminate.
  - intros i idecl hn hirr. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i) as [idecl0|] eqn:e; [|discriminate]. cbn in hn. injection hn as <-.
    have hb := Alli_nth_error _ _ _ _ _ _ (onInductives hoi) e.
    pose proof (ind_relevance_compat hb) as h. cbn in hirr. rw hirr in h.
    exact (irrelevant_propositional _ h).
Qed.

(** A block whose constructors are checked against its arities. *)
Lemma block_ok_of {cf : checker_flags} univs retro kn mdecl rest :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  env_model (mk_global_env univs rest retro) ->
  on_udecl univs mdecl.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl ->
  variant_decl kn mdecl ->
  block_ok (mk_global_env univs rest retro) kn mdecl.
Proof.
  intros wfr hfresh IH hud hoi hvar.
  destruct (sound_in _ (ind_universes mdecl) _ IH wfr eq_refl) as [sndr _].
  have hp := wfl_tclosed _ _ sndr _ (onParams hoi).
  have hma := env_model_cons univs retro kn (InductiveDecl (arities_decl mdecl)) rest
                (mk_global_env univs rest retro) wfr eq_refl hfresh IH
                (variant_arities _ _ hvar, block_ok_arities univs retro kn mdecl rest wfr IH hud hoi).
  destruct (sound_in _ (ind_universes mdecl) _ hma wfr eq_refl) as [snda _].
  pose proof (genv_agree_sym _ _ _ (genv_agree_fresh univs retro kn
                (InductiveDecl (arities_decl mdecl)) rest hfresh)) as hra.
  pose proof (genv_agree_other kn (InductiveDecl (arities_decl mdecl)) rest) as har.
  assert (hctor : forall i idecl k cdecl, nth_error (ind_bodies mdecl) i = Some idecl ->
    nth_error (ind_ctors idecl) k = Some cdecl ->
    ∑ (hb : on_ind_body (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes))
                kn mdecl i idecl) cunivs,
      (nth_error (ind_cunivs hb) k = Some cunivs) ×
      on_constructor (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes))
        kn mdecl i idecl (ind_indices idecl) cdecl cunivs).
  { intros i idecl k cdecl hn hk.
    have hb := Alli_nth_error _ _ _ _ _ _ (onInductives hoi) hn.
    destruct (All2_nth_error_Some _ _ (onConstructors hb) hk) as [cunivs [hc oc]].
    exact (hb; (cunivs; (hc, oc))). }
  assert (hpsat : forall v pv,
    satisfies v (global_ext_constraints (mk_global_env univs rest retro, mdecl.(ind_universes))) ->
    tsat (genv_of rest) v (ptel mdecl) junk pv ->
    sat_ctx (genv_of ((kn, InductiveDecl (arities_decl mdecl)) :: rest)) v
      (penv (genv_of rest) v mdecl pv) (ind_params mdecl)).
  { intros v pv hv hf. apply (sat_ctx_genv _ _ _ _ _ _ hra hp).
    exact (params_sat _ _ sndr _ v pv (onParams hoi) hv hf). }
  assert (hctel : forall i idecl k cdecl v, nth_error (ind_bodies mdecl) i = Some idecl ->
    nth_error (ind_ctors idecl) k = Some cdecl ->
    tagree (genv_of ((kn, InductiveDecl (arities_decl mdecl)) :: rest)) v (genv_of rest) v (ctel cdecl)).
  { intros i idecl k cdecl v hn hk.
    apply (tagree_noocc (genv_of ((kn, InductiveDecl (arities_decl mdecl)) :: rest)) (genv_of rest) _ kn _
             (fun c u v => eqS_refl _) har). unfold ctel. apply Forall_rev.
    destruct (proj1 (Forall_forall _ _) (proj2 hvar) idecl (nth_error_In _ _ hn)) as [_ hc].
    exact (proj1 (proj1 (Forall_forall _ _) hc cdecl (nth_error_In _ _ hk))). }
  split.
  - exact hud.
  - exact hp.
  - intros i idecl hn.
    split; [exact (eq_sym (onNpars hoi))|exact (tclosed_impl _ _ _ _ (fun c h => or_right kn c _ h) hp)|].
    apply Forall_forall. intros cdecl hin. destruct (In_nth_error _ _ hin) as [k hk].
    destruct (hctor i idecl k cdecl hn hk) as [hb [cunivs [_ oc]]].
    split; [|split].
    + exact (tclosed_impl _ _ _ _ (fun c h => h) (sorts_tclosed _ _ snda _ _ _ (on_cargs oc))).
    + eapply (ctx_inst_forallb _ _ _ _ (on_cindices oc)). intros t U hj.
      destruct (snda _ _ _ hj.1) as [hw _]. rw app_context_length in hw.
      exact (wfm_impl _ _ _ _ (fun c h => h) hw).
    + have hl := ctx_inst_length (on_cindices oc).
      rw context_assumptions_rev context_assumptions_lift_context in hl. exact hl.
  - intros i idecl k cdecl v pv hn hk hv hps hpv hf. constructor.
    destruct (hctor i idecl k cdecl hn hk) as [hb [cunivs [hcu oc]]].
    assert (hq : forall s, In s cunivs -> forall X, X ∈ interp_sort v s ->
                 X ∈ 𝕍 (lvl v (ind_sort idecl))).
    { pose proof (ind_sorts hb) as [_ hsm]. revert hsm hps.
      destruct (ind_sort idecl) as [| |u']; cbn; [discriminate|discriminate|].
      intros hsm _ s hs X hX.
      have hall := proj1 (Forall_forall _ _) hsm cunivs (nth_error_In _ _ hcu).
      have hle := proj1 (Forall_forall _ _) hall s hs.
      destruct s as [| |u]; cbn in hle; try contradiction. cbn in hX |- *.
      exact (univ_le_incl (hle v hv) X hX). }
    pose proof (sorts_ctx_tall _ _ snda _ _ _ _ (on_cargs oc) v hv hq _ (hpsat v pv hv hf)) as ht.
    exact (tsmall_agree _ _ _ _ _ _ _ _ (hctel i idecl k cdecl v hn hk) (fun i => eqS_refl _)
             (tall_tsmall _ _ _ _ _ ht)).
  - intros i idecl s k cdecl hn hip hs hel hk.
    destruct (hctor i idecl k cdecl hn hk) as [hb [cunivs [hcu oc]]].
    have hl := All2_length (onConstructors hb). apply nth_error_Some_length in hk.
    destruct (singleton_elim _ _ _ _ _ _ (ind_sorts hb) hip hs hel) as [e|[ss [e _]]];
      rw e in hl; cbn in hl; lia.
  - intros i idecl s cdecl v pv bs hn hip hs hel hk hv hpv hf hbl hbs. constructor.
    destruct (hctor i idecl 0 cdecl hn hk) as [hb [cunivs [hcu oc]]].
    destruct (singleton_elim _ _ _ _ _ _ (ind_sorts hb) hip hs hel) as [e|[ss [e hss]]];
      rw e in hcu; cbn in hcu; [discriminate|]. injection hcu as ->.
    assert (hq : forall s, In s cunivs -> forall X, X ∈ interp_sort v s -> X ∈ 𝒫 oneS).
    { intros s' hs' X hX. rw interp_sort_prop in hX; [|exact hX].
      exact (proj1 (forallb_forall _ _) hss s' hs'). }
    pose proof (sorts_ctx_tall _ _ snda _ _ _ _ (on_cargs oc) v hv hq _ (hpsat v pv hv hf)) as ht.
    pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hctel i idecl 0 cdecl v hn hk))
                  (fun i => eqS_refl _) hbs) as hba.
    have hbl' : #|bs| = context_assumptions (ctel cdecl) by (unfold ctel; now rw context_assumptions_rev).
    exact (tall_empty _ _ _ _ _ ht hba hbl').
  - intros i idecl hn hirr.
    have hb := Alli_nth_error _ _ _ _ _ _ (onInductives hoi) hn.
    pose proof (ind_relevance_compat hb) as h. rw hirr in h.
    exact (irrelevant_propositional _ h).
Qed.

Lemma only_variants_tail univs retro kn d rest :
  only_variants (mk_global_env univs ((kn, d) :: rest) retro) ->
  only_variants (mk_global_env univs rest retro).
Proof. intros h. now inversion h. Qed.

(** By induction on a well-formed environment with variant blocks and no
    axioms, its interpretation is a model. *)
Theorem env_model_wf {cf : checker_flags} univs retro decls :
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  only_variants (mk_global_env univs decls retro) ->
  no_axioms (mk_global_env univs decls retro) ->
  env_model (mk_global_env univs decls retro).
Proof.
  intros hu hdecls. induction hdecls as [|rest kn d hrest IH hd]; intros hov hna.
  { constructor; intros *; intros hc; exfalso; first [exact hc|exact (proj1 hc)]. }
  have wfr : wf (mk_global_env univs rest retro) by (split; [exact hu|exact hrest]).
  specialize (IH (only_variants_tail _ _ _ _ _ hov) (no_axioms_tail _ _ _ _ _ hna)).
  pose proof (kn_fresh _ _ _ _ _ _ hd) as hfresh. pose proof (on_udecl_udecl _ _ _ _ _ _ hd) as hud.
  pose proof (on_global_decl_d _ _ _ _ _ _ hd) as hon. cbn in hud, hon.
  apply (env_model_cons univs retro kn d rest _ wfr eq_refl hfresh IH).
  destruct d as [cb|mdecl]; cbn.
  - have hbody : cb.(cst_body) <> None by (unfold no_axioms in hna; now inversion hna).
    destruct (cst_body cb) as [b|] eqn:hb; [|contradiction].
    unfold on_constant_decl in hon. destruct hon as [hbody' [s [hty _]]].
    cbn in hbody', hty. rw hb in hbody'. cbn in hbody'.
    destruct (sound_in _ (cst_universes cb) _ IH wfr eq_refl) as [snd _].
    destruct (snd [] _ _ hty) as [hwty _].
    destruct (snd [] _ _ hbody') as [hwb [hsem]].
    split; [exact hud|]. exists b. split; [reflexivity|]. split; [exact hwty|]. split; [exact hwb|].
    constructor. intros v hv. exact (hsem v (fun _ => ∅) hv ttS).
  - have hvar : variant_decl kn mdecl by (inversion hov; assumption).
    exact (hvar, block_ok_of univs retro kn mdecl rest wfr hfresh IH hud hon hvar).
Qed.

End ModelGlobal.
