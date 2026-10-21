(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICFixShape
  PCUICReflect PCUICGuardSpec PCUICContextSubst PCUICUnivSubst PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelFix.

(** * The blocks of fixpoints the kernel accepts have unique solutions

    The kernel accepts a block of fixpoints when its definitions have the
    shape of the minor premises of a recursor ([PCUICFixShape]), and asks
    for the typing of each branch with its recursive calls replaced by
    induction hypotheses.  This file reads the shape off the syntax, and
    builds the solution of the block from the soundness of these typings:
    by a recursion on the values of the inductive type ([ModelFix.fix_sol_rec])
    when the definitions are into types, and as the one proof [∅] of each
    definition ([ModelFix.fix_sol_prop]) when they are into propositions. *)

Module ModelFixOk (Import Z : IZFU).
Include ModelFix.ModelFix Z.
Import L.

Set Default Goal Selector "!".

(** ** The products and abstractions of a shape *)

Lemma strip_prods_S m t Δ T : FixShape.strip_prods (S m) t = Some (Δ, T) ->
  ∑ na sA sB A B Δ', (t = tProd na sA sB A B) × (FixShape.strip_prods m B = Some (Δ', T)) ×
    (Δ = Δ' ++ [vass na sA A]).
Proof.
  destruct t; cbn; try discriminate.
  destruct (FixShape.strip_prods m t2) as [[Δ' T']|] eqn:e; cbn; [|discriminate].
  intros h. injection h as <- <-. eexists _, _, _, _, _, _. split; [reflexivity|]. split; [exact e|reflexivity].
Qed.

Lemma strip_prods_length m t Δ T : FixShape.strip_prods m t = Some (Δ, T) -> #|Δ| = m.
Proof.
  induction m as [|m IH] in t, Δ |- *; [cbn; intros h; now injection h as <- _|].
  intros h. destruct (strip_prods_S _ _ _ _ h) as (na & sA & sB & A & B & Δ' & -> & h' & ->).
  rw length_app (IH _ _ h'). cbn. lia.
Qed.

Lemma strip_prods_add m m' t Δ T Δ' T' :
  FixShape.strip_prods m t = Some (Δ, T) -> FixShape.strip_prods m' T = Some (Δ', T') ->
  FixShape.strip_prods (m + m') t = Some (Δ' ++ Δ, T').
Proof.
  induction m as [|m IH] in t, Δ |- *.
  - cbn. intros h. injection h as <- <-. now rw app_nil_r.
  - intros h h'. destruct (strip_prods_S _ _ _ _ h) as (na & sA & sB & A & B & Δ0 & -> & h0 & ->).
    cbn. rw (IH _ _ h0 h'). cbn. now rw app_assoc.
Qed.

Lemma strip_prods_s_strip m t s Δ T s' :
  FixShape.strip_prods_s m t s = Some (Δ, T, s') -> FixShape.strip_prods m t = Some (Δ, T).
Proof.
  induction m as [|m IH] in t, s, Δ, s' |- *; [cbn; intros h; now injection h as <- <- _|].
  destruct t; cbn; try discriminate.
  destruct (FixShape.strip_prods_s m t2 sB) as [[[Δ0 T0] s0]|] eqn:e; cbn; [|discriminate].
  intros h. injection h as <- <- _. now rw (IH _ _ _ _ e).
Qed.

Lemma strip_lambdas_add m m' t b c :
  FixShape.strip_lambdas m t = Some b -> FixShape.strip_lambdas m' b = Some c ->
  FixShape.strip_lambdas (m + m') t = Some c.
Proof.
  induction m as [|m IH] in t |- *; [cbn; intros h; now injection h as <-|].
  destruct t; cbn; try discriminate. exact (IH _).
Qed.

Lemma peel_lambdas_strip t n c : FixShape.peel_lambdas t = (n, c) -> FixShape.strip_lambdas n t = Some c.
Proof.
  induction t in n, c |- *; cbn; try (intros h; injection h as <- <-; reflexivity).
  intros h. have IH := IHt3 (FixShape.peel_lambdas t3).1 (FixShape.peel_lambdas t3).2.
  destruct (FixShape.peel_lambdas t3) as [n' c']. injection h as <- <-.
  cbn. exact (IH eq_refl).
Qed.

(** What [def_shape] checks of a definition. *)
Record shape_facts (Σ : global_env) (d : def sort term) (sh : FixShape.fix_def_shape) : Type := {
  sf_mdecl : mutual_inductive_body;
  sf_na : aname; sf_sA : sort; sf_args : list term; sf_Δ : context;
  sf_lookup : lookup_env Σ sh.(FixShape.fs_ind).(inductive_mind) = Some (InductiveDecl sf_mdecl);
  sf_tele : sh.(FixShape.fs_tele) = vass sf_na sf_sA (tInd sh.(FixShape.fs_ind) sh.(FixShape.fs_u) sf_args) :: sf_Δ;
  sf_stripB : FixShape.strip_prods (S d.(rarg)) d.(dtype) = Some (sh.(FixShape.fs_tele), sh.(FixShape.fs_B));
  sf_rest : FixShape.strip_prods_s #|sh.(FixShape.fs_rest)| sh.(FixShape.fs_B) sh.(FixShape.fs_sB) =
    Some (sh.(FixShape.fs_rest), sh.(FixShape.fs_core), sh.(FixShape.fs_score));
  sf_Δlen : #|sf_Δ| = d.(rarg);
  sf_npars : sf_mdecl.(ind_npars) <= #|sf_args|;
  sf_nidx : sh.(FixShape.fs_nidx) = #|sf_args| - sf_mdecl.(ind_npars);
  sf_nidx_le : sh.(FixShape.fs_nidx) <= d.(rarg);
  sf_idx : skipn sf_mdecl.(ind_npars) sf_args = List.rev (map tRel (seq 0 sh.(FixShape.fs_nidx)));
  sf_nfixed : sh.(FixShape.fs_nfixed) = d.(rarg) - sh.(FixShape.fs_nidx);
  sf_fixed : sh.(FixShape.fs_fixed) = skipn sh.(FixShape.fs_nidx) sf_Δ;
  sf_pars : sh.(FixShape.fs_pars) =
    map (lift0 (S #|sh.(FixShape.fs_rest)|)) (firstn sf_mdecl.(ind_npars) sf_args);
  sf_body : FixShape.strip_lambdas (S d.(rarg) + #|sh.(FixShape.fs_rest)|) d.(dbody) =
    Some (tCase sh.(FixShape.fs_ci) sh.(FixShape.fs_p) (tRel #|sh.(FixShape.fs_rest)|) sh.(FixShape.fs_brs));
  sf_ci : sh.(FixShape.fs_ci).(ci_ind) = sh.(FixShape.fs_ind) }.

Lemma strip_prods_s_length m t s Δ T s' : FixShape.strip_prods_s m t s = Some (Δ, T, s') -> #|Δ| = m.
Proof. intros h. exact (strip_prods_length _ _ _ _ (strip_prods_s_strip _ _ _ _ _ _ h)). Qed.

Section ShapeFacts.
Local Arguments FixShape.strip_lambdas : simpl never.
Local Arguments FixShape.strip_prods_s : simpl never.

Lemma def_shape_facts Σ d sh : FixShape.def_shape Σ d = Some sh -> shape_facts Σ d sh.
Proof.
  unfold FixShape.def_shape.
  destruct (FixShape.strip_prods (rarg d) (dtype d)) as [[Δ T]|] eqn:hs; cbn; [|discriminate].
  destruct T as [| | | |na sA sB A B| | | | | | | | | | |]; try discriminate.
  destruct A as [| | | | | | | | |ind u args| | | | | |]; try discriminate.
  destruct (lookup_env Σ (inductive_mind ind)) as [[|mdecl]|] eqn:hl; cbn; try discriminate.
  destruct ((ind_npars mdecl <=? #|args|) && (#|args| - ind_npars mdecl <=? rarg d) &&
            (skipn (ind_npars mdecl) args == List.rev (map tRel (seq 0 (#|args| - ind_npars mdecl)))))
    eqn:hc; [|discriminate].
  apply andb_prop in hc as [hc hc3]. apply andb_prop in hc as [hc1 hc2].
  apply Nat.leb_le in hc1, hc2. apply eqb_eq in hc3.
  destruct (FixShape.strip_lambdas (S (rarg d)) (dbody d)) as [body|] eqn:hb; cbn; [|discriminate].
  destruct (FixShape.peel_lambdas body) as [nrest core] eqn:hp.
  destruct (FixShape.strip_prods_s nrest B sB) as [[[Δr B'] sB']|] eqn:hr; cbn; [|discriminate].
  destruct core as [| | | | | | | | | | |ci p c brs| | | |]; try discriminate.
  destruct c as [i| | | | | | | | | | | | | | |]; try discriminate.
  destruct ((i =? nrest) && (ci_ind ci == ind)) eqn:hi; [|discriminate].
  apply andb_prop in hi as [hi1 hi2]. apply Nat.eqb_eq in hi1. apply eqb_eq in hi2. subst i.
  intros h. injection h as <-.
  have hrl := strip_prods_s_length _ _ _ _ _ _ hr. subst nrest.
  unshelve econstructor; [exact mdecl|exact na|exact sA|exact args|exact Δ|..]; cbn; try reflexivity; try assumption.
  - have h1 := strip_prods_add _ 1 _ _ _ [vass na sA (tInd ind u args)] B hs eq_refl.
    now rw Nat.add_1_r in h1.
  - exact (strip_prods_length _ _ _ _ hs).
  - exact (strip_lambdas_add _ _ _ _ _ hb (peel_lambdas_strip _ _ _ hp)).
Qed.
End ShapeFacts.

(** ** The obligations of a block *)

Lemma map_option_out_nth {A B} (f : A -> option B) l l' i a :
  map_option_out (map f l) = Some l' -> nth_error l i = Some a ->
  ∑ b, (f a = Some b) × (nth_error l' i = Some b).
Proof.
  intros h hi. have h2 := map_option_out_map_inv _ _ _ h. clear h.
  induction h2 as [|x y l l' hxy _ IH] in i, hi |- *; [destruct i; discriminate|].
  destruct i as [|i]; cbn in hi |- *.
  - injection hi as <-. exact (y; (hxy, eq_refl)).
  - exact (IH _ hi).
Qed.

Lemma map_option_out_mapi_rec_nth {A B} (f : nat -> A -> option B) l : forall n l' i a,
  map_option_out (mapi_rec f l n) = Some l' -> nth_error l i = Some a ->
  ∑ b, (f (n + i)%nat a = Some b) × (nth_error l' i = Some b).
Proof.
  induction l as [|x l IH]; intros n l' i a h hi; [destruct i; discriminate|].
  cbn in h. destruct (f n x) as [y|] eqn:hy; [|discriminate].
  destruct (map_option_out (mapi_rec f l (S n))) as [l''|] eqn:hl; [|discriminate].
  injection h as <-. destruct i as [|i]; cbn in hi |- *.
  - injection hi as <-. rw Nat.add_0_r. exact (y; (hy, eq_refl)).
  - destruct (IH _ _ _ _ hl hi) as [b [hb hn]]. rw Nat.add_succ_r. exact (b; (hb, hn)).
Qed.

Lemma map_option_out_mapi_nth {A B} (f : nat -> A -> option B) l l' i a :
  map_option_out (mapi f l) = Some l' -> nth_error l i = Some a ->
  ∑ b, (f i a = Some b) × (nth_error l' i = Some b).
Proof. intros h hi. exact (map_option_out_mapi_rec_nth f l 0 l' i a h hi). Qed.

Lemma nth_error_combine {A B} (l1 : list A) (l2 : list B) i a b :
  nth_error l1 i = Some a -> nth_error l2 i = Some b -> nth_error (combine l1 l2) i = Some (a, b).
Proof.
  induction l1 as [|x l1 IH] in l2, i |- *; [destruct i; discriminate|].
  destruct l2 as [|y l2]; [destruct i; discriminate|].
  destruct i as [|i]; cbn; [intros h1 h2; injection h1 as <-; injection h2 as <-; reflexivity|].
  exact (IH _ _).
Qed.

Lemma All_concat_nth {A} (P : A -> Type) (l : list (list A)) i l' :
  All P (concat l) -> nth_error l i = Some l' -> All P l'.
Proof.
  induction l as [|x l IH] in i |- *; [destruct i; discriminate|].
  cbn. intros h. destruct (All_app h) as [h1 h2].
  destruct i as [|i]; cbn; [intros e; injection e as <-; exact h1|exact (IH _ h2)].
Qed.

(** The predicate of the obligations of a definition: the match's, at the
    motive [fun Δ_idx x => B'] of the definition. *)
Definition ob_pred (sh : FixShape.fix_def_shape) (inds' : list term) : predicate term :=
  {| pparams := sh.(FixShape.fs_pars); pindices := inds'; psort := sh.(FixShape.fs_score);
     puinst := sh.(FixShape.fs_p).(puinst); pcontext := sh.(FixShape.fs_p).(pcontext);
     preturn := FixShape.motive_return sh.(FixShape.fs_nidx) #|sh.(FixShape.fs_rest)| sh.(FixShape.fs_core) |}.

(** What [def_obligations] checks of a definition, and the obligations of its
    branches. *)
Record def_facts (Σ : global_env) (kn : kername) (mdecl : mutual_inductive_body) (nfix : nat)
    (shapes : list FixShape.fix_def_shape) (sh : FixShape.fix_def_shape) (obk : list fix_obligation) : Type := {
  df_idecl : one_inductive_body;
  df_inds : list term;
  df_nth : nth_error mdecl.(ind_bodies) sh.(FixShape.fs_ind).(inductive_ind) = Some df_idecl;
  df_kelim : df_idecl.(ind_kelim) <> None;
  df_wfp : wf_predicateb mdecl df_idecl sh.(FixShape.fs_p);
  df_wfb : wf_branchesb df_idecl sh.(FixShape.fs_brs);
  df_pars : map_option_out (map (FixShape.abstract (#|sh.(FixShape.fs_rest)| + #|sh.(FixShape.fs_tele)|) nfix 0
      FixShape.no_call 0 []) sh.(FixShape.fs_p).(pparams)) = Some sh.(FixShape.fs_pars);
  df_u : sh.(FixShape.fs_p).(puinst) = sh.(FixShape.fs_u);
  df_pctx : #|sh.(FixShape.fs_p).(pcontext)| = S sh.(FixShape.fs_nidx);
  df_psort : Sort.is_propositional sh.(FixShape.fs_p).(psort) = Sort.is_propositional sh.(FixShape.fs_score);
  df_obs : forall c cdecl br, nth_error df_idecl.(ind_ctors) c = Some cdecl ->
    nth_error sh.(FixShape.fs_brs) c = Some br ->
    ∑ ob, (FixShape.branch_obligation Σ kn mdecl df_idecl nfix shapes sh (ob_pred sh df_inds) c cdecl br = Some ob) ×
      (nth_error obk c = Some ob) }.

Lemma def_obligations_facts Σ kn mdecl nfix shapes sh obk :
  FixShape.def_obligations Σ kn mdecl nfix shapes sh = Some obk -> def_facts Σ kn mdecl nfix shapes sh obk.
Proof.
  unfold FixShape.def_obligations.
  destruct (nth_error (ind_bodies mdecl) (inductive_ind (FixShape.fs_ind sh))) as [idecl|] eqn:hi;
    cbn; [|discriminate].
  destruct (match ind_kelim idecl with Some _ => true | None => false end &&
            wf_predicateb mdecl idecl (FixShape.fs_p sh) && wf_branchesb idecl (FixShape.fs_brs sh)) eqn:hc;
    [|discriminate].
  apply andb_prop in hc as [hc hwb]. apply andb_prop in hc as [hk hwp].
  destruct (map_option_out (map (FixShape.abstract _ nfix 0 FixShape.no_call 0 []) (pparams (FixShape.fs_p sh))))
    as [pars'|] eqn:hp; cbn; [|discriminate].
  destruct (map_option_out (map (FixShape.abstract _ nfix 0 FixShape.no_call 0 []) (pindices (FixShape.fs_p sh))))
    as [inds'|] eqn:hx; cbn; [|discriminate].
  destruct ((pars' == FixShape.fs_pars sh) && (puinst (FixShape.fs_p sh) == FixShape.fs_u sh) &&
            (#|pcontext (FixShape.fs_p sh)| =? S (FixShape.fs_nidx sh)) &&
            (Sort.is_propositional (psort (FixShape.fs_p sh)) == Sort.is_propositional (FixShape.fs_score sh)))
    eqn:hc; [|discriminate].
  apply andb_prop in hc as [hc h4]. apply andb_prop in hc as [hc h3]. apply andb_prop in hc as [h1 h2].
  apply eqb_eq in h1, h2, h4. apply Nat.eqb_eq in h3. subst pars'.
  intros hobs.
  unshelve econstructor; [exact idecl|exact inds'|..]; try assumption.
  - destruct (ind_kelim idecl); [discriminate|discriminate].
  - intros c cdecl br hc hb.
    destruct (map_option_out_mapi_nth _ _ _ _ _ hobs (nth_error_combine _ _ _ _ _ hc hb)) as [ob [hob hn]].
    exact (ob; (hob, hn)).
Qed.

(** What [fix_obligations] checks of a block. *)
Record block_facts (Σ : global_env) (mfix : mfixpoint) (obs : list fix_obligation) : Type := {
  bf_shapes : list FixShape.fix_def_shape;
  bf_kn : kername;
  bf_mdecl : mutual_inductive_body;
  bf_map : map_option_out (map (FixShape.def_shape Σ) mfix) = Some bf_shapes;
  bf_lookup : lookup_env Σ bf_kn = Some (InductiveDecl bf_mdecl);
  bf_kn_eq : forall k sh, nth_error bf_shapes k = Some sh -> sh.(FixShape.fs_ind).(inductive_mind) = bf_kn;
  bf_fixed : forall k k' sh sh', nth_error bf_shapes k = Some sh -> nth_error bf_shapes k' = Some sh' ->
    sh.(FixShape.fs_fixed) = sh'.(FixShape.fs_fixed);
  bf_defs : forall k sh, nth_error bf_shapes k = Some sh ->
    ∑ obk, (FixShape.def_obligations Σ bf_kn bf_mdecl #|mfix| bf_shapes sh = Some obk) ×
      (forall P : fix_obligation -> Type, All P obs -> All P obk) }.

Lemma fix_obligations_facts Σ mfix obs :
  FixShape.fix_obligations Σ mfix = Some obs -> block_facts Σ mfix obs.
Proof.
  unfold FixShape.fix_obligations.
  destruct (map_option_out (map (FixShape.def_shape Σ) mfix)) as [shapes|] eqn:hs; cbn; [|discriminate].
  destruct shapes as [|sh0 rest] eqn:hsh; [discriminate|]. rw -hsh.
  set (kn := inductive_mind (FixShape.fs_ind sh0)).
  destruct (forallb _ rest) eqn:hall; [|discriminate].
  destruct (lookup_env Σ kn) as [[|mdecl]|] eqn:hl; try discriminate.
  destruct (map_option_out (map (FixShape.def_obligations Σ kn mdecl #|mfix| shapes) shapes)) as [obss|] eqn:ho;
    cbn; [|discriminate].
  intros e. injection e as <-.
  assert (hsh' : forall k sh, nth_error shapes k = Some sh ->
            inductive_mind (FixShape.fs_ind sh) = kn /\ FixShape.fs_fixed sh = FixShape.fs_fixed sh0).
  { intros [|k] sh; rw hsh; cbn; [intros e; injection e as <-; split; reflexivity|].
    intros hk. have hin := nth_error_In _ _ hk.
    have h := proj1 (forallb_forall _ _) hall _ hin. apply andb_prop in h as [h1 h2].
    apply eqb_eq in h1, h2. split; [exact h1|exact h2]. }
  rw -hsh in hs.
  unshelve econstructor; [exact shapes|exact kn|exact mdecl|..]; try assumption.
  - intros k sh hk. exact (proj1 (hsh' k sh hk)).
  - intros k k' sh sh' hk hk'. rw (proj2 (hsh' k sh hk)) (proj2 (hsh' k' sh' hk')). reflexivity.
  - intros k sh hk. destruct (map_option_out_nth _ _ _ _ _ ho hk) as [obk [hob hn]].
    exists obk. split; [exact hob|]. intros P hP. exact (All_concat_nth _ _ _ _ hP hn).
Qed.

(** ** The values of the arguments of a definition *)

Section Nodes.
  Context (g : genv) (v : valuation).

  Lemma sat_ass_app_intro E Δ Δ' :
    sat_ass g v E Δ -> sat_ass g v (fun i => E (#|Δ| + i)) Δ' -> sat_ass g v E (Δ ++ Δ').
  Proof.
    induction Δ as [|d Δ IH] in E |- *; cbn; [intros _ h; exact h|].
    intros [h1 h2] h3. split; [exact (IH _ h1 h3)|exact h2].
  Qed.

  (** The components of a tuple, the last one first. *)
  Fixpoint tvals (m : nat) (e : ZFSet) : list ZFSet :=
    match m with
    | 0 => []
    | S m => tvals m (psnd e) ++ [pfst e]
    end.

  Lemma tvals_length m e : #|tvals m e| = m.
  Proof. induction m as [|m IH] in e |- *; cbn; [reflexivity|]. rw length_app IH. cbn. lia. Qed.

  Lemma tenvn_ctx_env m E e i : tenvn m E e i ≡ ctx_env m (tvals m e) E i.
  Proof.
    induction m as [|m IH] in E, e, i |- *; cbn.
    - unfold ctx_env. cbn. now rw Nat.sub_0_r.
    - refine (trans (IH _ _ _) _). replace (S m) with (m + 1) by lia.
      apply sym. apply ctx_env_snoc; [apply tvals_length|reflexivity].
  Qed.

  Lemma tenvn_shift m E e i : tenvn m E e (m + i) ≡ E i.
  Proof.
    refine (trans (tenvn_ctx_env _ _ _ _) _). unfold ctx_env.
    destruct (Nat.ltb_spec (m + i) m); [lia|]. now replace (m + i - m) with i by lia.
  Qed.

  Lemma strip_prods_concl m t Δ T : FixShape.strip_prods m t = Some (Δ, T) -> dconcln m t = T.
  Proof.
    induction m as [|m IH] in t, Δ |- *; [cbn; intros h; now injection h as _ <-|].
    intros h. destruct (strip_prods_S _ _ _ _ h) as (na & sA & sB & A & B & Δ' & -> & h' & ->).
    cbn. exact (IH _ _ h').
  Qed.

  (** The values of a tuple of the first domains of a type satisfy the
      products [strip_prods] takes apart. *)
  Lemma strip_prods_sat m t Δ T γ e :
    FixShape.strip_prods m t = Some (Δ, T) -> e ∈ dsetp g v m t γ -> sat_ass g v (tenvn m γ e) Δ.
  Proof.
    induction m as [|m IH] in t, Δ, γ, e |- *; [cbn; intros h; injection h as <- _; intros _; exact ttS|].
    intros h. destruct (strip_prods_S _ _ _ _ h) as (na & sA & sB & A & B & Δ' & -> & h' & ->).
    intros he. apply in_dsetp_prod in he. destruct he as [a [ha [e' [he' ee]]]].
    destruct (sym ee). cbn [tenvn].
    refine (transp2S (fun x y => sat_ass g v (tenvn m (scons x γ) y) _) (sym (pfst_pair a e'))
              (sym (psnd_pair a e')) _).
    have hl := strip_prods_length _ _ _ _ h'.
    apply sat_ass_app_intro; [exact (IH _ _ _ _ h' he')|]. rw hl. cbn. split; [exact ttS|].
    refine (transp2S (fun x X => x ∈ X) (sym (tenvn_shift m (scons a γ) e' 0)) _ ha).
    apply interp_ext. intros i. apply sym. exact (tenvn_shift _ _ _ (S i)).
  Qed.
End Nodes.

(** ** Reading the type of an obligation *)

Section ObType.
  Context (g : genv) (v : valuation).

  Lemma ctx_env_app n1 l1 n2 l2 E i : #|l1| = n1 ->
    ctx_env (n1 + n2) (l1 ++ l2) E i ≡ ctx_env n1 l1 (ctx_env n2 l2 E) i.
  Proof.
    intros <-. unfold ctx_env.
    destruct (Nat.ltb_spec i #|l1|) as [h|h].
    - rw (proj2 (Nat.ltb_lt _ _) (ltac:(lia) : i < #|l1| + n2)) app_nth1 //.
    - destruct (Nat.ltb_spec i (#|l1| + n2)), (Nat.ltb_spec (i - #|l1|) n2); try lia.
      + rw app_nth2 //.
      + now replace (i - (#|l1| + n2)) with (i - #|l1| - n2) by lia.
  Qed.

  Lemma tenv_ass T γ bs i : Forall (fun d => d.(decl_body) = None) T -> #|bs| = #|T| ->
    tenv g v T γ bs i ≡ ctx_env #|T| (List.rev bs) γ i.
  Proof.
    induction T as [|d T IH] in γ, bs, i |- *; intros hT hl.
    - destruct bs; [|discriminate]. unfold ctx_env. cbn. now rw Nat.sub_0_r.
    - inversion hT as [|? ? hd hT']; subst. destruct bs as [|b bs]; [discriminate|]. cbn in hl |- *.
      rw hd. cbn. refine (trans (IH (scons b γ) bs i hT' ltac:(lia)) _).
      replace (S #|T|) with (#|T| + 1) by lia. apply sym, ctx_env_snoc; [now rw List.length_rev|reflexivity].
  Qed.

  Lemma context_assumptions_ass Δ : Forall (fun d => d.(decl_body) = None) Δ -> context_assumptions Δ = #|Δ|.
  Proof. induction 1 as [|d Δ hd _ IH]; cbn; [reflexivity|]. rw hd. cbn. lia. Qed.

  Lemma app_inhabited F a z : z ∈ app F a -> exS ZFSet (fun y => ⟨ a ; y ⟩ ∈ F).
  Proof.
    intros h. unfold app in h. apply ZFinunion in h. destruct h as [y [hy _]].
    apply ZFincomp in hy. exists y. exact (sndS hy).
  Qed.

  Lemma apps_inhabited F l z : z ∈ apps F l -> exS ZFSet (fun y => y ∈ F).
  Proof.
    induction l as [|a l IH] in F, z |- *; cbn; [intros h; exists z; exact h|].
    intros h. destruct (IH _ _ h) as [y hy]. destruct (app_inhabited _ _ _ hy) as [y' hy'].
    exists ⟨ a ; y' ⟩. exact hy'.
  Qed.

  Lemma app_lam_dom A f a z : z ∈ app (lam A f) a -> a ∈ A.
  Proof.
    intros h. destruct (app_inhabited _ _ _ h) as [y hy]. apply in_lam in hy.
    destruct hy as [x [hx e]]. destruct (pair_inj _ _ _ _ e) as [e1 _].
    exact (transpS (fun x => x ∈ A) (sym e1) hx).
  Qed.

  (** An inhabited application of an abstraction along a context of
      assumptions is at values of the context. *)
  Lemma apps_lam_tsat Δ T s t γ bs z :
    Forall (fun d => d.(decl_body) = None) Δ -> Sort.is_propositional s = false -> #|bs| = #|Δ| ->
    z ∈ apps (interp g v γ (it_mkLambda_or_LetIn Δ T s t)) bs -> tsat g v (List.rev Δ) γ bs.
  Proof.
    induction Δ as [|d Δ IH] in T, s, t, bs, z |- *; intros hΔ hs hl.
    - destruct bs; [|discriminate]. intros _. exact ttS.
    - inversion hΔ as [|? ? hd hΔ']; subst.
      destruct bs as [|b0 bs0]; [discriminate|].
      destruct (exists_last (l := b0 :: bs0) ltac:(discriminate)) as [bs [b e0]]. rw e0 in hl |- *. clear e0 b0 bs0.
      rw length_app in hl. cbn in hl.
      rw it_mkLambda_or_LetIn_cons apps_app. cbn [apps].
      unfold type_of_lambda_or_LetIn, mkLambda_or_LetIn. rw hd. cbn [fst snd].
      intros hz.
      have hs' : Sort.is_propositional (Sort.sort_of_product (decl_sort d) s) = false
        by (now rw sort_of_product_propositional).
      destruct (app_inhabited _ _ _ hz) as [y hy].
      have hts := IH _ _ _ bs _ hΔ' hs' ltac:(lia) hy.
      have e := apps_it_mkLambda g v Δ (tProd (decl_name d) (decl_sort d) s (decl_type d) T) _
                  (tLambda (decl_name d) (decl_sort d) s (decl_type d) T t) γ bs hs'
                  ltac:(rw (context_assumptions_ass _ hΔ'); lia) hts.
      have hz' := transpS (fun F => z ∈ app F b) e hz. cbn [interp] in hz'. rw hs in hz'.
      have hb := app_lam_dom _ _ _ _ hz'.
      have hca : context_assumptions (List.rev Δ) = #|bs|
        by (rw context_assumptions_rev (context_assumptions_ass _ hΔ'); lia).
      cbn. apply (sndS (tsat_app _ _ _ _ _ _)). split.
      + apply (sndS (tsat_args_app_iff _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca))). exact hts.
      + rw hca skipn_all_app. cbn. rw hd. split; [|exact ttS].
        refine (transpS (fun X => b ∈ X) (interp_ext _ _ _ _ _ _) hb).
        intros i. apply sym, tenv_args_app. lia.
  Qed.
  Lemma subst_env_0 s E i :
    subst_env g v s 0 E i = if i <? #|s| then interp g v E (nth i s (tRel 0)) else E (i - #|s|).
  Proof.
    unfold subst_env. rw (proj2 (Nat.ltb_ge i 0) (Nat.le_0_l _)) Nat.sub_0_r. reflexivity.
  Qed.

  Lemma interp_lift n k t E :
    interp g v E (lift n k t) ≡ interp g v (fun i => if i <? k then E i else E (n + i)) t.
  Proof.
    rw lift_rename. refine (trans (interp_rename _ _ _ _ _) _). apply interp_ext. intros i.
    unfold lift_renaming. destruct (Nat.leb_spec k i), (Nat.ltb_spec i k); try lia; reflexivity.
  Qed.

  (** The return type [B'] of a definition, read off the predicate context
      of a match on its argument [x], at values of [Δ_idx] and [x] that are
      those of the definition's arguments. *)
  Lemma motive_return_sem nidx nrest B' N vals :
    #|vals| = S nidx -> (forall j, j < S nidx -> nth j vals ∅ ≡ N (nrest + j)) ->
    interp g v (ctx_env (S nidx) vals N) (FixShape.motive_return nidx nrest B') ≡ interp g v N B'.
  Proof.
    intros hl hv. unfold FixShape.motive_return.
    refine (trans (interp_subst _ _ _ _ _ _) _). refine (trans (interp_lift _ _ _ _) _).
    apply interp_ext. intros i. rw subst_env_0 length_app !length_map !length_seq.
    destruct (Nat.ltb_spec i (nrest + S nidx)) as [h|h].
    - destruct (Nat.ltb_spec i nrest) as [h'|h'].
      + rw app_nth1; [now rw length_map length_seq|].
        rw (nth_indep _ _ (tRel (S nidx + 0))); [now rw length_map length_seq|].
        rw (map_nth tRel) seq_nth //. cbn [interp]. unfold ctx_env.
        rw (proj2 (Nat.ltb_ge _ _) (ltac:(lia) : S nidx <= S nidx + i)).
        now replace (S nidx + i - S nidx) with i by lia.
      + rw app_nth2; [now rw length_map length_seq|]. rw length_map length_seq.
        rw (map_nth tRel) seq_nth; [lia|]. cbn [interp]. unfold ctx_env.
        destruct (Nat.ltb_spec (0 + (i - nrest)) (S nidx)); [|lia].
        refine (trans (hv (i - nrest) ltac:(lia)) _). now replace (nrest + (i - nrest)) with i by lia.
    - rw subst_env_0 length_app !length_map !length_seq.
      rw (proj2 (Nat.ltb_ge _ _) (ltac:(lia) : nrest + S nidx <= nrest + S nidx + S nidx + i)).
      unfold ctx_env. rw (proj2 (Nat.ltb_ge _ _) (ltac:(lia) : S nidx <= nrest + S nidx + S nidx + i - (nrest + S nidx))).
      now replace (nrest + S nidx + S nidx + i - (nrest + S nidx) - S nidx) with i by lia.
  Qed.
End ObType.

End ModelFixOk.
