(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICFixShape
  PCUICReflect PCUICGuardSpec.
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

End ModelFixOk.
