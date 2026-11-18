(* Distributed under the terms of the MIT license. *)
(** * Equality after erasure, and the weak-head steps

    [erase_annotations t] is the PCUIC image of what the translation to
    Template keeps of [t]: it removes every lift [tUp] and replaces every
    datum that the translation drops (binder and node sorts, the codomain of
    a lambda, the body type of a let, the whole annotation of an application
    node, the instance, parameters and sort of a projection, the sort of a
    predicate and of a recursive definition) by a closed placeholder.  The
    contexts of a predicate and of a branch keep their names, bodies and
    types (erased), since iota reads them; typing fixes them to the
    declaration's up to names, which the translation keeps.

    Two terms are equal after erasure when their images are equal.  This
    file proves that the weak-head steps of the normalizer respect this
    relation: a lift step does not change the image
    ([whred1_lift_step_or_core]), and two steps from terms with equal images
    reach terms with equal images, unless one of them is a step that does not
    change its own image ([whred1_erase_agree]).  Substitution, lifting and
    universe instantiation commute with the erasure. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICSigmaCalculus PCUICTyping PCUICGlobalEnv PCUICAst PCUICAstUtils PCUICCumulativitySpec PCUICInduction PCUICLiftSubst
  PCUICCases PCUICUnivSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICDeepNormalDeterminism.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.PCUIC Require Export PCUICEraseAnnotations.

Lemma erase_context_with_idem Γ :
  onctx (fun t => ea (ea t) = ea t) Γ ->
  erase_context_with ea (erase_context_with ea Γ) = erase_context_with ea Γ.
Proof.
  induction 1 as [|x Γ hx _ IH]; [reflexivity|].
  unfold erase_context_with, map_context_su in *. cbn. rw IH. destruct x as [na [b|] ty s], hx as [hb ht]; cbn in *; unfold map_decl_su; cbn;
    rw ht; [rw hb|]; reflexivity.
Qed.

Lemma erase_idem t : ea (ea t) = ea t.
Proof.
  induction t using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su in *; cbn in *; autorewrite with map;
    cbn; try easy.
  all: try (f_equal; solve_all; fail).
  destruct X as [hpar [hind [hctx hret]]].
  change (map (map_decl_su (fun _ : sort => er_sort) ea) ?G) with (erase_context_with ea G).
  rw erase_context_with_idem //. rw IHt hret. f_equal; [f_equal; solve_all|].
  unfold tCaseBrsProp in X0. eapply All_map_eq. eapply All_impl; tea.
  intros [bc bb] [hb hbody]; cbn in *. rw hbody.
  pose proof (erase_context_with_idem bc hb) as e.
  unfold erase_context_with, map_context_su in e. now rw e.
Qed.


Lemma erase_context_length Γ : #|erase_context Γ| = #|Γ|.
Proof. unfold erase_context, erase_context_with, map_context_su. now rw length_map. Qed.

Lemma erase_context_subst_instance u Γ :
  erase_context (subst_instance u Γ) = subst_instance u (erase_context Γ).
Proof.
  unfold erase_context in *.
  induction Γ as [|[na b ty s] Γ IH]; [reflexivity|].
  unfold erase_context_with, map_context_su in *; cbn. rw IH.
  destruct b; unfold map_decl_su, map_decl; cbn; rw !erase_subst_instance; reflexivity.
Qed.
Lemma erase_context_cons d Γ :
  erase_context (d :: Γ) = map_decl_su (fun _ => er_sort) ea d :: erase_context Γ.
Proof. reflexivity. Qed.

Lemma erase_context_subst_context σ k Γ :
  erase_context (subst_context σ k Γ) = subst_context (map ea σ) k (erase_context Γ).
Proof.
  induction Γ as [|[na b ty s] Γ IH]; [reflexivity|].
  rw erase_context_cons !subst_context_snoc erase_context_cons IH erase_context_length.
  f_equal. destruct b; unfold map_decl, map_decl_su; cbn; rw !erase_subst; reflexivity.
Qed.

(** ** Erasure commutes with the operations reduction performs *)

Definition erase_predicate (p : predicate term) : predicate term :=
  {| puinst := p.(puinst); psort := er_sort;
     pparams := map ea p.(pparams); pindices := map ea p.(pindices);
     pcontext := erase_context p.(pcontext); preturn := ea p.(preturn) |}.

Definition erase_branch (b : branch term) : branch term :=
  {| bcontext := erase_context b.(bcontext); bbody := ea b.(bbody) |}.

Lemma erase_case ci p c brs :
  ea (tCase ci p c brs) = tCase ci (erase_predicate p) (ea c) (map erase_branch brs).
Proof. reflexivity. Qed.

Lemma erase_context_assumptions Γ : context_assumptions (erase_context Γ) = context_assumptions Γ.
Proof.
  unfold erase_context, erase_context_with, map_context_su.
  induction Γ as [|[na [b|] ty s] Γ IH]; cbn; congruence.
Qed.

Lemma erase_extended_subst Γ k :
  map ea (extended_subst Γ k) = extended_subst (erase_context Γ) k.
Proof.
  induction Γ as [|[na [b|] ty s] Γ IH] in k |- *; [reflexivity| |].
  - rw erase_context_cons. cbn. rw IH erase_subst erase_lift.
    rw erase_context_assumptions !extended_subst_length erase_context_length IH.
    reflexivity.
  - rw erase_context_cons. cbn. rw IH. reflexivity.
Qed.

Lemma erase_expand_lets Γ t :
  ea (expand_lets Γ t) = expand_lets (erase_context Γ) (ea t).
Proof.
  unfold expand_lets, expand_lets_k.
  rw erase_subst erase_lift erase_extended_subst.
  now rw erase_context_assumptions erase_context_length.
Qed.

Lemma erase_inst_case_context pars u Γ :
  erase_context (inst_case_context pars u Γ) =
  inst_case_context (map ea pars) u (erase_context Γ).
Proof.
  unfold inst_case_context. rw erase_context_subst_context erase_context_subst_instance.
  now rw map_rev.
Qed.

Lemma erase_set_binder_names (names : list aname) Γ :
  erase_context (map2 set_binder_name names Γ) = map2 set_binder_name names (erase_context Γ).
Proof.
  unfold erase_context, erase_context_with, map_context_su in *.
  induction names in Γ |- *; destruct Γ as [|[na b ty s] Γ]; cbn; auto.
  rw IHnames. reflexivity.
Qed.

Lemma erase_iota_red npar p args br :
  ea (iota_red npar p args br) =
  iota_red npar (erase_predicate p) (map ea args) (erase_branch br).
Proof.
  unfold iota_red, inst_case_branch_context.
  rw erase_subst erase_expand_lets erase_inst_case_context.
  now rw map_rev map_skipn.
Qed.

Lemma erase_make_projections ci c pars inds u pctx bctx ctx args :
  map ea (make_projections ci c pars inds u pctx bctx ctx args) =
  make_projections ci (ea c) (map ea pars) (map ea inds) u (erase_context pctx)
    (erase_context bctx) (erase_context ctx) (erase_context args).
Proof.
  induction args as [|[na [b|] ty s] args IH]; [reflexivity| |].
  - rw erase_context_cons. cbn. exact IH.
  - rw erase_context_cons. cbn. rw IH. f_equal. cbn.
    rw erase_lift erase_subst erase_expand_lets IH.
    rw !erase_context_length. unfold expand_lets, expand_lets_k.
    rw erase_context_assumptions erase_context_length. reflexivity.
Qed.

Definition erase_annot (a : app_annot) : app_annot :=
  mk_app_annot er_name er_sort er_sort er_ph er_ph (ea a.(aa_arg)).

(** Erasure drops a lift of either kind. *)
Lemma erase_up_at T s' g : ea (up_at T s' g) = ea g.
Proof. destruct T; reflexivity. Qed.

Lemma erase_mkApps f args : ea (mkApps f args) = mkApps (ea f) (map erase_annot args).
Proof. induction args in f |- *; cbn; [reflexivity|]. now rw IHargs. Qed.

Lemma erase_isConstruct_app t : isConstruct_app t -> isConstruct_app (ea t).
Proof. destruct t; cbn; congruence. Qed.

Lemma erase_is_constructor n args :
  is_constructor n (map aa_arg args) ->
  is_constructor n (map aa_arg (map erase_annot args)).
Proof.
  unfold is_constructor. rw !nth_error_map.
  destruct (nth_error args n); cbn; [apply erase_isConstruct_app|easy].
Qed.

Definition erase_defs (mfix : mfixpoint) : mfixpoint :=
  map (map_def_su (fun _ => er_sort) ea ea) mfix.

Lemma erase_fix_subst mfix : map ea (fix_subst mfix) = fix_subst (erase_defs mfix).
Proof.
  unfold fix_subst, erase_defs. rw length_map.
  induction #|mfix|; cbn; [reflexivity|]. now rw IHn.
Qed.

Lemma erase_cofix_subst mfix : map ea (cofix_subst mfix) = cofix_subst (erase_defs mfix).
Proof.
  unfold cofix_subst, erase_defs. rw length_map.
  induction #|mfix|; cbn; [reflexivity|]. now rw IHn.
Qed.

Lemma erase_unfold_fix mfix idx narg fn :
  unfold_fix mfix idx = Some (narg, fn) ->
  unfold_fix (erase_defs mfix) idx = Some (narg, ea fn).
Proof.
  unfold unfold_fix, erase_defs. rw nth_error_map.
  destruct nth_error as [d|]; cbn; [|congruence]. intros [= <- <-].
  now rw erase_subst -erase_fix_subst.
Qed.

Lemma erase_unfold_cofix mfix idx narg fn :
  unfold_cofix mfix idx = Some (narg, fn) ->
  unfold_cofix (erase_defs mfix) idx = Some (narg, ea fn).
Proof.
  unfold unfold_cofix, erase_defs. rw nth_error_map.
  destruct nth_error as [d|]; cbn; [|congruence]. intros [= <- <-].
  now rw erase_subst -erase_cofix_subst.
Qed.

(** The reduct of an irrelevant match, as a function of the declarations and
    the node's own data. *)
Definition ic_reduct_of ci mdecl idecl cdecl (p : predicate term) c br :=
  let cbty := case_branch_result ci mdecl idecl p br cdecl in
  let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
  iota_red 0 p (List.rev (make_projections ci_br c p.(pparams) p.(pindices)
    p.(puinst) p.(pcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl)
    cbty.1 cbty.1)) br.

Lemma ic_reduct_eq {cf : checker_flags} {Σ Γ ci p c brs} (d : irrelevant_case_data Σ Γ ci p c brs) :
  ic_reduct d = ic_reduct_of ci (ic_mdecl d) (ic_idecl d) (ic_cdecl d) p c (ic_branch d).
Proof. reflexivity. Qed.

Lemma erase_forget_types Γ : forget_types (erase_context Γ) = forget_types Γ.
Proof.
  unfold erase_context, erase_context_with, map_context_su, forget_types.
  now rw map_map.
Qed.

Lemma erase_case_branch_context ci mdecl idecl p br cdecl :
  erase_context (case_branch_result ci mdecl idecl p br cdecl).1 =
  map2 set_binder_name (forget_types br.(bcontext))
    (inst_case_context (map ea p.(pparams)) p.(puinst)
      (erase_context (cstr_branch_context ci.(ci_ind) mdecl cdecl))).
Proof.
  unfold case_branch_result. rw case_branch_type_fst.
  unfold case_branch_context, case_branch_context_gen, pre_case_branch_context_gen.
  now rw erase_set_binder_names erase_inst_case_context.
Qed.

Lemma erase_map_idem l : map ea (map ea l) = map ea l.
Proof. rw map_map. apply map_ext, erase_idem. Qed.

Lemma erase_context_idem Γ : erase_context (erase_context Γ) = erase_context Γ.
Proof.
  unfold erase_context. apply erase_context_with_idem.
  induction Γ as [|[na b ty s] Γ IH]; constructor; auto.
  split; cbn; [destruct b; cbn; [apply erase_idem|exact tt]|apply erase_idem].
Qed.

Lemma erase_predicate_idem p : erase_predicate (erase_predicate p) = erase_predicate p.
Proof.
  unfold erase_predicate; cbn [pparams pindices pcontext preturn puinst psort].
  now rw erase_map_idem erase_map_idem erase_context_idem erase_idem.
Qed.

Lemma erase_branch_idem b : erase_branch (erase_branch b) = erase_branch b.
Proof.
  unfold erase_branch; cbn [bcontext bbody]. now rw erase_context_idem erase_idem.
Qed.

(** The erasure of the reduct only reads the erasure of the node. *)
Lemma erase_ic_reduct_of ci mdecl idecl cdecl p c br :
  ea (ic_reduct_of ci mdecl idecl cdecl p c br) =
  ea (ic_reduct_of ci mdecl idecl cdecl (erase_predicate p) (ea c) (erase_branch br)).
Proof.
  unfold ic_reduct_of. rw !erase_iota_red !map_rev !erase_make_projections.
  rw !erase_case_branch_context. cbn [erase_branch erase_predicate pparams puinst
    pindices pcontext bcontext].
  rw ?erase_forget_types ?erase_idem !erase_map_idem ?erase_context_idem.
  now rw ?erase_predicate_idem ?erase_branch_idem.
Qed.

(** * The covariant mask (TO_REVIEW note 182, option (a'))

    [cov_mask] is a post-pass on erased terms.  At a constructor of a block
    with a covariant variance it drops the universe instance, and at a match
    on a relevant such block whose branch contexts have no let-ins it drops the
    instance, the parameters and the indices of the predicate.  A coercion
    pushed through a constructor or a match ([dn_upI_construct],
    [dn_upI_case]) changes exactly these data, so the two sides of the push
    have equal masked images.  Without let-ins the reduct of a match does not
    read the dropped data. *)

Section CovMask.
Context (Σ : global_env).

Definition cov_lookup (i : inductive) := lookup_inductive_gen (lookup_env Σ) i.

Definition cov_block (i : inductive) : bool :=
  match cov_lookup i with
  | Some (mdecl, idecl) => isSome (ind_cov i mdecl idecl)
  | None => false
  end.

(** The number of parameters of the block, and the arguments of a
    constructor node of a covariant block under the mask: the parameters
    are replaced by the closed placeholder, the fields are kept (TO_REVIEW
    note 201.20). *)
Definition cov_npars (i : inductive) : nat :=
  match cov_lookup i with
  | Some (mdecl, idecl) => mdecl.(ind_npars)
  | None => 0
  end.

Definition cov_ctor_args (n : nat) (l : list term) : list term :=
  map (fun _ => er_ph) (firstn n l) ++ skipn n l.

Definition relevant_b (r : relevance) : bool :=
  match r with Relevant => true | Irrelevant => false end.

Definition cov_rel_block (i : inductive) : bool :=
  match cov_lookup i with
  | Some (mdecl, idecl) => isSome (ind_cov i mdecl idecl) && relevant_b idecl.(ind_relevance)
  | None => false
  end.

Definition assum_ctx_b (Γ : context) : bool := is_assumption_context Γ.

Definition cov_case_masked (i : inductive) (brs : list (branch term)) : bool :=
  cov_rel_block i && forallb (fun b => assum_ctx_b b.(bcontext)) brs.

Fixpoint cov_mask (t : term) : term :=
  match t with
  | tRel n => tRel n
  | tVar n => tVar n
  | tEvar n args => tEvar n (map cov_mask args)
  | tSort s => tSort s
  | tUp s s' A => tUp s s' (cov_mask A)
  | tUpA T s' f => tUpA (cov_mask T) s' (cov_mask f)
  | tUpI i u u' args t => tUpI i u u' (map cov_mask args) (cov_mask t)
  | tProd na sA sB A B => tProd na sA sB (cov_mask A) (cov_mask B)
  | tLambda na sA sB A T b => tLambda na sA sB (cov_mask A) (cov_mask T) (cov_mask b)
  | tLetIn na sB b A t T =>
      tLetIn na sB (cov_mask b) (cov_mask A) (cov_mask t) (cov_mask T)
  | tApp na sA sB A B f a =>
      tApp na sA sB (cov_mask A) (cov_mask B) (cov_mask f) (cov_mask a)
  | tConst c u => tConst c u
  | tInd ind u args => tInd ind u (map cov_mask args)
  | tConstruct ind k u args =>
      tConstruct ind k (if cov_block ind then Instance.empty else u)
        (if cov_block ind then cov_ctor_args (cov_npars ind) (map cov_mask args)
         else map cov_mask args)
  | tCase ci p c brs =>
      let m := cov_case_masked ci.(ci_ind) brs in
      tCase ci
        {| puinst := if m then Instance.empty else p.(puinst); psort := p.(psort);
           pparams := if m then [] else map cov_mask p.(pparams);
           pindices := if m then [] else map cov_mask p.(pindices);
           pcontext := map_context_su (fun s => s) cov_mask p.(pcontext);
           preturn := cov_mask p.(preturn) |}
        (cov_mask c)
        (map (fun b => {| bcontext := map_context_su (fun s => s) cov_mask b.(bcontext);
                          bbody := cov_mask b.(bbody) |}) brs)
  | tProj p u pars s c => tProj p u (map cov_mask pars) s (cov_mask c)
  | tFix ds i => tFix (map (map_def_su (fun s => s) cov_mask cov_mask) ds) i
  | tCoFix ds i => tCoFix (map (map_def_su (fun s => s) cov_mask cov_mask) ds) i
  | tPrim p => tPrim (map_prim cov_mask p)
  end.

Definition cov_mask_context (Γ : context) : context := map_context_su (fun s => s) cov_mask Γ.

Lemma assum_ctx_b_map fs f (Γ : context) :
  assum_ctx_b (map_context_su fs f Γ) = assum_ctx_b Γ.
Proof.
  unfold assum_ctx_b. induction Γ as [|[na [b|] ty s] Γ IH]; cbn; auto.
Qed.

Lemma cov_case_masked_map i (g : branch term -> branch term) brs :
  (forall b, assum_ctx_b (g b).(bcontext) = assum_ctx_b b.(bcontext)) ->
  cov_case_masked i (map g brs) = cov_case_masked i brs.
Proof.
  intro hg. unfold cov_case_masked. f_equal. rw forallb_map.
  apply forallb_ext. intro b. apply hg.
Qed.

Lemma cov_ctor_args_map (f : term -> term) n l :
  f er_ph = er_ph -> cov_ctor_args n (map f l) = map f (cov_ctor_args n l).
Proof.
  intro e. unfold cov_ctor_args. rewrite map_app firstn_map skipn_map !map_map.
  f_equal. apply map_ext. intros _. now rewrite e.
Qed.

Lemma cov_ctor_args_eq n l l' :
  n <= #|l| -> n <= #|l'| -> skipn n l = skipn n l' ->
  cov_ctor_args n l = cov_ctor_args n l'.
Proof.
  intros hl hl' e. unfold cov_ctor_args. rewrite e. f_equal.
  assert (hr : forall m : list term, n <= #|m| ->
    map (fun _ => er_ph) (firstn n m) = repeat er_ph n).
  { clear. intros m. revert n. induction m; intros [|n] h; cbn in *; try lia; auto.
    f_equal. apply IHm. lia. }
  now rewrite !hr.
Qed.

Lemma cov_ctor_args_length n l : #|cov_ctor_args n l| = #|l|.
Proof.
  unfold cov_ctor_args. rewrite length_app length_map -length_app firstn_skipn.
  reflexivity.
Qed.

Lemma cov_ctor_args_idem n l : cov_ctor_args n (cov_ctor_args n l) = cov_ctor_args n l.
Proof.
  unfold cov_ctor_args.
  assert (hc : forall m : list term,
    map (fun _ : term => er_ph) (map (fun _ : term => er_ph) m) = map (fun _ => er_ph) m)
    by (intro m; now rewrite map_map).
  destruct (Nat.le_ge_cases n #|l|) as [h|h].
  - assert (e1 : firstn n (map (fun _ : term => er_ph) (firstn n l)) =
      map (fun _ : term => er_ph) (firstn n l))
      by (apply firstn_all2; rewrite length_map firstn_length; lia).
    assert (e2 : skipn n (map (fun _ : term => er_ph) (firstn n l)) = [])
      by (apply skipn_all2; rewrite length_map firstn_length; lia).
    rewrite firstn_app skipn_app e1 e2 length_map firstn_length.
    replace (n - Nat.min n #|l|) with 0 by lia.
    cbn. now rewrite app_nil_r hc.
  - assert (e : skipn n l = []) by (apply skipn_all2; lia).
    assert (f : firstn n l = l) by (apply firstn_all2; lia).
    rewrite e f !app_nil_r.
    assert (e1 : firstn n (map (fun _ : term => er_ph) l) = map (fun _ : term => er_ph) l)
      by (apply firstn_all2; rewrite length_map; lia).
    assert (e2 : skipn n (map (fun _ : term => er_ph) l) = [])
      by (apply skipn_all2; rewrite length_map; lia).
    rewrite e1 e2 app_nil_r. apply hc.
Qed.

Lemma cov_args_length (b : bool) n l : #|if b then cov_ctor_args n l else l| = #|l|.
Proof. destruct b; [apply cov_ctor_args_length|reflexivity]. Qed.

Lemma cov_args_skipn (b : bool) n m l :
  (b = true -> n <= m) -> skipn m (if b then cov_ctor_args n l else l) = skipn m l.
Proof.
  destruct b; [|reflexivity]. intro h. specialize (h eq_refl).
  unfold cov_ctor_args. rewrite skipn_app length_map firstn_length.
  destruct (Nat.le_ge_cases n #|l|) as [hl|hl].
  - assert (e : skipn m (map (fun _ : term => er_ph) (firstn n l)) = [])
      by (apply skipn_all2; rewrite length_map firstn_length; lia).
    rewrite e skipn_skipn. cbn. f_equal. lia.
  - assert (e : skipn m (map (fun _ : term => er_ph) (firstn n l)) = [])
      by (apply skipn_all2; rewrite length_map firstn_length; lia).
    assert (e' : skipn n l = []) by (apply skipn_all2; lia).
    assert (e'' : skipn m l = []) by (apply skipn_all2; lia).
    now rewrite e e' e'' skipn_nil.
Qed.

Lemma cov_args_nth_error (b : bool) n m l :
  (b = true -> n <= m) -> nth_error (if b then cov_ctor_args n l else l) m = nth_error l m.
Proof.
  intro h. pose proof (e := cov_args_skipn b n m l h).
  rewrite -(Nat.add_0_r m) -!MRList.nth_error_skipn. now rewrite (f_equal (fun L => nth_error L 0) e).
Qed.

(** A side condition on the case and projection nodes along the head
    positions [erased_step] reduces in: at a covariant block, the node's
    parameter count is at least the declared one, so dropping the declared
    parameters of a constructor (TO_REVIEW note 201.20) is invisible to iota
    and to projection.  Typed terms satisfy it (note 201.22). *)
Definition npar_ok (i : inductive) (n : nat) : bool :=
  if cov_block i then Nat.leb (cov_npars i) n else true.

Fixpoint head_npars_ok (t : term) : bool :=
  match t with
  | tCase ci _ c _ => npar_ok ci.(ci_ind) ci.(ci_npar) && head_npars_ok c
  | tProj p _ _ _ c => npar_ok p.(proj_ind) p.(proj_npars) && head_npars_ok c
  | tApp _ _ _ _ _ f a => head_npars_ok f && head_npars_ok a
  | _ => true
  end.

Lemma head_npars_ok_mkApps f l :
  head_npars_ok (mkApps f l) = head_npars_ok f && forallb (fun a => head_npars_ok a.(aa_arg)) l.
Proof.
  induction l in f |- *; cbn; [now rewrite andb_true_r|].
  rewrite IHl. cbn. now rewrite andb_assoc.
Qed.

Lemma npar_ok_le i n : npar_ok i n = true -> cov_block i = true -> cov_npars i <= n.
Proof. unfold npar_ok. intros h hb. rewrite hb in h. now apply Nat.leb_le. Qed.

End CovMask.


Section CovMaskLemmas.
Context (Σ : global_env).

Ltac cm_case :=
  try (erewrite cov_case_masked_map; [|intros; reflexivity]);
  try (destruct cov_case_masked; cbn; solve_all; fail).

Ltac cm_ctor :=
  try (destruct cov_block;
       [etransitivity; [|apply cov_ctor_args_map; reflexivity]; f_equal|];
       rewrite ?map_map; solve_all; fail).

Lemma cov_mask_lift t n k : cov_mask Σ (lift n k t) = lift n k (cov_mask Σ t).
Proof.
  induction t in n, k |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_k, map_branch_k,
    map_context_su, map_decl_su in *;
    cbn in *; autorewrite with map; cbn; solve_all; try easy;
    repeat progress (f_equal; solve_all).
  all: cm_case.
  all: cm_ctor.
Qed.

Lemma cov_mask_subst t σ k : cov_mask Σ (subst σ k t) = subst (map (cov_mask Σ) σ) k (cov_mask Σ t).
Proof.
  induction t in k |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_k, map_branch_k,
    map_context_su, map_decl_su in *;
    cbn in *; autorewrite with map; cbn; solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
  all: cm_case.
  all: cm_ctor.
  all: try (destruct (Nat.leb k n); cbn; [|reflexivity];
    rw nth_error_map; destruct (nth_error σ (n - k)); cbn; [now rw cov_mask_lift|reflexivity]).
Qed.

Lemma cov_mask_subst_instance u t : cov_mask Σ (subst_instance u t) = subst_instance u (cov_mask Σ t).
Proof.
  induction t using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate, map_branch,
    map_context_su, map_decl_su in *;
    cbn in *; autorewrite with map; cbn; solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
  all: cm_case.
  all: cm_ctor.
  all: destruct cov_block; cbn; reflexivity.
Qed.

Lemma nth_error_seq_ltb s q i : nth_error (seq s q) i = if i <? q then Some (s + i)%nat else None.
Proof.
  induction q in s, i |- *; destruct i; [reflexivity|reflexivity| |].
  - cbn [seq nth_error]. rw Nat.add_0_r. reflexivity.
  - cbn [seq nth_error]. rw IHq. change (S i <? S q) with (i <? q).
    destruct (i <? q); [f_equal; lia|reflexivity].
Qed.

Ltac rels_ih := match goal with
  | |- subst ?s ?k1 (lift ?q ?k2 ?t) = ?t =>
    replace k2 with (q + k1)%nat by (cbn; lia)
  end.

Lemma subst_rels_lift_id t q k :
  subst (List.map tRel (seq 0 q)) k (lift q (q + k) t) = t.
Proof.
  induction t in k |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_k, map_branch_k, id in *;
    cbn in *; solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
  all: try (rels_ih; eauto).
  all: try (destruct p; cbn in *; f_equal; solve_all; rels_ih; eauto).
  all: try (destruct x; cbn in *; f_equal; solve_all; rels_ih; eauto).
  rw nth_error_map nth_error_seq_ltb length_seq.
  repeat match goal with |- context [?a <=? ?b] => destruct (Nat.leb_spec a b) end;
  repeat match goal with |- context [?a <? ?b] => destruct (Nat.ltb_spec a b) end;
  cbn; f_equal; lia.
Qed.

Lemma erase_up_entry a b c t : ea (up_entry a b c t) = ea t.
Proof.
  unfold up_entry.
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; reflexivity.
Qed.

Lemma erase_up_tel tel tel' pre args : List.map ea (up_tel tel tel' pre args) = List.map ea args.
Proof.
  induction tel in tel', pre, args |- *; destruct tel', args; cbn; auto.
  f_equal; [apply erase_up_entry|apply IHtel].
Qed.

Lemma erase_ctor_up_fields i mdecl cdecl u u' pars fields :
  List.map ea (ctor_up_fields i mdecl cdecl u u' pars fields) = List.map ea fields.
Proof.
  unfold ctor_up_fields, mapi. generalize 0.
  induction fields; cbn; auto. intro n. f_equal; [|apply IHfields].
  unfold cov_coerce.
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; reflexivity.
Qed.
Definition cov_mask_annot (a : app_annot) : app_annot :=
  mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
    (cov_mask Σ a.(aa_dom)) (cov_mask Σ a.(aa_cod)) (cov_mask Σ a.(aa_arg)).

Lemma cov_mask_mkApps f l :
  cov_mask Σ (mkApps f l) = mkApps (cov_mask Σ f) (List.map cov_mask_annot l).
Proof. induction l in f |- *; cbn; auto. Qed.

Lemma erase_case_down_branches ci mdecl idecl u u' args brs :
  #|brs| = #|idecl.(ind_ctors)| ->
  List.map erase_branch (case_down_branches ci mdecl idecl u u' args brs) =
  List.map erase_branch brs.
Proof.
  unfold case_down_branches. generalize (ind_ctors idecl).
  induction brs as [|br brs IH]; intros [|cdecl ctors] hl; cbn in hl; try lia; cbn; auto.
  f_equal; [|apply IH; lia].
  unfold erase_branch, case_down_branch; cbn. f_equal.
  rw erase_subst erase_lift map_rev erase_ctor_up_fields map_rev rev_involutive.
  rw map_map. cbn.
  pose proof (subst_rels_lift_id (ea (bbody br)) #|bcontext br| 0) as e.
  rw Nat.add_0_r in e. exact e.
Qed.
End CovMaskLemmas.

Abbreviation cm Σ t := (cov_mask Σ (ea t)).

(** The mask commutes with the context operations a match reduct uses. *)
Section CovMaskCommute.
Context (Σ : global_env).
Local Notation cmk := (cov_mask Σ).
Local Notation cmc := (cov_mask_context Σ).

Lemma cov_mask_context_cons d Γ : cmc (d :: Γ) = map_decl_su (fun s => s) cmk d :: cmc Γ.
Proof. reflexivity. Qed.

Lemma cov_mask_context_length Γ : #|cmc Γ| = #|Γ|.
Proof. unfold cov_mask_context, map_context_su. now rw length_map. Qed.

Lemma cov_mask_context_assumptions Γ : context_assumptions (cmc Γ) = context_assumptions Γ.
Proof.
  unfold cov_mask_context, map_context_su.
  induction Γ as [|[na [b|] ty s] Γ IH]; cbn; congruence.
Qed.

Lemma cov_mask_extended_subst Γ k :
  map cmk (extended_subst Γ k) = extended_subst (cmc Γ) k.
Proof.
  induction Γ as [|[na [b|] ty s] Γ IH] in k |- *; [reflexivity| |].
  - rw cov_mask_context_cons. cbn. rw IH cov_mask_subst cov_mask_lift.
    rw cov_mask_context_assumptions !extended_subst_length cov_mask_context_length IH.
    reflexivity.
  - rw cov_mask_context_cons. cbn. rw IH. reflexivity.
Qed.

Lemma cov_mask_expand_lets Γ t :
  cmk (expand_lets Γ t) = expand_lets (cmc Γ) (cmk t).
Proof.
  unfold expand_lets, expand_lets_k.
  rw cov_mask_subst cov_mask_lift cov_mask_extended_subst.
  now rw cov_mask_context_assumptions cov_mask_context_length.
Qed.

Lemma cov_mask_context_subst_context σ k Γ :
  cmc (subst_context σ k Γ) = subst_context (map cmk σ) k (cmc Γ).
Proof.
  unfold cov_mask_context, map_context_su.
  induction Γ as [|[na [b|] ty s] Γ IH]; [reflexivity| |];
    rw !subst_context_snoc; cbn; rw IH; unfold map_decl_su, subst_decl, map_decl; cbn;
    rw ?cov_mask_subst length_map; reflexivity.
Qed.

Lemma cov_mask_context_subst_instance u Γ :
  cmc (subst_instance u Γ) = subst_instance u (cmc Γ).
Proof.
  unfold cov_mask_context, map_context_su.
  induction Γ as [|[na [b|] ty s] Γ IH]; [reflexivity| |]; cbn; rw IH;
    unfold map_decl_su; cbn; rw ?cov_mask_subst_instance; reflexivity.
Qed.

Lemma cov_mask_inst_case_context pars u Γ :
  cmc (inst_case_context pars u Γ) = inst_case_context (map cmk pars) u (cmc Γ).
Proof.
  unfold inst_case_context. rw cov_mask_context_subst_context cov_mask_context_subst_instance.
  now rw map_rev.
Qed.
End CovMaskCommute.


(** * The erased weak head step

    The weak head step of [normal_derivation], read on erased terms: no lift
    rules, and none of the side conditions that read erased data (relevance
    of an application node, instance comparisons, the principal annotations
    of a [Quot.mk] spine).  Relevance of the inductive at a match is kept: it
    is read off the declaration, not the node. *)
Section ErasedStep.
Context {cf : checker_flags} (Σ : global_env_ext).

Inductive erased_step (Γ : context) : term -> term -> Type :=
| es_beta na sA sB A B na' sA' sB' A' B' b a :
    erased_step Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a) (b{0 := a})
| es_zeta na sB b B t T :
    erased_step Γ (tLetIn na sB b B t T) (t{0 := b})
| es_rel i body :
    option_map decl_body (nth_error Γ i) = Some (Some body) ->
    erased_step Γ (tRel i) (lift0 (S i) body)
| es_delta c decl body u :
    declared_constant Σ c decl -> decl.(cst_body) = Some body ->
    erased_step Γ (tConst c u) (ea body)@[u]
| es_iota ci k u args p brs br mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Relevant ->
    nth_error brs k = Some br ->
    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
    erased_step Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
      (iota_red ci.(ci_npar) p args br)
| es_iota_irrel ci p c br mdecl idecl cdecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Irrelevant ->
    idecl.(ind_ctors) = [cdecl] ->
    erased_step Γ (tCase ci p c [br]) (ea (ic_reduct_of ci mdecl idecl cdecl p c br))
| es_cofix_proj p u pars s mfix idx args narg fn :
    unfold_cofix mfix idx = Some (narg, fn) ->
    erased_step Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args))
      (tProj p u pars s (mkApps fn args))
| es_proj p u pars s args u' arg :
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    erased_step Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg
| es_fix mfix idx args narg fn :
    unfold_fix mfix idx = Some (narg, fn) ->
    is_constructor narg (map aa_arg args) = true ->
    erased_step Γ (mkApps (tFix mfix idx) args) (mkApps fn args)
| es_fix_arg mfix idx pre a suffix a' narg fn :
    unfold_fix mfix idx = Some (narg, fn) ->
    #|pre| = narg ->
    erased_step Γ a.(aa_arg) a' ->
    erased_step Γ (mkApps (tFix mfix idx) (pre ++ a :: suffix))
      (mkApps (tFix mfix idx)
        (pre ++ mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
          a.(aa_dom) a.(aa_cod) a' :: suffix))
| es_quot_lift lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 mk1 mk2 mk3 :
    declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
    declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
    n6.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
    erased_step Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6])
      (tApp er_name er_sort er_sort er_ph er_ph n4.(aa_arg) mk3.(aa_arg))
| es_quot_lift_arg lift u decl n1 n2 n3 n4 n5 n6 q' :
    declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
    erased_step Γ n6.(aa_arg) q' ->
    erased_step Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6])
      (mkApps (tConst lift u)
        [n1; n2; n3; n4; n5; mk_app_annot n6.(aa_name) n6.(aa_sdom) n6.(aa_scod)
          n6.(aa_dom) n6.(aa_cod) q'])
| es_quot_ind ind u decl mk u' decl' n1 n2 n3 n4 n5 mk1 mk2 mk3 :
    declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
    declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
    n5.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
    erased_step Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5])
      (tApp er_name er_sort er_sort er_ph er_ph n4.(aa_arg) mk3.(aa_arg))
| es_quot_ind_arg ind u decl n1 n2 n3 n4 n5 q' :
    declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
    erased_step Γ n5.(aa_arg) q' ->
    erased_step Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5])
      (mkApps (tConst ind u)
        [n1; n2; n3; n4; mk_app_annot n5.(aa_name) n5.(aa_sdom) n5.(aa_scod)
          n5.(aa_dom) n5.(aa_cod) q'])
| es_app na sA sB A B f f' a :
    erased_step Γ f f' ->
    erased_step Γ (tApp na sA sB A B f a) (tApp na sA sB A B f' a)
| es_case ci p c c' brs mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Relevant ->
    erased_step Γ c c' ->
    erased_step Γ (tCase ci p c brs) (tCase ci p c' brs)
| es_proj_cong p u pars s c c' :
    erased_step Γ c c' ->
    erased_step Γ (tProj p u pars s c) (tProj p u pars s c').

End ErasedStep.
Derive Signature for erased_step.

(** * Erasure maps a step to an erased step or to nothing *)

Section Simulation.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).

Definition erase_step_property (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t u => (cm Σ t = cm Σ u) + erased_step Σ (erase_context Γ) (ea t) (ea u)
  | _ => unit
  end.

(** The two sides of [dn_upI_case] have one masked image. *)
Lemma cm_upI_case (wfΣ : wf Σ) {ci p c brs u u' args mdecl idecl cov} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  idecl.(ind_relevance) = Relevant ->
  ind_cov ci.(ci_ind) mdecl idecl = Some cov ->
  #|brs| = #|idecl.(ind_ctors)| ->
  forallb (fun b => is_assumption_context b.(bcontext)) brs = true ->
  cm Σ (tCase ci p (tUpI ci.(ci_ind) u u' args c) brs) =
  cm Σ (tCase ci (case_down_predicate ci mdecl u u' args p) c
    (case_down_branches ci mdecl idecl u u' args brs)).
Proof.
  intros d e e0 hl e2.
  rw !erase_case. cbn [ea].
  match goal with hl : #|brs| = _ |- _ => rw (erase_case_down_branches _ _ _ _ _ _ _ hl) end.
  unshelve eapply declared_inductive_to_gen in d; tea.
  assert (hm : cov_case_masked Σ ci.(ci_ind) (List.map erase_branch brs) = true).
  { unfold cov_case_masked, cov_rel_block, cov_lookup.
    rw (declared_inductive_lookup_gen d) e0 e. cbn.
    rw forallb_map. rw -e2. apply forallb_ext.
    intro b. exact (assum_ctx_b_map _ _ (bcontext b)). }
  cbn [cov_mask]. rw hm. f_equal. unfold erase_predicate, case_down_predicate; cbn.
  f_equal. destruct #|pcontext p|; [reflexivity|].
  rw erase_subst erase_lift. cbn. f_equal. symmetry. exact (subst_rels_lift_id _ 1 0).
Qed.

Lemma erase_step (wfΣ : wf Σ) j (h : normal_derivation Σ j) : erase_step_property j.
Proof.
  induction h; cbn [erase_step_property] in *; try exact tt.
  all: try (left; reflexivity).
  - (* beta *) right. cbn. rw erase_subst. apply es_beta.
  - (* zeta *) right. cbn. rw erase_subst. apply es_zeta.
  - (* rel *) right. rw erase_lift. cbn. apply es_rel.
    unfold erase_context, erase_context_with, map_context_su. rw nth_error_map.
    destruct (nth_error Γ i) as [[na [bd|] ty s]|]; cbn in *; congruence.
  - (* delta *) right. cbn. rw erase_subst_instance. eapply es_delta; tea.
  - (* iota *) right. rw erase_iota_red erase_case. cbn [ea]. eapply es_iota; tea.
    + rw nth_error_map. match goal with h : nth_error brs _ = Some _ |- _ => rw h end.
      reflexivity.
    + cbn. now rw length_map erase_context_assumptions.
  - (* irrelevant iota *) right. rw ic_reduct_eq erase_ic_reduct_of erase_case.
    pose proof (ic_one_branch d) as hb. pose proof (ic_declared d) as hd.
    pose proof (ic_relevance d) as hr. pose proof (ic_one_constructor d) as hc.
    generalize (ic_mdecl d) (ic_idecl d) (ic_cdecl d) (ic_branch d) hb hd hr hc.
    clear. intros mdecl idecl cdecl br -> hd hr hc. cbn [map].
    eapply es_iota_irrel; tea.
  - (* cofix projection *) right. cbn [ea]. rw !erase_mkApps.
    eapply es_cofix_proj. eapply erase_unfold_cofix; tea.
  - (* projection *) right. cbn [ea]. eapply es_proj. rw nth_error_map.
    match goal with h : nth_error args _ = Some _ |- _ => rw h end. reflexivity.
  - (* fix *) right. rw !erase_mkApps. eapply es_fix; [eapply erase_unfold_fix; tea|].
    now apply erase_is_constructor.
  - (* fix argument *) rw !erase_mkApps !map_app. cbn [map].
    destruct IHh as [eq|st];
      [left; rw !cov_mask_mkApps !map_app; cbn [List.map]; unfold cov_mask_annot, erase_annot; cbn; now rw eq|right].
    eapply es_fix_arg; [eapply erase_unfold_fix; tea|now rw length_map|exact st].
  - (* Quot.lift *) right. rw erase_mkApps. cbn [map ea].
    eapply (es_quot_lift Σ _ lift u decl mk u' decl' (erase_annot n1) (erase_annot n2)
      (erase_annot n3) (erase_annot n4) (erase_annot n5) (erase_annot n6)
      (erase_annot mk1) (erase_annot mk2) (erase_annot mk3)); tea.
    cbn. match goal with h : aa_arg _ = mkApps _ _ |- _ => rw h end.
    rw erase_mkApps. reflexivity.
  - (* Quot.lift argument *) rw !erase_mkApps. cbn [map].
    destruct IHh as [eq|st];
      [left; rw !cov_mask_mkApps; cbn [List.map]; unfold cov_mask_annot, erase_annot; cbn; now rw eq|right].
    eapply es_quot_lift_arg; tea.
  - (* Quot.ind *) right. rw erase_mkApps. cbn [map ea].
    eapply (es_quot_ind Σ _ ind u decl mk u' decl' (erase_annot n1) (erase_annot n2)
      (erase_annot n3) (erase_annot n4) (erase_annot n5)
      (erase_annot mk1) (erase_annot mk2) (erase_annot mk3)); tea.
    cbn. match goal with h : aa_arg _ = mkApps _ _ |- _ => rw h end.
    rw erase_mkApps. reflexivity.
  - (* Quot.ind argument *) rw !erase_mkApps. cbn [map].
    destruct IHh as [eq|st];
      [left; rw !cov_mask_mkApps; cbn [List.map]; unfold cov_mask_annot, erase_annot; cbn; now rw eq|right].
    eapply es_quot_ind_arg; tea.
  - (* application *) cbn [ea]. destruct IHh as [eq|st]; [left; cbn [cov_mask]; now rw eq|right].
    now apply es_app.
  - (* match *) rw !erase_case. destruct IHh as [eq|st]; [left; cbn [cov_mask]; now rw eq|right].
    eapply es_case; tea.
  - (* projection *) cbn [ea]. destruct IHh as [eq|st]; [left; cbn [cov_mask]; now rw eq|right].
    now apply es_proj_cong.
  - (* under a lift *) exact IHh.
  - (* arity lift beta: erasure drops the lift *) left. f_equal. cbn [ea]. rw erase_up_at. reflexivity.
  - (* under an arity lift *) exact IHh.
  - (* under a covariant coercion: erasure drops the node *) exact IHh.
  - (* a coercion into a constructor: the masked images agree *)
    left. cbn [ea cov_mask].
    match goal with hd : declared_constructor _ _ _ _ _, hc : ind_cov _ _ _ = Some _ |- _ =>
      destruct hd as [hdi _];
      unshelve eapply declared_inductive_to_gen in hdi; tea;
      assert (hb : cov_block Σ i = true) by
        (unfold cov_block, cov_lookup; rw (declared_inductive_lookup_gen hdi) hc; reflexivity)
    end.
    rw hb. f_equal.
    unfold cov_npars, cov_lookup. rw (declared_inductive_lookup_gen hdi).
    rw map_app /ind_up_pars /ind_up_args erase_up_tel erase_ctor_up_fields.
    apply cov_ctor_args_eq.
    + rewrite !length_map. lia.
    + rewrite !length_map length_app !length_map firstn_length length_skipn. lia.
    + rewrite map_app skipn_all_app_eq; [rewrite !length_map firstn_length; lia|].
      now rewrite !skipn_map.
  - (* a match on a coercion: the masked images agree *)
    left. eapply cm_upI_case; eassumption.
Qed.

End Simulation.

(** * The erased step is deterministic *)

Section ErasedValues.
Context {cf : checker_flags} (Σ : global_env_ext).

Lemma es_not_value_former Γ t u : erased_step Σ Γ t u -> value_former t = false.
Proof. intro h. destruct h; try reflexivity; apply value_former_mkApps_fix. Qed.

Lemma es_head_not_cofix Γ t u : erased_step Σ Γ t u -> head_cofix t = false.
Proof.
  induction 1; unfold head_cofix in *; rw ?head_tapp ?head_mkApps; try reflexivity.
  rw (head_tapp (mk_app_annot na sA sB A B a) f). assumption.
Qed.

Lemma es_not_mkApps_cofix Γ mfix idx args u :
  erased_step Σ Γ (mkApps (tCoFix mfix idx) args) u -> False.
Proof.
  intro h. pose proof (es_head_not_cofix _ _ _ h) as hh. unfold head_cofix in hh.
  rw head_mkApps in hh. cbn in hh. discriminate hh.
Qed.

Lemma es_fix_shape Γ t v :
  erased_step Σ Γ t v ->
  forall mfix' idx' args' narg' fn',
  t = mkApps (tFix mfix' idx') args' ->
  unfold_fix mfix' idx' = Some (narg', fn') ->
  (narg' < #|args'|) *
  (is_constructor narg' (map aa_arg args') = true -> v = mkApps fn' args').
Proof.
  induction 1; intros mfix' idx' args' narg' fn' hargs hunf.
  all: try head_absurd.
  - apply mkApps_notApp_inj in hargs as [he <-]; [| reflexivity | reflexivity].
    noconf he. rw hunf in e. noconf e. split; [|reflexivity].
    unfold is_constructor in e0. destruct (nth_error _ _) eqn:hn in e0;
      [|discriminate]. apply nth_error_Some_length in hn. now rw length_map in hn.
  - apply mkApps_notApp_inj in hargs as [he <-]; [| reflexivity | reflexivity].
    noconf he. rw hunf in e. noconf e.
    subst narg.
    split; [len; lia|].
    intro hc. exfalso. unfold is_constructor in hc.
    replace (nth_error (map aa_arg (pre ++ a :: suffix)) #|pre|)
      with (Some a.(aa_arg)) in hc.
    2:{ rw map_app nth_error_app_ge; [len; lia|].
        replace (#|pre| - #|map aa_arg pre|) with 0 by (len; lia). reflexivity. }
    pose proof (es_not_value_former _ _ _ X) as hv.
    apply isConstruct_app_value_former in hc. congruence.
  - destruct args' as [|x args'] using rev_ind; [discriminate hargs|clear IHargs'].
    rw mkApps_app in hargs. cbn in hargs. unfold mkApp in hargs. noconf hargs.
    destruct (IHX _ _ _ _ _ eq_refl hunf) as [hlt heq].
    split; [len; lia|]. intro hc.
    assert (hc' : is_constructor narg' (map aa_arg args') = true).
    { unfold is_constructor in *. rw map_app nth_error_app_lt in hc; [len; lia|]. exact hc. }
    rw (heq hc') mkApps_app. reflexivity.
Qed.

Lemma es_fix_arg_shape Γ t v :
  erased_step Σ Γ t v ->
  forall mfix' idx' pre' a'' suffix' narg' fn' a3,
  t = mkApps (tFix mfix' idx') (pre' ++ a'' :: suffix') ->
  unfold_fix mfix' idx' = Some (narg', fn') ->
  #|pre'| = narg' ->
  erased_step Σ Γ a''.(aa_arg) a3 ->
  (forall w, erased_step Σ Γ a''.(aa_arg) w -> w = a3) ->
  v = mkApps (tFix mfix' idx')
        (pre' ++ mk_app_annot a''.(aa_name) a''.(aa_sdom) a''.(aa_scod)
           a''.(aa_dom) a''.(aa_cod) a3 :: suffix').
Proof.
  induction 1; intros mfix' idx' pre' a'' suffix' narg' fn' a3 hargs hunf hpre hstep huniq.
  all: try head_absurd.
  - exfalso.
    apply mkApps_notApp_inj in hargs as [he ->]; [| reflexivity | reflexivity].
    noconf he. rw hunf in e. noconf e. subst narg.
    unfold is_constructor in e0.
    replace (nth_error (map aa_arg (pre' ++ a'' :: suffix')) #|pre'|)
      with (Some a''.(aa_arg)) in e0.
    2:{ rw map_app nth_error_app_ge; [len; lia|].
        replace (#|pre'| - #|map aa_arg pre'|) with 0 by (len; lia). reflexivity. }
    pose proof (es_not_value_former _ _ _ hstep) as hv.
    apply isConstruct_app_value_former in e0. congruence.
  - apply mkApps_notApp_inj in hargs as [he hl]; [| reflexivity | reflexivity].
    noconf he. rw hunf in e. noconf e.
    apply app_inj_length_l in hl as [-> hl]; [|lia].
    noconf hl. now rw (huniq _ X).
  - destruct suffix' as [|y suf] using rev_ind; [|clear IHsuf].
    + exfalso.
      rw mkApps_app in hargs. cbn in hargs. unfold mkApp in hargs. noconf hargs.
      destruct (es_fix_shape _ _ _ X _ _ _ _ _ eq_refl hunf) as [hlt _]. lia.
    + rw app_comm_cons app_assoc mkApps_app in hargs. cbn in hargs.
      unfold mkApp in hargs. noconf hargs.
      rw (IHX _ _ _ _ _ _ _ _ eq_refl hunf hpre hstep huniq).
      rw app_comm_cons app_assoc. symmetry. now rw mkApps_app.
Qed.

Lemma es_quot_shape Γ t v :
  erased_step Σ Γ t v ->
  forall c u args decl,
  t = mkApps (tConst c u) args ->
  declared_constant Σ c decl ->
  (forall decl', declared_constant Σ c decl' -> decl' = decl) ->
  decl.(cst_body) = None ->
  ∑ m, (((decl.(cst_quot) = Some QuotLift) * (m = 5))
        + ((decl.(cst_quot) = Some QuotInd) * (m = 4)))
    * ∑ a, (nth_error args m = Some a)
      * ((∑ mk u' decl' m1 m2 m3,
            declared_constant Σ mk decl' * (decl'.(cst_quot) = Some QuotMk)
            * (a.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3]))
         + (∑ a', erased_step Σ Γ a.(aa_arg) a')).
Proof.
  induction 1; intros cq uq argsq declq hargs hdecl huniq hbody.
  all: try (apply (f_equal head) in hargs; rw ?head_mkApps in hargs;
            cbn in hargs; discriminate hargs).
  all: try (apply mkApps_notApp_inj in hargs as [he <-];
            [| reflexivity | reflexivity]; noconf he).
  - exfalso.
    change (mkApps (tConst c u) [] = mkApps (tConst cq uq) argsq) in hargs.
    apply mkApps_notApp_inj in hargs as [he _]; [| reflexivity | reflexivity].
    noconf he. rw (huniq _ d) in e. rw hbody in e. discriminate e.
  - exists 5. split; [left; split; [now rw -(huniq _ d)|reflexivity]|].
    exists n6. split; [reflexivity|].
    left. exists mk, u', decl', mk1, mk2, mk3. repeat split; eassumption.
  - exists 5. split; [left; split; [now rw -(huniq _ d)|reflexivity]|].
    exists n6. split; [reflexivity|]. right. exists q'. exact X.
  - exists 4. split; [right; split; [now rw -(huniq _ d)|reflexivity]|].
    exists n5. split; [reflexivity|].
    left. exists mk, u', decl', mk1, mk2, mk3. repeat split; eassumption.
  - exists 4. split; [right; split; [now rw -(huniq _ d)|reflexivity]|].
    exists n5. split; [reflexivity|]. right. exists q'. exact X.
  - destruct argsq as [|x argsq] using rev_ind; [discriminate hargs|clear IHargsq].
    rw mkApps_app in hargs. cbn in hargs. unfold mkApp in hargs. noconf hargs.
    destruct (IHX _ _ _ _ eq_refl hdecl huniq hbody) as [m [hm [a [hnth hcase]]]].
    exists m. split; [exact hm|]. exists a. split; [|exact hcase].
    rw nth_error_app_lt; [|exact hnth].
    apply nth_error_Some_length in hnth. exact hnth.
Qed.

End ErasedValues.

Ltac es_step_absurd :=
  exfalso;
  match goal with
  | H : erased_step _ _ (mkApps (tCoFix _ _) _) _ |- _ =>
      exact (es_not_mkApps_cofix _ _ _ _ _ _ H)
  | H : erased_step _ _ _ _ |- _ =>
      pose proof (es_not_value_former _ _ _ _ H) as hvf; discriminate hvf
  end.

Ltac es_spine_of t :=
  lazymatch t with
  | mkApps (tConst ?c ?u) ?l => constr:((c, u, l))
  | mkApp ?a ?f =>
      let r := es_spine_of f in
      lazymatch r with (?c, ?u, ?l) => constr:((c, u, l ++ [a])) end
  | tApp ?na ?sA ?sB ?A ?B ?f ?a =>
      let r := es_spine_of f in
      lazymatch r with
      | (?c, ?u, ?l) => constr:((c, u, l ++ [mk_app_annot na sA sB A B a]))
      end
  | tConst ?c ?u => constr:((c, u, @nil app_annot))
  end.

Ltac es_quot_spine_in H :=
  lazymatch type of H with
  | erased_step ?S ?G ?t ?v =>
      let r := es_spine_of t in
      lazymatch r with
      | (?c, ?u, ?l) =>
          let l' := eval cbv [app] in l in
          change (erased_step S G (mkApps (tConst c u) l') v) in H
      end
  end.

Section ErasedDeterminism.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ).

Ltac es_quot_decls_unique :=
  repeat match goal with
  | d : declared_constant _ ?c ?decl, d' : declared_constant _ ?c ?decl' |- _ =>
      tryif constr_eq decl decl' then fail
      else (pose proof (declared_constant_unique wfΣ d d'); subst decl')
  end.

Ltac es_annot_eta :=
  repeat match goal with
  | Hn : aa_name ?x = aa_name ?y, Hs : aa_sdom ?x = aa_sdom ?y,
    Hc : aa_scod ?x = aa_scod ?y, Hd : aa_dom ?x = aa_dom ?y,
    Hco : aa_cod ?x = aa_cod ?y, Ha : aa_arg ?x = aa_arg ?y |- _ =>
      tryif constr_eq x y then fail
      else (assert (y = x) by (destruct x, y; cbn in *; congruence); subst y)
  end.

Ltac es_quot_mk_spine_inj :=
  match goal with
  | E : ?t = mkApps (tConst _ _) _, E' : ?t = mkApps (tConst _ _) _ |- _ =>
      tryif constr_eq E E' then fail
      else (rw E in E'; apply mkApps_notApp_inj in E' as [he hl];
            [| reflexivity | reflexivity]; noconf he; noconf hl)
  end.

Ltac es_quot_stuck_absurd :=
  exfalso;
  repeat match goal with
  | H : erased_step _ _ ?t _, E : ?t = mkApps (tConst _ _) _ |- _ => rw E in H
  end;
  match goal with
  | H : erased_step _ _ _ _,
    d : declared_constant _ ?c ?decl, e : cst_quot ?decl = Some _ |- _ =>
      es_quot_spine_in H;
      lazymatch type of H with
      | erased_step _ _ (mkApps (tConst c ?u) ?l) _ =>
          destruct (es_quot_shape _ _ _ _ H c u l decl eq_refl d
                      (fun d' hd' => declared_constant_unique wfΣ d hd')
                      (quot_constant_body wfΣ d e))
            as [m [[[hk hm]|[hk hm]] [a [hnth hcase]]]];
          subst m; cbn in hnth; first [discriminate hnth | congruence]
      end
  end.

Lemma erased_step_unique Γ t u v :
  erased_step Σ Γ t u -> erased_step Σ Γ t v -> u = v.
Proof.
  intro h; induction h in v |- *; intro hv.
  9:{ symmetry. exact (snd (es_fix_shape _ _ _ _ hv _ _ _ _ _ eq_refl e) e0). }
  9:{ symmetry. exact (es_fix_arg_shape _ _ _ _ hv _ _ _ _ _ _ _ _
                         eq_refl e e0 h (fun w hw => eq_sym (IHh w hw))). }
  all: depelim hv.
  all: try reflexivity.
  all: try head_absurd.
  all: try es_step_absurd.
  all: try (exfalso; match goal with
    | Hd : declared_inductive _ ?i _ ?id, Hr : ind_relevance ?id = Relevant,
      Hd' : declared_inductive _ ?i _ ?id', Hr' : ind_relevance ?id' = Irrelevant |- _ =>
        exact (relevance_absurd wfΣ Hd Hd' Hr Hr') end).
  all: try (now f_equal; congruence).
  all: try (now f_equal; eauto).
  all: try (now cofix_spine_inj; f_equal; congruence).
  all: es_annot_eta.
  all: try es_quot_stuck_absurd.
  all: try (now es_quot_mk_spine_inj; es_quot_decls_unique; f_equal; congruence).
  all: try (now repeat f_equal; eauto).
  - (* two unfoldings of one constant *)
    pose proof (declared_constant_unique wfΣ d d0) as ->. rw e in e0. now noconf e0.
  - (* two irrelevant contractions *)
    pose proof d as dg. pose proof d0 as dg0.
    unshelve eapply declared_inductive_to_gen in dg, dg0; tea.
    destruct (declared_inductive_inj dg dg0) as [<- <-].
    match goal with H : ind_ctors _ = [_], H' : ind_ctors _ = [_] |- _ => tryif constr_eq H H' then fail else (rw H in H'; noconf H') end. reflexivity.
  - (* the application congruence against the fixpoint contraction *)
    assert (hfull : erased_step Σ Γ (tApp na sA sB A B f a) (tApp na sA sB A B f' a))
      by now constructor.
    exact (snd (es_fix_shape _ _ _ _ hfull _ _ _ _ _ H e) e0).
  - (* the application congruence against the argument congruence *)
    destruct suffix as [|y suf] using rev_ind; [|clear IHsuf].
    + exfalso.
      rw mkApps_app in H. cbn in H. unfold mkApp in H. noconf H.
      destruct (es_fix_shape _ _ _ _ h _ _ _ _ _ eq_refl e) as [hlt _]. lia.
    + rw app_comm_cons app_assoc mkApps_app in H. cbn in H.
      unfold mkApp in H. noconf H.
      assert (hshort : erased_step Σ Γ (mkApps (tFix mfix idx) (pre ++ a0 :: suf))
          (mkApps (tFix mfix idx) (pre ++ mk_app_annot a0.(aa_name)
             a0.(aa_sdom) a0.(aa_scod) a0.(aa_dom) a0.(aa_cod) a' :: suf)))
        by (eapply es_fix_arg; eassumption).
      rw (IHh _ hshort) app_comm_cons app_assoc. symmetry. now rw mkApps_app.
Qed.

(** * The checkpoint: two steps from erasure-equal terms agree after erasure

    Each step either keeps the masked erasure (a lift step or a coercion
    step, possibly under the head congruences) or is matched by an erased
    step; two erased steps from one
    erased term in one erased context have the same result.  So steps of two
    terms with equal erasure stay in equal erasure, up to the lift steps one
    side takes on its own. *)
Theorem erasure_step_agreement Γ Γ' t t' u u' :
  whred1 Σ Γ t t' -> whred1 Σ Γ' u u' ->
  erase_context Γ = erase_context Γ' -> ea t = ea u ->
  (cm Σ t = cm Σ t') + (cm Σ u = cm Σ u') + (ea t' = ea u').
Proof.
  intros ht hu eΓ e.
  destruct (erase_step Σ wfΣ (nj_step Γ t t') ht) as [ht'|st]; [left; left; exact ht'|].
  destruct (erase_step Σ wfΣ (nj_step Γ' u u') hu) as [hu'|su]; [left; right; exact hu'|].
  right. rw eΓ e in st. exact (erased_step_unique _ _ _ _ st su).
Qed.

End ErasedDeterminism.

(** * Erased steps commute with the covariant mask *)

Section CovMaskIdem.
Context (Σ : global_env).

Lemma cov_mask_ctx_idem (Γ : context) :
  onctx (fun t => cov_mask Σ (cov_mask Σ t) = cov_mask Σ t) Γ ->
  map_context_su (fun s => s) (cov_mask Σ) (map_context_su (fun s => s) (cov_mask Σ) Γ) =
  map_context_su (fun s => s) (cov_mask Σ) Γ.
Proof.
  unfold map_context_su. intro h. rw map_map. apply All_map_eq.
  eapply All_impl; [exact h|]. intros [na b ty s] [hb ht]; cbn in *.
  unfold map_decl_su; cbn. rw ht. destruct b; cbn in *; [now rw hb|reflexivity].
Qed.

Lemma cov_mask_idem t : cov_mask Σ (cov_mask Σ t) = cov_mask Σ t.
Proof.
  induction t using term_forall_list_ind; try solve [cbn in *;
    autorewrite with map; unfold map_def, map_def_su,
    map_context_su, map_decl_su in *;
    cbn in *; autorewrite with map; cbn; solve_all; try easy;
    try (repeat progress (f_equal; solve_all));
    try (destruct cov_block; reflexivity)].
  all: try match goal with
    | |- cov_mask Σ (cov_mask Σ (tConstruct ?i _ _ _)) = _ =>
      cbn [cov_mask]; destruct (cov_block Σ i);
      [rewrite -(cov_ctor_args_map (cov_mask Σ)) // map_map cov_ctor_args_idem;
       f_equal; f_equal; solve_all
      |rewrite map_map; f_equal; solve_all]
    end.
  destruct X as [hpar [hind [hctx hret]]].
  cbn [cov_mask]. cbn [pparams pindices puinst psort pcontext preturn bcontext bbody].
  erewrite cov_case_masked_map;
    [|intros; exact (assum_ctx_b_map (fun s => s) (cov_mask Σ) _)].
  rw cov_mask_ctx_idem // IHt hret map_map.
  f_equal.
  - destruct cov_case_masked; cbn; [reflexivity|]. f_equal; rw map_map; solve_all.
  - apply All_map_eq. eapply All_impl; [exact X0|]. intros b [hc hb]; cbn.
    rw hb. f_equal. exact (cov_mask_ctx_idem _ hc).
Qed.

Lemma is_assumption_context_spec Γ : is_assumption_context Γ -> assumption_context Γ.
Proof.
  induction Γ as [|[na [b|] ty s] Γ IH]; cbn; intro h; [constructor|discriminate|].
  constructor. now apply IH.
Qed.

Lemma is_assumption_subst_context σ k Γ :
  is_assumption_context (subst_context σ k Γ) = is_assumption_context Γ.
Proof.
  induction Γ as [|[na [b|] ty s] Γ IH]; [reflexivity| |];
    rw subst_context_snoc; cbn; auto.
Qed.

Lemma is_assumption_subst_instance u (Γ : context) :
  is_assumption_context (subst_instance u Γ) = is_assumption_context Γ.
Proof.
  induction Γ as [|[na [b|] ty s] Γ IH]; cbn; auto.
Qed.

(** Without let-ins the reduct of a match does not read the predicate. *)
Lemma iota_red_assumption npar p p' args br :
  is_assumption_context br.(bcontext) ->
  iota_red npar p args br = iota_red npar p' args br.
Proof.
  intro h. unfold iota_red, inst_case_branch_context, inst_case_context.
  rw !expand_lets_assumption_context //; apply is_assumption_context_spec;
    now rw is_assumption_subst_context is_assumption_subst_instance.
Qed.

Definition cov_mask_pred_full (p : predicate term) : predicate term :=
  {| puinst := p.(puinst); psort := p.(psort);
     pparams := map (cov_mask Σ) p.(pparams);
     pindices := map (cov_mask Σ) p.(pindices);
     pcontext := cov_mask_context Σ p.(pcontext);
     preturn := cov_mask Σ p.(preturn) |}.

Definition cov_mask_branch (b : branch term) : branch term :=
  {| bcontext := cov_mask_context Σ b.(bcontext); bbody := cov_mask Σ b.(bbody) |}.

Lemma iota_red_skipn_eq npar p args args' br :
  skipn npar args = skipn npar args' -> iota_red npar p args br = iota_red npar p args' br.
Proof. intro e. unfold iota_red. now rewrite e. Qed.

Lemma cov_mask_iota_red npar p args br :
  cov_mask Σ (iota_red npar p args br) =
  iota_red npar (cov_mask_pred_full p) (map (cov_mask Σ) args) (cov_mask_branch br).
Proof.
  unfold iota_red, inst_case_branch_context.
  rw cov_mask_subst cov_mask_expand_lets cov_mask_inst_case_context.
  now rw map_rev map_skipn.
Qed.

Lemma erase_cov_mask_context (Γ : context) :
  onctx (fun t => ea (cov_mask Σ t) = cov_mask Σ (ea t)) Γ ->
  erase_context (map_context_su (fun s => s) (cov_mask Σ) Γ) =
  map_context_su (fun s => s) (cov_mask Σ) (erase_context Γ).
Proof.
  unfold erase_context, erase_context_with, map_context_su. intro h. rw !map_map.
  apply All_map_eq. eapply All_impl; [exact h|]. intros [na b ty s] [hb ht]; cbn in *.
  unfold map_decl_su; cbn. rw ht. destruct b; cbn in *; [now rw hb|reflexivity].
Qed.

Lemma ea_cov_mask t : ea (cov_mask Σ t) = cov_mask Σ (ea t).
Proof.
  induction t using term_forall_list_ind; try solve [cbn in *;
    autorewrite with map; unfold map_def, map_def_su, erase_context_with,
    map_context_su, map_decl_su in *;
    cbn in *; autorewrite with map; cbn; solve_all; try easy;
    try (repeat progress (f_equal; solve_all));
    try (destruct cov_block; reflexivity)].
  all: try match goal with
    | |- ea (cov_mask Σ (tConstruct ?i _ _ _)) = _ =>
      cbn [cov_mask erase_annotations]; destruct (cov_block Σ i);
      [rewrite -(cov_ctor_args_map ea) // !map_map; f_equal; f_equal; solve_all
      |rewrite !map_map; f_equal; solve_all]
    end.
  destruct X as [hpar [hind [hctx hret]]].
  cbn [cov_mask erase_annotations]. cbn [pparams pindices puinst psort pcontext preturn bcontext bbody].
  unfold erase_predicate, erase_branch.
  cbn [pparams pindices puinst psort pcontext preturn bcontext bbody].
  erewrite (cov_case_masked_map _ _ (fun b => {| bcontext := erase_context b.(bcontext); bbody := ea b.(bbody) |}) _);
    [|intros; exact (assum_ctx_b_map _ _ _)].
  change (erase_context_with ea ?G) with (erase_context G).
  rw erase_cov_mask_context // IHt hret !map_map.
  f_equal.
  - destruct cov_case_masked; cbn; [reflexivity|]. f_equal; rw !map_map; solve_all.
  - apply All_map_eq. eapply All_impl; [exact X0|]. intros b [hc hb]; cbn.
    rw hb. f_equal. exact (erase_cov_mask_context _ hc).
Qed.

Lemma cov_mask_context_idem Γ : cov_mask_context Σ (cov_mask_context Σ Γ) = cov_mask_context Σ Γ.
Proof.
  apply cov_mask_ctx_idem. induction Γ as [|[na b ty s] Γ IH]; constructor; auto.
  split; cbn; [destruct b; cbn; [apply cov_mask_idem|exact tt]|apply cov_mask_idem].
Qed.

Lemma cov_mask_map_idem l : map (cov_mask Σ) (map (cov_mask Σ) l) = map (cov_mask Σ) l.
Proof. rw map_map. apply map_ext, cov_mask_idem. Qed.

Lemma cov_mask_set_binder_names (names : list aname) Γ :
  cov_mask_context Σ (map2 set_binder_name names Γ) = map2 set_binder_name names (cov_mask_context Σ Γ).
Proof.
  unfold cov_mask_context, map_context_su in *.
  induction names in Γ |- *; destruct Γ as [|[na b ty s] Γ]; cbn; auto.
  rw IHnames. reflexivity.
Qed.

Lemma cov_mask_forget_types Γ : forget_types (cov_mask_context Σ Γ) = forget_types Γ.
Proof.
  unfold cov_mask_context, map_context_su, forget_types. now rw map_map.
Qed.

Lemma cov_mask_make_projections ci c pars inds u pctx bctx ctx args :
  cov_rel_block Σ ci.(ci_ind) = false ->
  map (cov_mask Σ) (make_projections ci c pars inds u pctx bctx ctx args) =
  make_projections ci (cov_mask Σ c) (map (cov_mask Σ) pars) (map (cov_mask Σ) inds) u
    (cov_mask_context Σ pctx) (cov_mask_context Σ bctx) (cov_mask_context Σ ctx)
    (cov_mask_context Σ args).
Proof.
  intro hirr.
  induction args as [|[na [b|] ty s] args IH]; [reflexivity| |].
  - rw cov_mask_context_cons. cbn. exact IH.
  - rw cov_mask_context_cons. cbn. rw IH. f_equal. cbn [cov_mask].
    unfold cov_case_masked. rw hirr. cbn.
    rw cov_mask_lift cov_mask_subst cov_mask_expand_lets IH.
    rw !cov_mask_context_length. unfold expand_lets, expand_lets_k.
    rw cov_mask_context_assumptions cov_mask_context_length. reflexivity.
Qed.

Lemma cov_mask_case_branch_context ci mdecl idecl p br cdecl :
  cov_mask_context Σ (case_branch_result ci mdecl idecl p br cdecl).1 =
  map2 set_binder_name (forget_types br.(bcontext))
    (inst_case_context (map (cov_mask Σ) p.(pparams)) p.(puinst)
      (cov_mask_context Σ (cstr_branch_context ci.(ci_ind) mdecl cdecl))).
Proof.
  unfold case_branch_result. rw case_branch_type_fst.
  unfold case_branch_context, case_branch_context_gen, pre_case_branch_context_gen.
  now rw cov_mask_set_binder_names cov_mask_inst_case_context.
Qed.

Lemma cov_mask_pred_full_idem p : cov_mask_pred_full (cov_mask_pred_full p) = cov_mask_pred_full p.
Proof.
  unfold cov_mask_pred_full; cbn [pparams pindices pcontext preturn puinst psort].
  now rw !cov_mask_map_idem cov_mask_context_idem cov_mask_idem.
Qed.

Lemma cov_mask_branch_idem b : cov_mask_branch (cov_mask_branch b) = cov_mask_branch b.
Proof.
  unfold cov_mask_branch; cbn [bcontext bbody]. now rw cov_mask_context_idem cov_mask_idem.
Qed.

Lemma cov_mask_ic_reduct_of ci mdecl idecl cdecl p c br :
  cov_rel_block Σ ci.(ci_ind) = false ->
  cov_mask Σ (ic_reduct_of ci mdecl idecl cdecl p c br) =
  cov_mask Σ (ic_reduct_of ci mdecl idecl cdecl (cov_mask_pred_full p) (cov_mask Σ c)
    (cov_mask_branch br)).
Proof.
  intro hirr.
  unfold ic_reduct_of. rw !cov_mask_iota_red !map_rev !cov_mask_make_projections //.
  rw !cov_mask_case_branch_context. cbn [cov_mask_branch cov_mask_pred_full pparams puinst
    pindices pcontext bcontext preturn bbody psort].
  rw ?cov_mask_forget_types ?cov_mask_idem !cov_mask_map_idem ?cov_mask_context_idem.
  now rw cov_mask_pred_full_idem cov_mask_branch_idem.
Qed.
(** The mask keeps every head former, so it keeps every head test. *)
Lemma cov_mask_decompose_app t :
  decompose_app (cov_mask Σ t) =
  (cov_mask Σ (decompose_app t).1, map (cov_mask_annot Σ) (decompose_app t).2).
Proof.
  destruct (decompose_app t) as [h l] eqn:hd. cbn.
  pose proof (decompose_app_notApp _ _ _ hd) as hna.
  assert (ht : t = mkApps h l).
  { pose proof (mkApps_decompose_app_rec t []) as e.
    unfold decompose_app in hd. rw hd in e. exact e. }
  subst t. rw cov_mask_mkApps. apply decompose_app_mkApps.
  destruct h; cbn in *; congruence.
Qed.

Lemma cov_mask_head t : head (cov_mask Σ t) = cov_mask Σ (head t).
Proof. unfold head. now rw cov_mask_decompose_app. Qed.

Lemma cov_mask_value_former t : value_former (cov_mask Σ t) = value_former t.
Proof. destruct t; reflexivity. Qed.

Lemma cov_mask_isConstruct_app_eq t : isConstruct_app (cov_mask Σ t) = isConstruct_app t.
Proof. destruct t; reflexivity. Qed.

Lemma cov_mask_isFixApp t : isFixApp (cov_mask Σ t) = isFixApp t.
Proof. unfold isFixApp. rw cov_mask_head. now destruct (head t). Qed.

Lemma cov_mask_head_cofix t : head_cofix (cov_mask Σ t) = head_cofix t.
Proof. unfold head_cofix. rw cov_mask_head. now destruct (head t). Qed.

Lemma cov_mask_quot_kind_of Σ' h : quot_kind_of Σ' (cov_mask Σ h) = quot_kind_of Σ' h.
Proof. destruct h; reflexivity. Qed.

Lemma cov_mask_quot_mk_spineb Σ' t :
  quot_mk_spineb Σ' (cov_mask Σ t) = quot_mk_spineb Σ' t.
Proof.
  unfold quot_mk_spineb. rw cov_mask_decompose_app.
  destruct (decompose_app t) as [h l]. cbn.
  rw cov_mask_quot_kind_of length_map. reflexivity.
Qed.

Lemma cov_mask_quot_eliminator_headb Σ' t :
  quot_eliminator_headb Σ' (cov_mask Σ t) = quot_eliminator_headb Σ' t.
Proof.
  unfold quot_eliminator_headb. rw cov_mask_decompose_app.
  destruct (decompose_app t) as [h l]. cbn.
  rw cov_mask_quot_kind_of length_map. reflexivity.
Qed.

End CovMaskIdem.

Section CovMaskSim.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ).

Definition cov_mask_defs (mfix : mfixpoint) : mfixpoint :=
  map (map_def_su (fun s => s) (cov_mask Σ) (cov_mask Σ)) mfix.

Lemma cov_mask_fix_subst mfix : map (cov_mask Σ) (fix_subst mfix) = fix_subst (cov_mask_defs mfix).
Proof.
  unfold fix_subst, cov_mask_defs. rw length_map.
  induction #|mfix|; cbn; [reflexivity|]. now rw IHn.
Qed.

Lemma cov_mask_cofix_subst mfix : map (cov_mask Σ) (cofix_subst mfix) = cofix_subst (cov_mask_defs mfix).
Proof.
  unfold cofix_subst, cov_mask_defs. rw length_map.
  induction #|mfix|; cbn; [reflexivity|]. now rw IHn.
Qed.

Lemma cov_mask_unfold_fix mfix idx narg fn :
  unfold_fix mfix idx = Some (narg, fn) ->
  unfold_fix (cov_mask_defs mfix) idx = Some (narg, cov_mask Σ fn).
Proof.
  unfold unfold_fix, cov_mask_defs. rw nth_error_map.
  destruct nth_error as [d|]; cbn; [|congruence]. intros [= <- <-].
  now rw cov_mask_subst -cov_mask_fix_subst.
Qed.

Lemma cov_mask_unfold_cofix mfix idx narg fn :
  unfold_cofix mfix idx = Some (narg, fn) ->
  unfold_cofix (cov_mask_defs mfix) idx = Some (narg, cov_mask Σ fn).
Proof.
  unfold unfold_cofix, cov_mask_defs. rw nth_error_map.
  destruct nth_error as [d|]; cbn; [|congruence]. intros [= <- <-].
  now rw cov_mask_subst -cov_mask_cofix_subst.
Qed.

Lemma cov_mask_isConstruct_app t : isConstruct_app t -> isConstruct_app (cov_mask Σ t).
Proof. destruct t; cbn; congruence. Qed.

Lemma cov_mask_is_constructor n args :
  is_constructor n (map aa_arg args) ->
  is_constructor n (map aa_arg (map (cov_mask_annot Σ) args)).
Proof.
  unfold is_constructor. rw !nth_error_map.
  destruct (nth_error args n); cbn; [apply cov_mask_isConstruct_app|easy].
Qed.

Lemma cov_mask_annot_idem a : cov_mask_annot Σ (cov_mask_annot Σ a) = cov_mask_annot Σ a.
Proof. unfold cov_mask_annot; cbn. now rw !cov_mask_idem. Qed.

Lemma cov_mask_annots_idem l :
  map (cov_mask_annot Σ) (map (cov_mask_annot Σ) l) = map (cov_mask_annot Σ) l.
Proof. rw map_map. apply map_ext, cov_mask_annot_idem. Qed.

Lemma cov_mask_defs_idem m : cov_mask_defs (cov_mask_defs m) = cov_mask_defs m.
Proof.
  unfold cov_mask_defs. rw map_map. apply map_ext. intros [na ty b r s].
  unfold map_def_su; cbn. now rw !cov_mask_idem.
Qed.

Lemma cov_block_of_lookup {ind mdecl idecl v} :
  lookup_inductive_gen (lookup_env Σ) ind = Some (mdecl, idecl) ->
  ind_cov ind mdecl idecl = Some v -> cov_block Σ ind = true.
Proof. intros hl hc. unfold cov_block, cov_lookup. now rw hl hc. Qed.

Lemma cov_rel_block_irrel ind mdecl idecl :
  declared_inductive Σ ind mdecl idecl -> idecl.(ind_relevance) = Irrelevant ->
  cov_rel_block Σ ind = false.
Proof.
  intros d hr. unshelve eapply declared_inductive_to_gen in d; tea.
  unfold cov_rel_block, cov_lookup. rw (declared_inductive_lookup_gen d) hr.
  now rw andb_false_r.
Qed.

Ltac hok_sub :=
  match goal with hok : head_npars_ok _ _ = true |- _ =>
    let h := fresh in pose proof hok as h;
    cbn [head_npars_ok andb] in h; rewrite ?head_npars_ok_mkApps ?forallb_app in h;
    cbn [forallb head_npars_ok aa_arg andb] in h;
    repeat match goal with h' : (_ && _) = true |- _ => apply andb_prop in h' as [? ?] end;
    assumption
  end.

Lemma cov_mask_step Γ a b :
  erased_step Σ Γ a b -> head_npars_ok Σ a = true ->
  ∑ y, erased_step Σ Γ (cov_mask Σ a) y × (cov_mask Σ y = cov_mask Σ b).
Proof.
  induction 1; intro hok.
  all: try solve [eexists; split; [econstructor; eassumption|reflexivity]].
  - (* beta *) cbn [cov_mask]. eexists; split; [econstructor|].
    rw !cov_mask_subst. cbn. now rw !cov_mask_idem.
  - (* zeta *) cbn [cov_mask]. eexists; split; [econstructor|].
    rw !cov_mask_subst. cbn. now rw !cov_mask_idem.
  - (* iota *) cbn [cov_mask].
    pose proof (hle := npar_ok_le Σ (ci_ind ci) (ci_npar ci) ltac:(hok_sub)).
    eexists; split.
    { eapply es_iota; [eassumption|eassumption|rw nth_error_map e0; reflexivity|].
      rw cov_args_length length_map e1. cbn [bcontext].
      change (map_context_su (fun s => s) (cov_mask Σ) ?G) with (cov_mask_context Σ G).
      now rw cov_mask_context_assumptions. }
    rw (iota_red_skipn_eq _ _ _ _ _ (cov_args_skipn _ _ _ _ hle)).
    rw !cov_mask_iota_red.
    change ({| bcontext := map_context_su (fun s => s) (cov_mask Σ) (bcontext br);
               bbody := cov_mask Σ (bbody br) |}) with (cov_mask_branch Σ br).
    rw cov_mask_branch_idem cov_mask_map_idem.
    destruct (cov_case_masked Σ ci brs) eqn:hm.
    + apply iota_red_assumption. unfold cov_mask_branch; cbn [bcontext].
      pose proof (assum_ctx_b_map (fun s => s) (cov_mask Σ) (bcontext br)) as ha.
      unfold assum_ctx_b in ha. unfold cov_mask_context. rw ha.
      unfold cov_case_masked in hm. apply andb_prop in hm as [_ hf].
      exact ((proj1 (forallb_forall _ _) hf) br (nth_error_In _ _ e0)).
    + cbn beta iota. f_equal. unfold cov_mask_pred_full.
      cbn [pparams pindices puinst psort pcontext preturn].
      change (map_context_su (fun s => s) (cov_mask Σ) ?G) with (cov_mask_context Σ G).
      now rw !cov_mask_map_idem cov_mask_context_idem cov_mask_idem.
  - (* irrelevant iota *)
    pose proof (cov_rel_block_irrel _ _ _ d e) as hirr.
    cbn [cov_mask]. unfold cov_case_masked. rw hirr. cbn [andb].
    eexists; split; [eapply es_iota_irrel; eassumption|].
    rw -!ea_cov_mask. apply (f_equal ea).
    rewrite [X in X = _]cov_mask_ic_reduct_of // [X in _ = X]cov_mask_ic_reduct_of //.
    unfold cov_mask_pred_full, cov_mask_branch.
    cbn [pparams pindices puinst psort pcontext preturn bcontext bbody].
    change (map_context_su (fun s => s) (cov_mask Σ) ?G) with (cov_mask_context Σ G).
    now rw ?cov_mask_map_idem ?cov_mask_context_idem ?cov_mask_idem.
  - (* cofix projection *)
    cbn [cov_mask]. rw cov_mask_mkApps. cbn [cov_mask].
    eexists; split; [eapply es_cofix_proj; exact (cov_mask_unfold_cofix _ _ _ _ e)|].
    cbn [cov_mask]. now rw !cov_mask_mkApps cov_mask_idem cov_mask_map_idem cov_mask_annots_idem.
  - (* projection *)
    cbn [cov_mask].
    pose proof (hle := npar_ok_le Σ (proj_ind p) (proj_npars p) ltac:(hok_sub)).
    eexists; split; [eapply es_proj;
      rw (cov_args_nth_error _ _ _ _ (fun hb => Nat.le_trans _ _ _ (hle hb) (Nat.le_add_r _ _)))
        nth_error_map e; reflexivity|].
    apply cov_mask_idem.
  - (* fix *)
    rw cov_mask_mkApps. cbn [cov_mask].
    eexists; split; [eapply es_fix; [exact (cov_mask_unfold_fix _ _ _ _ e)
      |exact (cov_mask_is_constructor _ _ e0)]|].
    now rw !cov_mask_mkApps cov_mask_idem cov_mask_annots_idem.
  - (* fix argument *)
    destruct (IHX ltac:(hok_sub)) as [y' [st ey]].
    rw cov_mask_mkApps map_app. cbn [map cov_mask].
    eexists; split.
    { eapply es_fix_arg; [exact (cov_mask_unfold_fix _ _ _ _ e)|rw length_map; exact e0|exact st]. }
    rw !cov_mask_mkApps !map_app. cbn [map cov_mask].
    rw !cov_mask_annots_idem.
    change (map (map_def_su (fun s => s) (cov_mask Σ) (cov_mask Σ)) ?m) with (cov_mask_defs m).
    rw cov_mask_defs_idem. unfold cov_mask_annot. cbn [aa_arg aa_name aa_sdom aa_scod aa_dom aa_cod].
    now rw ey !cov_mask_idem.
  - (* Quot.lift *)
    rw cov_mask_mkApps. cbn [map]. eexists; split.
    { eapply es_quot_lift; [eassumption|eassumption|eassumption|eassumption|].
      unfold cov_mask_annot; cbn [aa_arg]. rw e1 cov_mask_mkApps. reflexivity. }
    unfold cov_mask_annot; cbn [aa_arg cov_mask]. now rw !cov_mask_idem.
  - (* Quot.lift argument *)
    destruct (IHX ltac:(hok_sub)) as [y' [st ey]].
    rw cov_mask_mkApps. cbn [map]. eexists; split.
    { eapply es_quot_lift_arg; [eassumption|eassumption|exact st]. }
    rw !cov_mask_mkApps. cbn [map]. unfold cov_mask_annot.
    cbn [aa_arg aa_name aa_sdom aa_scod aa_dom aa_cod].
    now rw ey !cov_mask_idem.
  - (* Quot.ind *)
    rw cov_mask_mkApps. cbn [map]. eexists; split.
    { eapply es_quot_ind; [eassumption|eassumption|eassumption|eassumption|].
      unfold cov_mask_annot; cbn [aa_arg]. rw e1 cov_mask_mkApps. reflexivity. }
    unfold cov_mask_annot; cbn [aa_arg cov_mask]. now rw !cov_mask_idem.
  - (* Quot.ind argument *)
    destruct (IHX ltac:(hok_sub)) as [y' [st ey]].
    rw cov_mask_mkApps. cbn [map]. eexists; split.
    { eapply es_quot_ind_arg; [eassumption|eassumption|exact st]. }
    rw !cov_mask_mkApps. cbn [map]. unfold cov_mask_annot.
    cbn [aa_arg aa_name aa_sdom aa_scod aa_dom aa_cod].
    now rw ey !cov_mask_idem.
  - (* application *)
    destruct (IHX ltac:(hok_sub)) as [y' [st ey]]. cbn [cov_mask].
    eexists; split; [eapply es_app; exact st|].
    transitivity (cov_mask Σ (cov_mask Σ (tApp na sA sB A B f' a))); [|apply cov_mask_idem].
    cbn [cov_mask]. now rw ey !cov_mask_idem.
  - (* match *)
    destruct (IHX ltac:(hok_sub)) as [y' [st ey]]. cbn [cov_mask].
    eexists; split; [eapply es_case; [eassumption|eassumption|exact st]|].
    transitivity (cov_mask Σ (cov_mask Σ (tCase ci p c' brs))); [|apply cov_mask_idem].
    cbn [cov_mask]. now rw ey !cov_mask_idem.
  - (* projection congruence *)
    destruct (IHX ltac:(hok_sub)) as [y' [st ey]]. cbn [cov_mask].
    eexists; split; [eapply es_proj_cong; exact st|].
    transitivity (cov_mask Σ (cov_mask Σ (tProj p u pars s c'))); [|apply cov_mask_idem].
    cbn [cov_mask]. now rw ey !cov_mask_idem.
Qed.
(** The same simulation in the masked context: the masked term steps in the
    context whose bodies are masked. *)
Lemma cov_mask_step_masked Γ a b :
  erased_step Σ Γ a b -> head_npars_ok Σ a = true ->
  ∑ y, erased_step Σ (cov_mask_context Σ Γ) (cov_mask Σ a) y × (cov_mask Σ y = cov_mask Σ b).
Proof.
  induction 1; intro hok.
  3:{ (* variable: the masked context holds the masked body *)
    cbn [cov_mask]. eexists; split.
    { apply es_rel. unfold cov_mask_context, map_context_su. rw nth_error_map.
      destruct (nth_error Γ i) as [[na [bd|] ty s]|]; cbn in *; try congruence.
      injection e as ->. reflexivity. }
    rw !cov_mask_lift cov_mask_idem. reflexivity. }
  all: try solve [eexists; split; [econstructor; eassumption|reflexivity]].
  - (* beta *) cbn [cov_mask]. eexists; split; [econstructor|].
    rw !cov_mask_subst. cbn. now rw !cov_mask_idem.
  - (* zeta *) cbn [cov_mask]. eexists; split; [econstructor|].
    rw !cov_mask_subst. cbn. now rw !cov_mask_idem.
  - (* iota *) cbn [cov_mask].
    pose proof (hle := npar_ok_le Σ (ci_ind ci) (ci_npar ci) ltac:(hok_sub)).
    eexists; split.
    { eapply es_iota; [eassumption|eassumption|rw nth_error_map e0; reflexivity|].
      rw cov_args_length length_map e1. cbn [bcontext].
      change (map_context_su (fun s => s) (cov_mask Σ) ?G) with (cov_mask_context Σ G).
      now rw cov_mask_context_assumptions. }
    rw (iota_red_skipn_eq _ _ _ _ _ (cov_args_skipn _ _ _ _ hle)).
    rw !cov_mask_iota_red.
    change ({| bcontext := map_context_su (fun s => s) (cov_mask Σ) (bcontext br);
               bbody := cov_mask Σ (bbody br) |}) with (cov_mask_branch Σ br).
    rw cov_mask_branch_idem cov_mask_map_idem.
    destruct (cov_case_masked Σ ci brs) eqn:hm.
    + apply iota_red_assumption. unfold cov_mask_branch; cbn [bcontext].
      pose proof (assum_ctx_b_map (fun s => s) (cov_mask Σ) (bcontext br)) as ha.
      unfold assum_ctx_b in ha. unfold cov_mask_context. rw ha.
      unfold cov_case_masked in hm. apply andb_prop in hm as [_ hf].
      exact ((proj1 (forallb_forall _ _) hf) br (nth_error_In _ _ e0)).
    + cbn beta iota. f_equal. unfold cov_mask_pred_full.
      cbn [pparams pindices puinst psort pcontext preturn].
      change (map_context_su (fun s => s) (cov_mask Σ) ?G) with (cov_mask_context Σ G).
      now rw !cov_mask_map_idem cov_mask_context_idem cov_mask_idem.
  - (* irrelevant iota *)
    pose proof (cov_rel_block_irrel _ _ _ d e) as hirr.
    cbn [cov_mask]. unfold cov_case_masked. rw hirr. cbn [andb].
    eexists; split; [eapply es_iota_irrel; eassumption|].
    rw -!ea_cov_mask. apply (f_equal ea).
    rewrite [X in X = _]cov_mask_ic_reduct_of // [X in _ = X]cov_mask_ic_reduct_of //.
    unfold cov_mask_pred_full, cov_mask_branch.
    cbn [pparams pindices puinst psort pcontext preturn bcontext bbody].
    change (map_context_su (fun s => s) (cov_mask Σ) ?G) with (cov_mask_context Σ G).
    now rw ?cov_mask_map_idem ?cov_mask_context_idem ?cov_mask_idem.
  - (* cofix projection *)
    cbn [cov_mask]. rw cov_mask_mkApps. cbn [cov_mask].
    eexists; split; [eapply es_cofix_proj; exact (cov_mask_unfold_cofix _ _ _ _ e)|].
    cbn [cov_mask]. now rw !cov_mask_mkApps cov_mask_idem cov_mask_map_idem cov_mask_annots_idem.
  - (* projection *)
    cbn [cov_mask].
    pose proof (hle := npar_ok_le Σ (proj_ind p) (proj_npars p) ltac:(hok_sub)).
    eexists; split; [eapply es_proj;
      rw (cov_args_nth_error _ _ _ _ (fun hb => Nat.le_trans _ _ _ (hle hb) (Nat.le_add_r _ _)))
        nth_error_map e; reflexivity|].
    apply cov_mask_idem.
  - (* fix *)
    rw cov_mask_mkApps. cbn [cov_mask].
    eexists; split; [eapply es_fix; [exact (cov_mask_unfold_fix _ _ _ _ e)
      |exact (cov_mask_is_constructor _ _ e0)]|].
    now rw !cov_mask_mkApps cov_mask_idem cov_mask_annots_idem.
  - (* fix argument *)
    destruct (IHX ltac:(hok_sub)) as [y' [st ey]].
    rw cov_mask_mkApps map_app. cbn [map cov_mask].
    eexists; split.
    { eapply es_fix_arg; [exact (cov_mask_unfold_fix _ _ _ _ e)|rw length_map; exact e0|exact st]. }
    rw !cov_mask_mkApps !map_app. cbn [map cov_mask].
    rw !cov_mask_annots_idem.
    change (map (map_def_su (fun s => s) (cov_mask Σ) (cov_mask Σ)) ?m) with (cov_mask_defs m).
    rw cov_mask_defs_idem. unfold cov_mask_annot. cbn [aa_arg aa_name aa_sdom aa_scod aa_dom aa_cod].
    now rw ey !cov_mask_idem.
  - (* Quot.lift *)
    rw cov_mask_mkApps. cbn [map]. eexists; split.
    { eapply es_quot_lift; [eassumption|eassumption|eassumption|eassumption|].
      unfold cov_mask_annot; cbn [aa_arg]. rw e1 cov_mask_mkApps. reflexivity. }
    unfold cov_mask_annot; cbn [aa_arg cov_mask]. now rw !cov_mask_idem.
  - (* Quot.lift argument *)
    destruct (IHX ltac:(hok_sub)) as [y' [st ey]].
    rw cov_mask_mkApps. cbn [map]. eexists; split.
    { eapply es_quot_lift_arg; [eassumption|eassumption|exact st]. }
    rw !cov_mask_mkApps. cbn [map]. unfold cov_mask_annot.
    cbn [aa_arg aa_name aa_sdom aa_scod aa_dom aa_cod].
    now rw ey !cov_mask_idem.
  - (* Quot.ind *)
    rw cov_mask_mkApps. cbn [map]. eexists; split.
    { eapply es_quot_ind; [eassumption|eassumption|eassumption|eassumption|].
      unfold cov_mask_annot; cbn [aa_arg]. rw e1 cov_mask_mkApps. reflexivity. }
    unfold cov_mask_annot; cbn [aa_arg cov_mask]. now rw !cov_mask_idem.
  - (* Quot.ind argument *)
    destruct (IHX ltac:(hok_sub)) as [y' [st ey]].
    rw cov_mask_mkApps. cbn [map]. eexists; split.
    { eapply es_quot_ind_arg; [eassumption|eassumption|exact st]. }
    rw !cov_mask_mkApps. cbn [map]. unfold cov_mask_annot.
    cbn [aa_arg aa_name aa_sdom aa_scod aa_dom aa_cod].
    now rw ey !cov_mask_idem.
  - (* application *)
    destruct (IHX ltac:(hok_sub)) as [y' [st ey]]. cbn [cov_mask].
    eexists; split; [eapply es_app; exact st|].
    transitivity (cov_mask Σ (cov_mask Σ (tApp na sA sB A B f' a))); [|apply cov_mask_idem].
    cbn [cov_mask]. now rw ey !cov_mask_idem.
  - (* match *)
    destruct (IHX ltac:(hok_sub)) as [y' [st ey]]. cbn [cov_mask].
    eexists; split; [eapply es_case; [eassumption|eassumption|exact st]|].
    transitivity (cov_mask Σ (cov_mask Σ (tCase ci p c' brs))); [|apply cov_mask_idem].
    cbn [cov_mask]. now rw ey !cov_mask_idem.
  - (* projection congruence *)
    destruct (IHX ltac:(hok_sub)) as [y' [st ey]]. cbn [cov_mask].
    eexists; split; [eapply es_proj_cong; exact st|].
    transitivity (cov_mask Σ (cov_mask Σ (tProj p u pars s c'))); [|apply cov_mask_idem].
    cbn [cov_mask]. now rw ey !cov_mask_idem.
Qed.
(** Steps of terms with equal masks reach terms with equal masks. *)
Lemma cov_mask_step_unique Γ a a' b b' :
  erased_step Σ Γ a b -> erased_step Σ Γ a' b' ->
  head_npars_ok Σ a = true -> head_npars_ok Σ a' = true ->
  cov_mask Σ a = cov_mask Σ a' -> cov_mask Σ b = cov_mask Σ b'.
Proof.
  intros h h' ok ok' e.
  destruct (cov_mask_step _ _ _ h ok) as [y [st ey]].
  destruct (cov_mask_step _ _ _ h' ok') as [y' [st' ey']].
  rw e in st. rw -ey -ey'. f_equal. exact (erased_step_unique wfΣ _ _ _ _ st st').
Qed.

End CovMaskSim.
