(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICFixShape
  PCUICReflect PCUICGuardSpec PCUICContextSubst PCUICUnivSubst PCUICSigmaCalculus PCUICCtxInst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelFix ModelFixOk ModelFixSol.

(** * The solutions of the blocks into types

    A recursor-shaped block whose definitions are into types is solved by
    the well-founded recursion of [fix_sol_rec], on the nodes of its
    definitions: the arguments of a definition up to those after its
    recursive argument.  At a node, the value of the recursive argument is a
    constructor's value; the definition's match takes that constructor's
    branch, which is the obligation of the branch, the calls replaced by
    induction hypotheses, and so in the definition's type. *)

Module ModelFixType (Import Z : IZFU).
Include ModelFixSol.ModelFixSol Z.
Import L.

Set Default Goal Selector "!".

Lemma sat_ass_app_r g v E Δ Δ' : sat_ass g v E (Δ ++ Δ') -> sat_ass g v (fun i => E (#|Δ| + i)) Δ'.
Proof.
  induction Δ as [|d Δ IH] in E |- *; cbn; [intros h; exact h|].
  intros [h1 _]. exact (IH _ h1).
Qed.

(** The environment of a node, the block's functions bound under the
    node's arguments, against the node's own environment. *)
Lemma tenvn_fix_lt m nfix l γ e i :
  i < m -> tenvn m (ctx_env nfix l γ) e i ≡ tenvn m γ e i.
Proof. apply tenvn_lt. Qed.

Lemma tenvn_fix_ge m nfix l γ e i :
  #|l| = nfix -> m + nfix <= i -> tenvn m (ctx_env nfix l γ) e i ≡ tenvn m γ e (i - nfix).
Proof.
  intros hl hi. have h1 : m <= i by lia. have h2 : m <= i - nfix by lia.
  refine (trans (tenvn_ge m _ e i h1) (sym (trans (tenvn_ge m γ e (i - nfix) h2) _))).
  unfold ctx_env. rw (proj2 (Nat.ltb_ge _ _) (ltac:(lia) : nfix <= i - m)).
  now replace (i - m - nfix) with (i - nfix - m) by lia.
Qed.

Section FixType.
  Context {cf : checker_flags} (Σ : global_env_ext) (g : genv) (hg : genv_ok g).
  Context (hctor : forall ind k mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    g.(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args).
  Context (hclosed : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    ind_closed (declared_name Σ) mdecl idecl).
  Context (hbranch : forall ind k mdecl idecl u v pv cv, declared_inductive Σ ind mdecl idecl ->
    g.(g_branch) ind k u v pv cv ≡ branch_sem g mdecl idecl k u v pv cv).
  Context (hind_sub : forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl -> x ∈ g.(g_ind) ind u v args -> x ∈ ind_sem g mdecl idecl u v args).
  Context (mfix : mfixpoint) (shapes : list FixShape.fix_def_shape) (kn : kername)
    (mdecl : mutual_inductive_body) (obs : list fix_obligation).
  Context (hmap : map_option_out (map (FixShape.def_shape Σ) mfix) = Some shapes).
  Context (hlookup : lookup_env Σ kn = Some (InductiveDecl mdecl)).
  Context (hkn : forall k sh, nth_error shapes k = Some sh -> sh.(FixShape.fs_ind).(inductive_mind) = kn).
  Context (hdefs : forall k sh, nth_error shapes k = Some sh ->
    ∑ obk, (FixShape.def_obligations Σ kn mdecl #|mfix| shapes sh = Some obk) ×
      (forall P : fix_obligation -> Type, All P obs -> All P obk)).
  (** The definitions are into types up to their arguments after the
      recursive one, and the types of the block are not propositions. *)
  Context (hrelm : forall k d sh, nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
    relprods (S d.(rarg) + #|sh.(FixShape.fs_rest)|) d.(dtype)).
  Context (hrelind : forall j idecl, nth_error mdecl.(ind_bodies) j = Some idecl ->
    Sort.is_propositional idecl.(ind_sort) = false).

  Lemma ty_shapes_length : #|shapes| = #|mfix|.
  Proof. rw -(map_option_out_length _ _ hmap) length_map. reflexivity. Qed.

  Lemma ty_shape_facts k d sh :
    nth_error mfix k = Some d -> nth_error shapes k = Some sh -> shape_facts Σ d sh.
  Proof.
    intros hk hsh. destruct (map_option_out_nth _ _ _ _ _ hmap hk) as [sh' [h1 h2]].
    rw hsh in h2. injection h2 as <-. exact (def_shape_facts _ _ _ h1).
  Qed.

  Lemma ty_def_of_shape k sh : nth_error shapes k = Some sh -> ∑ d, nth_error mfix k = Some d.
  Proof.
    intros hsh. destruct (nth_error mfix k) as [d|] eqn:hk; [exact (d; eq_refl)|].
    apply nth_error_None in hk. have := nth_error_Some_length hsh. rw ty_shapes_length. lia.
  Qed.

  Lemma ty_shape_of_def k d : nth_error mfix k = Some d -> ∑ sh, nth_error shapes k = Some sh.
  Proof.
    intros hk. destruct (nth_error shapes k) as [sh|] eqn:hsh; [exact (sh; eq_refl)|].
    apply nth_error_None in hsh. have := nth_error_Some_length hk. rw ty_shapes_length in hsh. lia.
  Qed.

  Lemma ty_sf_mdecl k d sh (sf : shape_facts Σ d sh) : nth_error shapes k = Some sh -> sf_mdecl _ _ _ sf = mdecl.
  Proof.
    intros hsh. have h := sf_lookup _ _ _ sf. rw (hkn _ _ hsh) hlookup in h. now injection h as ->.
  Qed.

  Lemma ty_declared k sh idecl : nth_error shapes k = Some sh ->
    nth_error mdecl.(ind_bodies) sh.(FixShape.fs_ind).(inductive_ind) = Some idecl ->
    declared_inductive Σ sh.(FixShape.fs_ind) mdecl idecl.
  Proof.
    intros hsh hj. split; [|exact hj]. rw (hkn _ _ hsh). exact (lookup_global_Some_if_In _ _ _ hlookup).
  Qed.

  (** The number of arguments of a node, and the match under them. *)
  Definition tm (k : nat) : nat :=
    match nth_error mfix k, nth_error shapes k with
    | Some d, Some sh => S d.(rarg) + #|sh.(FixShape.fs_rest)|
    | _, _ => 0
    end.

  Definition tinner (k : nat) : term :=
    match nth_error shapes k with
    | Some sh => tCase sh.(FixShape.fs_ci) sh.(FixShape.fs_p) (tRel #|sh.(FixShape.fs_rest)|) sh.(FixShape.fs_brs)
    | None => tRel 0
    end.

  Lemma tm_eq k d sh : nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
    tm k = S d.(rarg) + #|sh.(FixShape.fs_rest)|.
  Proof. intros hk hsh. unfold tm. now rw hk hsh. Qed.

  Lemma tinner_eq k sh : nth_error shapes k = Some sh ->
    tinner k = tCase sh.(FixShape.fs_ci) sh.(FixShape.fs_p) (tRel #|sh.(FixShape.fs_rest)|) sh.(FixShape.fs_brs).
  Proof. intros hsh. unfold tinner. now rw hsh. Qed.

  Lemma shape_strip d sh (sf : shape_facts Σ d sh) :
    FixShape.strip_prods (S d.(rarg) + #|sh.(FixShape.fs_rest)|) d.(dtype) =
    Some (sh.(FixShape.fs_rest) ++ sh.(FixShape.fs_tele), sh.(FixShape.fs_core)).
  Proof. exact (strip_prods_add _ _ _ _ _ _ _ (sf_stripB _ _ _ sf) (strip_prods_s_strip _ _ _ _ _ _ (sf_rest _ _ _ sf))). Qed.

  Lemma shape_tele_length d sh (sf : shape_facts Σ d sh) : #|sh.(FixShape.fs_tele)| = S d.(rarg).
  Proof. exact (strip_prods_length _ _ _ _ (sf_stripB _ _ _ sf)). Qed.

  Context (v : valuation) (γ : nat -> ZFSet).
  Context (hobm : All (fun ob => Box (interp g v γ (ob_lambda ob) ∈ interp g v γ (ob_pi ob))) obs).

  (** ** The constructor at a node

      At a node of a definition, the value of the recursive argument is the
      value of a constructor, whose branch has an obligation. *)
  Record node_data (d : def sort term) (sh : FixShape.fix_def_shape) (sf : shape_facts Σ d sh) (e : ZFSet) : Type := {
    nd_idecl : one_inductive_body;
    nd_inds : list term;
    nd_c : nat;
    nd_cdecl : constructor_body;
    nd_br : branch term;
    nd_ob : fix_obligation;
    nd_bs : list ZFSet;
    nd_decl : declared_inductive Σ sh.(FixShape.fs_ind) mdecl nd_idecl;
    nd_wfp : wf_predicateb mdecl nd_idecl sh.(FixShape.fs_p);
    nd_pctx : #|sh.(FixShape.fs_p).(pcontext)| = S sh.(FixShape.fs_nidx);
    nd_psort : Sort.is_propositional sh.(FixShape.fs_p).(psort) = Sort.is_propositional sh.(FixShape.fs_score);
    nd_pars : map_option_out (map (FixShape.abstract (#|sh.(FixShape.fs_rest)| + #|sh.(FixShape.fs_tele)|) #|mfix| 0
      FixShape.no_call 0 []) sh.(FixShape.fs_p).(pparams)) = Some sh.(FixShape.fs_pars);
    nd_ctor : nth_error nd_idecl.(ind_ctors) nd_c = Some nd_cdecl;
    nd_brn : nth_error sh.(FixShape.fs_brs) nd_c = Some nd_br;
    nd_bo : FixShape.branch_obligation Σ kn mdecl nd_idecl #|mfix| shapes sh (ob_pred sh nd_inds) nd_c nd_cdecl nd_br =
      Some nd_ob;
    nd_obm : interp g v γ (ob_lambda nd_ob) ∈ interp g v γ (ob_pi nd_ob);
    nd_bsl : #|nd_bs| = context_assumptions nd_cdecl.(cstr_args);
    nd_bsat : tsat g (subst_instance_valuation sh.(FixShape.fs_p).(puinst) v) (ctel nd_cdecl)
      (penv g (subst_instance_valuation sh.(FixShape.fs_p).(puinst) v) mdecl
         (map (interp g v (tenvn (S d.(rarg) + #|sh.(FixShape.fs_rest)|) γ e)) sh.(FixShape.fs_pars))) nd_bs;
    nd_x : tenvn (S d.(rarg) + #|sh.(FixShape.fs_rest)|) γ e #|sh.(FixShape.fs_rest)| ≡ ctor_val nd_idecl nd_c nd_bs;
    nd_ci : cindices g (subst_instance_valuation sh.(FixShape.fs_p).(puinst) v) mdecl nd_cdecl
        (map (interp g v (tenvn (S d.(rarg) + #|sh.(FixShape.fs_rest)|) γ e)) sh.(FixShape.fs_pars)) nd_bs ≡
      map (interp g v (tenvn (S d.(rarg) + #|sh.(FixShape.fs_rest)|) γ e))
        (map (lift0 (S #|sh.(FixShape.fs_rest)|)) (skipn mdecl.(ind_npars) (sf_args _ _ _ sf))) }.

  Lemma node_dec k d sh (sf : shape_facts Σ d sh) e (Q : SProp) :
    nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
    e ∈ dsetp g v (S d.(rarg) + #|sh.(FixShape.fs_rest)|) d.(dtype) γ ->
    (node_data d sh sf e -> Q) -> Q.
  Proof.
    intros hk hsh he hQ.
    have hmd := ty_sf_mdecl _ _ _ sf hsh.
    destruct (hdefs _ _ hsh) as [obk [hdo hall]].
    destruct (def_obligations_facts _ _ _ _ _ _ _ hdo) as [idecl inds hnth hkel hwfp hwfb hpars hpu hpctx hps hobs'].
    have hd := ty_declared _ _ _ hsh hnth.
    set (nrest := #|sh.(FixShape.fs_rest)|).
    set (N := tenvn (S d.(rarg) + nrest) γ e).
    (* the value of the recursive argument *)
    have hsat := strip_prods_sat g v _ _ _ _ γ e (shape_strip _ _ sf) he.
    have hx := sat_ass_app_r _ _ _ _ _ hsat. rw (sf_tele _ _ _ sf) in hx. destruct hx as [_ hx].
    cbv beta iota delta [vass decl_body decl_type] in hx. cbn [interp] in hx. rw Nat.add_0_r in hx.
    set (a := map (interp g v (fun n => N (#|FixShape.fs_rest sh| + S n))) (sf_args _ _ _ sf)) in hx.
    have hxs := hind_sub _ _ _ _ _ _ _ hd (or_intror hkel) hx.
    unfold ind_sem in hxs. apply ZFincomp in hxs. destruct hxs as [_ [c [bs [hxc hfit]]]].
    unfold ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) c) as [cdecl|] eqn:hc; [|destruct hfit].
    destruct hfit as [hbsl [hts hci]].
    (* its branch *)
    have hbrl : #|idecl.(ind_ctors)| = #|sh.(FixShape.fs_brs)|.
    { have h := wf_branchesP idecl sh.(FixShape.fs_brs). rw hwfb in h. inversion h as [h'|]. exact (Forall2_length h'). }
    destruct (nth_error sh.(FixShape.fs_brs) c) as [br|] eqn:hbr.
    2:{ apply nth_error_None in hbr. have := nth_error_Some_length hc. lia. }
    destruct (hobs' c cdecl br hc hbr) as [ob [hob hobn]].
    destruct (All_nth_error _ _ _ _ _ (hall _ hobm) hobn) as [hobm'].
    (* the parameters and indices, at the node *)
    assert (hNs : forall n, N (#|FixShape.fs_rest sh| + S n) ≡ N (S nrest + n)).
    { intros n. now rw Nat.add_succ_r. }
    have hnp := sf_npars _ _ _ sf. rw hmd in hnp.
    assert (hpv : firstn mdecl.(ind_npars) a ≡ map (interp g v N) sh.(FixShape.fs_pars)).
    { rw (sf_pars _ _ _ sf) hmd. refine (sym (trans (map_interp_lift0k _ _ _ _ _) _)).
      unfold a. rw firstn_map. apply map_interp_env. intros n. exact (sym (hNs n)). }
    assert (hiv : skipn mdecl.(ind_npars) a ≡
                  map (interp g v N) (map (lift0 (S nrest)) (skipn mdecl.(ind_npars) (sf_args _ _ _ sf)))).
    { refine (sym (trans (map_interp_lift0k _ _ _ _ _) _)).
      unfold a. rw skipn_map. apply map_interp_env. intros n. exact (sym (hNs n)). }
    rw -hpu in hts hci.
    apply hQ. unshelve econstructor.
    - exact idecl.
    - exact inds.
    - exact c.
    - exact cdecl.
    - exact br.
    - exact ob.
    - exact bs.
    - exact hd.
    - exact hwfp.
    - exact hpctx.
    - exact hps.
    - exact hpars.
    - exact hc.
    - exact hbr.
    - exact hob.
    - exact hobm'.
    - exact (eqS_nat _ _ hbsl).
    - exact (transpS (fun pv => tsat g _ (ctel cdecl) (penv g _ mdecl pv) bs) hpv hts).
    - exact hxc.
    - exact (trans (fequal (fun pv => cindices g (subst_instance_valuation sh.(FixShape.fs_p).(puinst) v) mdecl cdecl pv bs)
                (sym hpv)) (trans hci hiv)).
  Qed.

  (** ** The match at a node

      The block's functions bound under the arguments of a node, the
      definition's match at the node is the branch of the constructor of the
      value of its recursive argument. *)
  Definition Eo (m : nat) (l : list ZFSet) (e : ZFSet) : nat -> ZFSet := tenvn m (ctx_env #|mfix| (List.rev l) γ) e.

  Lemma loc_node m l e : #|l| = #|mfix| -> LocRel m #|mfix| (Eo m l e) (tenvn m γ e).
  Proof.
    intros hl. split.
    - intros i hi. exact (sym (tenvn_fix_lt _ _ _ _ _ _ hi)).
    - intros i hi. rw Nat.add_0_r. have hrl : #|List.rev l| = #|mfix| by rw List.length_rev.
      exact (sym (tenvn_fix_ge m #|mfix| (List.rev l) γ e i hrl hi)).
  Qed.

  Lemma pars_node d sh (sf : shape_facts Σ d sh) l e :
    #|l| = #|mfix| ->
    map_option_out (map (FixShape.abstract (#|sh.(FixShape.fs_rest)| + #|sh.(FixShape.fs_tele)|) #|mfix| 0
      FixShape.no_call 0 []) sh.(FixShape.fs_p).(pparams)) = Some sh.(FixShape.fs_pars) ->
    map (interp g v (Eo (S d.(rarg) + #|sh.(FixShape.fs_rest)|) l e)) sh.(FixShape.fs_p).(pparams) ≡
    map (interp g v (tenvn (S d.(rarg) + #|sh.(FixShape.fs_rest)|) γ e)) sh.(FixShape.fs_pars).
  Proof.
    intros hl hp. have h2 := map_option_out_map_inv _ _ _ hp. clear hp.
    have hm : #|sh.(FixShape.fs_rest)| + #|sh.(FixShape.fs_tele)| = S d.(rarg) + #|sh.(FixShape.fs_rest)|
      by (rw (shape_tele_length _ _ sf); lia).
    rw hm in h2.
    induction h2 as [|t r l1 l2 htr _ IH]; cbn; [reflexivity|].
    refine (fequal2 (fun x y => x :: y) _ IH).
    exact (sym (abstract_loc_sem g v _ _ FixShape.no_call (fun _ _ _ => eq_refl) t r _ _ htr (loc_node _ _ _ hl))).
  Qed.

  Lemma case_node k d sh (sf : shape_facts Σ d sh) e (nd : node_data d sh sf e) l :
    nth_error mfix k = Some d -> nth_error shapes k = Some sh -> #|l| = #|mfix| ->
    let m := S d.(rarg) + #|sh.(FixShape.fs_rest)| in
    interp g v (Eo m l e) (tCase sh.(FixShape.fs_ci) sh.(FixShape.fs_p) (tRel #|sh.(FixShape.fs_rest)|) sh.(FixShape.fs_brs)) ≡
    interp g v (branch_env g v mdecl (nd_cdecl _ _ _ _ nd) sh.(FixShape.fs_p).(puinst)
                  (map (interp g v (tenvn m γ e)) sh.(FixShape.fs_pars)) (nd_bs _ _ _ _ nd) (Eo m l e)) (nd_br _ _ _ _ nd).(bbody).
  Proof.
    intros hk hsh hl m. destruct nd as [idecl inds c cdecl br ob bs hd hwfp hpctx hps hpars hc hbr hbo hobm' hbsl hbs hx hci].
    cbn [nd_cdecl nd_bs nd_br].
    destruct (branch_obligation_inv _ _ _ _ _ _ _ _ _ _ _ _ hbo) as [hbl _].
    destruct (shape_rel _ _ _ sf (hrelm _ _ _ hk hsh)) as [_ [_ hsc]].
    rw interp_tCase hps hsc.
    have hd' : declared_inductive Σ sh.(FixShape.fs_ci).(ci_ind) mdecl idecl by (rw (sf_ci _ _ _ sf); exact hd).
    assert (hcv : interp g v (Eo m l e) (tRel #|sh.(FixShape.fs_rest)|) ≡ ctor_val idecl c bs).
    { cbn [interp]. refine (trans (tenvn_fix_lt _ _ _ _ _ _ _) hx). unfold m. lia. }
    refine (trans (case_select_rel Σ g hbranch v _ _ _ _ mdecl idecl c cdecl br bs _ _ hd' hc hbr hbl hbsl
                     (hrelind _ _ (proj2 hd)) hcv) _).
    exact (fequal (fun pv => interp g v (branch_env g v mdecl cdecl _ pv bs _) _) (pars_node d sh sf l e hl hpars)).
  Qed.

  Lemma ctx_env_nil E i : ctx_env 0 [] E i = E i.
  Proof. unfold ctx_env. cbn. now rw Nat.sub_0_r. Qed.

  (** The environment of a branch at a node, without induction hypotheses,
      against the one with the block's functions. *)
  Lemma branch_loc cdecl pu pv bs m l e :
    #|l| = #|mfix| ->
    LocRel (#|cdecl.(cstr_args)| + m) #|mfix| (branch_env g v mdecl cdecl pu pv bs (Eo m l e))
      (ctx_env 0 [] (branch_env g v mdecl cdecl pu pv bs (tenvn m γ e))).
  Proof.
    intros hl. set (nB := #|cdecl.(cstr_args)|). split.
    - intros i hi. rw ctx_env_nil. destruct (Nat.ltb_spec i nB) as [h|h].
      + refine (trans (branch_env_arg _ _ _ _ _ _ _ _ _ h) (sym (branch_env_arg _ _ _ _ _ _ _ _ _ h))).
      + replace i with (nB + (i - nB)) by lia.
        refine (trans (branch_env_shift _ _ _ _ _ _ _ _ _) (sym (trans (branch_env_shift _ _ _ _ _ _ _ _ _) _))).
        apply tenvn_fix_lt. lia.
    - intros i hi. rw ctx_env_nil Nat.add_0_r.
      have e1 := branch_env_shift g v mdecl cdecl pu pv bs (tenvn m γ e) (i - #|mfix| - nB).
      have e2 := branch_env_shift g v mdecl cdecl pu pv bs (Eo m l e) (i - nB).
      fold nB in e1, e2.
      replace (nB + (i - #|mfix| - nB)) with (i - #|mfix|) in e1 by lia.
      replace (nB + (i - nB)) with i in e2 by lia.
      refine (trans e1 (sym (trans e2 _))).
      have hrl : #|List.rev l| = #|mfix| by rw List.length_rev.
      refine (trans (tenvn_fix_ge m #|mfix| (List.rev l) γ e (i - nB) hrl ltac:(lia)) _).
      now replace (i - nB - #|mfix|) with (i - #|mfix| - nB) by lia.
  Qed.

  (** The nodes of the block, by definition. *)
  Lemma node_cases k e (Q : SProp) :
    fnodes g v γ mfix tm (k, e) ->
    (forall d sh, nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
       e ∈ dsetn g v (S d.(rarg) + #|sh.(FixShape.fs_rest)|) d.(dtype) γ -> Q) -> Q.
  Proof.
    intros ht hQ. destruct (fnodes_inv _ _ _ _ _ _ ht) as [hk [he]]. cbn in hk, he.
    destruct (nth_error mfix k) as [d|] eqn:hd; [|apply nth_error_None in hd; lia].
    destruct (ty_shape_of_def _ _ hd) as [sh hsh].
    unfold fdty in he. rw hd (tm_eq _ _ _ hd hsh) in he. exact (hQ d sh eq_refl hsh he).
  Qed.

  Lemma fstep_node k d sh e rec :
    nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
    fstep g v γ mfix tm tinner (k, e) rec =
    interp g v (Eo (S d.(rarg) + #|sh.(FixShape.fs_rest)|) (fvals g v γ mfix tm rec) e)
      (tCase sh.(FixShape.fs_ci) sh.(FixShape.fs_p) (tRel #|sh.(FixShape.fs_rest)|) sh.(FixShape.fs_brs)).
  Proof. intros hk hsh. unfold fstep, finner. cbn [fst snd]. rw (tm_eq _ _ _ hk hsh) (tinner_eq _ _ hsh). reflexivity. Qed.

  Lemma fconcl_node k d sh e :
    nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
    fconcl g v γ mfix tm (k, e) = interp g v (tenvn (S d.(rarg) + #|sh.(FixShape.fs_rest)|) γ e) sh.(FixShape.fs_core).
  Proof.
    intros hk hsh. have sf := ty_shape_facts _ _ _ hk hsh. unfold fconcl, fdty. cbn [fst snd].
    rw hk (tm_eq _ _ _ hk hsh) (strip_prods_concl _ _ _ _ (shape_strip _ _ sf)). reflexivity.
  Qed.

  Lemma tm_rel k : k < #|mfix| -> relprods (tm k) (fdty mfix k).
  Proof.
    intros hk. destruct (nth_error mfix k) as [d|] eqn:hd; [|apply nth_error_None in hd; lia].
    destruct (ty_shape_of_def _ _ hd) as [sh hsh]. unfold fdty. rw hd (tm_eq _ _ _ hd hsh). exact (hrelm _ _ _ hd hsh).
  Qed.

  Lemma tm_strip k : k < #|mfix| -> FixShape.strip_lambdas (tm k) (fdbody mfix k) = Some (tinner k).
  Proof.
    intros hk. destruct (nth_error mfix k) as [d|] eqn:hd; [|apply nth_error_None in hd; lia].
    destruct (ty_shape_of_def _ _ hd) as [sh hsh]. have sf := ty_shape_facts _ _ _ hd hsh.
    unfold fdbody. rw hd (tm_eq _ _ _ hd hsh) (tinner_eq _ _ hsh). exact (sf_body _ _ _ sf).
  Qed.

  (** ** Blocks over a family without recursive arguments *)

  Section NonRec.
  Context (hnorec : forall j idecl c cdecl q dd Δd ind' u' args' s',
    nth_error mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) c = Some cdecl ->
    nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
    FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = kn -> False).

  (** At a node, the match is the obligation of the constructor's branch,
      which has no induction hypotheses, whatever the block's functions. *)
  Lemma var_node k d sh e :
    nth_error mfix k = Some d -> nth_error shapes k = Some sh ->
    let m := S d.(rarg) + #|sh.(FixShape.fs_rest)| in
    e ∈ dsetn g v m d.(dtype) γ ->
    exS ZFSet (fun y => y ∈ interp g v (tenvn m γ e) sh.(FixShape.fs_core) ∧
      forall l, #|l| = #|mfix| ->
        interp g v (Eo m l e)
          (tCase sh.(FixShape.fs_ci) sh.(FixShape.fs_p) (tRel #|sh.(FixShape.fs_rest)|) sh.(FixShape.fs_brs)) ≡ y).
  Proof.
    intros hk hsh m he. have sf := ty_shape_facts _ _ _ hk hsh.
    have hmd := ty_sf_mdecl _ _ _ sf hsh.
    apply (node_dec k d sh sf e _ hk hsh (dsetn_dsetp g v _ _ _ _ he)). intros nd.
    have hcase := fun l hl => case_node k d sh sf e nd l hk hsh hl.
    destruct nd as [idecl inds c cdecl br ob bs hd hwfp hpctx hps hpars hc hbr hbo hobm' hbsl hbs hx hci].
    cbn [nd_cdecl nd_bs nd_br] in hcase.
    destruct (branch_obligation_inv _ _ _ _ _ _ _ _ _ _ _ _ hbo) as [hbl [ihs [t [hihs [habs ->]]]]].
    destruct ihs as [|e0 ihs].
    2:{ destruct (ih_entries_spec _ _ _ _ _ _ _ _ hihs 0 e0 eq_refl)
          as [q dd decl Δd ind0 u0' args0 s0 Δ i' u' args' sI k' sh' hdd hdecl hass hdec hkn' _ _ _ _ _].
        destruct (hnorec _ _ _ _ _ _ _ _ _ _ _ (proj2 hd) hc hdd hass hdec (eq_sym hkn')). }
    set (pv := map (interp g v (tenvn m γ e)) sh.(FixShape.fs_pars)).
    set (BE := branch_env g v mdecl cdecl sh.(FixShape.fs_p).(puinst) pv bs (tenvn m γ e)).
    exists (interp g v (ctx_env 0 [] BE) t). split.
    - have hon := ob_at_node Σ g hg hctor hclosed v γ d sh sf idecl inds c cdecl br [] t e bs [].
      cbv zeta in hon. rw hmd in hon.
      destruct (shape_rel _ _ _ sf (hrelm _ _ _ hk hsh)) as [_ [_ hsc]].
      have hres := hon hd hc hwfp hpctx hbl hobm' (dsetn_dsetp g v _ _ _ _ he) hbsl hbs hx hci eq_refl ttS.
      rw hsc in hres. exact hres.
    - intros l hl. refine (trans (hcase l hl) _).
      have hm : #|sh.(FixShape.fs_rest)| + #|sh.(FixShape.fs_tele)| = m
        by (unfold m; rw (shape_tele_length _ _ sf); lia).
      rw hm in habs.
      exact (sym (abstract_loc_sem g v _ _ _ (fun k k' stk => branch_call_nil _ _ _ _ _ k k' stk) _ _ _ _ habs
                    (branch_loc cdecl _ pv bs m l e hl))).
  Qed.

  (** A block into types over a family without recursive arguments has a
      unique solution: at each node, the obligation of the branch the
      match takes. *)
  Theorem fix_ok_type_nonrec :
    (forall k, k < #|mfix| -> headok g v γ (fdty mfix k)) ->
    (forall l, #|l| = #|mfix| ->
      (forall k, k < #|mfix| -> nth k l ∅ ∈ interp g v γ (fdty mfix k)) ->
      forall k, k < #|mfix| ->
        interp g v (ctx_env #|mfix| (List.rev l) γ) (fdbody mfix k) ∈ interp g v γ (fdty mfix k)) ->
    exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v γ mfix) (fix_bods g v γ mfix))).
  Proof.
    intros hok hbody.
    apply (fix_sol_rec g v γ mfix tm tinner (fun _ _ => FalseS)); [| | |exact tm_rel|exact tm_strip|exact hok|exact hbody].
    - intros P hP t ht. apply hP; [exact ht|]. intros c [].
    - intros [k e] rec rec' ht _. apply (node_cases k e _ ht). intros d sh hk hsh he.
      rw !(fstep_node _ _ _ _ _ hk hsh).
      destruct (var_node k d sh e hk hsh he) as [y [_ hy]].
      exact (trans (hy _ (length_fvals _ _ _ _ _ _)) (sym (hy _ (length_fvals _ _ _ _ _ _)))).
    - intros [k e] rec ht _. apply (node_cases k e _ ht). intros d sh hk hsh he.
      rw (fstep_node _ _ _ _ _ hk hsh) (fconcl_node _ _ _ _ hk hsh).
      destruct (var_node k d sh e hk hsh he) as [y [hy1 hy]].
      exact (transpS (fun z => z ∈ _) (sym (hy _ (length_fvals _ _ _ _ _ _))) hy1).
  Qed.
  End NonRec.
End FixType.
End ModelFixType.
