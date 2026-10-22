(* Distributed under the terms of the MIT license. *)
(** * LazyReflect.v — reflection of the IL calculus into [red1t] (WP-D1)

    il2's [TransRed.v] ([red1_trans], [ired_trans]) and [TransSN.sn_cred]
    restated on Rocq4All's erased syntax.  The IL image of an [Ast.term]
    is the lazy front end's translation [LazyFront.trans_at]; the calculus
    runs on its [strip], which is the strict translation ([strip_tr]).  The
    source-side reduction is C1's [TemplateRed.red1t], open in the de Bruijn
    context [Γ]: a free [tRel k] at depth [d] is the hypothesis atom
    [AHyp (k - d)], whose δ step is [rt_rel] (il2's [TransOpen] is not
    needed).

    Results (Section [Reflect], under [front_hyps], WP-D2's obligation):
    - [red1_trans] / [red1_trans_gen]: every [cred F] step of the code of
      [t] is the image of a [red1t] step [t → u], and [u] keeps the
      invariant ([rfrag] and the leaves in the tables);
    - [ired_trans]: many steps;
    - [sn_cred] / [sn_cred_code]: [Acc] of [t] for [red1t] (WP-C3's
      [acc_red1t]) gives [Acc (cred F)] of the code, as
      [ILLazyTerm.eval_halts] consumes it;
    - [head_normal_transfer] / [head_normal_no_head_step]: if the code is
      head normal ([iwhnf_head]) then [t] has no [red1t] head redex
      ([head_step]: every head rule of [red1t] but [rt_cofix_proj]).

    The source terms are restricted to the syntactic fragment [rfrag]: no
    cast, [tVar], [tEvar], primitive or array, [mkApps]-normal spines, and
    every case [case_ready] (inductive declared, predicate and branch
    contexts buildable), each true on erasures of typed terms.  Frozen
    cases (irrelevant inductive) are shown neutral by [fh_ind_inj]: the
    frozen alias [(ind, true)] is never a constructor's [cr_ind]; inert
    cofixpoints by the atom [ACofix] having no δ body; FixRel is matched
    by [tred_fix_relevance] through [itele_binder_ts]. *)

From Stdlib Require Import List Arith Lia Bool Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast TemplateBasicAst AstUtils.
From IL2 Require Import IL ILRed.
From IL2 Require ILDecode.
From MetaRocq.Lazy Require Import LazyIndex LazyFront TemplateRed LazyAstLemmas.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

Create Rewrite HintDb tr.
Create Rewrite HintDb lv.

Lemma Forall_concat_map_inv {A B} (P : B -> Prop) (g : A -> list B) l :
  Forall P (concat (map g l)) -> Forall (fun x => Forall P (g x)) l.
Proof. induction l; cbn; intros H; constructor; apply Forall_app in H; tauto. Qed.

Lemma Forall_concat_map_intro {A B} (P : B -> Prop) (g : A -> list B) l :
  Forall (fun x => Forall P (g x)) l -> Forall P (concat (map g l)).
Proof. induction 1; cbn; [constructor|]. apply List.Forall_app. auto. Qed.

Lemma Forall_map_intro {A B} (P : B -> Prop) (f : A -> B) l : Forall (fun x => P (f x)) l -> Forall P (map f l).
Proof. induction 1; cbn; constructor; auto. Qed.

Lemma Forall_map_inv {A B} (P : B -> Prop) (f : A -> B) l : Forall P (map f l) -> Forall (fun x => P (f x)) l.
Proof. induction l; cbn; intros H; inversion H; constructor; auto. Qed.

Definition is_some {A} (o : option A) : bool := match o with Some _ => true | None => false end.

(** ** 1. Unfolding equations of the front end's recursive functions *)

Definition names_ctxs (brs : list (T.branch T.term)) : list (list (aname * option il)) :=
  map (fun br => map (fun na => (na, None)) br.(T.bcontext)) brs.

Definition case_ctxs (Σ : E.global_declarations) (tb : tables) (lvl : nat) ci (p : T.predicate T.term) brs
  : list (list (aname * option il)) :=
  match case_view Σ ci p brs with
  | Some ctxs =>
      match lvl with
      | 0 => names_ctxs brs
      | S l => map (ctx_trans (trans_at Σ tb l strict_policy) (#|p.(T.pparams)| + #|case_indices p|)) ctxs
      end
  | None => names_ctxs brs
  end.

Definition case_pars (f : T.term -> il) (p : T.predicate T.term) : list il :=
  map f p.(T.pparams) ++ match p.(T.pinvert) with Some l => map f l | None => [] end.




Section Eqs.
Variables (Σ : E.global_declarations) (tb : tables) (lvl : nat) (π : policy).
Local Abbreviation tr := (trans_at Σ tb lvl π).

Lemma tr_rel d k : tr d (tRel k) = if Nat.ltb k d then Irel k else Iatom (tb_atom tb (AHyp (k - d))).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_sort d s : tr d (tSort s) = Iatom (tb_atom tb (ASort s)).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_cast d t k v : tr d (tCast t k v) = tr d t.
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_prod d na A B : tr d (tProd na A B) = Iprod na (tr d A) (tr (S d) B).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_lam d na A b : tr d (tLambda na A b) = Ilam na (tr d A) (tr (S d) b).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_let d na b A t : tr d (tLetIn na b A t) = Ilet na (delay π b (tr d b)) (tr d A) (tr (S d) t).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_app d f args : tr d (tApp f args) = mkIApps (tr d f) (map (fun a => delay π a (tr d a)) args).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_const d c u : tr d (tConst c u) = Iatom (tb_atom tb (AConst c u)).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_ind d i u : tr d (tInd i u) = Iatom (tb_atom tb (AInd i u)).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_ctor d i k u : tr d (tConstruct i k u) = Ictor (tb_ctor tb i k u).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_case d ci p c brs : tr d (tCase ci p c brs) =
  Icase (cinfo_of tb ci p (is_frozen (case_view Σ ci p brs))) (case_pars (tr d) p)
        (tr (#|p.(T.pcontext)| + d) p.(T.preturn)) (tr d c)
        (combine (case_ctxs Σ tb lvl ci p brs) (map (fun br => tr (#|br.(T.bcontext)| + d) br.(T.bbody)) brs)).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_proj d p c : tr d (tProj p c) = Iproj (tb_proj tb p) (tr d c).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_fix d mfix i : tr d (tFix mfix i) =
  Ifix (map (fun df => (df.(B.dname), tr d df.(B.dtype), df.(B.rarg), tr (#|mfix| + d) df.(B.dbody))) mfix) i.
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_cofix d mfix i : tr d (tCoFix mfix i) =
  mkIApps (Iatom (tb_atom tb (ACofix (cofix_meta mfix) i)))
    (concat (map (fun df => [delay π df.(B.dtype) (tr d df.(B.dtype));
                             hole_lams #|mfix| df.(B.dname) (Iatom (tb_atom tb AHole))
                               (tr (#|mfix| + d) df.(B.dbody))]) mfix)).
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_var d id : tr d (tVar id) = Iatom gidx_first.
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_evar d ev args : tr d (tEvar ev args) = Iatom gidx_first.
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_int d i : tr d (tInt i) = Iatom gidx_first.
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_float d f : tr d (tFloat f) = Iatom gidx_first.
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_string d s : tr d (tString s) = Iatom gidx_first.
Proof. destruct lvl; reflexivity. Qed.
Lemma tr_array d u arr def ty : tr d (tArray u arr def ty) = Iatom gidx_first.
Proof. destruct lvl; reflexivity. Qed.
End Eqs.

#[global] Hint Rewrite tr_rel tr_sort tr_cast tr_prod tr_lam tr_let tr_app tr_const tr_ind tr_ctor
  tr_case tr_proj tr_fix tr_cofix tr_var tr_evar tr_int tr_float tr_string tr_array : tr.

Definition case_leaves (Σ : E.global_declarations) (lvl : nat) ci (p : T.predicate T.term) brs : list leaf :=
  match case_view Σ ci p brs with
  | Some ctxs =>
      match lvl with
      | 0 => [Lbad]
      | S l => concat (map (ctx_leaves (leaves_at l Σ) (#|p.(T.pparams)| + #|case_indices p|)) ctxs)
      end
  | None => []
  end.

Section LEqs.
Variables (Σ : E.global_declarations) (lvl : nat).
Local Abbreviation lv := (leaves_at lvl Σ).

Lemma lv_rel d k : lv d (tRel k) = if Nat.ltb k d then [] else [Latom (AHyp (k - d))].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_sort d s : lv d (tSort s) = [Latom (ASort s)].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_cast d t k v : lv d (tCast t k v) = lv d t.
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_prod d na A B : lv d (tProd na A B) = lv d A ++ lv (S d) B.
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_lam d na A b : lv d (tLambda na A b) = lv d A ++ lv (S d) b.
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_let d na b A t : lv d (tLetIn na b A t) = lv d b ++ lv d A ++ lv (S d) t.
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_app d f args : lv d (tApp f args) = lv d f ++ concat (map (lv d) args).
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_const d c u : lv d (tConst c u) = [Latom (AConst c u)].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_ind d i u : lv d (tInd i u) = [Latom (AInd i u)].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_ctor d i k u : lv d (tConstruct i k u) = [Lctor i k u; Lind i false].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_case d ci p c brs : lv d (tCase ci p c brs) =
  Lind ci.(ci_ind) (is_frozen (case_view Σ ci p brs)) :: Linst p.(T.puinst) (ninv p) ::
  concat (map (lv d) p.(T.pparams)) ++
  match p.(T.pinvert) with Some l => concat (map (lv d) l) | None => [] end ++
  lv (#|p.(T.pcontext)| + d) p.(T.preturn) ++ lv d c ++
  concat (map (fun br => lv (#|br.(T.bcontext)| + d) br.(T.bbody)) brs) ++
  case_leaves Σ lvl ci p brs.
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_proj d p c : lv d (tProj p c) = Lproj p :: Lind p.(proj_ind) false :: lv d c.
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_fix d mfix i : lv d (tFix mfix i) =
  concat (map (fun df => lv d df.(B.dtype) ++ lv (#|mfix| + d) df.(B.dbody)) mfix).
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_cofix d mfix i : lv d (tCoFix mfix i) =
  Latom (ACofix (cofix_meta mfix) i) :: Latom AHole ::
      map (fun j => Latom (ACofix (cofix_meta mfix) j)) (seq 0 #|mfix|) ++
  concat (map (fun df => lv d df.(B.dtype) ++ lv (#|mfix| + d) df.(B.dbody)) mfix).
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_var d id : lv d (tVar id) = [Lbad].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_evar d ev args : lv d (tEvar ev args) = [Lbad].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_int d i : lv d (tInt i) = [Lbad].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_float d f : lv d (tFloat f) = [Lbad].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_string d s : lv d (tString s) = [Lbad].
Proof. destruct lvl; reflexivity. Qed.
Lemma lv_array d u arr def ty : lv d (tArray u arr def ty) = [Lbad].
Proof. destruct lvl; reflexivity. Qed.
End LEqs.

#[global] Hint Rewrite lv_rel lv_sort lv_cast lv_prod lv_lam lv_let lv_app lv_const lv_ind lv_ctor
  lv_case lv_proj lv_fix lv_cofix lv_var lv_evar lv_int lv_float lv_string lv_array : lv.

(** ** 2. Laziness markers: the calculus sees the strict translation *)

Lemma combine_map {A B C D} (f : A -> C) (g : B -> D) (l1 : list A) (l2 : list B) :
  map (fun x => (f (fst x), g (snd x))) (combine l1 l2) = combine (map f l1) (map g l2).
Proof. revert l2; induction l1 as [|a l1 IH]; intros [|b l2]; cbn; f_equal; auto. Qed.

Definition strip_ctx (ctx : list (aname * option il)) : list (aname * option il) :=
  map (fun d => (fst d, option_map strip (snd d))) ctx.

Lemma strip_delay π a p : strip (delay π a p) = strip p.
Proof. unfold delay. destruct (π a); reflexivity. Qed.

Lemma strip_hole_lams k na h b : strip (hole_lams k na h b) = hole_lams k na (strip h) (strip b).
Proof. induction k; cbn; congruence. Qed.

Lemma ctx_trans_strip (f g : nat -> T.term -> il) np ctx :
  (forall d t, strip (f d t) = g d t) -> strip_ctx (ctx_trans f np ctx) = ctx_trans g np ctx.
Proof.
  intros H. induction ctx as [|[na [b|]] ctx IH]; cbn; [reflexivity| |]; unfold strip_ctx in *; cbn; f_equal; auto.
  now rewrite H.
Qed.

Lemma strip_names_ctxs brs : map strip_ctx (names_ctxs brs) = names_ctxs brs.
Proof. unfold names_ctxs, strip_ctx. rewrite map_map. apply map_ext. intros br. now rewrite map_map. Qed.

Lemma strip_case_pars (f g : T.term -> il) p :
  (forall l, T.pinvert p = Some l -> Forall (fun x => strip (f x) = g x) l) ->
  Forall (fun x => strip (f x) = g x) (T.pparams p) ->
  map strip (case_pars f p) = case_pars g p.
Proof.
  intros Hi Hp. unfold case_pars. rewrite map_app, map_map. f_equal; [now apply map_ext_Forall|].
  destruct (T.pinvert p) as [l|]; [|reflexivity]. rewrite map_map. now apply map_ext_Forall, Hi.
Qed.

Ltac strip_cbn := cbn [B.dname B.dtype B.dbody B.rarg fst snd strip delay strict_policy] in *.

Lemma strip_tr : forall lvl Σ tb π t d, strip (trans_at Σ tb lvl π d t) = trans_at Σ tb lvl strict_policy d t.
Proof.
  induction lvl as [|l IHl]; intros Σ tb π t; induction t using ast_ind; intros d;
    autorewrite with tr; cbn [strip]; rewrite ?strip_delay, ?strip_mkIApps.
  all: try solve [f_equal; auto].
  all: try solve [destruct (Nat.ltb n d); reflexivity].
  all: try solve [f_equal; [auto|rewrite !map_map; apply map_ext_Forall; fmp; rewrite strip_delay; auto]].
  all: match goal with
  | |- Icase _ _ _ _ _ = _ =>
       f_equal; [apply strip_case_pars; [intros ? E; eapply Forall_mp; [eauto|]; intros; auto|fmp; auto]|auto|auto|];
       change (fun br : list (aname * option il) * il => (map (fun d => (fst d, option_map strip (snd d))) (fst br), strip (snd br)))
         with (fun br : list (aname * option il) * il => (strip_ctx (fst br), strip (snd br)));
       rewrite combine_map; f_equal;
       [|rewrite map_map; apply map_ext_Forall; fmp; auto];
       unfold case_ctxs; destruct (case_view Σ ci p brs); try apply strip_names_ctxs;
       rewrite map_map; apply map_ext; intros ctx; apply ctx_trans_strip; intros; apply IHl
  | |- Ifix _ _ = _ =>
       f_equal; rewrite map_map; apply map_ext_Forall; fmp; destruct Hx as [H1 H2]; cbn -[trans_at]; now rewrite H1, H2
  | |- mkIApps _ _ = _ =>
       f_equal; rewrite concat_map, map_map; f_equal; apply map_ext_Forall; fmp; destruct Hx as [H1 H2]; cbn -[trans_at];
       rewrite strip_delay, strip_hole_lams, H1, H2; reflexivity
  end.
Qed.

(** ** 3. A case's view depends on the shape of the case only *)

Local Notation "'let*' x ':=' a 'in' b" :=
  (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

Fixpoint cv_go (md : E.mutual_inductive_body) (id : E.one_inductive_body) (ind : inductive) (u : Instance.t)
    (pars : list T.term) (k : nat) (brs : list (T.branch T.term)) : option (list (list (aname * option T.term))) :=
  match brs with
  | [] => Some []
  | br :: brs' =>
      let* cd := nth_error id.(E.ind_ctors) k in
      let* fields := lz_fields_context ind u md cd pars br.(T.bcontext) in
      let* rest := cv_go md id ind u pars (S k) brs' in
      Some (map (fun d => (d.(B.decl_name), d.(B.decl_body))) fields :: rest)
  end.

Lemma case_view_go Σ ci p brs : case_view Σ ci p brs =
  match lz_inductive Σ ci.(ci_ind) with
  | Some (md, id) =>
      match id.(E.ind_relevance) with
      | Relevant => cv_go md id ci.(ci_ind) p.(T.puinst) (lz_param_rels #|p.(T.pparams)| #|case_indices p|) 0 brs
      | Irrelevant => None
      end
  | None => None
  end.
Proof.
  unfold case_view. destruct (lz_inductive Σ (ci_ind ci)) as [[md id]|]; [|reflexivity].
  destruct (E.ind_relevance id); [|reflexivity]. cbv zeta. generalize 0.
  induction brs as [|br brs IH]; intros k; [reflexivity|]. cbn - [lz_fields_context].
  destruct (nth_error _ k); [|reflexivity]. destruct (lz_fields_context _ _ _ _ _ _); [|reflexivity].
  rewrite IH. reflexivity.
Qed.

Lemma cv_go_ext md id ind u pars k brs brs' : map T.bcontext brs = map T.bcontext brs' ->
  cv_go md id ind u pars k brs = cv_go md id ind u pars k brs'.
Proof.
  revert k brs'; induction brs as [|br brs IH]; intros k [|br' brs'] E; cbn in E; try discriminate; [reflexivity|].
  injection E as E1 E2. cbn. rewrite E1, (IH (S k) brs' E2). reflexivity.
Qed.

Lemma length_case_indices p : #|case_indices p| = match ninv p with Some n => n | None => 0 end.
Proof. unfold case_indices, ninv. destruct (T.pinvert p); reflexivity. Qed.

Lemma case_view_ext Σ ci p p' brs brs' :
  T.puinst p = T.puinst p' -> #|T.pparams p| = #|T.pparams p'| -> ninv p = ninv p' ->
  map T.bcontext brs = map T.bcontext brs' ->
  case_view Σ ci p brs = case_view Σ ci p' brs'.
Proof.
  intros Hu Hp Hi Hb. rewrite !case_view_go, !length_case_indices, Hu, Hp, Hi.
  destruct (lz_inductive Σ (ci_ind ci)) as [[md id]|]; [|reflexivity].
  destruct (E.ind_relevance id); [|reflexivity]. now apply cv_go_ext.
Qed.

Lemma map_bcontext_map_branches (f : nat -> T.term -> T.term) k (brs : list (T.branch T.term)) :
  map T.bcontext (map_branches_k f k brs) = map T.bcontext brs.
Proof. rewrite map_map. apply map_ext. intros []; reflexivity. Qed.

Lemma map_bcontext_map_branch (f : T.term -> T.term) (brs : list (T.branch T.term)) :
  map T.bcontext (map (map_branch f) brs) = map T.bcontext brs.
Proof. rewrite map_map. apply map_ext. intros []; reflexivity. Qed.

Lemma ninv_map_predicate u (f g : T.term -> T.term) (p : T.predicate T.term) : ninv (map_predicate u f g p) = ninv p.
Proof. unfold ninv. destruct p as [? ? ? ? []]; cbn; rewrite ?length_map; reflexivity. Qed.

Lemma case_view_map Σ ci (f g : T.term -> T.term) k brs (h : nat -> T.term -> T.term) p :
  case_view Σ ci (map_predicate id f g p) (map_branches_k h k brs) = case_view Σ ci p brs.
Proof.
  apply case_view_ext; cbn; rewrite ?length_map; auto using ninv_map_predicate, map_bcontext_map_branches.
Qed.

Lemma tred_context_names_len names Γ Δ :
  tred_context_names names Γ = Some Δ -> #|Δ| = #|names|.
Proof.
  revert Γ Δ; induction names as [|na names IH]; intros [|d Γ] Δ; cbn; try discriminate.
  - now intros [= <-].
  - destruct (tred_context_names names Γ) eqn:E; cbn; [|discriminate]. intros [= <-]. cbn. f_equal. eauto.
Qed.

Lemma cv_go_lengths md id ind u pars k brs ctxs : cv_go md id ind u pars k brs = Some ctxs ->
  Forall2 (fun ctx br => #|ctx| = #|T.bcontext br|) ctxs brs.
Proof.
  revert k ctxs; induction brs as [|br brs IH]; intros k ctxs; cbn.
  - intros [= <-]. constructor.
  - destruct (nth_error _ k); [|discriminate].
    destruct (lz_fields_context _ _ _ _ _ _) eqn:Ef; [|discriminate].
    destruct (cv_go _ _ _ _ _ _ brs) eqn:Er; [|discriminate]. intros [= <-]. constructor; [|eauto].
    rewrite length_map. unfold lz_fields_context, tred_branch_context in Ef.
    destruct (tred_parameter_values _ _ _); [|discriminate]. now apply tred_context_names_len in Ef.
Qed.

Lemma case_view_lengths Σ ci p brs ctxs : case_view Σ ci p brs = Some ctxs ->
  Forall2 (fun ctx br => #|ctx| = #|T.bcontext br|) ctxs brs.
Proof.
  rewrite case_view_go. destruct (lz_inductive _ _) as [[md id]|]; [|discriminate].
  destruct (E.ind_relevance id); [|discriminate]. apply cv_go_lengths.
Qed.

Lemma case_ctxs_lengths Σ tb lvl ci p brs :
  Forall2 (fun ctx br => #|ctx| = #|T.bcontext br|) (case_ctxs Σ tb lvl ci p brs) brs.
Proof.
  assert (Hn : Forall2 (fun ctx br => #|ctx| = #|T.bcontext br|) (names_ctxs brs) brs).
  { unfold names_ctxs. induction brs; constructor; auto. now rewrite length_map. }
  unfold case_ctxs. destruct (case_view Σ ci p brs) eqn:E; [|exact Hn]. destruct lvl; [exact Hn|].
  apply case_view_lengths in E. clear Hn. induction E; constructor; auto.
  unfold ctx_trans. rewrite <- H. clear. induction x as [|[? ?] ?]; cbn; congruence.
Qed.

(** ** 4. The strict translation at depth [d] is IL-closed at [d] *)

Lemma length_case_pars f p : #|case_pars f p| = #|T.pparams p| + #|case_indices p|.
Proof. unfold case_pars, case_indices. destruct (T.pinvert p); rewrite length_app, !length_map; cbn; lia. Qed.


Lemma ctx_trans_length (f : nat -> T.term -> il) np ctx : #|ctx_trans f np ctx| = #|ctx|.
Proof. unfold ctx_trans. induction ctx as [|[? ?] ?]; cbn; congruence. Qed.

Lemma ctx_trans_closed (f : nat -> T.term -> il) np ctx :
  (forall d t, iclosed d (f d t) = true) -> ictx_closed np (map snd (ctx_trans f np ctx)) = true.
Proof.
  intros H. pose proof (ctx_trans_length f np) as HL. unfold ctx_trans in *.
  induction ctx as [|[na [b|]] ctx IH]; cbn; auto.
  rewrite IH, length_map, HL, H. reflexivity.
Qed.

Lemma forallb_combine_brs (C : list (list (aname * option il))) (brs : list (T.branch T.term)) g np d :
  Forall2 (fun ctx br => #|ctx| = #|T.bcontext br|) C brs ->
  Forall (fun ctx => ictx_closed np (map snd ctx) = true) C ->
  Forall (fun br => iclosed (#|T.bcontext br| + d) (g br) = true) brs ->
  forallb (fun br =>
    (fix ctxc (ctx : list (aname * option il)) : bool :=
       match ctx with
       | [] => true
       | (_, None) :: ctx' => ctxc ctx'
       | (_, Some b) :: ctx' => ctxc ctx' && iclosed (length ctx' + np) b
       end) (fst br) && iclosed (length (fst br) + d) (snd br))
    (combine C (map g brs)) = true.
Proof.
  induction 1; intros HC Hb; cbn; [reflexivity|]. inversion HC; inversion Hb; subst.
  rewrite ctxc_ictx_closed, H, H3, H7. cbn. auto.
Qed.

Lemma forallb_concat_map {A B} (f : B -> bool) (g : A -> list B) l :
  forallb f (concat (map g l)) = forallb (fun x => forallb f (g x)) l.
Proof. induction l; cbn; [reflexivity|]. now rewrite forallb_app, IHl. Qed.

Lemma iclosed_hole_lams k na h b d : iclosed d h = true -> iclosed d (hole_lams k na h b) = iclosed (k + d) b.
Proof.
  revert d; induction k; intros d Hh; cbn; [reflexivity|]. rewrite Hh. cbn.
  rewrite IHk by (eapply iclosed_up; [|exact Hh]; lia). f_equal. lia.
Qed.

Lemma ctx_names_closed np (brs : list (T.branch T.term)) :
  Forall (fun ctx => ictx_closed np (map snd ctx) = true) (names_ctxs brs).
Proof.
  unfold names_ctxs. induction brs as [|br brs IH]; constructor; auto.
  generalize (T.bcontext br). induction l; cbn; auto.
Qed.

Lemma iclosed_tr : forall lvl Σ tb t d, iclosed d (trans_at Σ tb lvl strict_policy d t) = true.
Proof.
  induction lvl as [|l IHl]; intros Σ tb t; induction t using ast_ind; intros d;
    autorewrite with tr; cbn [iclosed delay strict_policy]; rewrite ?iclosed_mkIApps; auto.
  all: try solve [destruct (Nat.ltb_spec n d); cbn; auto; apply Nat.ltb_lt; lia].
  all: try solve [rewrite ?andb_true_iff; auto].
  all: try solve [rewrite IHt; cbn; rewrite forallb_map, forallb_forall; intros x Hx;
                  eapply Forall_forall in H; eauto].
  all: try solve [rewrite forallb_forall; intros x Hx; apply in_map_iff in Hx as (y & <- & Hy);
                  eapply Forall_forall in H; eauto; destruct H as [H1 H2]; cbn; rewrite H1, length_map, H2; reflexivity].
  all: match goal with
  | |- iclosed _ (Iatom _) && _ = true =>
      cbn; rewrite forallb_concat_map, forallb_forall; intros x Hx; eapply Forall_forall in H; eauto;
      destruct H as [H1 H2]; cbn; rewrite H1, iclosed_hole_lams, H2; reflexivity
  | |- _ =>
      rewrite !andb_true_iff; repeat split; auto;
      [unfold case_pars; rewrite forallb_app; apply andb_true_intro; split;
         [rewrite forallb_map, forallb_forall; intros x Hx; eapply Forall_forall in H; eauto
         |destruct (T.pinvert p) eqn:E; [rewrite forallb_map, forallb_forall; intros x Hx; eapply Forall_forall in H0; eauto|reflexivity]]
      |apply forallb_combine_brs;
        [apply case_ctxs_lengths
        |unfold case_ctxs; destruct (case_view Σ ci p brs); try apply ctx_names_closed;
         apply Forall_forall; intros ctx Hctx; apply in_map_iff in Hctx as (c0 & <- & _); rewrite length_case_pars; apply ctx_trans_closed; intros; apply IHl
        |apply Forall_forall; intros br Hbr; eapply Forall_forall in H1; eauto]]
  end.
Qed.


(** ** 5. The translation under lifting *)

Lemma cinfo_of_map tb ci (f g : T.term -> T.term) p fr : cinfo_of tb ci (map_predicate id f g p) fr = cinfo_of tb ci p fr.
Proof. unfold cinfo_of. rewrite ninv_map_predicate. reflexivity. Qed.

Lemma case_indices_map (f g : T.term -> T.term) p : #|case_indices (map_predicate id f g p)| = #|case_indices p|.
Proof. unfold case_indices. destruct p as [? ? ? ? []]; cbn; rewrite ?length_map; reflexivity. Qed.

Lemma names_ctxs_map (h : nat -> T.term -> T.term) k brs : names_ctxs (map_branches_k h k brs) = names_ctxs brs.
Proof. unfold names_ctxs. rewrite map_map. apply map_ext. intros []; reflexivity. Qed.

Lemma case_ctxs_map Σ tb lvl ci (f g : T.term -> T.term) (h : nat -> T.term -> T.term) k p brs :
  case_ctxs Σ tb lvl ci (map_predicate id f g p) (map_branches_k h k brs) = case_ctxs Σ tb lvl ci p brs.
Proof.
  unfold case_ctxs. rewrite case_view_map, names_ctxs_map, case_indices_map. cbn. rewrite length_map. reflexivity.
Qed.

Lemma forallb_combine_inv (C : list (list (aname * option il))) (brs : list (T.branch T.term)) g (P : _ -> bool) c :
  Forall2 (fun ctx br => #|ctx| = #|T.bcontext br|) C brs ->
  forallb (fun br => P (fst br) && iclosed (length (fst br) + c) (snd br)) (combine C (map g brs)) = true ->
  Forall (fun br => iclosed (#|T.bcontext br| + c) (g br) = true) brs.
Proof.
  induction 1; cbn; [constructor|]. intros Hb. apply andb_prop in Hb as [Hb Hr]. apply andb_prop in Hb as [_ Hb].
  constructor; [now rewrite <- H|auto].
Qed.

Definition trv (tb : tables) (d j : nat) : il := if Nat.ltb j d then Irel j else Iatom (tb_atom tb (AHyp (j - d))).
Definition lvar (n k j : nat) : nat := if Nat.leb k j then n + j else j.

Definition lift_ok tb c n k d1 d2 : Prop :=
  forall j, j < c \/ d2 <= j -> trv tb d1 (lvar n k j) = trv tb d2 j.

Definition ishift (t : il) : il := match t with Irel y => Irel (S y) | t => t end.

Lemma trv_S tb d x : trv tb (S d) (S x) = ishift (trv tb d x).
Proof. unfold trv. destruct (Nat.ltb_spec (S x) (S d)), (Nat.ltb_spec x d); cbn; try lia; reflexivity. Qed.

Lemma lvar_S n k j : lvar n (S k) (S j) = S (lvar n k j).
Proof. unfold lvar. cbn [Nat.leb]. destruct (Nat.leb k j); lia. Qed.

Lemma lift_ok_S tb c n k d1 d2 : lift_ok tb c n k d1 d2 -> lift_ok tb (S c) n (S k) (S d1) (S d2).
Proof.
  unfold lift_ok. intros H [|j] Hj.
  - reflexivity.
  - rewrite lvar_S, !trv_S. f_equal. apply H. lia.
Qed.

Lemma lift_ok_plus tb m c n k d1 d2 : lift_ok tb c n k d1 d2 -> lift_ok tb (m + c) n (m + k) (m + d1) (m + d2).
Proof. induction m; cbn; auto. intros H. apply lift_ok_S. auto. Qed.

Lemma cofix_meta_map (f g : T.term -> T.term) mfix : cofix_meta (map (map_def f g) mfix) = cofix_meta mfix.
Proof. unfold cofix_meta. rewrite map_map. reflexivity. Qed.

Lemma iclosed_case_inv c ci pars pr sc brs : iclosed c (Icase ci pars pr sc brs) = true ->
  forallb (iclosed c) pars = true /\ iclosed (#|ci_pnames ci| + c) pr = true /\ iclosed c sc = true /\
  forallb (fun br =>
    (fix ctxc (ctx : list (aname * option il)) : bool :=
       match ctx with
       | [] => true
       | (_, None) :: ctx' => ctxc ctx'
       | (_, Some b) :: ctx' => ctxc ctx' && iclosed (length ctx' + length pars) b
       end) (fst br) && iclosed (length (fst br) + c) (snd br)) brs = true.
Proof. cbn. intros H. bsplit. auto. Qed.

Section Lift.
Variables (Σ : E.global_declarations) (tb : tables) (lvl : nat).
Local Abbreviation ts := (trans_at Σ tb lvl strict_policy).

Lemma tr_lift : forall t c n k d1 d2, iclosed c (ts d2 t) = true -> lift_ok tb c n k d1 d2 ->
  ts d1 (lift n k t) = ts d2 t.
Proof.
  induction t using ast_ind; intros c0 n0 k0 d1 d2 Hc Hok; cbn [lift]; autorewrite with tr in *;
    cbn [iclosed delay strict_policy] in Hc |- *; rewrite ?iclosed_mkIApps, ?forallb_map in Hc; bsplit; fall.
  all: try reflexivity.
  - unfold lift_ok in Hok. specialize (Hok n). unfold trv, lvar in Hok. rewrite Hok; [reflexivity|].
    destruct (Nat.ltb_spec n d2); [|right; lia]. left. cbn in Hc. apply Nat.ltb_lt in Hc. exact Hc.
  - eauto.
  - f_equal; eauto using lift_ok_S.
  - f_equal; eauto using lift_ok_S.
  - f_equal; eauto using lift_ok_S.
  - f_equal; [eauto|]. rewrite !map_map. apply map_ext_Forall. fmp2. eauto.
  - rewrite case_view_map, cinfo_of_map, case_ctxs_map. cbn [T.pcontext map_predicate]. f_equal.
    + match goal with H : Forall _ (case_pars _ _) |- _ => rename H into Hp end.
      unfold case_pars in Hp |- *. apply Forall_app in Hp as [Hp1 Hp2]. apply Forall_map_inv in Hp1.
      cbn. rewrite !map_map. f_equal; [apply map_ext_Forall; fmp2; eauto|].
      destruct (T.pinvert p) eqn:E; cbn in *; [|reflexivity]. rewrite map_map. apply Forall_map_inv in Hp2.
      specialize (H0 _ eq_refl). apply map_ext_Forall. fmp2. eauto.
    + eapply IHt; [eassumption|]. apply lift_ok_plus. exact Hok.
    + eauto.
    + f_equal. rewrite map_map. apply map_ext_Forall.
      match goal with Hb : Forall _ (combine _ _) |- _ =>
        apply forallb_Forall_iff in Hb;
        pose proof (forallb_combine_inv _ _ _ _ _ (case_ctxs_lengths Σ tb lvl ci p brs) Hb) as Hb' end.
      fmp2. cbn. eapply Hx; [exact Hx'|]. apply lift_ok_plus. exact Hok.
  - f_equal. eauto.
  - f_equal. rewrite map_map. apply map_ext_Forall.
    fmp2.
    destruct Hx as [H1 H2]. cbn in *. bsplit. rewrite !length_map in *.
    f_equal; [f_equal; f_equal; eauto|]. eapply H2; [eassumption|]. apply lift_ok_plus. exact Hok.
  - rewrite cofix_meta_map. f_equal. rewrite map_map, length_map. f_equal. apply map_ext_Forall.
    match goal with Hm : Forall _ (concat _), HI : Forall (fun _ => _ /\ _) mfix |- _ =>
      apply Forall_concat_map_inv in Hm; eapply (Forall_mp2 _ _ _ mfix HI Hm) end.
    intros x [Hty Hbo] Hx'. cbn in Hx'. inversion Hx' as [|? ? Ha Hx'']; subst. inversion Hx'' as [|? ? Hb]; subst.
    rewrite iclosed_hole_lams in Hb by reflexivity. cbn. f_equal; [eauto|]. f_equal. f_equal.
    eapply Hbo; [eassumption|]. apply lift_ok_plus. exact Hok.
Qed.
End Lift.

(** ** 6. The translation under substitution of closed images *)

Lemma isubst_hole_lams s m k na h b : isubst s m (hole_lams k na (Iatom h) b) = hole_lams k na (Iatom h) (isubst s (k + m) b).
Proof. revert m; induction k; intros m; cbn; [reflexivity|]. rewrite IHk. do 3 f_equal. lia. Qed.

Lemma map_combine_brs (C : list (list (aname * option il))) (brs : list (T.branch T.term)) (g h : T.branch T.term -> il) f :
  Forall2 (fun ctx br => #|ctx| = #|T.bcontext br|) C brs ->
  Forall (fun br => f #|T.bcontext br| (g br) = h br) brs ->
  map (fun br => (fst br, f (length (fst br)) (snd br))) (combine C (map g brs)) = combine C (map h brs).
Proof. induction 1; intros Hb; cbn; [reflexivity|]. inversion Hb; subst. rewrite H, H3. f_equal. auto. Qed.

Section Subst.
Variables (Σ : E.global_declarations) (tb : tables) (lvl : nat).
Local Abbreviation ts := (trans_at Σ tb lvl strict_policy).

Lemma tr_app_strict d f args : ts d (tApp f args) = mkIApps (ts d f) (map (ts d) args).
Proof. rewrite tr_app. reflexivity. Qed.

Lemma tr_mkApps d f args : ts d (mkApps f args) = mkIApps (ts d f) (map (ts d) args).
Proof.
  destruct args as [|a args]; [reflexivity|]. destruct f; try (apply tr_app_strict).
  cbn [mkApps]. rewrite !tr_app_strict, map_app, mkIApps_app. reflexivity.
Qed.

Lemma tr_lift0 m d a : iclosed 0 (ts d a) = true -> ts (m + d) (lift m 0 a) = ts d a.
Proof.
  intros H. eapply tr_lift; [exact H|]. intros j [Hj|Hj]; [lia|]. unfold trv, lvar. cbn [Nat.leb].
  destruct (Nat.ltb_spec (m + j) (m + d)), (Nat.ltb_spec j d); try lia. do 3 f_equal. lia.
Qed.

Lemma tr_subst : forall t s m d, forallb (fun a => iclosed 0 (ts d a)) s = true ->
  ts (m + d) (subst s m t) = isubst (map (ts d) s) m (ts (m + #|s| + d) t).
Proof.
  induction t using ast_ind; intros s0 m d Hs; cbn [subst]; autorewrite with tr;
    cbn [isubst delay strict_policy]; rewrite ?isubst_mkIApps; try reflexivity.
  - destruct (Nat.leb_spec m n).
    + destruct (nth_error s0 (n - m)) eqn:E.
      * rewrite tr_lift0.
        -- destruct (Nat.ltb_spec n (m + #|s0| + d)); [|apply nth_error_Some_length in E; lia]. cbn.
           destruct (Nat.leb_spec m n); [|lia]. rewrite nth_error_map, E. reflexivity.
        -- apply forallb_Forall_iff in Hs. eapply Forall_forall in Hs; [exact Hs|]. eapply nth_error_In; eauto.
      * apply nth_error_None in E. autorewrite with tr.
        destruct (Nat.ltb_spec (n - #|s0|) (m + d)), (Nat.ltb_spec n (m + #|s0| + d)); try lia; cbn.
        -- destruct (Nat.leb_spec m n); [|lia]. rewrite nth_error_map, (proj2 (nth_error_None _ _) E); cbn; rewrite ?length_map; reflexivity.
        -- assert (Ea : n - #|s0| - (m + d) = n - (m + #|s0| + d)) by lia. now rewrite Ea.
    + autorewrite with tr. destruct (Nat.ltb_spec n (m + d)), (Nat.ltb_spec n (m + #|s0| + d)); try lia. cbn.
      destruct (Nat.leb_spec m n); [lia|reflexivity].
  - f_equal; auto.
  - f_equal; [auto|exact (IHt2 s0 (S m) d Hs)].
  - f_equal; [auto|exact (IHt2 s0 (S m) d Hs)].
  - f_equal; [auto|auto|exact (IHt3 s0 (S m) d Hs)].
  - rewrite tr_mkApps. f_equal; auto. rewrite !map_map. apply map_ext_Forall. fmp. auto.
  - rewrite case_view_map, cinfo_of_map, case_ctxs_map. cbn [T.pcontext map_predicate]. f_equal.
    + unfold case_pars. cbn. rewrite !map_app, !map_map. f_equal; [apply map_ext_Forall; fmp; auto|].
      destruct (T.pinvert p) eqn:E; cbn; [|reflexivity]. rewrite !map_map. specialize (H0 _ eq_refl).
      apply map_ext_Forall. fmp. auto.
    + cbn [ci_pnames cinfo_of T.preturn map_predicate].
      replace (#|T.pcontext p| + (m + d)) with ((#|T.pcontext p| + m) + d) by lia. rewrite IHt by auto.
      replace (#|T.pcontext p| + (m + #|s0| + d)) with (#|T.pcontext p| + m + #|s0| + d) by lia. reflexivity.
    + auto.
    + symmetry.
      rewrite (map_combine_brs _ _ _ (fun br => ts (#|T.bcontext br| + (m + d)) (subst s0 (#|T.bcontext br| + m) (T.bbody br)))
                 (fun n x => isubst (map (ts d) s0) (n + m) x)).
      * f_equal. rewrite map_map. apply map_ext. intros []. reflexivity.
      * apply case_ctxs_lengths.
      * fmp. destruct x; cbn in *. replace (#|bcontext| + (m + d)) with ((#|bcontext| + m) + d) by lia.
        rewrite Hx by auto. f_equal. f_equal. lia.
  - f_equal. auto.
  - f_equal. rewrite !map_map, !length_map. apply map_ext_Forall. fmp. destruct Hx as [H1 H2]. cbn.
    rewrite H1 by auto. replace (#|mfix| + (m + d)) with ((#|mfix| + m) + d) by lia. rewrite H2 by auto.
    replace (#|mfix| + m + #|s0| + d) with (#|mfix| + (m + #|s0| + d)) by lia. reflexivity.
  - rewrite cofix_meta_map, length_map. f_equal. rewrite concat_map, !map_map. f_equal. apply map_ext_Forall. fmp.
    destruct Hx as [H1 H2]. cbn. rewrite isubst_hole_lams, H1 by auto.
    replace (#|mfix| + (m + d)) with ((#|mfix| + m) + d) by lia. rewrite H2 by auto.
    replace (#|mfix| + m + #|s0| + d) with (#|mfix| + (m + #|s0| + d)) by lia. reflexivity.
Qed.
End Subst.

(** ** 7. IL inversions *)

Definition nonapp (h : il) : Prop := forall f a, h <> Iapp f a.

Lemma mkIApps_inj h h' l l' : nonapp h -> nonapp h' -> mkIApps h l = mkIApps h' l' -> h = h' /\ l = l'.
Proof.
  intros H H' E. apply (f_equal spine) in E. rewrite !spine_mkIApps_head in E by auto. now injection E.
Qed.

Lemma mkIApps_nonapp_eq h l x : nonapp x -> mkIApps h l = x -> l = [] /\ h = x.
Proof.
  intros Hx E. destruct l as [|a l] using rev_ind; [auto|]. rewrite mkIApps_snoc in E. subst. exfalso. eapply Hx; eauto.
Qed.

Lemma mkIApps_nonnil_app h l : l <> [] -> exists f a, mkIApps h l = Iapp f a.
Proof.
  intros Hl. destruct l as [|a l] using rev_ind; [congruence|]. rewrite mkIApps_snoc. eauto.
Qed.

Section Inv.
Variables (rd : readings) (glob : gidx -> il) (F : flags).

Lemma cred_spine : forall l h Y, cred rd glob F (mkIApps h l) Y ->
  (exists h', cred rd glob F h h' /\ Y = mkIApps h' l) \/
  (exists l1 a a' l2, l = l1 ++ a :: l2 /\ cred rd glob F a a' /\ Y = mkIApps h (l1 ++ a' :: l2)) \/
  (exists l1 l2 Z, l = l1 ++ l2 /\ l1 <> [] /\ ihead rd glob F (mkIApps h l1) Z /\
                   iclosed 0 (mkIApps h l1) = true /\ Y = mkIApps Z l2).
Proof.
  induction l as [|a l IH] using rev_ind; intros h Y HY.
  - left. exists Y. auto.
  - rewrite mkIApps_snoc in HY. inversion HY; subst.
    + right; right. exists (l ++ [a]), [], Y. rewrite app_nil_r, mkIApps_snoc. repeat split; auto.
    + destruct (IH h f' H2) as [(h' & Hh & ->)|[(l1 & b & b' & l2 & -> & Hb & ->)|(l1 & l2 & Z & -> & Hn & Hz & Hc & ->)]].
      * left. exists h'. rewrite mkIApps_snoc. auto.
      * right; left. exists l1, b, b', (l2 ++ [a]). split; [rewrite <- app_assoc; reflexivity|]. split; [auto|].
        replace (l1 ++ b' :: l2 ++ [a]) with ((l1 ++ b' :: l2) ++ [a]) by (rewrite <- app_assoc; reflexivity).
        now rewrite mkIApps_snoc.
      * right; right. exists l1, (l2 ++ [a]), Z. rewrite app_assoc, mkIApps_snoc. repeat split; auto.
    + right; left. exists l, a, a', []. rewrite mkIApps_snoc. auto.
Qed.

Lemma cred_atom g Y : cred rd glob F (Iatom g) Y -> f_delta F g = true /\ Y = glob g.
Proof.
  intros H. inversion H; subst. inversion H0; subst; auto.
  match goal with E : mkIApps (Ifix _ _) _ = Iatom _ |- _ =>
    apply mkIApps_nonapp_eq in E; [destruct E; discriminate|intros ? ? ?; discriminate] end.
Qed.

Lemma ihead_spine h l Z : nonapp h -> l <> [] -> ihead rd glob F (mkIApps h l) Z ->
  (exists na A b a, h = Ilam na A b /\ l = [a] /\ f_beta F = true /\ Z = isubst [a] 0 b) \/
  (exists mfix i narg fn, h = Ifix mfix i /\ f_fix F = true /\ fix_rel_ok mfix i = true /\
     iunfold_fix mfix i = Some (narg, fn) /\ iis_constructor narg l = true /\ Z = mkIApps fn l).
Proof.
  intros Hh Hl HZ. destruct (mkIApps_nonnil_app h l Hl) as (f & a & E). inversion HZ; subst; try congruence.
  - left. clear E. destruct l as [|a' l] using rev_ind; [congruence|]. clear IHl. rewrite mkIApps_snoc in H. injection H as H1 ->.
    symmetry in H1. apply mkIApps_nonapp_eq in H1 as [-> ->]; [|intros ? ? ?; discriminate].
    exists na, A, b, a'. auto.
  - right. apply mkIApps_inj in H as [<- <-]; [|intros ? ? ?; discriminate|exact Hh]. do 4 eexists. eauto 10.
Qed.
End Inv.

(** ** 8. The syntactic fragment [rfrag]

    What the reflection needs of a source term, hereditarily: no shape the
    front end declines or [red1t] does not read ([tVar], [tEvar],
    primitives, arrays, casts), application spines in [mkApps]-normal form
    ([PCUICToTemplate.trans]'s output), and every case [ready]: its
    inductive declared, its predicate context and every branch context
    buildable, as [red1t]'s congruences under binders require
    ([rt_case_ret], [rt_case_br]).  Each is true on erasures of typed terms. *)

Fixpoint brs_ready ind md (id : E.one_inductive_body) u (pars : list T.term) k (brs : list (T.branch T.term)) : bool :=
  match brs with
  | [] => true
  | br :: brs =>
      match nth_error id.(E.ind_ctors) k with
      | Some cd => is_some (tred_branch_context ind md cd u pars br.(T.bcontext)) && brs_ready ind md id u pars (S k) brs
      | None => false
      end
  end.

Definition case_ready (Σ : E.global_declarations) ci (p : T.predicate T.term) brs : bool :=
  match tred_inductive Σ ci.(ci_ind) with
  | Some (md, id) => is_some (tred_predicate_context ci md id p) && brs_ready ci.(ci_ind) md id p.(T.puinst) p.(T.pparams) 0 brs
  | None => false
  end.

Definition rnode (Σ : E.global_declarations) (t : T.term) : bool :=
  match t with
  | tVar _ | tEvar _ _ | tCast _ _ _ | tInt _ | tFloat _ | tString _ | tArray _ _ _ _ => false
  | tApp _ _ => napp_node t
  | tCase ci p _ brs => case_ready Σ ci p brs
  | _ => true
  end.

Definition rfrag (Σ : E.global_declarations) : T.term -> bool := htest (rnode Σ).

Lemma brs_ready_nth ind md id u pars k brs n br : brs_ready ind md id u pars k brs = true -> nth_error brs n = Some br ->
  exists cd Δ, nth_error id.(E.ind_ctors) (k + n) = Some cd /\ tred_branch_context ind md cd u pars br.(T.bcontext) = Some Δ.
Proof.
  revert k n; induction brs as [|b brs IH]; intros k [|n] H E; cbn in *; try discriminate.
  - injection E as <-. destruct (nth_error _ k) as [cd|] eqn:Ec; [|discriminate]. bsplit.
    destruct (tred_branch_context _ _ _ _ _ _) eqn:Eb; [|discriminate]. exists cd, c. rewrite Nat.add_0_r. auto.
  - destruct (nth_error _ k); [|discriminate]. bsplit. rewrite <- Nat.add_succ_comm. eauto.
Qed.

(** *** Shapes of the strict translation on [rfrag] terms *)

Section Shapes.
Variables (Σ : E.global_declarations) (tb : tables) (lvl : nat).
Local Abbreviation ts := (trans_at Σ tb lvl strict_policy).

Lemma fst_spine_acc t acc acc' : fst (spine_acc t acc) = fst (spine_acc t acc').
Proof. revert acc acc'; induction t; intros; cbn; auto. Qed.

Lemma fst_spine_mkIApps h l : fst (spine (mkIApps h l)) = fst (spine h).
Proof.
  unfold spine. revert h; induction l as [|a l IH]; intros h; [reflexivity|]. cbn [mkIApps]. rewrite IH. cbn.
  apply fst_spine_acc.
Qed.

Lemma ts_nonapp_head d t : rfrag Σ t = true -> isApp t = false ->
  match t with tCoFix _ _ => exists g, fst (spine (ts d t)) = Iatom g | _ => nonapp (ts d t) end.
Proof.
  intros Hf Ha. destruct t; cbn in Ha; try discriminate; autorewrite with tr;
    try (intros ? ? ?; discriminate); try (cbn in Hf; discriminate).
  - destruct (Nat.ltb n d); intros ? ? ?; discriminate.
  - rewrite fst_spine_mkIApps. eexists; reflexivity.
Qed.

Lemma iis_ctor_app_ts d t : rfrag Σ t = true -> iis_ctor_app (ts d t) = tred_isConstruct_app t.
Proof.
  intros Hf. unfold iis_ctor_app, tred_isConstruct_app.
  assert (Hh : forall h, rfrag Σ h = true -> isApp h = false ->
             match fst (spine (ts d h)) with Ictor _ => true | _ => false end =
             match h with tConstruct _ _ _ => true | _ => false end).
  { intros h Hfh Hah. pose proof (ts_nonapp_head d h Hfh Hah) as Hn.
    destruct h; cbn in Hah; try discriminate; autorewrite with tr in *; try reflexivity;
      try (unfold spine; cbn; reflexivity).
    - destruct (Nat.ltb n d); reflexivity.
    - destruct Hn as [g ->]. reflexivity. }
  destruct t; try (apply Hh; auto; fail).
  cbn [AstUtils.decompose_app fst]. cbn in Hf. bsplit. rewrite tr_app_strict, fst_spine_mkIApps.
  apply Hh; auto.
Qed.

Lemma itele_binder_mkIApps_cons k h l : l <> [] -> itele_binder k (mkIApps h l) = None.
Proof. intros Hl. destruct (mkIApps_nonnil_app h l Hl) as (f & a & ->). reflexivity. Qed.

Lemma itele_binder_ts k d t : rfrag Σ t = true -> itele_binder k (ts d t) = tred_telescope_binder k t.
Proof.
  revert k d; induction t using ast_ind; intros k0 d Hf; cbn in Hf; bsplit; autorewrite with tr; cbn [delay strict_policy];
    try reflexivity; try discriminate.
  - destruct (Nat.ltb n d); reflexivity.
  - destruct k0; cbn; auto.
  - cbn. auto.
  - rewrite itele_binder_mkIApps_cons; [reflexivity|]. destruct args; [discriminate|]. discriminate.
  - destruct (concat _) eqn:E; [reflexivity|]. rewrite itele_binder_mkIApps_cons; [reflexivity|discriminate].
Qed.
End Shapes.

Section Inversions.
Variables (Σ : E.global_declarations) (tb : tables) (lvl : nat).
Local Abbreviation ts := (trans_at Σ tb lvl strict_policy).

(** The image of a non-application is a non-application, except for a
    cofixpoint (an atom spine). *)
Lemma ts_inv_lam d t na A' b' : rfrag Σ t = true -> ts d t = Ilam na A' b' ->
  exists A b, t = tLambda na A b /\ A' = ts d A /\ b' = ts (S d) b.
Proof.
  intros Hf E. destruct t; autorewrite with tr in E; try discriminate; cbn in Hf; try discriminate.
  - destruct (Nat.ltb n d); discriminate.
  - injection E as E1 E2 E3. subst. eauto.
  - bsplit. destruct args; [discriminate|]. apply mkIApps_nonapp_eq in E as [E _]; [discriminate|intros ? ? ?; discriminate].
  - apply mkIApps_nonapp_eq in E as [_ E]; [discriminate|intros ? ? ?; discriminate].
Qed.

Lemma ts_inv_fix d t mfix' i : rfrag Σ t = true -> ts d t = Ifix mfix' i ->
  exists mfix, t = tFix mfix i /\ mfix' = map (fun df => (df.(B.dname), ts d df.(B.dtype), df.(B.rarg), ts (#|mfix| + d) df.(B.dbody))) mfix.
Proof.
  intros Hf E. destruct t; autorewrite with tr in E; try discriminate; cbn in Hf; try discriminate.
  - destruct (Nat.ltb n d); discriminate.
  - bsplit. destruct args; [discriminate|]. apply mkIApps_nonapp_eq in E as [E _]; [discriminate|intros ? ? ?; discriminate].
  - injection E as E1 E2. subst. eauto.
  - apply mkIApps_nonapp_eq in E as [_ E]; [discriminate|intros ? ? ?; discriminate].
Qed.

Lemma ts_inv_ctor d t r args' : rfrag Σ t = true -> ts d t = mkIApps (Ictor r) args' ->
  exists i k u args, t = mkApps (tConstruct i k u) args /\ r = tb_ctor tb i k u /\ args' = map (ts d) args.
Proof.
  intros Hf E.
  assert (Hh : forall h, rfrag Σ h = true -> isApp h = false -> fst (spine (ts d h)) = Ictor r ->
             exists i k u, h = tConstruct i k u /\ r = tb_ctor tb i k u).
  { intros h Hfh Hah Hs. pose proof (ts_nonapp_head Σ tb lvl d h Hfh Hah) as Hn.
    destruct h; cbn in Hah; try discriminate; autorewrite with tr in *; try (cbn in Hs; discriminate);
      try (cbn in Hfh; discriminate).
    - destruct (Nat.ltb n d); discriminate.
    - cbn in Hs. injection Hs as Hs. subst. eauto.
    - destruct Hn as [g Hg]. rewrite Hg in Hs. discriminate. }
  assert (Hs : fst (spine (ts d t)) = Ictor r) by (rewrite E, fst_spine_mkIApps; reflexivity).
  destruct (isApp t) eqn:Ha.
  2:{ destruct (Hh _ Hf Ha Hs) as (i & k & u & -> & ->).
      autorewrite with tr in E. symmetry in E. apply mkIApps_nonapp_eq in E as [-> _]; [|intros ? ? ?; discriminate].
      exists i, k, u, []. auto. }
  destruct t; try discriminate. cbn in Hf. bsplit. rewrite tr_app_strict in E, Hs. rewrite fst_spine_mkIApps in Hs.
  destruct (Hh _ H0 H Hs) as (i & k & u & -> & ->). exists i, k, u, args.
  autorewrite with tr in E. apply mkIApps_inj in E as [_ <-]; [|intros ? ? ?; discriminate|intros ? ? ?; discriminate].
  split; [|auto]. destruct args; [discriminate|reflexivity].
Qed.
End Inversions.

(** ** 9. Helpers for the one-step reflection *)

Lemma map_eq_app_cons {A B} (f : A -> B) : forall l l1 x l2, map f l = l1 ++ x :: l2 ->
  exists L1 y L2, l = L1 ++ y :: L2 /\ map f L1 = l1 /\ f y = x /\ map f L2 = l2.
Proof.
  intros l l1 x l2 E. apply map_eq_app in E as (L1 & L' & -> & E1 & E2).
  destruct L' as [|y L2]; cbn in E2; [discriminate|]. injection E2 as E2 E3. exists L1, y, L2. auto.
Qed.

Lemma app_eq_app_cons {A} (a b l1 l2 : list A) x : a ++ b = l1 ++ x :: l2 ->
  (exists q, a = l1 ++ x :: q /\ l2 = q ++ b) \/ (exists q, b = q ++ x :: l2 /\ l1 = a ++ q).
Proof.
  revert l1; induction a as [|y a IH]; intros l1 E; cbn in E.
  - right. exists l1. auto.
  - destruct l1 as [|z l1]; cbn in E; injection E as -> E.
    + left. exists a. auto.
    + destruct (IH l1 E) as [(q & -> & ->)|(q & -> & ->)]; [left|right]; exists q; auto.
Qed.

Lemma concat_pairs_split {A B} (f g : A -> B) : forall l l1 x l2,
  concat (map (fun y => [f y; g y]) l) = l1 ++ x :: l2 ->
  exists L1 y L2, l = L1 ++ y :: L2 /\
    ((x = f y /\ l1 = concat (map (fun y => [f y; g y]) L1) /\ l2 = g y :: concat (map (fun y => [f y; g y]) L2)) \/
     (x = g y /\ l1 = concat (map (fun y => [f y; g y]) L1) ++ [f y] /\ l2 = concat (map (fun y => [f y; g y]) L2))).
Proof.
  induction l as [|y l IH]; intros l1 x l2 E; cbn in E; [destruct l1; discriminate|].
  destruct l1 as [|z [|w l1]]; cbn in E; injection E; intros; subst.
  - exists [], y, l. split; [reflexivity|]. left. auto.
  - exists [], y, l. split; [reflexivity|]. right. auto.
  - destruct (IH _ _ _ H) as (L1 & y' & L2 & -> & H'). clear E H. rename H' into H.
    exists (y :: L1), y', L2. split; [reflexivity|]. cbn. destruct H as [(-> & -> & ->)|(-> & -> & ->)]; [left|right]; auto.
Qed.

Lemma combine_split {A B} (C : list A) (D : list B) b1 x b2 : #|C| = #|D| -> combine C D = b1 ++ x :: b2 ->
  exists C1 c C2 D1 dd D2, C = C1 ++ c :: C2 /\ D = D1 ++ dd :: D2 /\ #|C1| = #|b1| /\ #|D1| = #|b1| /\ x = (c, dd) /\
    #|C2| = #|D2| /\ combine C1 D1 = b1 /\ combine C2 D2 = b2.
Proof.
  revert D b1; induction C as [|c C IH]; intros [|dd D] b1 Hl E; cbn in *; try (destruct b1; discriminate).
  destruct b1 as [|y b1]; cbn in E; injection E as E1 E2.
  - subst. exists [], c, C, [], dd, D. repeat split; auto.
  - subst. destruct (IH D b1 ltac:(lia) E2) as (C1 & c' & C2 & D1 & dd' & D2 & -> & -> & H1 & H2 & -> & H3 & <- & <-).
    exists (c :: C1), c', C2, (dd :: D1), dd', D2. cbn. repeat split; auto.
Qed.

Lemma Forall2_length {A B} (R : A -> B -> Prop) l l' : Forall2 R l l' -> #|l| = #|l'|.
Proof. induction 1; cbn; auto. Qed.

Lemma case_ctxs_ext Σ tb lvl ci p p' brs brs' :
  T.puinst p = T.puinst p' -> #|T.pparams p| = #|T.pparams p'| -> ninv p = ninv p' ->
  map T.bcontext brs = map T.bcontext brs' ->
  case_ctxs Σ tb lvl ci p brs = case_ctxs Σ tb lvl ci p' brs'.
Proof.
  intros Hu Hp Hi Hb. unfold case_ctxs. rewrite (case_view_ext Σ ci p p' brs brs') by auto.
  assert (Hn : names_ctxs brs = names_ctxs brs').
  { unfold names_ctxs. rewrite <- (map_map T.bcontext (fun c => map (fun na => (na, None)) c)), Hb, map_map. reflexivity. }
  rewrite Hn, !length_case_indices, Hp, Hi. reflexivity.
Qed.

Lemma cinfo_of_ext tb ci p p' fr : T.puinst p = T.puinst p' -> ninv p = ninv p' -> T.pcontext p = T.pcontext p' ->
  cinfo_of tb ci p fr = cinfo_of tb ci p' fr.
Proof. intros H1 H2 H3. unfold cinfo_of. now rewrite H1, H2, H3. Qed.

Lemma tred_fix_context_length mfix : #|tred_fix_context mfix| = #|mfix|.
Proof. unfold tred_fix_context. rewrite List.length_rev, mapi_length. reflexivity. Qed.

Lemma tred_predicate_context_length ci md id p Δ : tred_predicate_context ci md id p = Some Δ -> #|Δ| = #|T.pcontext p|.
Proof.
  unfold tred_predicate_context. destruct (tred_parameter_values _ _ _); [|discriminate].
  destruct (T.pcontext p) as [|self names]; [discriminate|].
  destruct (tred_context_names names _) eqn:E; [|discriminate]. intros [= <-]. cbn.
  apply tred_context_names_len in E. now rewrite E.
Qed.

Lemma tred_branch_context_length ind md cd u pars names Δ :
  tred_branch_context ind md cd u pars names = Some Δ -> #|Δ| = #|names|.
Proof.
  unfold tred_branch_context. destruct (tred_parameter_values _ _ _); [|discriminate]. apply tred_context_names_len.
Qed.

(** The heads of the IL rule table, by shape. *)
Lemma ihead_inv rd glob F t Z : ihead rd glob F t Z ->
  (exists na A b a, t = Iapp (Ilam na A b) a /\ Z = isubst [a] 0 b) \/
  (exists na dd A b, t = Ilet na dd A b /\ Z = isubst [dd] 0 b) \/
  (exists ci pars pr r args brs br, t = Icase ci pars pr (mkIApps (Ictor r) args) brs /\
     cr_ind rd r = ci_ind_i ci /\ nth_error brs (cr_c rd r) = Some br /\
     length args = ci_npar_i ci + iassum (fst br) /\ Z = iiota (ci_npar_i ci) pars args br) \/
  (exists p r args a, t = Iproj p (mkIApps (Ictor r) args) /\ cr_ind rd r = pr_ind rd p /\ cr_c rd r = 0 /\
     nth_error args (pr_npars rd p + pr_arg rd p) = Some a /\ Z = a) \/
  (exists mfix i args narg fn, t = mkIApps (Ifix mfix i) args /\ args <> [] /\ fix_rel_ok mfix i = true /\
     iunfold_fix mfix i = Some (narg, fn) /\ iis_constructor narg args = true /\ Z = mkIApps fn args) \/
  (exists g, t = Iatom g /\ f_delta F g = true /\ Z = glob g).
Proof.
  destruct 1.
  - left. eauto 10.
  - right; left. eauto 10.
  - right; right; left. eauto 20.
  - right; right; right; left. eauto 20.
  - right; right; right; right; left. exists mfix, i, args, narg, fn. repeat split; auto.
    intros ->. unfold iis_constructor in H2. destruct narg; discriminate.
  - right; right; right; right; right. eauto.
Qed.

(** A head step on a term that is not an application of a λ or a fixpoint,
    nor a [let], [case], [proj] or atom. *)
Ltac no_head H :=
  let E := fresh in
  apply ihead_inv in H as [(? & ? & ? & ? & E & ?)|[(? & ? & ? & ? & E & ?)|[(? & ? & ? & ? & ? & ? & ? & E & ?)|
    [(? & ? & ? & ? & E & ?)|[(? & ? & ? & ? & ? & E & ?Hne & ?)|(? & E & ?)]]]]];
  try discriminate E;
  try (match type of E with _ = mkIApps (Ifix _ _) _ =>
         symmetry in E; apply mkIApps_nonapp_eq in E as [? _]; [contradiction|intros ? ? ?; discriminate] end).

Ltac no_head' := match goal with H : ihead _ _ _ _ _ |- _ => no_head H end.

Lemma cred_hole_lams rd glob F k na h B Y : f_delta F h = false ->
  cred rd glob F (hole_lams k na (Iatom h) B) Y -> exists B', cred rd glob F B B' /\ Y = hole_lams k na (Iatom h) B'.
Proof.
  revert Y; induction k; intros Y Hh H; cbn in H.
  - exists Y. auto.
  - inversion H; subst.
    + no_head H0.
    + apply cred_atom in H4 as [H4 _]. congruence.
    + destruct (IHk _ Hh H4) as (B' & HB & ->). exists B'. auto.
Qed.

Lemma lv_mkApps lvl Σ d f args : leaves_at lvl Σ d (mkApps f args) = leaves_at lvl Σ d f ++ concat (map (leaves_at lvl Σ d) args).
Proof.
  destruct args as [|a args]; [cbn; now rewrite app_nil_r|]. destruct f; try (cbn [mkApps]; now rewrite lv_app).
  cbn [mkApps]. rewrite !lv_app, map_app, concat_app, app_assoc. reflexivity.
Qed.

Ltac fsplitL := repeat match goal with
  | H : Forall _ (_ ++ _) |- _ => apply Forall_app in H; destruct H
  | H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H
  | H : Forall _ (concat (map _ _)) |- _ => apply Forall_concat_map_inv in H
  end.

(** ** 9b. Fixpoints: unfolding and the relevance of the recursive argument *)

Section FixFacts.
Variables (Σ : E.global_declarations) (tb : tables) (lvl : nat).
Local Abbreviation ts := (trans_at Σ tb lvl strict_policy).

Definition fixmap d (mfix : B.mfixpoint T.term) :=
  map (fun df => (df.(B.dname), ts d df.(B.dtype), df.(B.rarg), ts (#|mfix| + d) df.(B.dbody))) mfix.

Lemma fix_rel_ok_ts d mfix i : forallb (fun df => rfrag Σ df.(B.dtype)) mfix = true ->
  fix_rel_ok (fixmap d mfix) i = true -> tred_fix_relevance mfix i = Some Relevant.
Proof.
  unfold fix_rel_ok, fixmap, tred_fix_relevance. rewrite nth_error_map. intros Hf.
  destruct (nth_error mfix i) as [df|] eqn:E; cbn; [|discriminate].
  unfold fd_rel_ok; cbn. apply nth_error_In in E. apply forallb_forall with (x := df) in Hf; [|exact E].
  rewrite itele_binder_ts by exact Hf. destruct (tred_telescope_binder _ _) as [na|]; cbn; [|discriminate].
  unfold rel_ok_binder. destruct (binder_relevance na); [reflexivity|discriminate].
Qed.

Lemma ts_recursive_subst d mfix : map (ts d) (tred_recursive_subst false mfix) = ifix_subst (fixmap d mfix).
Proof.
  unfold tred_recursive_subst, ifix_subst. cbv beta. unfold fixmap at 2. rewrite length_map.
  induction #|mfix| as [|n IHn]; cbn; [reflexivity|]. rewrite IHn, tr_fix. reflexivity.
Qed.

Lemma iunfold_fix_ts d mfix i narg fn' : iclosed 0 (Ifix (fixmap d mfix) i) = true ->
  iunfold_fix (fixmap d mfix) i = Some (narg, fn') ->
  exists fn, tred_unfold false mfix i = Some (narg, fn) /\ fn' = ts d fn.
Proof.
  intros Hc. unfold iunfold_fix, tred_unfold. unfold fixmap at 1. rewrite nth_error_map.
  destruct (nth_error mfix i) as [df|] eqn:E; cbn; [|discriminate]. intros [= <- <-].
  eexists; split; [reflexivity|].
  pose proof (tr_subst Σ tb lvl (B.dbody df) (tred_recursive_subst false mfix) 0 d) as Es. cbn [Nat.add] in Es.
  rewrite Es, ts_recursive_subst.
  - unfold tred_recursive_subst. f_equal. f_equal. clear. induction #|mfix|; cbn; auto.
  - unfold tred_recursive_subst. generalize #|mfix|. intros n. induction n; cbn; [reflexivity|].
    rewrite IHn, tr_fix, andb_true_r. exact Hc.
Qed.
End FixFacts.

(** ** 9c. The level bound is never reached on terms without [Lbad] *)

Definition nobad (ls : list leaf) : Prop := Forall (fun x => x <> Lbad) ls.

Lemma ctx_leaves_trans_stab (f g : nat -> T.term -> list leaf) (F G : nat -> T.term -> il) np ctx :
  (forall d t, nobad (f d t) -> F d t = G d t) -> nobad (ctx_leaves f np ctx) ->
  ctx_trans F np ctx = ctx_trans G np ctx.
Proof.
  intros H. unfold ctx_leaves, ctx_trans. induction ctx as [|[na [b|]] ctx IH]; cbn; intros Hn; auto.
  - unfold nobad in Hn. apply Forall_app in Hn as [H1 H2]. rewrite H by exact H1. f_equal. auto.
  - f_equal. auto.
Qed.

Ltac fmpN := match goal with |- Forall _ ?l =>
  match goal with
  | H1 : Forall (fun _ => forall _, _) l, H2 : Forall (fun _ => Forall _ _) l |- _ => eapply (Forall_mp2 _ _ _ l H1 H2)
  | H1 : Forall (fun _ => _ /\ _) l, H2 : Forall (fun _ => Forall _ _) l |- _ => eapply (Forall_mp2 _ _ _ l H1 H2)
  end end.

Lemma tr_stab : forall l Σ tb π t d, Forall (fun x => x <> Lbad) (leaves_at l Σ d t) ->
  trans_at Σ tb (S l) π d t = trans_at Σ tb l π d t.
Proof.
  induction l as [|l IHl]; intros Σ tb π t; induction t using ast_ind; intros d Hn;
    autorewrite with lv in Hn; autorewrite with tr; fsplitL; try reflexivity.
  all: try solve [eauto].
  all: try (f_equal; try solve [eauto]; unfold delay; f_equal; eauto; fail).
  all: try (f_equal; [auto|]; apply map_ext_Forall; fmpN; intros x Hx Hx'; cbn beta in *; unfold delay; rewrite Hx; auto; fail).
  all: try (f_equal; apply map_ext_Forall; fmpN;
            intros [] [Hx1 Hx2] Hx'; cbn in *; apply Forall_app in Hx' as [? ?]; rewrite Hx1, Hx2; auto; fail).
  all: try (f_equal; f_equal; apply map_ext_Forall; fmpN;
            intros [] [Hx1 Hx2] Hx'; cbn in *; apply Forall_app in Hx' as [? ?]; unfold delay; rewrite Hx1, Hx2; auto; fail).
  all: try (match goal with
  | |- Ilet _ _ _ _ = _ => f_equal; [unfold delay; destruct (π t1); [f_equal|]|..]; eauto
  | |- mkIApps (Iatom _) _ = _ =>
      f_equal; f_equal; apply map_ext_Forall; fmpN;
      intros [] [Hx1 Hx2] Hx'; cbn in *; apply Forall_app in Hx' as [? ?];
      unfold delay; rewrite Hx1, Hx2 by auto; reflexivity
  | |- mkIApps _ _ = _ =>
      f_equal; [eauto|]; apply map_ext_Forall; fmpN;
      intros x Hx Hx'; cbn beta in *; unfold delay; destruct (π x); [f_equal|]; eauto
  | |- Ifix _ _ = _ =>
      f_equal; apply map_ext_Forall; fmpN;
      intros [] [Hx1 Hx2] Hx'; cbn in *; apply Forall_app in Hx' as [? ?]; rewrite Hx1, Hx2 by auto; reflexivity
  end; fail).
  all: f_equal; try solve [eauto].
  all: try (match goal with |- case_pars _ ?p = _ => unfold case_pars; f_equal; [apply map_ext_Forall; fmpN; intros; eauto|];
       let E := fresh "E" in
       destruct (T.pinvert p) eqn:E; [|reflexivity];
       match goal with HI : forall l, Some _ = Some l -> _ |- _ => specialize (HI _ eq_refl) end;
       fsplitL; apply map_ext_Forall; fmpN; intros; eauto end; fail).
  all: f_equal; try (apply map_ext_Forall; fmpN; intros; eauto; fail).
  all: unfold case_ctxs, case_leaves in *;
       match goal with |- context [case_view ?Σ ?ci ?p ?brs] => destruct (case_view Σ ci p brs) end; [|reflexivity].
  - match goal with H6 : Forall _ [Lbad] |- _ => inversion H6; congruence end.
  - apply map_ext_Forall. apply Forall_forall. intros ctx Hctx.
    apply ctx_leaves_trans_stab with (f := leaves_at l Σ) (g := leaves_at l Σ); [intros; apply IHl; auto|].
    match goal with H6 : Forall _ (concat _) |- _ => apply Forall_concat_map_inv in H6;
      eapply Forall_forall in H6; [exact H6|exact Hctx] end.
Qed.


(** ** 9d. ι on the source side: context values as one substitution *)

Fixpoint nassum_b (bs : list (option T.term)) : nat :=
  match bs with [] => 0 | None :: bs => S (nassum_b bs) | Some _ :: bs => nassum_b bs end.

(** The values of a context's binders from its fields (innermost first),
    each let body substituted by the values of the outer binders: the
    source-side [ictx_subst]. *)
Fixpoint actx (bs : list (option T.term)) (rf : list T.term) : list T.term :=
  match bs with
  | [] => []
  | Some b :: bs' => let s := actx bs' rf in subst0 s b :: s
  | None :: bs' => match rf with a :: rf' => a :: actx bs' rf' | [] => [] end
  end.

Definition bodies (Γ : E.context) : list (option T.term) := map B.decl_body Γ.

Lemma tcvo_app ctx1 ctx2 vals args :
  tred_context_values_outer (ctx1 ++ ctx2) vals args =
  match tred_context_values_outer ctx1 vals args with
  | Some (v', r') => tred_context_values_outer ctx2 v' r'
  | None => None
  end.
Proof.
  revert vals args; induction ctx1 as [|d ctx1 IH]; intros vals args; cbn; [reflexivity|].
  destruct (B.decl_body d); [apply IH|]. destruct args; [reflexivity|apply IH].
Qed.

Lemma tcvo_spec Δ args vals rest : tred_context_values_outer (List.rev Δ) [] args = Some (vals, rest) ->
  exists A, args = A ++ rest /\ #|A| = nassum_b (bodies Δ) /\ vals = actx (bodies Δ) (List.rev A).
Proof.
  revert args vals rest; induction Δ as [|d Δ IH]; intros args vals rest H; cbn in H.
  - injection H as <- <-. exists []. auto.
  - rewrite tcvo_app in H. destruct (tred_context_values_outer (List.rev Δ) [] args) as [[v' r']|] eqn:E; [|discriminate].
    destruct (IH _ _ _ E) as (A & -> & HA & ->). cbn in H. unfold bodies in *; cbn.
    destruct (B.decl_body d) as [b|].
    + injection H as <- <-. exists A. auto.
    + destruct r' as [|a r']; [discriminate|]. injection H as <- <-. exists (A ++ [a]).
      rewrite <- app_assoc, rev_app_distr. cbn. rewrite length_app. cbn. repeat split; auto; lia.
Qed.

Lemma tcvo_exists Δ A rest : #|A| = nassum_b (bodies Δ) ->
  tred_context_values_outer (List.rev Δ) [] (A ++ rest) = Some (actx (bodies Δ) (List.rev A), rest).
Proof.
  revert A rest; induction Δ as [|d Δ IH]; intros A rest HA; cbn.
  - destruct A; [reflexivity|discriminate].
  - rewrite tcvo_app. unfold bodies in *; cbn in HA |- *. destruct (B.decl_body d) as [b|].
    + rewrite IH by exact HA. reflexivity.
    + destruct A as [|a A] using rev_ind; [cbn in HA; discriminate|]. clear IHA.
      rewrite length_app in HA. cbn in HA. rewrite <- app_assoc. cbn. rewrite IH by lia.
      rewrite rev_app_distr. reflexivity.
Qed.

Lemma tred_context_values_actx Δ args vals : tred_context_values Δ args = Some vals ->
  #|args| = nassum_b (bodies Δ) /\ vals = actx (bodies Δ) (List.rev args).
Proof.
  unfold tred_context_values. destruct (tred_context_values_outer (List.rev Δ) [] args) as [[v r]|] eqn:E; [|discriminate].
  destruct r; [|discriminate]. intros [= <-]. apply tcvo_spec in E as (A & -> & HA & ->). rewrite app_nil_r. auto.
Qed.

Lemma tred_context_values_exists Δ args : #|args| = nassum_b (bodies Δ) ->
  tred_context_values Δ args = Some (actx (bodies Δ) (List.rev args)).
Proof.
  intros H. unfold tred_context_values. rewrite <- (app_nil_r args), tcvo_exists by exact H. rewrite app_nil_r. reflexivity.
Qed.

Lemma length_actx bs rf : #|rf| = nassum_b bs -> #|actx bs rf| = #|bs|.
Proof.
  revert rf; induction bs as [|[b|] bs IH]; intros rf H; cbn in *; auto.
  destruct rf; cbn in *; [discriminate|]. f_equal. auto.
Qed.

(** Bodies of a substituted context, position by position. *)
Fixpoint bsub (σ : list T.term) (k : nat) (bs : list (option T.term)) : list (option T.term) :=
  match bs with
  | [] => []
  | b :: bs' => option_map (subst σ (#|bs'| + k)) b :: bsub σ k bs'
  end.

Lemma bodies_tred_subst_context σ k Γ : bodies (tred_subst_context σ k Γ) = bsub σ k (bodies Γ).
Proof. induction Γ as [|d Γ IH]; cbn; [reflexivity|]. unfold bodies in *. cbn. rewrite IH, length_map. reflexivity. Qed.

Lemma bodies_tred_context_names names Γ Δ : tred_context_names names Γ = Some Δ -> bodies Δ = bodies Γ.
Proof.
  revert Γ Δ; induction names as [|na names IH]; intros [|d Γ] Δ; cbn; try discriminate.
  - intros [= <-]. reflexivity.
  - destruct (tred_context_names names Γ) eqn:E; cbn; [|discriminate]. intros [= <-]. unfold bodies in *; cbn.
    f_equal. eauto.
Qed.

Lemma nassum_bsub σ k bs : nassum_b (bsub σ k bs) = nassum_b bs.
Proof. induction bs as [|[b|] bs IH]; cbn; auto. Qed.

Lemma length_bsub σ k bs : #|bsub σ k bs| = #|bs|.
Proof. induction bs; cbn; auto. Qed.

(** Hereditary closedness of a list of bodies: the body at position [j]
    (counted from the outside) is closed under [j + k] binders. *)
Fixpoint bclosed (k : nat) (bs : list (option T.term)) : bool :=
  match bs with
  | [] => true
  | b :: bs' => bclosed k bs' && match b with Some b => closedn (#|bs'| + k) b | None => true end
  end.

Lemma bsub_bsub σ τ bs : bclosed #|τ| bs = true ->
  bsub σ 0 (bsub τ 0 bs) = bsub (map (subst σ 0) τ) 0 bs.
Proof.
  induction bs as [|b bs IH]; intros H; cbn in *; [reflexivity|]. bsplit. rewrite length_bsub, IH by auto.
  f_equal. destruct b as [b|]; cbn; [|reflexivity]. f_equal. rewrite Nat.add_0_r. apply distr_subst_closed. exact H0.
Qed.

Lemma map_subst_actx σ bs rf : bclosed 0 bs = true -> #|rf| = nassum_b bs ->
  map (subst σ 0) (actx bs rf) = actx bs (map (subst σ 0) rf).
Proof.
  revert rf; induction bs as [|[b|] bs IH]; intros rf Hc Hl; cbn in *; bsplit; auto.
  - rewrite IH by auto. f_equal. rewrite distr_subst_closed; [now rewrite IH|]. cbn. rewrite length_actx by auto.
    rewrite Nat.add_0_r in H0. exact H0.
  - destruct rf; cbn in *; [discriminate|]. f_equal. auto.
Qed.

(** [actx] of σ-substituted bodies: one substitution by the values and σ. *)
Fixpoint actx_s (σ : list T.term) (bs : list (option T.term)) (rf : list T.term) : list T.term :=
  match bs with
  | [] => []
  | Some b :: bs' => let s := actx_s σ bs' rf in subst (s ++ σ) 0 b :: s
  | None :: bs' => match rf with a :: rf' => a :: actx_s σ bs' rf' | [] => [] end
  end.

Lemma length_actx_s σ bs rf : #|rf| = nassum_b bs -> #|actx_s σ bs rf| = #|bs|.
Proof.
  revert rf; induction bs as [|[b|] bs IH]; intros rf H; cbn in *; auto.
  destruct rf; cbn in *; [discriminate|]. f_equal. auto.
Qed.

Lemma actx_bsub σ bs rf : forallb napp σ = true -> #|rf| = nassum_b bs ->
  actx (bsub σ 0 bs) rf = actx_s σ bs rf.
Proof.
  revert rf; induction bs as [|[b|] bs IH]; intros rf Hσ Hl; cbn in *; auto.
  - rewrite IH by auto. f_equal. rewrite Nat.add_0_r.
    rewrite <- (length_actx_s σ bs rf Hl). rewrite <- (Nat.add_0_r #|actx_s σ bs rf|) at 1.
    apply subst_app_simpl. exact Hσ.
  - destruct rf; cbn in *; [discriminate|]. f_equal. auto.
Qed.

Lemma subst_param_rels P I : map (subst (List.rev (P ++ I)) 0) (List.rev (lz_param_rels #|P| #|I|)) = List.rev P.
Proof.
  unfold lz_param_rels. rewrite rev_involutive, map_map. apply List.nth_error_ext. intros i.
  rewrite nth_error_map, nth_error_seq, List.nth_error_rev.
  destruct (Nat.ltb_spec i #|P|); [|reflexivity]. cbn [option_map]. rewrite Nat.add_0_l.
  assert (Hs : forall s n, subst s 0 (tRel n) = match nth_error s n with Some b => lift 0 0 b | None => tRel (n - #|s|) end).
  { intros. cbn. rewrite Nat.sub_0_r. reflexivity. }
  rewrite Hs, List.nth_error_rev, length_app.
  destruct (Nat.ltb_spec (#|I| + i) (#|P| + #|I|)); [|lia].
  rewrite nth_error_app1 by lia. replace (#|P| + #|I| - S (#|I| + i)) with (#|P| - S i) by lia.
  destruct (nth_error P (#|P| - S i)) eqn:E; [|apply nth_error_None in E; lia]. cbn. now rewrite lift0.
Qed.

(** ** 9e. ι on the IL side *)

Fixpoint ibodies (f : nat -> T.term -> il) (np : nat) (bs : list (option T.term)) : list (option il) :=
  match bs with
  | [] => []
  | b :: bs' => option_map (f (#|bs'| + np)) b :: ibodies f np bs'
  end.

Lemma map_snd_ctx_trans f np (ctx : list (aname * option T.term)) :
  map snd (ctx_trans f np ctx) = ibodies f np (map snd ctx).
Proof. unfold ctx_trans. induction ctx as [|[na b] ctx IH]; cbn; [reflexivity|]. rewrite IH, length_map. reflexivity. Qed.

Lemma iassum_nassum_ctx_trans f np (ctx : list (aname * option T.term)) :
  iassum (ctx_trans f np ctx) = nassum_b (map snd ctx).
Proof. unfold ctx_trans. induction ctx as [|[na [b|]] ctx IH]; cbn; congruence. Qed.

Fixpoint bnobad (lvl : nat) (Σ : E.global_declarations) (np : nat) (bs : list (option T.term)) : Prop :=
  match bs with
  | [] => True
  | b :: bs' => bnobad lvl Σ np bs' /\
      match b with Some b => Forall (fun x => x <> Lbad) (leaves_at lvl Σ (#|bs'| + np) b) | None => True end
  end.

Section IotaIL.
Variables (Σ : E.global_declarations) (tb : tables) (l : nat).
Local Abbreviation tsS := (trans_at Σ tb (S l) strict_policy).
Local Abbreviation tsl := (trans_at Σ tb l strict_policy).

Lemma tr_closed_depth lvl X d b : closedn X b = true -> trans_at Σ tb lvl strict_policy (X + d) b = trans_at Σ tb lvl strict_policy X b.
Proof.
  intros Hc. rewrite <- (lift_closed b d X Hc) at 1. eapply tr_lift; [apply iclosed_tr|].
  intros j [Hj|Hj]; unfold trv, lvar.
  - destruct (Nat.leb_spec X j); [lia|]. destruct (Nat.ltb_spec j (X + d)), (Nat.ltb_spec j X); try lia. reflexivity.
  - destruct (Nat.leb_spec X j); [|lia]. destruct (Nat.ltb_spec (d + j) (X + d)), (Nat.ltb_spec j X); try lia.
    do 3 f_equal. lia.
Qed.

Lemma ictx_bridge : forall bs rf σ d, bclosed #|σ| bs = true -> bnobad l Σ #|σ| bs -> #|rf| = nassum_b bs ->
  forallb (fun x => iclosed 0 (tsS d x)) σ = true -> forallb (fun x => iclosed 0 (tsS d x)) rf = true ->
  map (tsS d) (actx_s σ bs rf) = ictx_subst (List.rev (map (tsS d) σ)) (ibodies tsl #|σ| bs) (map (tsS d) rf) /\
  forallb (fun x => iclosed 0 (tsS d x)) (actx_s σ bs rf) = true.
Proof.
  induction bs as [|[b|] bs IH]; intros rf σ d Hc Hn Hl Hσ Hrf;
    cbn [actx_s bclosed bnobad nassum_b ibodies map forallb ictx_subst option_map] in *; bsplit;
    [auto|destruct Hn as [Hn Hb]..].
  - destruct (IH rf σ d H Hn Hl Hσ Hrf) as [E Hs].
    assert (Hcl : forallb (fun x => iclosed 0 (tsS d x)) (actx_s σ bs rf ++ σ) = true) by (rewrite forallb_app, Hs, Hσ; reflexivity).
    pose proof (tr_subst Σ tb (S l) b (actx_s σ bs rf ++ σ) 0 d Hcl) as Es. cbn [Nat.add] in Es.
    rewrite length_app, length_actx_s in Es by exact Hl.
    rewrite tr_closed_depth in Es by exact H0. rewrite (tr_stab l Σ tb strict_policy b (#|bs| + #|σ|) Hb) in Es.
    rewrite Es, map_app, E, rev_involutive. split; [reflexivity|].
    rewrite Hs, andb_true_r. apply isubst_iclosed.
    + rewrite <- E, <- map_app, forallb_map. exact Hcl.
    + rewrite length_app, <- E, !length_map, length_actx_s by exact Hl. rewrite Nat.add_0_r. apply iclosed_tr.
  - destruct rf as [|a rf]; cbn [length map forallb ictx_subst] in *; [discriminate|]. bsplit.
    destruct (IH rf σ d H Hn ltac:(lia) Hσ H2) as [E Hs]. rewrite E. cbn [forallb]. rewrite H1, Hs. auto.
Qed.
End IotaIL.

(** ** 9f. ι: the bridge between the branch contexts at the case's
    parameters and at the parameters as relative indices *)

Lemma bodies_map_si u (Γ : E.context) : bodies (B.map_context (subst_instance u) Γ) = map (option_map (subst_instance u)) (bodies Γ).
Proof. unfold bodies, B.map_context. rewrite !map_map. reflexivity. Qed.

Lemma bclosed_map_si k u bs : bclosed k (map (option_map (subst_instance u)) bs) = bclosed k bs.
Proof. induction bs as [|[b|] bs IH]; cbn; rewrite ?length_map, ?IH, ?closedn_subst_instance; reflexivity. Qed.

Lemma nassum_map_si u bs : nassum_b (map (option_map (subst_instance u)) bs) = nassum_b bs.
Proof. induction bs as [|[b|] bs IH]; cbn; auto. Qed.

Lemma bclosed_bsub k k' s bs : bclosed (k + #|s|) bs = true -> forallb (closedn k') s = true -> bclosed (k + k') (bsub s k bs) = true.
Proof.
  induction bs as [|b bs IH]; intros Hc Hs; cbn in *; auto. bsplit. rewrite IH by auto. cbn.
  destruct b as [b|]; cbn; auto. rewrite length_bsub. rewrite Nat.add_assoc.
  apply closedn_subst_gen; auto. rewrite <- Nat.add_assoc. exact H0.
Qed.

Lemma actx_closed k' bs rf : bclosed 0 bs = true -> #|rf| = nassum_b bs -> forallb (closedn k') rf = true ->
  forallb (closedn k') (actx bs rf) = true.
Proof.
  revert rf; induction bs as [|[b|] bs IH]; intros rf Hc Hl Hr; cbn in *; bsplit; auto.
  - rewrite IH by auto. rewrite andb_true_r. rewrite <- (Nat.add_0_l k'). apply closedn_subst_gen; [now apply IH|].
    rewrite length_actx by auto. rewrite Nat.add_0_r in H0. exact H0.
  - destruct rf; cbn in *; [discriminate|]. bsplit. rewrite H1. auto.
Qed.

Lemma block_values_closed kn u bodies' : forallb (closedn 0) (tred_block_values kn u bodies') = true.
Proof.
  unfold tred_block_values. rewrite forallb_rev. unfold mapi.
  assert (H : forall n, forallb (closedn 0) (mapi_rec (fun i (_ : E.one_inductive_body) => tInd (mkInd kn i) u) bodies' n) = true).
  { induction bodies'; intros n; cbn; auto. }
  apply H.
Qed.

Lemma length_tred_subst_context σ k Γ : #|tred_subst_context σ k Γ| = #|Γ|.
Proof. induction Γ; cbn; congruence. Qed.

Lemma length_bodies Γ : #|bodies Γ| = #|Γ|.
Proof. apply length_map. Qed.

Lemma tred_context_names_ex names Γ Γ' Δ : tred_context_names names Γ = Some Δ -> #|Γ'| = #|Γ| ->
  exists Δ', tred_context_names names Γ' = Some Δ' /\ bodies Δ' = bodies Γ'.
Proof.
  revert Γ Γ' Δ; induction names as [|na names IH]; intros [|d Γ] [|d' Γ'] Δ H Hl; cbn in *; try discriminate; try lia.
  - exists []. auto.
  - destruct (tred_context_names names Γ) eqn:E; cbn in H; [|discriminate].
    destruct (IH _ Γ' _ E ltac:(lia)) as (Δ' & -> & Hb). eexists; split; [reflexivity|]. unfold bodies in *. cbn. f_equal. exact Hb.
Qed.

Lemma tred_context_values_length Δ args vals : tred_context_values Δ args = Some vals -> #|vals| = #|Δ|.
Proof.
  intros H. apply tred_context_values_actx in H as [Hl ->]. rewrite length_actx; [apply length_bodies|].
  rewrite List.length_rev. exact Hl.
Qed.

Section Iota.
Variables (Σ : E.global_declarations) (tb : tables) (l : nat).
Local Abbreviation tsS := (trans_at Σ tb (S l) strict_policy).
Local Abbreviation tsl := (trans_at Σ tb l strict_policy).

Lemma iota_contract d ind md cd u P I names FR cargs npar :
  bclosed 0 (bodies md.(E.ind_params)) = true ->
  bclosed (#|md.(E.ind_params)| + #|md.(E.ind_bodies)|) (bodies cd.(E.cstr_args)) = true ->
  tred_branch_context ind md cd u (lz_param_rels #|P| #|I|) names = Some FR ->
  bnobad l Σ (#|P| + #|I|) (bodies FR) ->
  forallb napp (P ++ I) = true ->
  forallb (fun x => iclosed 0 (tsS d x)) (P ++ I) = true ->
  forallb (fun x => iclosed 0 (tsS d x)) cargs = true ->
  #|cargs| = npar + nassum_b (bodies FR) ->
  exists FP values, tred_branch_context ind md cd u P names = Some FP /\ npar <= #|cargs| /\
    tred_context_values FP (skipn npar cargs) = Some values /\ #|values| = #|names| /\
    values = actx_s (List.rev (P ++ I)) (bodies FR) (List.rev (skipn npar cargs)) /\
    bclosed (#|P| + #|I|) (bodies FR) = true /\
    forallb (fun x => iclosed 0 (tsS d x)) values = true /\
    map (tsS d) values = ictx_subst (map (tsS d) (P ++ I)) (ibodies tsl (#|P| + #|I|) (bodies FR))
                           (List.rev (skipn npar (map (tsS d) cargs))).
Proof.
  intros Hpar Hargs HR Hnb Hnapp HPc Hac Hlen.
  set (σ := List.rev (P ++ I)).
  set (R := lz_param_rels #|P| #|I|).
  set (paramsI := B.map_context (subst_instance u) md.(E.ind_params)).
  set (Fi := B.map_context (subst_instance u)
               (tred_subst_context (tred_block_values (inductive_mind ind) (tred_abstract_instance md) md.(E.ind_bodies))
                  #|md.(E.ind_params)| cd.(E.cstr_args))).
  unfold tred_branch_context, tred_parameter_values in HR. fold paramsI Fi R in HR.
  destruct (tred_context_values paramsI R) as [vR|] eqn:EvR; [|discriminate].
  apply tred_context_values_actx in EvR as [HlR EvR].
  assert (HlenR : #|R| = #|P|) by (unfold R, lz_param_rels; rewrite List.length_rev, length_map, length_seq; reflexivity).
  assert (HbP : bclosed 0 (bodies paramsI) = true) by (unfold paramsI; rewrite bodies_map_si, bclosed_map_si; exact Hpar).
  (* the parameter values at P are the σ-images of those at R *)
  assert (EvP : tred_context_values paramsI P = Some (map (subst σ 0) vR)).
  { rewrite tred_context_values_exists by (rewrite <- HlR; lia). f_equal. rewrite EvR, map_subst_actx.
    - unfold σ, R. rewrite subst_param_rels. reflexivity.
    - exact HbP.
    - rewrite List.length_rev. exact HlR. }
  unfold tred_branch_context, tred_parameter_values. fold paramsI Fi. rewrite EvP. (* the fields *)
  assert (HbFi : bclosed #|vR| (bodies Fi) = true).
  { unfold Fi. rewrite bodies_map_si, bclosed_map_si, bodies_tred_subst_context.
    rewrite EvR, length_actx by (rewrite List.length_rev; exact HlR).
    unfold paramsI, B.map_context. rewrite length_bodies, length_map.
    pose proof (bclosed_bsub #|md.(E.ind_params)| 0
      (tred_block_values (inductive_mind ind) (tred_abstract_instance md) md.(E.ind_bodies)) (bodies cd.(E.cstr_args))) as Hb.
    rewrite Nat.add_0_r in Hb. apply Hb; [|apply block_values_closed].
    unfold tred_block_values. rewrite List.length_rev, mapi_length. exact Hargs. }
  destruct (tred_context_names_ex names (tred_subst_context vR 0 Fi) (tred_subst_context (map (subst σ 0) vR) 0 Fi) FR HR)
    as (FP & EFP & HbFP); [rewrite !length_tred_subst_context; reflexivity|].
  exists FP.
  assert (HbFR : bodies FR = bsub vR 0 (bodies Fi)).
  { rewrite (bodies_tred_context_names _ _ _ HR), bodies_tred_subst_context. reflexivity. }
  assert (HbFP' : bodies FP = bsub σ 0 (bodies FR)).
  { rewrite HbFP, bodies_tred_subst_context, HbFR, bsub_bsub by exact HbFi. reflexivity. }
  assert (HnFP : nassum_b (bodies FP) = nassum_b (bodies FR)) by (rewrite HbFP', nassum_bsub; reflexivity).
  assert (Hskip : #|skipn npar cargs| = nassum_b (bodies FP)) by (rewrite length_skipn, HnFP; lia).
  exists (actx (bodies FP) (List.rev (skipn npar cargs))).
  split; [exact EFP|]. split; [lia|]. split; [now apply tred_context_values_exists|].
  split.
  { rewrite length_actx by (rewrite List.length_rev; exact Hskip). rewrite length_bodies.
    symmetry. apply tred_context_names_len in EFP. lia. }
  assert (Hσn : forallb napp σ = true) by (unfold σ; rewrite forallb_rev; exact Hnapp).
  rewrite HbFP', actx_bsub by (auto; rewrite List.length_rev, <- HnFP; exact Hskip).
  split; [reflexivity|].
  (* closedness of FR's bodies at the parameters *)
  assert (HbFRc : bclosed #|σ| (bodies FR) = true).
  { rewrite HbFR. rewrite <- (Nat.add_0_l #|σ|). apply bclosed_bsub; [exact HbFi|].
    rewrite EvR. apply actx_closed; [exact HbP|rewrite List.length_rev; exact HlR|].
    rewrite forallb_rev. unfold R, lz_param_rels. rewrite forallb_rev, forallb_map. apply forallb_forall.
    intros k Hk. apply in_seq in Hk. cbn. apply Nat.ltb_lt. unfold σ. rewrite List.length_rev, length_app. lia. }
  assert (Hσc : forallb (fun x => iclosed 0 (tsS d x)) σ = true) by (unfold σ; rewrite forallb_rev; exact HPc).
  assert (Hrc : forallb (fun x => iclosed 0 (tsS d x)) (List.rev (skipn npar cargs)) = true).
  { rewrite forallb_rev. apply forallb_forall. intros x Hx. assert (Hx' : In x cargs) by (rewrite <- (firstn_skipn npar cargs); apply in_or_app; right; exact Hx).
    eapply forallb_forall in Hac; eauto. }
  assert (Hnp : #|σ| = #|P| + #|I|) by (unfold σ; rewrite List.length_rev, length_app; reflexivity).
  rewrite Hnp in HbFRc. split; [exact HbFRc|].
  destruct (ictx_bridge Σ tb l (bodies FR) (List.rev (skipn npar cargs)) σ d) as [E Hc]; rewrite ?Hnp; auto.
  - rewrite List.length_rev, <- HnFP. exact Hskip.
  - split; [exact Hc|]. rewrite E, Hnp. unfold σ. rewrite map_rev, rev_involutive, map_rev, skipn_map. reflexivity.
Qed.
End Iota.

Lemma nth_error_combine_inv {A B} (C : list A) (D : list B) k x y :
  nth_error (combine C D) k = Some (x, y) -> nth_error C k = Some x /\ nth_error D k = Some y.
Proof.
  revert D k; induction C as [|c C IH]; intros [|dd D] [|k] H; cbn in *; try discriminate.
  - now injection H as -> ->.
  - auto.
Qed.

Lemma cv_go_nth md id ind u pars k brs ctxs n cvk br : cv_go md id ind u pars k brs = Some ctxs ->
  nth_error ctxs n = Some cvk -> nth_error brs n = Some br ->
  exists cd FR, nth_error id.(E.ind_ctors) (k + n) = Some cd /\ lz_fields_context ind u md cd pars br.(T.bcontext) = Some FR /\
    cvk = map (fun d => (d.(B.decl_name), d.(B.decl_body))) FR.
Proof.
  revert k ctxs n; induction brs as [|b brs IH]; intros k ctxs n H Hc Hb; cbn in H; [destruct n; discriminate|].
  destruct (nth_error _ k) as [cd|] eqn:Ecd; [|discriminate].
  destruct (lz_fields_context _ _ _ _ _ _) as [FR|] eqn:EF; [|discriminate].
  destruct (cv_go _ _ _ _ _ _ brs) as [rest|] eqn:Er; [|discriminate]. injection H as <-.
  destruct n as [|n]; cbn in Hc, Hb.
  - injection Hc as <-. injection Hb as <-. exists cd, FR. rewrite Nat.add_0_r. auto.
  - destruct (IH _ _ _ Er Hc Hb) as (cd' & FR' & E1 & E2 & E3). exists cd', FR'. rewrite <- Nat.add_succ_comm. auto.
Qed.

Lemma ctx_leaves_bnobad lvl Σ np (L : leaf -> Prop) ctx : ~ L Lbad ->
  Forall L (ctx_leaves (leaves_at lvl Σ) np ctx) -> bnobad lvl Σ np (map snd ctx).
Proof.
  intros Hb. unfold ctx_leaves. induction ctx as [|[na [b|]] ctx IH]; cbn; intros H; auto.
  apply Forall_app in H as [H1 H2]. split; [auto|]. rewrite length_map.
  eapply Forall_mp; [exact H1|]. intros x Hx E. subst. contradiction.
Qed.

Lemma htest_impl (P Q : T.term -> bool) : (forall t, P t = true -> Q t = true) -> forall t, htest P t = true -> htest Q t = true.
Proof.
  intros HPQ. induction t using ast_ind; intros Ht; cbn in Ht |- *; bsplit; fall; rewrite ?HPQ by assumption; cbn; bintro; auto.
  all: try (apply forallb_Forall_iff; fmp2; auto; fail).
  all: try (apply forallb_Forall_iff; fmp2; destruct Hx; bsplit; bintro; auto; fail).
  destruct (T.pinvert p) eqn:E; cbn in *; auto.
  match goal with HI : forall l, Some _ = Some l -> _ |- _ => specialize (HI _ eq_refl) end.
  fall. apply forallb_Forall_iff; fmp2; auto.
Qed.

Lemma rfrag_napp Σ t : rfrag Σ t = true -> napp t = true.
Proof. apply htest_impl. intros []; cbn; auto. Qed.

Lemma case_pars_app (f : T.term -> il) p : case_pars f p = map f (T.pparams p ++ case_indices p).
Proof. unfold case_pars, case_indices. rewrite map_app. destruct (T.pinvert p); reflexivity. Qed.

(** ** 9g. Leaves under lifting, substitution and the level bound *)

Definition lvv (d j : nat) : list leaf := if Nat.ltb j d then [] else [Latom (AHyp (j - d))].

Lemma lvv_S d x : lvv (S d) (S x) = lvv d x.
Proof. unfold lvv. destruct (Nat.ltb_spec (S x) (S d)), (Nat.ltb_spec x d); try lia; reflexivity. Qed.

Definition lv_ok n k d1 d2 : Prop := forall j, lvv d1 (lvar n k j) = lvv d2 j.

Lemma lv_ok_S n k d1 d2 : lv_ok n k d1 d2 -> lv_ok n (S k) (S d1) (S d2).
Proof. intros H [|j]; [reflexivity|]. rewrite lvar_S, !lvv_S. apply H. Qed.

Lemma lv_ok_plus m n k d1 d2 : lv_ok n k d1 d2 -> lv_ok n (m + k) (m + d1) (m + d2).
Proof. induction m; cbn; auto using lv_ok_S. Qed.

Lemma case_leaves_map Σ lvl ci (f g : T.term -> T.term) (h : nat -> T.term -> T.term) k p brs :
  case_leaves Σ lvl ci (map_predicate id f g p) (map_branches_k h k brs) = case_leaves Σ lvl ci p brs.
Proof. unfold case_leaves. rewrite case_view_map, case_indices_map. cbn. rewrite length_map. reflexivity. Qed.

Lemma lv_lift lvl Σ : forall t n k d1 d2, lv_ok n k d1 d2 -> leaves_at lvl Σ d1 (lift n k t) = leaves_at lvl Σ d2 t.
Proof.
  induction t using ast_ind; intros n0 k0 d1 d2 Hok; cbn [lift]; autorewrite with lv; try reflexivity.
  - apply Hok.
  - auto.
  - f_equal; eauto using lv_ok_S.
  - f_equal; eauto using lv_ok_S.
  - f_equal; [eauto|f_equal; eauto using lv_ok_S].
  - f_equal; [eauto|]. rewrite map_map. f_equal. apply map_ext_Forall. fmp. auto.
  - rewrite case_view_map, case_leaves_map, ninv_map_predicate. cbn [T.pparams T.pinvert T.preturn T.pcontext map_predicate T.puinst id].
    rewrite (IHt n0 (#|T.pcontext p| + k0) (#|T.pcontext p| + d1) (#|T.pcontext p| + d2)) by (apply lv_ok_plus; exact Hok).
    rewrite (IHt0 n0 k0 d1 d2 Hok).
    assert (E1 : concat (map (leaves_at lvl Σ d1) (map (lift n0 k0) (T.pparams p))) = concat (map (leaves_at lvl Σ d2) (T.pparams p)))
      by (rewrite map_map; f_equal; apply map_ext_Forall; fmp; auto).
    assert (E2 : match option_map (map (lift n0 k0)) (T.pinvert p) with Some l => concat (map (leaves_at lvl Σ d1) l) | None => [] end =
                 match T.pinvert p with Some l => concat (map (leaves_at lvl Σ d2) l) | None => [] end).
    { destruct (T.pinvert p) eqn:E; cbn; [|reflexivity]. rewrite map_map. f_equal. apply map_ext_Forall.
      specialize (H0 _ eq_refl). fmp. auto. }
    assert (E3 : concat (map (fun br => leaves_at lvl Σ (#|T.bcontext br| + d1) (T.bbody br)) (map_branches_k (lift n0) k0 brs)) =
                 concat (map (fun br => leaves_at lvl Σ (#|T.bcontext br| + d2) (T.bbody br)) brs)).
    { rewrite map_map. f_equal. apply map_ext_Forall. fmp. destruct x; cbn. apply Hx. apply lv_ok_plus. exact Hok. }
    rewrite E1, E2, E3. reflexivity.
  - rewrite (IHt n0 k0 d1 d2 Hok). reflexivity.
  - rewrite map_map, length_map. f_equal. apply map_ext_Forall. fmp. destruct x, Hx; cbn in *. f_equal; auto using lv_ok_plus.
  - rewrite cofix_meta_map, map_map, length_map. do 4 f_equal. apply map_ext_Forall. fmp. destruct x, Hx; cbn in *.
    f_equal; auto using lv_ok_plus.
Qed.

Lemma lv_lift0 lvl Σ m d a : leaves_at lvl Σ (m + d) (lift m 0 a) = leaves_at lvl Σ d a.
Proof.
  apply lv_lift. intros j. unfold lvv, lvar. cbn [Nat.leb].
  destruct (Nat.ltb_spec (m + j) (m + d)), (Nat.ltb_spec j d); try lia; [reflexivity|]. do 3 f_equal. lia.
Qed.

Lemma lv_closed_depth lvl Σ X d b : closedn X b = true -> leaves_at lvl Σ (X + d) b = leaves_at lvl Σ X b.
Proof.
  intros Hc. rewrite <- (lift_closed b d X Hc) at 1. apply lv_lift. intros j. unfold lvv, lvar.
  destruct (Nat.leb_spec X j).
  - destruct (Nat.ltb_spec (d + j) (X + d)), (Nat.ltb_spec j X); try lia. do 3 f_equal. lia.
  - destruct (Nat.ltb_spec j (X + d)), (Nat.ltb_spec j X); try lia. reflexivity.
Qed.

Ltac fapp := repeat match goal with
  | |- Forall _ (_ ++ _) => apply List.Forall_app; split
  | |- Forall _ (_ :: _) => constructor
  end.

Lemma lv_subst lvl Σ (Lp : leaf -> Prop) : forall t s m d,
  Forall (fun a => Forall Lp (leaves_at lvl Σ d a)) s -> Forall Lp (leaves_at lvl Σ (m + #|s| + d) t) ->
  Forall Lp (leaves_at lvl Σ (m + d) (subst s m t)).
Proof.
  induction t using ast_ind; intros s0 m d Hs Ht; cbn [subst]; autorewrite with lv in *; fsplitL; auto.
  - destruct (Nat.leb_spec m n).
    + destruct (nth_error s0 (n - m)) eqn:E.
      * rewrite lv_lift0. eapply Forall_forall in Hs; [exact Hs|eapply nth_error_In; eauto].
      * apply nth_error_None in E. rewrite lv_rel. destruct (Nat.ltb_spec (n - #|s0|) (m + d)); [constructor|].
        destruct (Nat.ltb_spec n (m + #|s0| + d)); [lia|]. inversion Ht; subst. constructor; [|constructor].
        replace (n - #|s0| - (m + d)) with (n - (m + #|s0| + d)) by lia. assumption.
    + rewrite lv_rel. destruct (Nat.ltb_spec n (m + d)); [constructor|lia].
  - fapp; auto. exact (IHt2 s0 (S m) d Hs ltac:(assumption)).
  - fapp; auto. exact (IHt2 s0 (S m) d Hs ltac:(assumption)).
  - fapp; auto. exact (IHt3 s0 (S m) d Hs ltac:(assumption)).
  - rewrite lv_mkApps. fapp; [auto|]. apply Forall_concat_map_intro. apply Forall_map_intro.
    fmpN. intros x Hx Hx'; cbn beta in *. auto.
  - rewrite case_view_map, case_leaves_map, ninv_map_predicate. cbn [T.pparams T.pinvert T.preturn T.pcontext map_predicate T.puinst id].
    fapp; auto.
    + apply Forall_concat_map_intro. apply Forall_map_intro. fmpN. intros x Hx Hx'; cbn beta in *. auto.
    + destruct (T.pinvert p) eqn:E; cbn in *; [|constructor]. specialize (H0 _ eq_refl). fsplitL.
      apply Forall_concat_map_intro. apply Forall_map_intro. fmpN. intros x Hx Hx'; cbn beta in *. auto.
    + replace (#|T.pcontext p| + (m + d)) with ((#|T.pcontext p| + m) + d) by lia. apply IHt; auto.
      replace (#|T.pcontext p| + m + #|s0| + d) with (#|T.pcontext p| + (m + #|s0| + d)) by lia. assumption.
    + apply Forall_concat_map_intro. apply Forall_map_intro. fmpN. intros [] Hx Hx'; cbn in *.
      replace (#|bcontext| + (m + d)) with ((#|bcontext| + m) + d) by lia. apply Hx; auto.
      replace (#|bcontext| + m + #|s0| + d) with (#|bcontext| + (m + #|s0| + d)) by lia. assumption.
  - apply Forall_concat_map_intro. apply Forall_map_intro. rewrite length_map. fmpN.
    intros [] [Hx1 Hx2] Hx'; cbn in *. fsplitL. fapp; auto.
    replace (#|mfix| + (m + d)) with ((#|mfix| + m) + d) by lia. apply Hx2; auto.
    replace (#|mfix| + m + #|s0| + d) with (#|mfix| + (m + #|s0| + d)) by lia. assumption.
  - rewrite cofix_meta_map, length_map. fapp; auto. apply Forall_concat_map_intro. apply Forall_map_intro. fmpN.
    intros [] [Hx1 Hx2] Hx'; cbn in *. fsplitL. fapp; auto.
    replace (#|mfix| + (m + d)) with ((#|mfix| + m) + d) by lia. apply Hx2; auto.
    replace (#|mfix| + m + #|s0| + d) with (#|mfix| + (m + #|s0| + d)) by lia. assumption.
Qed.

Lemma ctx_leaves_stab (f g : nat -> T.term -> list leaf) np ctx :
  (forall d t, Forall (fun x => x <> Lbad) (g d t) -> f d t = g d t) ->
  Forall (fun x => x <> Lbad) (ctx_leaves g np ctx) -> ctx_leaves f np ctx = ctx_leaves g np ctx.
Proof.
  intros H. unfold ctx_leaves. induction ctx as [|[na [b|]] ctx IH]; cbn; intros Hn; auto.
  apply Forall_app in Hn as [H1 H2]. rewrite H by exact H1. f_equal. auto.
Qed.

Lemma lv_stab : forall l Σ t d, Forall (fun x => x <> Lbad) (leaves_at l Σ d t) ->
  leaves_at (S l) Σ d t = leaves_at l Σ d t.
Proof.
  induction l as [|l IHl]; intros Σ t; induction t using ast_ind; intros d Hn;
    autorewrite with lv in Hn |- *; fsplitL; try reflexivity.
  all: try solve [eauto].
  all: try (do 2 f_equal; eauto; fail).
  all: try (f_equal; eauto; fail).
  all: try (f_equal; [eauto|f_equal; eauto]; fail).
  all: try (f_equal; [eauto|f_equal; [eauto|eauto]]; fail).
  all: try (f_equal; [eauto|]; f_equal; apply map_ext_Forall; fmpN; intros; eauto; fail).
  all: try (match goal with |- context [cofix_meta] => idtac end; do 4 f_equal; apply map_ext_Forall; fmpN;
            intros [] [Hx1 Hx2] Hx'; cbn in *; apply Forall_app in Hx' as [? ?]; rewrite Hx1, Hx2 by auto; reflexivity).
  all: try (f_equal; apply map_ext_Forall; fmpN;
            intros [] [Hx1 Hx2] Hx'; cbn in *; apply Forall_app in Hx' as [? ?]; rewrite Hx1, Hx2 by auto; reflexivity).
  all: match goal with |- context [case_leaves ?Σ _ ?ci ?p ?brs] =>
    do 2 f_equal;
    refine (f_equal2 (@app leaf) _ _); [f_equal; apply map_ext_Forall; fmpN; intros; eauto|];
    refine (f_equal2 (@app leaf) _ _);
    [destruct (T.pinvert p) eqn:E; [|reflexivity]; match goal with HI : forall l, Some _ = Some l -> _ |- _ => specialize (HI _ eq_refl) end;
     fsplitL; f_equal; apply map_ext_Forall; fmpN; intros; eauto|];
    refine (f_equal2 (@app leaf) _ _); [eauto|];
    refine (f_equal2 (@app leaf) _ _); [eauto|];
    refine (f_equal2 (@app leaf) _ _); [f_equal; apply map_ext_Forall; fmpN; intros; eauto|];
    unfold case_leaves in *; destruct (case_view Σ ci p brs); [|reflexivity];
    first [ match goal with H6 : Forall _ [Lbad] |- _ => inversion H6; congruence end
          | f_equal; apply map_ext_Forall; apply Forall_forall; intros ctx Hctx;
            apply ctx_leaves_stab; [intros; apply IHl; auto|];
            match goal with H6 : Forall _ (concat _) |- _ => apply Forall_concat_map_inv in H6;
              eapply Forall_forall in H6; [exact H6|exact Hctx] end ]
  end.
Qed.

(** ** 9h. [rfrag] under lifting and substitution *)

Lemma is_some_tred_context_values Δ args : is_some (tred_context_values Δ args) = Nat.eqb #|args| (nassum_b (bodies Δ)).
Proof.
  destruct (Nat.eqb_spec #|args| (nassum_b (bodies Δ))) as [E|E].
  - now rewrite tred_context_values_exists.
  - destruct (tred_context_values Δ args) eqn:Ev; [|reflexivity]. apply tred_context_values_actx in Ev. tauto.
Qed.

Lemma is_some_tred_context_names names Γ : is_some (tred_context_names names Γ) = Nat.eqb #|names| #|Γ|.
Proof.
  revert Γ; induction names as [|na names IH]; intros [|d Γ]; cbn; try reflexivity.
  rewrite <- IH. destruct (tred_context_names names Γ); reflexivity.
Qed.

Lemma is_some_bind {A B} (o : option A) (f : A -> option B) : is_some (match o with Some x => f x | None => None end) =
  match o with Some x => is_some (f x) | None => false end.
Proof. destruct o; reflexivity. Qed.

Lemma is_some_bind_some {A B} (o : option A) (f : A -> B) :
  is_some (match o with Some x => Some (f x) | None => None end) = is_some o.
Proof. destruct o; reflexivity. Qed.

Lemma nassum_bodies_si u Γ : nassum_b (bodies (B.map_context (subst_instance u) Γ)) = nassum_b (bodies Γ).
Proof. rewrite bodies_map_si. apply nassum_map_si. Qed.

Lemma length_map_context {A B} (f : A -> B) Γ : #|B.map_context f Γ| = #|Γ|.
Proof. apply length_map. Qed.

Lemma is_some_branch_context ind md cd u u' P P' names : #|P| = #|P'| ->
  is_some (tred_branch_context ind md cd u P names) = is_some (tred_branch_context ind md cd u' P' names).
Proof.
  intros Hl. unfold tred_branch_context, tred_parameter_values.
  destruct (tred_context_values (B.map_context (subst_instance u) _) P) eqn:E1;
  destruct (tred_context_values (B.map_context (subst_instance u') _) P') eqn:E2; try reflexivity.
  - rewrite !is_some_tred_context_names, !length_tred_subst_context; unfold TemplateRed.B.map_context; rewrite ?length_map. reflexivity.
  - exfalso. pose proof (f_equal is_some E1) as F1. pose proof (f_equal is_some E2) as F2.
    rewrite is_some_tred_context_values, nassum_bodies_si in F1, F2. cbn in *. rewrite Hl in F1. congruence.
  - exfalso. pose proof (f_equal is_some E1) as F1. pose proof (f_equal is_some E2) as F2.
    rewrite is_some_tred_context_values, nassum_bodies_si in F1, F2. cbn in *. rewrite Hl in F1. congruence.
Qed.

Lemma is_some_predicate_context ci md id p p' : #|T.pparams p| = #|T.pparams p'| -> T.pcontext p = T.pcontext p' ->
  is_some (tred_predicate_context ci md id p) = is_some (tred_predicate_context ci md id p').
Proof.
  intros Hl Hc. unfold tred_predicate_context, tred_parameter_values. rewrite <- Hc.
  destruct (tred_context_values (B.map_context (subst_instance (T.puinst p)) _) (T.pparams p)) eqn:E1;
  destruct (tred_context_values (B.map_context (subst_instance (T.puinst p')) _) (T.pparams p')) eqn:E2;
  try (exfalso; pose proof (f_equal is_some E1) as F1; pose proof (f_equal is_some E2) as F2;
       rewrite is_some_tred_context_values, nassum_bodies_si in F1, F2; cbn in *; rewrite Hl in F1; congruence);
  try reflexivity.
  destruct (T.pcontext p) as [|self names]; [reflexivity|].
  rewrite !is_some_bind_some, !is_some_tred_context_names, !length_tred_subst_context.
  unfold TemplateRed.B.map_context. rewrite !length_map. reflexivity.
Qed.

Lemma brs_ready_ext ind md id u u' P P' k brs brs' : #|P| = #|P'| -> map T.bcontext brs = map T.bcontext brs' ->
  brs_ready ind md id u P k brs = brs_ready ind md id u' P' k brs'.
Proof.
  intros Hl. revert k brs'; induction brs as [|br brs IH]; intros k [|br' brs'] Hb; cbn in Hb; try discriminate; [reflexivity|].
  injection Hb as Hb1 Hb2. cbn. destruct (nth_error _ k); [|reflexivity].
  rewrite (is_some_branch_context ind md _ u u' P P' (T.bcontext br) Hl), Hb1, (IH (S k) brs' Hb2). reflexivity.
Qed.

Lemma case_ready_ext Σ ci p p' brs brs' : #|T.pparams p| = #|T.pparams p'| -> T.pcontext p = T.pcontext p' ->
  map T.bcontext brs = map T.bcontext brs' -> case_ready Σ ci p brs = case_ready Σ ci p' brs'.
Proof.
  intros Hl Hc Hb. unfold case_ready. destruct (tred_inductive Σ (ci_ind ci)) as [[md id]|]; [|reflexivity].
  rewrite (is_some_predicate_context ci md id p p' Hl Hc), (brs_ready_ext _ _ _ _ (T.puinst p') _ (T.pparams p') _ _ brs' Hl Hb).
  reflexivity.
Qed.

Lemma rfrag_mkApps Σ f args : rfrag Σ f = true -> forallb (rfrag Σ) args = true -> rfrag Σ (mkApps f args) = true.
Proof.
  intros Hf Ha. destruct args as [|a args]; [exact Hf|]. destruct (isApp f) eqn:Ea.
  - destruct f; try discriminate. cbn [mkApps]. unfold rfrag in *. cbn [htest rnode napp_node] in Hf |- *. bsplit.
    destruct args0 as [|b args0]; [discriminate|].
    rewrite H, H0, forallb_app, H1, Ha. reflexivity.
  - rewrite mkApps_tApp_normal by (auto; discriminate). unfold rfrag in *. cbn [htest rnode napp_node].
    rewrite Ea, Hf. cbn. exact Ha.
Qed.

Lemma rfrag_lift Σ : forall t n k, rfrag Σ (lift n k t) = rfrag Σ t.
Proof.
  unfold rfrag. induction t using ast_ind; intros n0 k0; cbn [lift htest rnode]; auto.
  all: try (rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; reflexivity).
  - cbn [napp_node]. rewrite isApp_lift, IHt, (forallb_map_ext_Forall _ _ (htest (rnode Σ)) args) by (fmp; auto).
    destruct args; reflexivity.
  - rewrite (case_ready_ext Σ ci (map_predicate id (lift n0 k0) (lift n0 (#|pcontext p| + k0)) p) p
               (map_branches_k (lift n0) k0 brs) brs);
      [|try (cbn; rewrite ?length_map; reflexivity); try (apply map_bcontext_map_branches)..].
    cbn [T.pparams T.preturn T.pinvert T.pcontext map_predicate]. f_equal.
    rewrite IHt, IHt0, (forallb_map_ext_Forall _ _ (htest (rnode Σ)) (T.pparams p)) by (fmp; auto).
    rewrite (forallb_map_ext_Forall _ _ (fun br => htest (rnode Σ) (T.bbody br)) brs) by (fmp; destruct x; cbn; auto).
    destruct (T.pinvert p) eqn:E; cbn; [|reflexivity].
    rewrite (forallb_map_ext_Forall _ _ (htest (rnode Σ)) l) by (specialize (H0 _ eq_refl); fmp; auto). reflexivity.
  - apply forallb_map_ext_Forall. fmp. destruct x, Hx as [Hy1 Hy2]; cbn. now rewrite Hy1, Hy2.
  - apply forallb_map_ext_Forall. fmp. destruct x, Hx as [Hy1 Hy2]; cbn. now rewrite Hy1, Hy2.
Qed.

Lemma rfrag_subst Σ : forall t s k, forallb (rfrag Σ) s = true -> rfrag Σ t = true -> rfrag Σ (subst s k t) = true.
Proof.
  induction t using ast_ind; intros s0 k0 Hs Ht; cbn [subst].
  all: try (unfold rfrag in Ht; cbn in Ht; discriminate).
  - destruct (Nat.leb k0 n); [|exact Ht]. destruct (nth_error s0 (n - k0)) eqn:E; [|reflexivity].
    rewrite rfrag_lift. eapply forallb_forall in Hs; [exact Hs|eapply nth_error_In; eauto].
  - exact Ht.
  - unfold rfrag in *. cbn [htest rnode] in Ht |- *. bsplit. fold (rfrag Σ) in *. rewrite IHt1, IHt2 by auto. reflexivity.
  - unfold rfrag in *. cbn [htest rnode] in Ht |- *. bsplit. fold (rfrag Σ) in *. rewrite IHt1, IHt2 by auto. reflexivity.
  - unfold rfrag in *. cbn [htest rnode] in Ht |- *. bsplit. fold (rfrag Σ) in *. rewrite IHt1, IHt2, IHt3 by auto. reflexivity.
  - unfold rfrag in Ht. cbn [htest rnode] in Ht. bsplit. fold (rfrag Σ) in *. apply rfrag_mkApps; [auto|].
    apply forallb_forall. intros x Hx. apply in_map_iff in Hx as (y & <- & Hy).
    match goal with HI : Forall (fun _ => forall _, _) args |- _ => eapply (proj1 (Forall_forall _ _) HI y Hy) end; [exact Hs|].
    match goal with HF : forallb (rfrag Σ) args = true |- _ => eapply forallb_forall in HF; eauto end.
  - exact Ht.
  - exact Ht.
  - exact Ht.
  - unfold rfrag in *. cbn [htest rnode] in Ht |- *. bsplit. fold (rfrag Σ) in *.
    rewrite (case_ready_ext Σ ci (map_predicate id (subst s0 k0) (subst s0 (#|pcontext p| + k0)) p) p
               (map_branches_k (subst s0) k0 brs) brs);
      [|try (cbn; rewrite ?length_map; reflexivity); try (apply map_bcontext_map_branches)..].
    cbn [T.pparams T.preturn T.pinvert T.pcontext map_predicate].
    match goal with HR : case_ready Σ ci p brs = true |- _ => rewrite HR end. cbn [andb].
    rewrite IHt, IHt0 by auto. bintro; auto.
    + apply forallb_forall. intros x Hx. apply in_map_iff in Hx as (y & <- & Hy).
      match goal with HI : Forall (fun _ => forall _, _) (T.pparams p) |- _ => eapply (proj1 (Forall_forall _ _) HI y Hy) end; [exact Hs|].
      match goal with HF : forallb (rfrag Σ) (T.pparams p) = true |- _ => eapply forallb_forall in HF; eauto end.
    + destruct (T.pinvert p) eqn:E; cbn in *; [|reflexivity].
      match goal with HI : forall l, Some _ = Some l -> _ |- _ => specialize (HI _ eq_refl) end.
      apply forallb_forall. intros x Hx. apply in_map_iff in Hx as (y & <- & Hy).
      match goal with HI : Forall (fun _ => forall _, _) l |- _ => eapply (proj1 (Forall_forall _ _) HI y Hy) end; [exact Hs|].
      match goal with HF : forallb (rfrag Σ) l = true |- _ => eapply forallb_forall in HF; eauto end.
    + apply forallb_forall. intros x Hx. apply in_map_iff in Hx as (y & <- & Hy). destruct y as [bc bb]; cbn.
      match goal with HI : Forall (fun _ => forall _, _) brs |- _ => eapply (proj1 (Forall_forall _ _) HI _ Hy) end; [exact Hs|].
      match goal with HF : forallb _ brs = true |- _ => eapply forallb_forall in HF; [exact HF|exact Hy] end.
  - unfold rfrag in *. cbn [htest rnode] in Ht |- *. fold (rfrag Σ) in *. rewrite IHt by auto. reflexivity.
  - unfold rfrag in *. cbn [htest rnode] in Ht |- *. bsplit. fold (rfrag Σ) in *.
    apply forallb_forall. intros x Hx. apply in_map_iff in Hx as (y & <- & Hy).
    match goal with HI : Forall _ mfix |- _ => destruct (proj1 (Forall_forall _ _) HI y Hy) as [Hy1 Hy2] end.
    match goal with HF : forallb _ mfix = true |- _ => pose proof (proj1 (forallb_forall _ _) HF y Hy) as Hz end.
    cbn in Hz |- *. bsplit. fold (rfrag Σ) in *. rewrite Hy1, Hy2 by auto. reflexivity.
  - unfold rfrag in *. cbn [htest rnode] in Ht |- *. bsplit. fold (rfrag Σ) in *.
    apply forallb_forall. intros x Hx. apply in_map_iff in Hx as (y & <- & Hy).
    match goal with HI : Forall _ mfix |- _ => destruct (proj1 (Forall_forall _ _) HI y Hy) as [Hy1 Hy2] end.
    match goal with HF : forallb _ mfix = true |- _ => pose proof (proj1 (forallb_forall _ _) HF y Hy) as Hz end.
    cbn in Hz |- *. bsplit. fold (rfrag Σ) in *. rewrite Hy1, Hy2 by auto. reflexivity.
Qed.

Lemma rfrag_subst_instance Σ u : forall t, rfrag Σ (subst_instance u t) = rfrag Σ t.
Proof.
  unfold rfrag. induction t using ast_ind; cbn [subst_instance subst_instance_constr htest rnode]; auto.
  all: try (fold (@subst_instance T.term _) in *; rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; reflexivity).
  - fold (@subst_instance T.term _) in *. cbn [napp_node]. rewrite IHt.
    rewrite (forallb_map_ext_Forall _ _ (htest (rnode Σ)) args) by (fmp; auto).
    destruct t; cbn; destruct args; reflexivity.
  - fold (@subst_instance T.term _) in *.
    rewrite (case_ready_ext Σ ci (map_predicate (subst_instance_instance u) (subst_instance u) (subst_instance u) p) p
               (map (map_branch (subst_instance u)) brs) brs);
      [|try (cbn; rewrite ?length_map; reflexivity); try (apply map_bcontext_map_branch)..].
    cbn [T.pparams T.preturn T.pinvert T.pcontext map_predicate]. f_equal.
    rewrite IHt, IHt0, (forallb_map_ext_Forall _ _ (htest (rnode Σ)) (T.pparams p)) by (fmp; auto).
    rewrite (forallb_map_ext_Forall _ _ (fun br => htest (rnode Σ) (T.bbody br)) brs) by (fmp; destruct x; cbn; auto).
    destruct (T.pinvert p) eqn:E; cbn; [|reflexivity].
    rewrite (forallb_map_ext_Forall _ _ (htest (rnode Σ)) l) by (specialize (H0 _ eq_refl); fmp; auto). reflexivity.
  - fold (@subst_instance T.term _) in *. apply forallb_map_ext_Forall. fmp. destruct x, Hx as [Hy1 Hy2]; cbn in *. now rewrite Hy1, Hy2.
  - fold (@subst_instance T.term _) in *. apply forallb_map_ext_Forall. fmp. destruct x, Hx as [Hy1 Hy2]; cbn in *. now rewrite Hy1, Hy2.
Qed.

Lemma rfrag_mkApps_inv Σ f args : rfrag Σ (mkApps f args) = true -> forallb (rfrag Σ) args = true.
Proof.
  destruct args as [|a args]; [reflexivity|]. destruct f; cbn [mkApps]; unfold rfrag; cbn [htest rnode]; intros H; bsplit;
    fold (rfrag Σ) in *; auto.
  rewrite forallb_app in H1. bsplit. auto.
Qed.

Lemma case_leaves_ext Σ lvl ci p p' brs brs' :
  T.puinst p = T.puinst p' -> #|T.pparams p| = #|T.pparams p'| -> ninv p = ninv p' ->
  map T.bcontext brs = map T.bcontext brs' -> case_leaves Σ lvl ci p brs = case_leaves Σ lvl ci p' brs'.
Proof.
  intros Hu Hp Hi Hb. unfold case_leaves. rewrite (case_view_ext Σ ci p p' brs brs') by auto.
  rewrite !length_case_indices, Hp, Hi. reflexivity.
Qed.

(** ** 9i. The invariant along the ι contraction *)

Definition brfrag Σ (bs : list (option T.term)) : bool :=
  forallb (fun b => match b with Some b => rfrag Σ b | None => true end) bs.

Lemma brfrag_bsub Σ s k bs : brfrag Σ bs = true -> forallb (rfrag Σ) s = true -> brfrag Σ (bsub s k bs) = true.
Proof.
  unfold brfrag. induction bs as [|[b|] bs IH]; cbn; intros H Hs; bsplit; auto. rewrite IH by auto.
  rewrite rfrag_subst by auto. reflexivity.
Qed.

Lemma brfrag_map_si Σ u bs : brfrag Σ (map (option_map (subst_instance u)) bs) = brfrag Σ bs.
Proof. unfold brfrag. induction bs as [|[b|] bs IH]; cbn; rewrite ?IH, ?rfrag_subst_instance; reflexivity. Qed.

Lemma actx_rfrag Σ bs rf : brfrag Σ bs = true -> forallb (rfrag Σ) rf = true -> forallb (rfrag Σ) (actx bs rf) = true.
Proof.
  unfold brfrag. revert rf; induction bs as [|[b|] bs IH]; intros rf H Hr; cbn in *; bsplit; auto.
  - rewrite IH by auto. rewrite rfrag_subst by auto. reflexivity.
  - destruct rf; cbn in *; auto.
Qed.

Lemma block_values_rfrag Σ kn u bodies' : forallb (rfrag Σ) (tred_block_values kn u bodies') = true.
Proof.
  unfold tred_block_values. rewrite forallb_rev. unfold mapi. generalize 0 as k.
  induction bodies' as [|b bodies' IH]; intros k; cbn; [reflexivity|]. apply IH.
Qed.

Lemma FR_brfrag Σ ind md cd u n m names FR :
  tred_branch_context ind md cd u (lz_param_rels n m) names = Some FR ->
  brfrag Σ (bodies md.(E.ind_params)) = true -> brfrag Σ (bodies cd.(E.cstr_args)) = true ->
  brfrag Σ (bodies FR) = true.
Proof.
  intros HR Hp Ha. unfold tred_branch_context, tred_parameter_values in HR.
  destruct (tred_context_values _ (lz_param_rels n m)) as [vR|] eqn:EvR; [|discriminate].
  apply tred_context_values_actx in EvR as [_ ->].
  rewrite (bodies_tred_context_names _ _ _ HR), bodies_tred_subst_context.
  apply brfrag_bsub.
  - rewrite bodies_map_si, brfrag_map_si, bodies_tred_subst_context. apply brfrag_bsub; [exact Ha|].
    apply block_values_rfrag.
  - apply actx_rfrag; [rewrite bodies_map_si, brfrag_map_si; exact Hp|].
    unfold lz_param_rels. rewrite rev_involutive, forallb_map. apply forallb_forall. intros; reflexivity.
Qed.

Fixpoint bleaves (P : leaf -> Prop) lvl Σ np d (bs : list (option T.term)) : Prop :=
  match bs with
  | [] => True
  | b :: bs' => bleaves P lvl Σ np d bs' /\
      match b with Some b => Forall P (leaves_at lvl Σ (#|bs'| + np + d) b) | None => True end
  end.

Lemma actx_s_inv Σ lvl (P : leaf -> Prop) σ bs rf d :
  forallb (rfrag Σ) σ = true -> forallb (rfrag Σ) rf = true -> brfrag Σ bs = true ->
  Forall (fun a => Forall P (leaves_at lvl Σ d a)) σ -> Forall (fun a => Forall P (leaves_at lvl Σ d a)) rf ->
  bleaves P lvl Σ #|σ| d bs -> #|rf| = nassum_b bs ->
  forallb (rfrag Σ) (actx_s σ bs rf) = true /\ Forall (fun a => Forall P (leaves_at lvl Σ d a)) (actx_s σ bs rf).
Proof.
  unfold brfrag. revert rf; induction bs as [|[b|] bs IH]; intros rf Hσ Hr Hb Lσ Lr Hl Hn; cbn in *; bsplit; auto.
  - destruct Hl as [Hl Hlb]. destruct (IH rf Hσ Hr ltac:(assumption) Lσ Lr Hl Hn) as [R1 R2]. split.
    + rewrite R1, rfrag_subst; auto. rewrite forallb_app, R1, Hσ. reflexivity.
    + constructor; [|exact R2]. rewrite <- (Nat.add_0_l d) at 1. apply lv_subst.
      * apply List.Forall_app. auto.
      * rewrite length_app, length_actx_s by exact Hn.
        match goal with |- Forall _ (leaves_at _ _ ?a _) => replace a with (#|bs| + #|σ| + d) by lia end. exact Hlb.
  - destruct rf as [|a rf]; cbn in *; [auto|]. bsplit. destruct Hl as [Hl _]. inversion Lr; subst.
    destruct (IH rf Hσ ltac:(assumption) Hb Lσ ltac:(assumption) Hl ltac:(lia)) as [R1 R2].
    rewrite R1, andb_true_r. auto.
Qed.

Lemma bleaves_of_ctx Σ l (P : leaf -> Prop) np d ctx : ~ P Lbad ->
  bclosed np (map snd ctx) = true -> Forall P (ctx_leaves (leaves_at l Σ) np ctx) ->
  bleaves P (S l) Σ np d (map snd ctx).
Proof.
  intros Hb. unfold ctx_leaves. induction ctx as [|[na [b|]] ctx IH]; cbn [bleaves map snd bclosed length]; intros Hc HL; auto.
  - bsplit. apply Forall_app in HL as [H1 H2]. split; [auto|]. rewrite length_map in *.
    rewrite lv_closed_depth by assumption.
    rewrite lv_stab; [exact H1|]. eapply Forall_mp; [exact H1|]. intros x Hx E. subst. contradiction.
Qed.

(** ** 9j. Facts for the head-normality transfer *)

Lemma nassum_branch_context ind md cd u u' P P' names F1 F2 :
  tred_branch_context ind md cd u P names = Some F1 -> tred_branch_context ind md cd u' P' names = Some F2 ->
  nassum_b (bodies F1) = nassum_b (bodies F2).
Proof.
  unfold tred_branch_context. intros H1 H2.
  destruct (tred_parameter_values md u P) as [v1|]; [|discriminate].
  destruct (tred_parameter_values md u' P') as [v2|]; [|discriminate].
  rewrite (bodies_tred_context_names _ _ _ H1), (bodies_tred_context_names _ _ _ H2), !bodies_tred_subst_context,
    !nassum_bsub, !bodies_map_si, !nassum_map_si. reflexivity.
Qed.

Lemma cv_go_ready md id ind u P R k brs : brs_ready ind md id u P k brs = true -> #|R| = #|P| ->
  exists ctxs, cv_go md id ind u R k brs = Some ctxs.
Proof.
  revert k; induction brs as [|br brs IH]; intros k H HR; cbn in *; [eauto|].
  destruct (nth_error _ k) as [cd|]; [|discriminate]. bsplit.
  rewrite (is_some_branch_context ind md cd u u P R) in H by auto.
  unfold lz_fields_context. destruct (tred_branch_context ind md cd u R (T.bcontext br)); [|discriminate].
  destruct (IH (S k) H0 HR) as (ctxs & ->). eauto.
Qed.

Lemma fix_rel_ok_ts_conv Σ tb lvl d mfix i : forallb (fun df => rfrag Σ df.(B.dtype)) mfix = true ->
  tred_fix_relevance mfix i = Some Relevant -> fix_rel_ok (fixmap Σ tb lvl d mfix) i = true.
Proof.
  unfold fix_rel_ok, fixmap, tred_fix_relevance. rewrite nth_error_map. intros Hf.
  destruct (nth_error mfix i) as [df|] eqn:E; cbn; [|discriminate].
  unfold fd_rel_ok; cbn. apply nth_error_In in E. apply forallb_forall with (x := df) in Hf; [|exact E].
  rewrite itele_binder_ts by exact Hf. destruct (tred_telescope_binder _ _) as [na|]; cbn; [|discriminate].
  intros [= E']. unfold rel_ok_binder. now rewrite E'.
Qed.

(** The IL's head normality as the engine's readback must produce it
    (WP-D3): no head rule applies, and the head of the spine is not a λ
    under an argument (a β-redex below the outermost application node,
    which [redex_head] alone does not see on an n-ary spine). *)
Definition iwhnf_head (rd : readings) (F : flags) (t : il) : bool :=
  negb (redex_head rd F t) && match spine t with (Ilam _ _ _, _ :: _) => false | _ => true end.

(** The head rules of [red1t] ([rt_cofix_proj] excepted: a projection of a
    cofixpoint is the driver wrapper's step, [whnf_s]'s [ws_proj_cofix]). *)
Inductive head_step (Σ : E.global_declarations) (Γ : E.context) : T.term -> Prop :=
| hs_beta na A b a args : head_step Σ Γ (tApp (tLambda na A b) (a :: args))
| hs_zeta na b A t : head_step Σ Γ (tLetIn na b A t)
| hs_rel i d body : nth_error Γ i = Some d -> d.(B.decl_body) = Some body -> head_step Σ Γ (tRel i)
| hs_delta c u cb body : tred_constant Σ c = Some cb -> cb.(E.cst_body) = Some body -> head_step Σ Γ (tConst c u)
| hs_iota ci p c u args brs md id cd br fields values :
    tred_inductive Σ ci.(ci_ind) = Some (md, id) ->
    id.(E.ind_relevance) = Relevant ->
    nth_error id.(E.ind_ctors) c = Some cd ->
    nth_error brs c = Some br ->
    tred_branch_context ci.(ci_ind) md cd p.(T.puinst) p.(T.pparams) br.(T.bcontext) = Some fields ->
    ci.(ci_npar) <= #|args| ->
    tred_context_values fields (skipn ci.(ci_npar) args) = Some values ->
    head_step Σ Γ (tCase ci p (mkApps (tConstruct ci.(ci_ind) c u) args) brs)
| hs_fix mfix idx args narg fn arg :
    tred_unfold false mfix idx = Some (narg, fn) ->
    nth_error args narg = Some arg ->
    tred_isConstruct_app arg = true ->
    tred_fix_relevance mfix idx = Some Relevant ->
    head_step Σ Γ (tApp (tFix mfix idx) args)
| hs_proj p u args arg :
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    head_step Σ Γ (tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args)).

(** ** 10. The hypotheses on the front end (WP-D2 discharges them) *)

Section Reflect.
Variables (Σ : E.global_declarations) (Γ : E.context) (lvl : nat) (tb : tables) (rd : readings)
  (glob : gidx -> il) (F : flags) (L : leaf -> Prop).
Local Abbreviation ts := (trans_at Σ tb lvl strict_policy).

Record front_hyps : Prop := {
  fh_nobad : ~ L Lbad;
  fh_delta : forall a, L (Latom a) -> f_delta F (tb_atom tb a) = is_some (atom_body Σ Γ a);
  fh_ind_inj : forall i b j c, L (Lind i b) -> L (Lind j c) -> tb_ind tb i b = tb_ind tb j c -> i = j /\ b = c;
  fh_ctor : forall i k u, L (Lctor i k u) ->
    cr_ind rd (tb_ctor tb i k u) = tb_ind tb i false /\ cr_c rd (tb_ctor tb i k u) = k;
  fh_proj : forall p, L (Lproj p) ->
    pr_ind rd (tb_proj tb p) = tb_ind tb (proj_ind p) false /\ pr_npars rd (tb_proj tb p) = proj_npars p /\
    pr_arg rd (tb_proj tb p) = proj_arg p;
  fh_glob : forall a v, L (Latom a) -> atom_body Σ Γ a = Some v -> glob (tb_atom tb a) = ts 0 v;
  fh_const_closed : forall c u v, L (Latom (AConst c u)) -> atom_body Σ Γ (AConst c u) = Some v -> closedn 0 v = true;
  fh_delta_inv : forall a v, L (Latom a) -> atom_body Σ Γ a = Some v ->
    rfrag Σ v = true /\ Forall L (leaves_at lvl Σ 0 v);
  fh_decl : forall ind md id, L (Lind ind false) -> tred_inductive Σ ind = Some (md, id) ->
    bclosed 0 (bodies md.(E.ind_params)) = true /\ brfrag Σ (bodies md.(E.ind_params)) = true /\
    forall cd, In cd id.(E.ind_ctors) ->
      bclosed (#|md.(E.ind_params)| + #|md.(E.ind_bodies)|) (bodies cd.(E.cstr_args)) = true /\
      brfrag Σ (bodies cd.(E.cstr_args)) = true
}.

Hypothesis FH : front_hyps.

(** The invariant carried along the reflected steps: the fragment and the
    leaves in the tables. *)
Definition Inv (d : nat) (u : T.term) : Prop := rfrag Σ u = true /\ Forall L (leaves_at lvl Σ d u).

Definition reflects (t : T.term) : Prop :=
  forall d Δ Y, #|Δ| = d -> rfrag Σ t = true -> Forall L (leaves_at lvl Σ d t) ->
    cred rd glob F (ts d t) Y -> exists u, ∥ red1t Σ (Δ ++ Γ) t u ∥ /\ Y = ts d u /\ Inv d u.

Ltac use_ih IH Δ' u :=
  match type of IH with reflects ?x =>
    match goal with Hc' : cred _ _ _ (trans_at _ _ _ _ _ x) _ |- _ =>
      edestruct (IH _ Δ' _ eq_refl ltac:(eassumption) ltac:(eassumption) Hc') as (u & [?r] & -> & [?Hu1 ?Hu2])
    end
  end.

(** Closing an [Inv] goal for a congruence: the node is unchanged, its
    children have the invariant. *)
Ltac fix_inv := split;
  [unfold rfrag in *; cbn [htest rnode]; rewrite forallb_app; cbn [forallb B.dtype B.dbody tred_set_dtype tred_set_dbody];
   bintro; auto; try (apply forallb_Forall_iff; assumption)
  |autorewrite with lv; rewrite !length_app in *; cbn [length] in *; rewrite map_app, concat_app;
   cbn [map concat B.dtype B.dbody tred_set_dtype tred_set_dbody]; fapp; try (apply Forall_concat_map_intro; assumption); auto].

Ltac inv_cong := split;
  [unfold rfrag in *; cbn [htest rnode] in *; bsplit; bintro; auto
  |autorewrite with lv in *; fsplitL; fapp; auto].

Lemma Inv_tApp d f args : isApp f = false -> args <> [] -> rfrag Σ f = true -> Forall (fun x => rfrag Σ x = true) args ->
  Forall L (leaves_at lvl Σ d f) -> Forall (fun x => Forall L (leaves_at lvl Σ d x)) args -> Inv d (tApp f args).
Proof.
  intros Ha Hn Hf Hr Lf Lr. split.
  - unfold rfrag in *. cbn [htest rnode napp_node]. rewrite Ha, Hf. destruct args; [congruence|]. cbn.
    apply forallb_Forall_iff in Hr. cbn in Hr. exact Hr.
  - rewrite lv_app. fapp; [exact Lf|]. apply Forall_concat_map_intro. exact Lr.
Qed.

Lemma Inv_mkApps d f args : Inv d f -> Forall (fun x => rfrag Σ x = true) args ->
  Forall (fun x => Forall L (leaves_at lvl Σ d x)) args -> Inv d (mkApps f args).
Proof.
  intros [Hf Lf] Hr Lr. split.
  - apply rfrag_mkApps; [exact Hf|]. apply forallb_Forall_iff. exact Hr.
  - rewrite lv_mkApps. fapp; [exact Lf|]. apply Forall_concat_map_intro. exact Lr.
Qed.

Lemma length_rec_subst b mfix : #|tred_recursive_subst b mfix| = #|mfix|.
Proof. unfold tred_recursive_subst. induction #|mfix|; cbn; auto. Qed.

Lemma rec_subst_inv d mfix i : Inv d (tFix mfix i) ->
  forallb (rfrag Σ) (tred_recursive_subst false mfix) = true /\
  Forall (fun a => Forall L (leaves_at lvl Σ d a)) (tred_recursive_subst false mfix).
Proof.
  intros [Hf Lf]. unfold tred_recursive_subst. induction #|mfix| as [|n IH]; cbn; [split; auto|].
  destruct IH as [IH1 IH2]. split.
  - rewrite IH1, andb_true_r. unfold rfrag in *. cbn [htest rnode] in *. exact Hf.
  - constructor; [|exact IH2]. rewrite lv_fix in *. exact Lf.
Qed.

Lemma nodelta_atom a : L (Latom a) -> atom_body Σ Γ a = None -> f_delta F (tb_atom tb a) = false.
Proof. intros Ha Hb. rewrite (fh_delta FH a Ha), Hb. reflexivity. Qed.

Lemma cred_noatom a Y : L (Latom a) -> atom_body Σ Γ a = None -> ~ cred rd glob F (Iatom (tb_atom tb a)) Y.
Proof. intros Ha Hb Hc. apply cred_atom in Hc as [Hc _]. rewrite nodelta_atom in Hc by auto. discriminate. Qed.

Lemma reflect_rel n : reflects (tRel n).
Proof.
  intros d Δ Y HΔ Hf HL Hc. rewrite tr_rel in Hc. rewrite lv_rel in HL. destruct (Nat.ltb_spec n d).
  - inversion Hc; subst. no_head'.
  - apply cred_atom in Hc as [Hd ->]. inversion HL as [|? ? Ha _]; subst.
    rewrite (fh_delta FH _ Ha) in Hd. destruct (atom_body Σ Γ (AHyp (n - #|Δ|))) as [v|] eqn:Eb; [|discriminate].
    rewrite (fh_glob FH _ _ Ha Eb). destruct (fh_delta_inv FH _ _ Ha Eb) as [Hrv Hlv]. cbn in Eb.
    destruct (nth_error Γ (n - #|Δ|)) as [decl|] eqn:En; [|discriminate].
    destruct (B.decl_body decl) as [b|] eqn:Ed; cbn in Eb; [|discriminate]. injection Eb as <-.
    exists (lift (S n) 0 b). split; [|split].
    + constructor. apply (rt_rel Σ (Δ ++ Γ) n decl b); [|exact Ed]. rewrite nth_error_app2 by lia. exact En.
    + replace (S n) with (#|Δ| + S (n - #|Δ|)) by lia. rewrite <- (simpl_lift b #|Δ| (S (n - #|Δ|)) 0 0) by lia.
      rewrite <- (Nat.add_0_r #|Δ|) at 2. symmetry. apply tr_lift0. apply iclosed_tr.
    + split; [rewrite rfrag_lift; rewrite rfrag_lift in Hrv; exact Hrv|].
      replace (S n) with (#|Δ| + S (n - #|Δ|)) by lia. rewrite <- (simpl_lift b #|Δ| (S (n - #|Δ|)) 0 0) by lia.
      pose proof (lv_lift0 lvl Σ #|Δ| 0 (lift (S (n - #|Δ|)) 0 b)) as Hl0. rewrite Nat.add_0_r in Hl0. rewrite Hl0. exact Hlv.
Qed.

Lemma reflect_atom_nobody t a : ts 0 t = Iatom (tb_atom tb a) -> (forall d, ts d t = Iatom (tb_atom tb a)) ->
  (forall d, leaves_at lvl Σ d t = [Latom a]) -> atom_body Σ Γ a = None -> reflects t.
Proof.
  intros _ Ht Hl Hb d Δ Y _ _ HL Hc. rewrite Ht in Hc. rewrite Hl in HL. inversion HL; subst.
  exfalso. eapply cred_noatom; eauto.
Qed.

Lemma reflect_sort s : reflects (tSort s).
Proof. eapply reflect_atom_nobody; intros; try apply tr_sort; try apply lv_sort; reflexivity. Qed.

Lemma reflect_ind i u : reflects (tInd i u).
Proof. eapply reflect_atom_nobody; intros; try apply tr_ind; try apply lv_ind; reflexivity. Qed.

Lemma reflect_ctor i k u : reflects (tConstruct i k u).
Proof. intros d Δ Y _ _ _ Hc. rewrite tr_ctor in Hc. inversion Hc; subst. no_head'. Qed.

Lemma reflect_const c u : reflects (tConst c u).
Proof.
  intros d Δ Y HΔ _ HL Hc. rewrite tr_const in Hc. rewrite lv_const in HL. inversion HL as [|? ? Ha _]; subst.
  apply cred_atom in Hc as [Hd ->]. rewrite (fh_delta FH _ Ha) in Hd.
  destruct (atom_body Σ Γ (AConst c u)) as [v|] eqn:Eb; [|discriminate].
  rewrite (fh_glob FH _ _ Ha Eb). pose proof (fh_const_closed FH _ _ _ Ha Eb) as Hcl.
  destruct (fh_delta_inv FH _ _ Ha Eb) as [Hrv Hlv].
  cbn in Eb. unfold lz_lookup in Eb. destruct (tred_lookup Σ c) as [[cb|]|] eqn:El; try discriminate.
  destruct (E.cst_body cb) as [bd|] eqn:Ebd; cbn in Eb; [|discriminate]. injection Eb as <-.
  exists (subst_instance u bd). split; [|split].
  - constructor. apply (rt_delta Σ (Δ ++ Γ) c u cb bd); [|exact Ebd]. unfold tred_constant. now rewrite El.
  - pose proof (tr_lift0 Σ tb lvl #|Δ| 0 _ (iclosed_tr _ _ _ (subst_instance u bd) 0)) as E0.
    rewrite Nat.add_0_r, (lift_closed _ _ _ Hcl) in E0. now symmetry.
  - split; [exact Hrv|]. pose proof (lv_closed_depth lvl Σ 0 #|Δ| _ Hcl) as Hl0. cbn in Hl0. rewrite Hl0. exact Hlv.
Qed.

Lemma reflect_prod na A B : reflects A -> reflects B -> reflects (tProd na A B).
Proof.
  intros IHA IHB d Δ Y HΔ Hf HL Hc. rewrite tr_prod in Hc. rewrite lv_prod in HL. fsplitL. cbn in Hf. bsplit.
  inversion Hc; subst; [no_head'| |].
  - use_ih IHA (Δ) A_1. exists (tProd na A_1 B). split; [constructor; now constructor|].
    split; [now rewrite tr_prod|inv_cong].
  - use_ih IHB (E.vass na A :: Δ) B_1. exists (tProd na A B_1).
    split; [constructor; now constructor|]. split; [now rewrite tr_prod|inv_cong].
Qed.

Lemma reflect_lam na A b : reflects A -> reflects b -> reflects (tLambda na A b).
Proof.
  intros IHA IHB d Δ Y HΔ Hf HL Hc. rewrite tr_lam in Hc. rewrite lv_lam in HL. fsplitL. cbn in Hf. bsplit.
  inversion Hc; subst; [no_head'| |].
  - use_ih IHA (Δ) A_1. exists (tLambda na A_1 b). split; [constructor; now constructor|].
    split; [now rewrite tr_lam|inv_cong].
  - use_ih IHB (E.vass na A :: Δ) b_1. exists (tLambda na A b_1).
    split; [constructor; now constructor|]. split; [now rewrite tr_lam|inv_cong].
Qed.

Lemma reflect_let na b A t : reflects b -> reflects A -> reflects t -> reflects (tLetIn na b A t).
Proof.
  intros IHb IHA IHt d Δ Y HΔ Hf HL Hc. rewrite tr_let in Hc. cbn [delay strict_policy] in Hc.
  rewrite lv_let in HL. fsplitL. cbn in Hf. bsplit.
  inversion Hc; subst.
  - match goal with H' : ihead _ _ _ _ _ |- _ => apply ihead_inv in H' as [(? & ? & ? & ? & E & ?)|[(? & ? & ? & ? & E & ->)|[(? & ? & ? & ? & ? & ? & ? & E & ?)|
      [(? & ? & ? & ? & E & ?)|[(? & ? & ? & ? & ? & E & ?Hne & ?)|(? & E & ?)]]]]] end; try discriminate E.
    + injection E as <- <- <- <-. exists (subst0 [b] t). split; [constructor; constructor|]. split.
      * match goal with Hcl : iclosed 0 (Ilet _ _ _ _) = true |- _ => cbn in Hcl; bsplit end.
        pose proof (tr_subst Σ tb lvl t [b] 0 #|Δ|) as Es. cbn [Nat.add length map] in Es. rewrite Es; [reflexivity|].
        cbn. rewrite andb_true_r. assumption.
      * split; [apply rfrag_subst; cbn; rewrite ?andb_true_r; auto|].
        apply (lv_subst lvl Σ L t [b] 0 #|Δ|); [constructor; auto|cbn; assumption].
    + symmetry in E. apply mkIApps_nonapp_eq in E as [? _]; [contradiction|intros ? ? ?; discriminate].
  - use_ih IHb (Δ) b_1. exists (tLetIn na b_1 A t). split; [constructor; now constructor|].
    split; [now rewrite tr_let|inv_cong].
  - use_ih IHA (Δ) A_1. exists (tLetIn na b A_1 t). split; [constructor; now constructor|].
    split; [now rewrite tr_let|inv_cong].
  - use_ih IHt (E.vdef na b A :: Δ) t_1. exists (tLetIn na b A t_1).
    split; [constructor; now constructor|]. split; [now rewrite tr_let|inv_cong].
Qed.

Lemma reflect_proj p c : reflects c -> reflects (tProj p c).
Proof.
  intros IHc d Δ Y HΔ Hf HL Hc. rewrite tr_proj in Hc. rewrite lv_proj in HL. fsplitL. cbn in Hf. bsplit.
  inversion Hc; subst.
  - match goal with H' : ihead _ _ _ _ _ |- _ => apply ihead_inv in H' as [(? & ? & ? & ? & E & ?)|[(? & ? & ? & ? & E & ?)|[(? & ? & ? & ? & ? & ? & ? & E & ?)|
      [(q & r & args & a & E & Hi & Hk & Ha & ->)|[(? & ? & ? & ? & ? & E & ?Hne & ?)|(? & E & ?)]]]]] end; try discriminate E.
    + injection E as <- Ec. destruct (ts_inv_ctor Σ tb lvl _ _ _ _ Hf Ec) as (i & k & u & args0 & -> & -> & ->).
      match goal with Hl : Forall L (leaves_at _ _ _ (mkApps _ _)) |- _ => rewrite lv_mkApps, lv_ctor in Hl end. fsplitL.
      match goal with Hl : L (Lctor _ _ _) |- _ => destruct (fh_ctor FH _ _ _ Hl) as [Hr Hc'] end.
      match goal with Hl : L (Lproj _) |- _ => destruct (fh_proj FH _ Hl) as (Hpi & Hpn & Hpa) end.
      rewrite Hr, Hpi in Hi.
      match goal with H1 : L (Lind i false), H2 : L (Lind (proj_ind p) false) |- _ =>
        destruct (fh_ind_inj FH _ _ _ _ H1 H2 Hi) as [-> _] end.
      rewrite Hc' in Hk. subst k. rewrite Hpn, Hpa, nth_error_map in Ha.
      destruct (nth_error args0 _) as [arg|] eqn:En; cbn in Ha; [|discriminate]. injection Ha as <-.
      exists arg. split; [constructor; now apply rt_proj|]. split; [reflexivity|].
      split.
      * apply rfrag_mkApps_inv in Hf. eapply forallb_forall in Hf; [exact Hf|eapply nth_error_In; eauto].
      * match goal with Hl : Forall (fun x => Forall L _) args0 |- _ =>
          eapply Forall_forall in Hl; [exact Hl|eapply nth_error_In; eauto] end.
    + symmetry in E. apply mkIApps_nonapp_eq in E as [? _]; [contradiction|intros ? ? ?; discriminate].
  - use_ih IHc Δ c_1. exists (tProj p c_1). split; [constructor; now constructor|]. split; [now rewrite tr_proj|inv_cong].
Qed.

Lemma reflect_fix mfix i : Forall (fun df => reflects df.(B.dtype) /\ reflects df.(B.dbody)) mfix -> reflects (tFix mfix i).
Proof.
  intros IH d Δ Y HΔ Hf HL Hc. rewrite tr_fix in Hc. rewrite lv_fix in HL. fsplitL. cbn in Hf. bsplit. fall.
  inversion Hc; subst.
  - no_head'.
  - match goal with E : _ = map _ mfix |- _ => symmetry in E; destruct (map_eq_app_cons _ _ _ _ _ E) as (M1 & df & M2 & -> & E1 & Edf & E2) end.
    injection Edf as Ena Ety Era Ebd. subst. fsplitL. bsplit.
    match goal with Hr : reflects (B.dtype df) /\ reflects (B.dbody df) |- _ => destruct Hr as [IHt _] end.
    use_ih IHt Δ ty_1. exists (tFix (M1 ++ tred_set_dtype df ty_1 :: M2) i). split; [constructor; now constructor|].
    split; [rewrite tr_fix, !map_app, !length_app; reflexivity|fix_inv].
  - match goal with E : _ = map _ mfix |- _ => symmetry in E; destruct (map_eq_app_cons _ _ _ _ _ E) as (M1 & df & M2 & -> & E1 & Edf & E2) end.
    injection Edf as Ena Ety Era Ebd. subst. fsplitL. bsplit.
    match goal with Hr : reflects (B.dtype df) /\ reflects (B.dbody df) |- _ => destruct Hr as [_ IHb] end.
    match goal with Hc' : cred _ _ _ (trans_at _ _ _ _ _ (B.dbody df)) _ |- _ =>
      edestruct (IHb _ (tred_fix_context (M1 ++ df :: M2) ++ Δ) _ ltac:(rewrite length_app, tred_fix_context_length; reflexivity)
                 ltac:(eassumption) ltac:(eassumption) Hc') as (b_1 & [r] & -> & [Hu1 Hu2]) end.
    exists (tFix (M1 ++ tred_set_dbody df b_1 :: M2) i). split; [|split].
    + constructor. apply rt_fix_body. rewrite <- app_assoc in r. exact r.
    + rewrite tr_fix, !map_app, !length_app. reflexivity.
    + rewrite length_app in Hu2. cbn [length] in Hu2. fix_inv.
Qed.

Lemma reflect_app f args : reflects f -> Forall reflects args -> reflects (tApp f args).
Proof.
  intros IHf IHa d Δ Y HΔ Hf HL Hc. subst d. rewrite tr_app_strict in Hc. rewrite lv_app in HL. fsplitL.
  cbn in Hf. bsplit. fall.
  match goal with H : isApp f = false |- _ => rename H into Hna end.
  assert (Hne : args <> []) by (destruct args; [discriminate|congruence]).
  apply cred_spine in Hc as [(h' & Hh & ->)|[(l1 & a & a' & l2 & El & Ha & ->)|(l1 & l2 & Z & El & Hn & Hz & Hcl & ->)]].
  - use_ih IHf Δ f_1. exists (mkApps f_1 args). split; [constructor; now constructor|]. split; [now rewrite tr_mkApps|].
    apply Inv_mkApps; [split; assumption|assumption|assumption].
  - destruct (map_eq_app_cons _ _ _ _ _ El) as (A1 & x & A2 & -> & <- & <- & <-). fsplitL.
    match goal with H : reflects x |- _ => use_ih H Δ x_1 end. exists (tApp f (A1 ++ x_1 :: A2)). split; [constructor; now constructor|].
    split; [rewrite tr_app_strict, map_app; reflexivity|].
    apply Inv_tApp; auto; [destruct A1; discriminate| |]; apply List.Forall_app; split; auto.
  - apply map_eq_app in El as (L1 & L2 & -> & E1 & E2). subst l1 l2.
    assert (Hcases : (exists m j, f = tCoFix m j) \/ nonapp (ts #|Δ| f)).
    { pose proof (ts_nonapp_head Σ tb lvl #|Δ| f ltac:(assumption) Hna) as Hh. destruct f; eauto. }
    destruct Hcases as [(m & j & ->)|Hh].
    { exfalso. rewrite tr_cofix, <- mkIApps_app in Hz. cbn [delay strict_policy] in Hz.
      apply ihead_spine in Hz.
      - destruct Hz as [(? & ? & ? & ? & E & _)|(? & ? & ? & ? & E & _)]; discriminate.
      - intros ? ? ?; discriminate.
      - intros E; apply app_eq_nil in E as [_ E]; contradiction. }
    destruct (ihead_spine rd glob F _ _ _ Hh Hn Hz)
      as [(na & A' & b' & a' & Eh & El1 & _ & ->)|(mfix' & i' & narg & fn & Eh & _ & Hrel & Hu & Hic & ->)].
    + (* β *)
      destruct (ts_inv_lam Σ tb lvl _ _ _ _ _ ltac:(eassumption) Eh) as (A & b & -> & -> & ->).
      destruct L1 as [|a [|? ?]]; cbn in El1; try discriminate. injection El1 as <-.
      exists (mkApps (subst0 [a] b) L2). split; [constructor; constructor|]. split.
      * rewrite tr_mkApps. f_equal.
        pose proof (tr_subst Σ tb lvl b [a] 0 #|Δ|) as Es. cbn [Nat.add length map] in Es. rewrite Es; [reflexivity|].
        cbn in Hcl |- *. bsplit. now rewrite H5.
      * fsplitL. apply Inv_mkApps; auto.
        match goal with H : rfrag Σ (tLambda _ _ _) = true |- _ => unfold rfrag in H; cbn [htest rnode] in H; bsplit end.
        match goal with H : Forall L (leaves_at _ _ _ (tLambda _ _ _)) |- _ => rewrite lv_lam in H; fsplitL end.
        split; [apply rfrag_subst; [cbn; rewrite andb_true_r; assumption|assumption]|].
        apply (lv_subst lvl Σ L b [a] 0 #|Δ|); [constructor; auto|cbn; assumption].
    + (* fix *)
      destruct (ts_inv_fix Σ tb lvl _ _ _ _ ltac:(eassumption) Eh) as (mfix & -> & ->).
      rewrite tr_fix in Hcl. rewrite iclosed_mkIApps in Hcl. apply andb_prop in Hcl as [Hcl _].
      destruct (iunfold_fix_ts Σ tb lvl #|Δ| mfix i' narg fn Hcl Hu) as (fn0 & Hu0 & ->).
      unfold iis_constructor in Hic. rewrite nth_error_map in Hic.
      destruct (nth_error L1 narg) as [arg|] eqn:Ea; cbn in Hic; [|discriminate].
      assert (Harg : In arg (L1 ++ L2)) by (apply in_or_app; left; eapply nth_error_In; eauto).
      rewrite iis_ctor_app_ts in Hic by (match goal with H3 : Forall (fun x => rfrag Σ x = true) (L1 ++ L2) |- _ => eapply Forall_forall in H3; eauto end).
      exists (mkApps fn0 (L1 ++ L2)). split; [|split].
      * constructor. eapply rt_fix; eauto.
        -- rewrite nth_error_app1; [exact Ea|]. apply nth_error_Some. congruence.
        -- match goal with H2 : rfrag Σ (tFix mfix i') = true |- _ => pose proof H2 as H2'; cbn in H2'; bsplit end.
           eapply fix_rel_ok_ts; [|exact Hrel].
           match goal with H6 : forallb _ mfix = true |- _ => rewrite forallb_forall in *; intros x Hx; specialize (H6 x Hx); bsplit; auto end.
      * rewrite tr_mkApps, map_app, mkIApps_app. reflexivity.
      * apply Inv_mkApps; auto.
        assert (HinvF : Inv #|Δ| (tFix mfix i')) by (split; assumption).
        destruct (rec_subst_inv _ _ _ HinvF) as [Rr Rl].
        unfold tred_unfold in Hu0. destruct (nth_error mfix i') as [df|] eqn:Edf; cbn in Hu0; [|discriminate].
        injection Hu0 as _ <-. apply nth_error_In in Edf.
        destruct HinvF as [Hf1 Hl1]. unfold rfrag in Hf1. cbn [htest rnode] in Hf1.
        pose proof (proj1 (forallb_forall _ _) Hf1 df Edf) as Hdf. cbn beta in Hdf. bsplit.
        rewrite lv_fix in Hl1. apply Forall_concat_map_inv in Hl1. pose proof (proj1 (Forall_forall _ _) Hl1 df Edf) as Hl2.
        cbn beta in Hl2. fsplitL.
        split; [apply rfrag_subst; [exact Rr|assumption]|].
        apply (lv_subst lvl Σ L _ _ 0 #|Δ|); [exact Rl|]. rewrite length_rec_subst. cbn. assumption.
Qed.


Lemma cofix_meta_set_dtype M1 df ty M2 : cofix_meta (M1 ++ tred_set_dtype df ty :: M2) = cofix_meta (M1 ++ df :: M2).
Proof. unfold cofix_meta. rewrite !map_app. reflexivity. Qed.

Lemma cofix_meta_set_dbody M1 df b M2 : cofix_meta (M1 ++ tred_set_dbody df b :: M2) = cofix_meta (M1 ++ df :: M2).
Proof. unfold cofix_meta. rewrite !map_app. reflexivity. Qed.

Lemma reflect_cofix mfix i : Forall (fun df => reflects df.(B.dtype) /\ reflects df.(B.dbody)) mfix -> reflects (tCoFix mfix i).
Proof.
  intros IH d Δ Y HΔ Hf HL Hc. subst d. rewrite tr_cofix in Hc. cbn [delay strict_policy] in Hc.
  rewrite lv_cofix in HL. fsplitL. cbn in Hf. bsplit. fall.
  apply cred_spine in Hc as [(h' & Hh & ->)|[(l1 & a & a' & l2 & El & Ha & ->)|(l1 & l2 & Z & El & Hn & Hz & Hcl & ->)]].
  - exfalso. eapply (cred_noatom (ACofix (cofix_meta mfix) i)); [eassumption|reflexivity|exact Hh].
  - apply (concat_pairs_split (fun df => ts #|Δ| (B.dtype df))
             (fun df => hole_lams #|mfix| (B.dname df) (Iatom (tb_atom tb AHole)) (ts (#|mfix| + #|Δ|) (B.dbody df)))) in El
      as (M1 & df & M2 & -> & [(-> & -> & ->)|(-> & -> & ->)]); fsplitL; bsplit.
    + match goal with Hr : reflects (B.dtype df) /\ reflects (B.dbody df) |- _ => destruct Hr as [IHt _] end.
      use_ih IHt Δ ty_1. exists (tCoFix (M1 ++ tred_set_dtype df ty_1 :: M2) i). split; [constructor; now constructor|].
      split; [rewrite tr_cofix, cofix_meta_set_dtype; cbn [delay strict_policy]; rewrite !map_app, concat_app, !length_app;
              reflexivity|].
      split; [unfold rfrag in *; cbn [htest rnode]; rewrite forallb_app; cbn [forallb B.dtype B.dbody tred_set_dtype];
              bintro; auto; apply forallb_Forall_iff; assumption|].
      rewrite lv_cofix, cofix_meta_set_dtype. rewrite !length_app in *. cbn [length] in *. rewrite map_app, concat_app.
      cbn [map concat B.dtype B.dbody tred_set_dtype]. fapp; try (apply Forall_concat_map_intro; assumption); auto.
    + match goal with Hr : reflects (B.dtype df) /\ reflects (B.dbody df) |- _ => destruct Hr as [_ IHb] end.
      apply cred_hole_lams in Ha as (B' & HB & ->); [|apply nodelta_atom; [eassumption|reflexivity]].
      edestruct (IHb _ (tred_fix_context (M1 ++ df :: M2) ++ Δ) _ ltac:(rewrite length_app, tred_fix_context_length; reflexivity)
                 ltac:(eassumption) ltac:(eassumption) HB) as (b_1 & [r] & -> & [Hu1 Hu2]).
      exists (tCoFix (M1 ++ tred_set_dbody df b_1 :: M2) i). split; [|split].
      * constructor. apply rt_cofix_body. rewrite <- app_assoc in r. exact r.
      * rewrite tr_cofix, cofix_meta_set_dbody. cbn [delay strict_policy]. rewrite !map_app, concat_app, !length_app.
        cbn. rewrite <- app_assoc. reflexivity.
      * split; [unfold rfrag in *; cbn [htest rnode]; rewrite forallb_app; cbn [forallb B.dtype B.dbody tred_set_dbody];
                bintro; auto; apply forallb_Forall_iff; assumption|].
        rewrite lv_cofix, cofix_meta_set_dbody. rewrite !length_app in *. cbn [length] in *. rewrite map_app, concat_app.
        cbn [map concat B.dtype B.dbody tred_set_dbody]. fapp; try (apply Forall_concat_map_intro; assumption); auto.
  - exfalso. rewrite <- (app_nil_r l1) in Hz. 
    apply ihead_spine in Hz.
    + destruct Hz as [(? & ? & ? & ? & E & _)|(? & ? & ? & ? & E & _)]; discriminate.
    + intros ? ? ?; discriminate.
    + rewrite app_nil_r. exact Hn.
Qed.

Lemma combine_app {A B} (l1 l2 : list A) (m1 m2 : list B) : #|l1| = #|m1| ->
  combine (l1 ++ l2) (m1 ++ m2) = combine l1 m1 ++ combine l2 m2.
Proof. revert m1; induction l1; intros [|b m1] H; cbn in *; try lia; f_equal; auto. Qed.

Definition head_reflects (t : T.term) : Prop :=
  forall d Δ Y, #|Δ| = d -> rfrag Σ t = true -> Forall L (leaves_at lvl Σ d t) ->
    ihead rd glob F (ts d t) Y -> iclosed 0 (ts d t) = true ->
    exists u, ∥ red1t Σ (Δ ++ Γ) t u ∥ /\ Y = ts d u /\ Inv d u.

Lemma case_pars_set_pparams f p l : case_pars f (tred_set_pparams p l) = map f l ++ match T.pinvert p with Some l => map f l | None => [] end.
Proof. reflexivity. Qed.

Lemma Inv_case_cong d ci p p' c c' brs brs' :
  Inv d (tCase ci p c brs) -> T.puinst p' = T.puinst p -> #|T.pparams p'| = #|T.pparams p| -> ninv p' = ninv p ->
  T.pcontext p' = T.pcontext p -> map T.bcontext brs' = map T.bcontext brs ->
  Forall (Inv d) (T.pparams p') -> (forall l, T.pinvert p' = Some l -> Forall (Inv d) l) ->
  Inv (#|T.pcontext p| + d) (T.preturn p') -> Inv d c' ->
  Forall (fun br => Inv (#|T.bcontext br| + d) (T.bbody br)) brs' -> Inv d (tCase ci p' c' brs').
Proof.
  intros [Hf HL] Hu Hl Hi Hc Hb Hp Hpi Hr Hsc Hbr. split.
  - unfold rfrag in *. cbn [htest rnode] in Hf |- *. bsplit.
    rewrite (case_ready_ext Σ ci p' p brs' brs Hl Hc Hb), H. cbn.
    destruct Hr as [Hr _], Hsc as [Hsc _]. unfold rfrag in Hr, Hsc. rewrite Hr, Hsc. bintro; auto.
    + apply forallb_Forall_iff. eapply Forall_mp; [exact Hp|]. intros x [Hx _]. exact Hx.
    + destruct (T.pinvert p') eqn:E; cbn; [|reflexivity]. specialize (Hpi _ eq_refl).
      apply forallb_Forall_iff. eapply Forall_mp; [exact Hpi|]. intros x [Hx _]. exact Hx.
    + apply forallb_Forall_iff. eapply Forall_mp; [exact Hbr|]. intros x [Hx _]. exact Hx.
  - rewrite lv_case in HL |- *. fsplitL.
    rewrite (case_view_ext Σ ci p' p brs' brs Hu Hl Hi Hb), (case_leaves_ext Σ lvl ci p' p brs' brs Hu Hl Hi Hb), Hu, Hi, Hc.
    fapp; auto.
    + apply Forall_concat_map_intro. eapply Forall_mp; [exact Hp|]. intros x [_ Hx]. exact Hx.
    + destruct (T.pinvert p') eqn:E; [|constructor]. specialize (Hpi _ eq_refl).
      apply Forall_concat_map_intro. eapply Forall_mp; [exact Hpi|]. intros x [_ Hx]. exact Hx.
    + apply Hr.
    + apply Hsc.
    + apply Forall_concat_map_intro. eapply Forall_mp; [exact Hbr|]. intros x [_ Hx]. exact Hx.
Qed.

Ltac pair_inv := match goal with |- Forall _ ?l =>
  match goal with H1 : Forall (fun _ => htest _ _ = true) l, H2 : Forall (fun _ => Forall L _) l |- _ =>
    apply (Forall_mp2 _ _ _ l H1 H2); intros ?x ?Hx ?Hx'; split; assumption end end.

Lemma Inv_case_parts d ci p c brs : Inv d (tCase ci p c brs) ->
  Forall (Inv d) (T.pparams p) /\ (forall l, T.pinvert p = Some l -> Forall (Inv d) l) /\
  Inv (#|T.pcontext p| + d) (T.preturn p) /\ Inv d c /\ Forall (fun br => Inv (#|T.bcontext br| + d) (T.bbody br)) brs.
Proof.
  intros [Hf HL]. unfold rfrag in Hf. cbn [htest rnode] in Hf. bsplit. fall. rewrite lv_case in HL. fsplitL.
  split; [|split; [|split; [|split]]].
  - pair_inv.
  - intros l E. rewrite E in *. cbn in *. fall. fsplitL. pair_inv.
  - split; assumption.
  - split; assumption.
  - pair_inv.
Qed.

Lemma Forall_Inv d l : Forall (fun x => rfrag Σ x = true) l -> Forall (fun x => Forall L (leaves_at lvl Σ d x)) l ->
  Forall (Inv d) l.
Proof. intros H1 H2. induction H1; inversion H2; subst; constructor; [split|]; auto. Qed.

Lemma reflect_case ci p c brs : head_reflects (tCase ci p c brs) ->
  Forall reflects p.(T.pparams) -> reflects p.(T.preturn) ->
  (forall l, p.(T.pinvert) = Some l -> Forall reflects l) -> reflects c ->
  Forall (fun br => reflects br.(T.bbody)) brs -> reflects (tCase ci p c brs).
Proof.
  intros Hiota IHp IHr IHi IHc IHb d Δ Y HΔ Hf HL Hc. pose proof Hf as Hf0. pose proof HL as HL0. subst d.
  destruct (Inv_case_parts _ _ _ _ _ (conj Hf0 HL0)) as (IIp & IIi & IIr & IIc & IIb).
  rewrite tr_case in Hc. rewrite lv_case in HL. fsplitL. cbn in Hf. bsplit. fall.
  match goal with H : case_ready Σ ci p brs = true |- _ => rename H into Hready end.
  unfold case_ready in Hready. destruct (tred_inductive Σ (ci_ind ci)) as [[md id]|] eqn:Eind; [|discriminate]. bsplit.
  inversion Hc; subst.
  - (* head *)
    apply (Hiota #|Δ| Δ Y eq_refl Hf0 HL0); [rewrite tr_case; assumption|rewrite tr_case; assumption].
  - (* parameter or index *)
    match goal with E : _ = case_pars _ _ |- _ => symmetry in E; unfold case_pars in E; apply app_eq_app_cons in E as [(q & Eq & ->)|(q & Eq & ->)] end.
    + destruct (map_eq_app_cons _ _ _ _ _ Eq) as (P1 & y & P2 & EP & <- & <- & <-).
      rewrite EP in *. fsplitL.
      match goal with H : reflects y |- _ => use_ih H Δ y_1 end.
      exists (tCase ci (tred_set_pparams p (P1 ++ y_1 :: P2)) c brs). split; [|split].
      * constructor. eapply rt_case_par; [exact EP|exact r].
      * rewrite tr_case. unfold case_pars. cbn [tred_set_pparams T.pparams T.pinvert T.pcontext T.preturn].
        rewrite (case_view_ext Σ ci (tred_set_pparams p (P1 ++ y_1 :: P2)) p brs brs); try reflexivity.
        2:{ cbn. rewrite EP, !length_app. reflexivity. }
        rewrite (case_ctxs_ext Σ tb lvl ci (tred_set_pparams p (P1 ++ y_1 :: P2)) p brs brs); try reflexivity.
        2:{ cbn. rewrite EP, !length_app. reflexivity. }
        unfold cinfo_of, ninv. cbn. rewrite map_app, <- app_assoc. reflexivity.
      * apply (Inv_case_cong #|Δ| ci p _ c c brs brs (conj Hf0 HL0)); cbn [tred_set_pparams T.puinst T.pparams T.pcontext T.preturn T.pinvert];
          try reflexivity; auto.
        -- rewrite EP, !length_app. reflexivity.
        -- apply List.Forall_app. split; [assumption|]. constructor; [split; assumption|assumption].
    + destruct (T.pinvert p) as [l|] eqn:Ei; [|destruct q; discriminate].
      destruct (map_eq_app_cons _ _ _ _ _ Eq) as (I1 & y & I2 & EI & <- & <- & <-).
      specialize (IHi _ eq_refl). subst l.
      match goal with H : option_default _ (Some _) _ = true |- _ => cbn in H end. fall. fsplitL.
      match goal with H : reflects y |- _ => use_ih H Δ y_1 end.
      exists (tCase ci (tred_set_pinvert p (I1 ++ y_1 :: I2)) c brs). split; [|split].
      * constructor. eapply rt_case_ind; [exact Ei|exact r].
      * rewrite tr_case. unfold case_pars. cbn [tred_set_pinvert T.pparams T.pinvert T.pcontext T.preturn].
        rewrite (case_view_ext Σ ci (tred_set_pinvert p (I1 ++ y_1 :: I2)) p brs brs); try reflexivity.
        2:{ unfold ninv. cbn. rewrite Ei. cbn. rewrite !length_app. reflexivity. }
        rewrite (case_ctxs_ext Σ tb lvl ci (tred_set_pinvert p (I1 ++ y_1 :: I2)) p brs brs); try reflexivity.
        2:{ unfold ninv. cbn. rewrite Ei. cbn. rewrite !length_app. reflexivity. }
        f_equal; [unfold cinfo_of, ninv; cbn; rewrite Ei; cbn; rewrite !length_app; reflexivity|rewrite map_app, <- app_assoc; reflexivity].
      * pose proof (IIi _ eq_refl) as IIi'. fsplitL.
        apply (Inv_case_cong #|Δ| ci p _ c c brs brs (conj Hf0 HL0)); cbn [tred_set_pinvert T.puinst T.pparams T.pcontext T.preturn T.pinvert];
          try reflexivity; auto.
        -- unfold ninv. cbn. rewrite Ei. cbn. rewrite !length_app. reflexivity.
        -- intros l0 E0. injection E0 as <-. apply List.Forall_app. split; [assumption|]. constructor; [split; assumption|assumption].
  - (* return predicate *)
    destruct (tred_predicate_context ci md id p) as [Δp|] eqn:Ep; [|discriminate].
    match goal with Hc' : cred _ _ _ (trans_at _ _ _ _ _ (T.preturn p)) _ |- _ =>
      edestruct (IHr _ (Δp ++ Δ) _ ltac:(rewrite length_app, (tred_predicate_context_length _ _ _ _ _ Ep); reflexivity)
                   ltac:(eassumption) ltac:(eassumption) Hc') as (r_1 & [r] & -> & [Hu1 Hu2]) end.
    exists (tCase ci (tred_set_preturn p r_1) c brs). split; [|split].
    + constructor. eapply rt_case_ret; [exact Eind|exact Ep|]. rewrite <- app_assoc in r. exact r.
    + rewrite tr_case. reflexivity.
    + apply (Inv_case_cong #|Δ| ci p _ c c brs brs (conj Hf0 HL0)); cbn [tred_set_preturn T.puinst T.pparams T.pcontext T.preturn T.pinvert];
        try reflexivity; auto. split; assumption.
  - (* scrutinee *)
    use_ih IHc Δ c_1. exists (tCase ci p c_1 brs). split; [constructor; now constructor|]. split; [now rewrite tr_case|].
    apply (Inv_case_cong #|Δ| ci p p c c_1 brs brs (conj Hf0 HL0)); try reflexivity; auto. split; assumption.
  - (* branch *)
    match goal with E : _ = combine _ _ |- _ => rename E into Ecb end. symmetry in Ecb.
    apply combine_split in Ecb as (C1 & ctx' & C2 & D1 & dd & D2 & EC & ED & HC1 & HD1 & Ex & HC2 & <- & <-).
    2:{ rewrite length_map; apply (Forall2_length _ _ _ (case_ctxs_lengths Σ tb lvl ci p brs)). }
    injection Ex as <- <-.
    destruct (map_eq_app_cons _ _ _ _ _ ED) as (B1 & br & B2 & EB & <- & Ebr & <-). subst brs. cbn beta in Ebr. subst. fsplitL.
    match goal with H : brs_ready _ _ _ _ _ 0 _ = true |- _ => rename H into Hbr end.
    destruct (brs_ready_nth _ _ _ _ _ _ _ #|B1| br Hbr) as (cd & Δb & Ecd & Eb).
    { rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. }
    match goal with Hc' : cred _ _ _ (trans_at _ _ _ _ _ (T.bbody br)) _, IHbr : reflects (T.bbody br) |- _ =>
      edestruct (IHbr _ (Δb ++ Δ) _ ltac:(rewrite length_app, (tred_branch_context_length _ _ _ _ _ _ _ Eb); reflexivity)
                   ltac:(eassumption) ltac:(eassumption) Hc') as (b_1 & [r] & -> & [Hu1 Hu2]) end.
    exists (tCase ci p c (B1 ++ {| T.bcontext := br.(T.bcontext); T.bbody := b_1 |} :: B2)). split; [|split].
    + constructor. eapply rt_case_br; [exact Eind|exact Ecd|exact Eb|]. rewrite <- app_assoc in r. exact r.
    + rewrite tr_case.
      rewrite (case_view_ext Σ ci p p (B1 ++ {| T.bcontext := br.(T.bcontext); T.bbody := b_1 |} :: B2) (B1 ++ br :: B2)); try reflexivity.
      2:{ rewrite !map_app. reflexivity. }
      rewrite (case_ctxs_ext Σ tb lvl ci p p (B1 ++ {| T.bcontext := br.(T.bcontext); T.bbody := b_1 |} :: B2) (B1 ++ br :: B2)); try reflexivity.
      2:{ rewrite !map_app. reflexivity. }
      rewrite EC, map_app, combine_app by (rewrite length_map in *; congruence). cbn. reflexivity.
    + apply (Inv_case_cong #|Δ| ci p p c c (B1 ++ br :: B2) _ (conj Hf0 HL0)); try reflexivity; auto.
      * rewrite !map_app. reflexivity.
      * apply List.Forall_app. split; [assumption|]. constructor; [cbn; split; assumption|assumption].
Qed.

Lemma reflect_case_head ci p c brs : head_reflects (tCase ci p c brs).
Proof.
  intros d Δ Y HΔ Hf HL Hh Hcl. subst d. pose proof HL as HL0.
  destruct (Inv_case_parts _ _ _ _ _ (conj Hf HL)) as (IIp & IIi & IIr & IIc & IIb). unfold Inv in IIp, IIi, IIr, IIc, IIb.
  rewrite tr_case in Hh, Hcl.
  apply ihead_inv in Hh as [(? & ? & ? & ? & E & ?)|[(? & ? & ? & ? & E & ?)|[(ci' & pars & pr & r & args & brs' & br' & E & Hcr & Hbr & Hlen & ->)|
    [(? & ? & ? & ? & E & ?)|[(? & ? & ? & ? & ? & E & ?Hne & ?)|(? & E & ?)]]]]]; try discriminate E.
  2:{ symmetry in E. apply mkIApps_nonapp_eq in E as [? _]; [contradiction|intros ? ? ?; discriminate]. }
  injection E as <- <- Epr Ec <-.
  pose proof Hf as Hf0. cbn in Hf. bsplit. fall.
  rewrite lv_case in HL. fsplitL.
  match goal with H : case_ready Σ ci p brs = true |- _ => rename H into Hready end.
  destruct (ts_inv_ctor Σ tb lvl _ _ _ _ ltac:(match goal with H : rfrag Σ c = true |- _ => exact H end) Ec) as (i & k & u & cargs & -> & -> & ->).
  match goal with Hl : Forall L (leaves_at _ _ _ (mkApps _ _)) |- _ => rewrite lv_mkApps, lv_ctor in Hl end. fsplitL.
  match goal with Hl : L (Lctor _ _ _) |- _ => destruct (fh_ctor FH _ _ _ Hl) as [Hr Hk] end.
  rewrite Hr in Hcr. cbn [cinfo_of ci_ind_i] in Hcr.
  match goal with H1 : L (Lind i false), H2 : L (Lind (ci_ind ci) _) |- _ =>
    destruct (fh_ind_inj FH _ _ _ _ H1 H2 Hcr) as [Ei Efr]; rename H1 into HLind end.
  rewrite <- Ei in *.
  destruct (case_view Σ ci p brs) as [ctxs|] eqn:Ecv; [clear Efr|try rewrite Ecv in Efr; cbn in Efr; discriminate].
  pose proof Ecv as Ecv'. rewrite case_view_go, <- Ei in Ecv'.
  destruct (lz_inductive Σ i) as [[md id]|] eqn:Eind; [|discriminate].
  destruct (E.ind_relevance id) eqn:Erel; [|discriminate].
  rewrite Hk in Hbr. unfold case_ctxs in Hbr. rewrite Ecv in Hbr.
  destruct lvl as [|l] eqn:El.
  { exfalso. apply (fh_nobad FH). match goal with H6 : Forall L (case_leaves _ _ _ _ _) |- _ =>
      unfold case_leaves in H6; rewrite Ecv in H6; inversion H6; assumption end. }
  destruct br' as [ctx b]. apply nth_error_combine_inv in Hbr as [Hctx Hb].
  rewrite nth_error_map in Hctx. rewrite nth_error_map in Hb.
  destruct (nth_error ctxs k) as [cvk|] eqn:Ecvk; cbn [option_map] in Hctx; [|discriminate]. injection Hctx as <-.
  destruct (nth_error brs k) as [br|] eqn:Ebr; cbn [option_map] in Hb; [|discriminate]. injection Hb as <-.
  destruct (cv_go_nth _ _ _ _ _ _ _ _ _ _ _ Ecv' Ecvk Ebr) as (cd & FR & Ecd & EFR & ->). cbn in Ecd.
  assert (HbFR : map snd (map (fun d0 => (B.decl_name d0, B.decl_body d0)) FR) = bodies FR) by (rewrite map_map; reflexivity).
  cbn [fst] in Hlen. rewrite iassum_nassum_ctx_trans, HbFR in Hlen. cbn [ci_npar_i cinfo_of] in Hlen. rewrite length_map in Hlen.
  destruct (fh_decl FH _ _ _ HLind Eind) as (Hpar & Hparf & Hargs).
  (* the bridge *)
  pose proof Hcl as Hcl0. cbn [iclosed] in Hcl. bsplit.
  match goal with H : iclosed 0 (trans_at _ _ _ _ _ (mkApps _ _)) = true |- _ =>
    rewrite tr_mkApps, iclosed_mkIApps, forallb_map in H; rewrite tr_ctor in H; cbn [iclosed andb] in H end.
  assert (Hnb : bnobad l Σ (#|T.pparams p| + #|case_indices p|) (bodies FR)).
  { rewrite <- HbFR. apply (ctx_leaves_bnobad l Σ _ L); [apply (fh_nobad FH)|].
    match goal with H6 : Forall L (case_leaves _ _ _ _ _) |- _ =>
      unfold case_leaves in H6; rewrite Ecv in H6; apply Forall_concat_map_inv in H6;
      eapply Forall_forall in H6; [exact H6|eapply nth_error_In; eauto] end. }
  assert (Hnapp : forallb napp (T.pparams p ++ case_indices p) = true).
  { rewrite forallb_app. apply andb_true_intro. split.
    - apply forallb_forall. intros x Hx. apply rfrag_napp with (Σ := Σ).
      match goal with H : Forall (fun x => rfrag Σ x = true) (T.pparams p) |- _ => eapply Forall_forall in H; eauto end.
    - unfold case_indices. destruct (T.pinvert p) eqn:Epi; [|reflexivity].
      match goal with H : option_default _ (Some _) _ = true |- _ => cbn in H end.
      apply forallb_forall. intros x Hx. apply rfrag_napp with (Σ := Σ).
      match goal with H : forallb (rfrag Σ) _ = true |- _ => eapply forallb_forall in H; eauto end. }
  assert (HPc : forallb (fun x => iclosed 0 (trans_at Σ tb (S l) strict_policy #|Δ| x)) (T.pparams p ++ case_indices p) = true).
  { match goal with H : forallb (iclosed 0) (case_pars _ _) = true |- _ => rewrite case_pars_app, forallb_map in H; exact H end. }
  destruct (iota_contract Σ tb l #|Δ| i md cd (T.puinst p) (T.pparams p) (case_indices p) (T.bcontext br) FR cargs (ci_npar ci)
              Hpar (proj1 (Hargs cd (nth_error_In _ _ Ecd))) EFR Hnb Hnapp HPc ltac:(assumption) Hlen)
    as (FP & values & EFP & Hnpar & Evals & Hlv & Evs & HbFRc & Hvc & Hmap).
  exists (subst0 values (T.bbody br)). split; [|split].
  - constructor. rewrite Ei. eapply rt_iota; rewrite <- ?Ei; eauto.
  - unfold iiota. cbn [fst snd ci_npar_i cinfo_of]. rewrite map_snd_ctx_trans, HbFR.
    pose proof (tr_subst Σ tb (S l) (T.bbody br) values 0 #|Δ| Hvc) as Es. cbn [Nat.add] in Es.
    rewrite Es, Hmap, Hlv, case_pars_app, skipn_map. reflexivity.
  - unfold Inv. rewrite El.
    destruct (Hargs cd (nth_error_In _ _ Ecd)) as [_ Hrfa].
    assert (HFRr : brfrag Σ (bodies FR) = true) by exact (FR_brfrag Σ i md cd (T.puinst p) _ _ _ FR EFR Hparf Hrfa).
    assert (HIσ : Forall (fun x => rfrag Σ x = true /\ Forall L (leaves_at (S l) Σ #|Δ| x)) (List.rev (T.pparams p ++ case_indices p))).
    { apply Forall_rev. apply List.Forall_app. split; [exact IIp|]. unfold case_indices.
      destruct (T.pinvert p) eqn:Epi; [now apply IIi|constructor]. }
    destruct IIc as [IIc1 IIc2]. apply rfrag_mkApps_inv in IIc1. rewrite lv_mkApps in IIc2. fsplitL.
    assert (HIa : Forall (fun x => rfrag Σ x = true /\ Forall L (leaves_at (S l) Σ #|Δ| x)) (List.rev (skipn (ci_npar ci) cargs))).
    { apply Forall_rev. apply Forall_forall. intros x Hx.
      assert (Hx' : In x cargs) by (rewrite <- (firstn_skipn (ci_npar ci) cargs); apply in_or_app; right; exact Hx).
      split; [eapply forallb_forall in IIc1; eauto|].
      match goal with H : Forall (fun x => Forall L _) cargs |- _ => eapply Forall_forall in H; eauto end. }
    assert (Hbl : bleaves L (S l) Σ #|List.rev (T.pparams p ++ case_indices p)| #|Δ| (bodies FR)).
    { rewrite List.length_rev, length_app. rewrite <- HbFR. apply bleaves_of_ctx; [apply (fh_nobad FH)|rewrite HbFR; exact HbFRc|].
      match goal with H6 : Forall L (case_leaves _ _ _ _ _) |- _ =>
        unfold case_leaves in H6; rewrite Ecv in H6; apply Forall_concat_map_inv in H6;
        eapply Forall_forall in H6; [exact H6|eapply nth_error_In; eauto] end. }
    destruct (actx_s_inv Σ (S l) L (List.rev (T.pparams p ++ case_indices p)) (bodies FR) (List.rev (skipn (ci_npar ci) cargs)) #|Δ|) as [Vr Vl].
    + apply forallb_Forall_iff. eapply Forall_mp; [exact HIσ|]. intros x [Hx _]. exact Hx.
    + apply forallb_Forall_iff. eapply Forall_mp; [exact HIa|]. intros x [Hx _]. exact Hx.
    + exact HFRr.
    + eapply Forall_mp; [exact HIσ|]. intros x [_ Hx]. exact Hx.
    + eapply Forall_mp; [exact HIa|]. intros x [_ Hx]. exact Hx.
    + exact Hbl.
    + rewrite List.length_rev, length_skipn. lia.
    + rewrite <- Evs in Vr, Vl.
      destruct (proj1 (Forall_forall _ _) IIb br (nth_error_In _ _ Ebr)) as [Bb1 Bb2].
      split; [apply rfrag_subst; auto|]. apply (lv_subst (S l) Σ L _ _ 0 #|Δ|); [exact Vl|]. rewrite Hlv. cbn. exact Bb2.
Qed.

Lemma reflect_nofrag t : rnode Σ t = false -> reflects t.
Proof. intros Hn d Δ Y _ Hf. unfold rfrag in Hf. destruct t; cbn in Hf, Hn; rewrite ?Hn in Hf; discriminate. Qed.

Theorem red1_trans_from_iota : (forall ci p c brs, head_reflects (tCase ci p c brs)) -> forall t, reflects t.
Proof.
  intros Hiota t. induction t using ast_ind.
  all: try (apply reflect_nofrag; reflexivity).
  - apply reflect_rel.
  - apply reflect_sort.
  - apply reflect_prod; assumption.
  - apply reflect_lam; assumption.
  - apply reflect_let; assumption.
  - apply reflect_app; assumption.
  - apply reflect_const.
  - apply reflect_ind.
  - apply reflect_ctor.
  - apply reflect_case; auto.
  - apply reflect_proj; assumption.
  - apply reflect_fix; assumption.
  - apply reflect_cofix; assumption.
Qed.

Theorem red1_trans_gen : forall t, reflects t.
Proof. apply red1_trans_from_iota. apply reflect_case_head. Qed.

(** **The one-step reflection** (WP-D1, [red1_trans]): a [cred F] step of
    the calculus's reading of the front end's code for [t] is the image of a
    [red1t] step of [t] in [Γ]. *)
Theorem red1_trans π t Y : rfrag Σ t = true -> Forall L (leaves_at lvl Σ 0 t) ->
  cred rd glob F (strip (trans_at Σ tb lvl π 0 t)) Y ->
  exists u, ∥ red1t Σ Γ t u ∥ /\ Y = strip (trans_at Σ tb lvl π 0 u) /\
    rfrag Σ u = true /\ Forall L (leaves_at lvl Σ 0 u).
Proof.
  intros Hf HL Hc. rewrite strip_tr in Hc.
  destruct (red1_trans_gen t 0 [] Y eq_refl Hf HL Hc) as (u & Hr & -> & HI). exists u. split; [exact Hr|].
  split; [now rewrite strip_tr|exact HI].
Qed.

(** Many [red1t] steps (squashed: [red1t] is [Type]-valued). *)
Definition red1t_sq (u v : T.term) : Prop := ∥ red1t Σ Γ u v ∥.
Definition redt : T.term -> T.term -> Prop := clos_refl_trans T.term red1t_sq.

(** **Many steps** (WP-D1, [ired_trans]). *)
Theorem ired_trans π t v : rfrag Σ t = true -> Forall L (leaves_at lvl Σ 0 t) ->
  ired rd glob F (strip (trans_at Σ tb lvl π 0 t)) v ->
  exists u, redt t u /\ v = strip (trans_at Σ tb lvl π 0 u) /\ rfrag Σ u = true /\ Forall L (leaves_at lvl Σ 0 u).
Proof.
  intros Hf HL H. remember (strip (trans_at Σ tb lvl π 0 t)) as X eqn:EX.
  apply clos_rt_rt1n_iff in H. revert t EX Hf HL.
  induction H as [x|x y z r _ IH]; intros t EX Hf HL.
  - exists t. split; [apply rt_refl|]. auto.
  - subst x. destruct (red1_trans π t y Hf HL r) as (u1 & R1 & E1 & Hf1 & HL1).
    destruct (IH u1 E1 Hf1 HL1) as (u & R & E & Hfu & HLu).
    exists u. split; [eapply rt_trans; [apply rt_step; exact R1|exact R]|]. auto.
Qed.

(** **Strong normalisation transfers** (WP-D1, [sn_cred]; il2's
    [TransSN.sn_cred_open]): accessibility of the source term for [red1t]
    (WP-C3's [acc_red1t]) gives accessibility of its code for the IL
    calculus, in the form [ILLazyTerm.eval_halts] consumes. *)
Theorem sn_cred π t : Acc (fun u v => red1t_sq v u) t -> rfrag Σ t = true -> Forall L (leaves_at lvl Σ 0 t) ->
  Acc (fun w v => cred rd glob F v w) (strip (trans_at Σ tb lvl π 0 t)).
Proof.
  induction 1 as [t _ IH]. intros Hf HL. constructor. intros w Hw.
  destruct (red1_trans π t w Hf HL Hw) as (u & R & -> & Hfu & HLu). apply IH; auto.
Qed.

Corollary sn_cred_code π t : Acc (fun u v => red1t_sq v u) t -> rfrag Σ t = true -> Forall L (leaves_at lvl Σ 0 t) ->
  Acc (fun w v => cred rd glob F v w) (ILDecode.dsubst [] 0 (trans_at Σ tb lvl π 0 t)).
Proof. intros. unfold ILDecode.dsubst. rewrite isubst_nil. apply sn_cred; auto. Qed.

Lemma nth_error_combine_intro {A B} (C : list A) (D : list B) k x y :
  nth_error C k = Some x -> nth_error D k = Some y -> nth_error (combine C D) k = Some (x, y).
Proof.
  revert D k; induction C as [|c C IH]; intros [|dd D] [|k] H1 H2; cbn in *; try discriminate; auto.
  congruence.
Qed.

(** **Head normality transfers** (WP-D1): if the IL reading of the code
    of [t] is head normal ([iwhnf_head], what the weak-head readback
    produces, WP-D3), then [t] has no [red1t] head redex. *)
Theorem head_normal_transfer t :
  f_beta F = true -> f_zeta F = true -> f_iota F = true -> f_fix F = true -> (forall q, f_proj F q = true) ->
  rfrag Σ t = true -> Forall L (leaves_at lvl Σ 0 t) -> head_step Σ Γ t -> iwhnf_head rd F (ts 0 t) = false.
Proof.
  intros Fb Fz Fi Ff Fp Hf HL Hs. unfold iwhnf_head.
  destruct Hs as [na A b a args|na b A t0|i decl body En Eb|c u cb body Ec Eb
                 |ci p c u args brs md id cd br fields values Eind Erel Ecd Ebr Efl Hnp Evl
                 |mfix idx args narg fn arg Hu Ha Hc Hrel|p u args arg Ha].
  - rewrite tr_app_strict, tr_lam. cbn [map]. rewrite spine_mkIApps_head by (intros ? ? ?; discriminate).
    apply andb_false_r.
  - rewrite tr_let. cbn. rewrite Fz. reflexivity.
  - rewrite tr_rel. cbn [Nat.ltb Nat.leb]. rewrite lv_rel in HL. cbn in HL. inversion HL as [|? ? Ha _]; subst.
    cbn [redex_head]. rewrite Nat.sub_0_r in *. rewrite (fh_delta FH _ Ha). cbn. rewrite En, Eb. reflexivity.
  - rewrite tr_const. rewrite lv_const in HL. inversion HL as [|? ? Ha _]; subst.
    cbn [redex_head]. rewrite (fh_delta FH _ Ha). cbn. unfold tred_constant in Ec. unfold lz_lookup.
    destruct (tred_lookup Σ c) as [[cb'|]|]; try discriminate. injection Ec as ->. rewrite Eb. reflexivity.
  - pose proof Hf as Hf0. unfold rfrag in Hf. cbn [htest rnode] in Hf. bsplit. fold (rfrag Σ) in *.
    pose proof HL as HL0. rewrite lv_case in HL. fsplitL.
    rewrite lv_mkApps, lv_ctor in *. fsplitL.
    rewrite tr_case, tr_mkApps, tr_ctor. cbn [redex_head]. rewrite Fi. rewrite spine_mkIApps_head by (intros ? ? ?; discriminate).
    cbn [ctor_redex andb].
    match goal with Hl : L (Lctor _ _ _) |- _ => destruct (fh_ctor FH _ _ _ Hl) as [Hr Hk] end.
    rewrite Hr, Hk.
    (* the case is not frozen *)
    match goal with H : case_ready Σ ci p brs = true |- _ => unfold case_ready in H; rewrite Eind in H; apply andb_prop in H as [_ Hbr] end.
    destruct (cv_go_ready md id (ci_ind ci) (T.puinst p) (T.pparams p) (lz_param_rels #|T.pparams p| #|case_indices p|) 0 brs Hbr)
      as (ctxs & Ecv).
    { unfold lz_param_rels. rewrite List.length_rev, length_map, length_seq. reflexivity. }
    assert (Ecv' : case_view Σ ci p brs = Some ctxs) by (rewrite case_view_go; unfold lz_inductive; rewrite Eind, Erel; exact Ecv).
    cbn [cinfo_of ci_ind_i ci_npar_i]. rewrite Ecv'. cbn [is_frozen]. rewrite gidx_eqb_refl. cbn [andb].
    pose proof (cv_go_lengths _ _ _ _ _ _ _ _ Ecv) as Hlens.
    destruct (nth_error ctxs c) as [cvk|] eqn:Ecvk.
    2:{ apply nth_error_None in Ecvk. apply nth_error_Some_length in Ebr. apply Forall2_length in Hlens. lia. }
    unfold case_ctxs. rewrite Ecv'.
    destruct lvl as [|l] eqn:El.
    { exfalso. apply (fh_nobad FH). match goal with H6 : Forall L (case_leaves _ _ _ _ _) |- _ =>
        unfold case_leaves in H6; rewrite Ecv' in H6; inversion H6; assumption end. }
    rewrite (nth_error_combine_intro _ _ c _ (trans_at Σ tb (S l) strict_policy (#|T.bcontext br| + 0) (T.bbody br)))
      by (rewrite nth_error_map; first [rewrite Ecvk; reflexivity | rewrite Ebr; reflexivity]).
    destruct (cv_go_nth _ _ _ _ _ _ _ _ _ _ _ Ecv Ecvk Ebr) as (cd' & FR & Ecd' & EFR & ->). cbn in Ecd'.
    rewrite Ecd in Ecd'. injection Ecd' as <-.
    cbn [fst]. rewrite iassum_nassum_ctx_trans, map_map. cbn [snd].
    change (map (fun x => B.decl_body x) FR) with (bodies FR).
    rewrite (nassum_branch_context _ _ _ _ _ _ _ _ _ _ EFR Efl), length_map.
    apply tred_context_values_actx in Evl as [Hl _]. rewrite length_skipn in Hl.
    replace #|args| with (ci_npar ci + nassum_b (bodies fields)) by lia. rewrite Nat.eqb_refl. reflexivity.
  - assert (Hne : args <> []) by (intros ->; destruct narg; discriminate).
    pose proof Hf as Hf0. unfold rfrag in Hf. cbn [htest rnode] in Hf. bsplit. fold (rfrag Σ) in *. fall.
    rewrite tr_app_strict, tr_fix.
    destruct (mkIApps_nonnil_app (Ifix (fixmap Σ tb lvl 0 mfix) idx) (map (ts 0) args)) as (f0 & a0 & E);
      [destruct args; [congruence|discriminate]|].
    unfold fixmap in E. rewrite E. cbn [redex_head]. rewrite <- E.
    rewrite spine_mkIApps_head by (intros ? ? ?; discriminate).
    assert (Hfx : fix_rel_ok (fixmap Σ tb lvl 0 mfix) idx = true).
    { apply fix_rel_ok_ts_conv; [|exact Hrel].
      unfold rfrag in Hf0. cbn [htest rnode napp_node andb] in Hf0. bsplit.
      match goal with H : forallb (fun d => _ && _) mfix = true |- _ => rename H into Hm end.
      apply forallb_forall. intros x Hx. eapply forallb_forall in Hm; [|exact Hx]. bsplit. assumption. }
    unfold fixmap in Hfx. rewrite Ff, Hfx.
    unfold tred_unfold in Hu. unfold iunfold_fix. rewrite nth_error_map.
    destruct (nth_error mfix idx) as [df|] eqn:Edf; cbn in Hu |- *; [|discriminate]. injection Hu as <- _.
    unfold iis_constructor. rewrite nth_error_map, Ha. cbn.
    rewrite iis_ctor_app_ts, Hc by (match goal with H3 : Forall (fun x => rfrag Σ x = true) args |- _ =>
      eapply Forall_forall in H3; [exact H3|eapply nth_error_In; eauto] end).
    rewrite orb_true_r. reflexivity.
  - rewrite lv_proj in HL. fsplitL. rewrite lv_mkApps, lv_ctor in *. fsplitL.
    rewrite tr_proj, tr_mkApps, tr_ctor. cbn [redex_head]. rewrite Fp.
    rewrite spine_mkIApps_head by (intros ? ? ?; discriminate). cbn [ctor_redex andb].
    match goal with Hl : L (Lctor _ _ _) |- _ => destruct (fh_ctor FH _ _ _ Hl) as [Hr Hk] end.
    match goal with Hl : L (Lproj _) |- _ => destruct (fh_proj FH _ Hl) as (Hpi & Hpn & Hpa) end.
    rewrite Hr, Hk, Hpi, Hpn, Hpa, ?gidx_eqb_refl, ?Nat.eqb_refl. cbn. rewrite nth_error_map, Ha; reflexivity.
Qed.

Corollary head_normal_no_head_step t :
  f_beta F = true -> f_zeta F = true -> f_iota F = true -> f_fix F = true -> (forall q, f_proj F q = true) ->
  rfrag Σ t = true -> Forall L (leaves_at lvl Σ 0 t) -> iwhnf_head rd F (ts 0 t) = true -> ~ head_step Σ Γ t.
Proof. intros Fb Fz Fi Ff Fp Hf HL Hw Hs. rewrite (head_normal_transfer t) in Hw; auto; discriminate. Qed.

End Reflect.
