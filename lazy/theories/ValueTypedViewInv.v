(* Distributed under the terms of the MIT license. *)
(** * ValueTypedViewInv.v — the typed triple of a sub-code (W3-PLUGX-PLAN §2, packet P1)

    The view's children (fix types and bodies, a product's codomain, a case's predicate and
    branches) are sub-codes of a structured value's code, run in the value's environment.  Their
    typing is the parent's: every [vty] constructor of a structured value stores
    [vtys Γ rho s Δ × code_at Γ #|Δ| code t0 × typing (Γ ,,, Δ) t0 A0].  This file

    - inverts [vty] at fixpoints, products, local thunks and blocks ([vty_cumul] stripped by
      induction, as [ValueTypedUnfold.vty_accu_view_at]; the switch atom is
      [ValueTypedUnfold.vatom_switch_inv]);
    - reads the sub-codes off a code ([code_at_fix], [code_at_prod], [code_at_case]): [strip],
      [nmh] and the leaves are homomorphic, [LazyFront.trans_at] puts a fix body at depth
      [#|mfix| + d], a product's codomain at [S d], a predicate at [#|pcontext| + d], a branch body
      at [#|bcontext| + d].

    Deviation from the plan's statement of [code_at_case]: the IL parameters of a case are the
    term's parameters FOLLOWED BY its indices ([LazyFront.trans_at] translates [pinvert], which
    [PCUICToTemplate.trans] sets to [Some pindices]), so the first conjunct is
    [All2 (code_at Γ d) pars (pparams p ++ pindices p)] ([ValueTypedRowsIota.code_case_pars]). *)

From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICLiftSubst.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require Import GIdx IL ILDecode ILMachine ILLazyMachine ILLazyDecode ILLazyInv Thunk.
From MetaRocq.Lazy Require Import LazyGuard Red1aNb ValueTypedSubst ValueTyped.
From MetaRocq.Lazy Require LazyFront LazyReflect ValueTypedRowsEval ValueTypedRowsCase ValueTypedRowsIota
  ValueTypedPlug ValueTypedReadback ValueTypedUnfold.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
Import ListNotations.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Two lists of the same length related pointwise. *)
Lemma All2_of_nth {A B} (P : A -> B -> Type) (l : list A) (l' : list B) : #|l| = #|l'| ->
  (forall k a b, nth_error l k = Some a -> nth_error l' k = Some b -> P a b) -> All2 P l l'.
Proof.
  revert l'. induction l as [|a l IH]; intros [|b l'] e h; cbn in e; try discriminate; constructor.
  - exact (h 0 a b eq_refl eq_refl).
  - apply IH; [lia|]. intros k x y hx hy. exact (h (S k) x y hx hy).
Qed.

(** ** Inversions of [vty] at structured values *)

Section Inv.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}.
Context (decls : Ast.Env.global_declarations) (tbd : nat -> LazyFront.tables) (Ld : nat -> LazyFront.leaf -> Prop).

Local Abbreviation vty := (vty Σ decls tbd Ld).
Local Abbreviation vtys := (vtys Σ decls tbd Ld).
Local Abbreviation code_at := (code_at decls tbd Ld).

Lemma vty_fix_inv {Γ mfix rho i t A} : vty Γ (Tfix mfix rho i) t A ->
  ∑ Δ s mfix0 A0, vtys Γ rho s Δ × code_at Γ #|Δ| (Ifix mfix i) (tFix mfix0 i)
    × (Σ ;;; Γ ,,, Δ |- tFix mfix0 i : A0) × (t = subst0 s (tFix mfix0 i)).
Proof.
  intros h. remember (Tfix mfix rho i) as v eqn:ev. induction h; try discriminate ev; try exact (IHh ev).
  injection ev as -> -> ->. do 4 eexists. split; [eassumption|split; [eassumption|split; [eassumption|reflexivity]]].
Qed.

Lemma vty_prod_inv {Γ na vA cl t A} : vty Γ (Tprod na vA cl) t A ->
  ∑ Ac B rho Δ s A0 B0 sA sB, (cl = Tclos (Ilam na Ac B) rho) × vtys Γ rho s Δ
    × code_at Γ #|Δ| (Iprod na Ac B) (tProd na sA sB A0 B0)
    × (Σ ;;; Γ ,,, Δ |- tProd na sA sB A0 B0 : tSort (Sort.sort_of_product sA sB)).
Proof.
  intros h. remember (Tprod na vA cl) as v eqn:ev. induction h; try discriminate ev; try exact (IHh ev).
  injection ev; intros; subst. do 9 eexists. split; [reflexivity|split; [eassumption|split; eassumption]].
Qed.

(** [vty_prod_inv] with the domain's typing, its conversion to the code's domain instance and the
    term ([vty_cumul] keeps the term). *)
Lemma vty_prod_full {Γ na vA cl t A} : vty Γ (Tprod na vA cl) t A ->
  ∑ cA Ac B rho Δ s A0 B0 sA sB, (cl = Tclos (Ilam na Ac B) rho) × vty Γ vA cA (tSort sA) × vtys Γ rho s Δ
    × code_at Γ #|Δ| (Iprod na Ac B) (tProd na sA sB A0 B0)
    × (Σ ;;; Γ ,,, Δ |- tProd na sA sB A0 B0 : tSort (Sort.sort_of_product sA sB))
    × cumulSpec0 typing Σ Γ Conv (subst0 s A0) cA (tSort sA) × (t = tProd na sA sB cA (subst s 1 B0)).
Proof.
  intros h. remember (Tprod na vA cl) as v eqn:ev. induction h; try discriminate ev; try exact (IHh ev).
  injection ev; intros; subst. do 10 eexists.
  split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  split; [eassumption|]. split; [eassumption|reflexivity].
Qed.

Lemma vty_thunk_inv {Γ p e th t A} : vty Γ (Tthunk (None, p, e) th) t A ->
  ∑ Δ s t0 A0, vtys Γ e s Δ × code_at Γ #|Δ| p t0 × (Σ ;;; Γ ,,, Δ |- t0 : A0).
Proof.
  intros h. remember (Tthunk (None, p, e) th) as v eqn:ev. induction h; try discriminate ev; try exact (IHh ev).
  injection ev as -> -> ->. do 4 eexists. split; [eassumption|split; eassumption].
Qed.

Lemma vty_block_inv {Γ r np bt prho fs t A} : vty Γ (Tblock r np bt prho fs) t A ->
  ∑ Δ s ps0, vtys Γ prho s Δ
    × All2 (fun p p0 => code_at Γ #|Δ| p p0 × ∑ T, Σ ;;; Γ ,,, Δ |- p0 : T) (tblock_pars np bt) ps0.
Proof.
  intros h. remember (Tblock r np bt prho fs) as v eqn:ev. induction h; try discriminate ev; try exact (IHh ev).
  injection ev as -> -> -> -> ->. do 3 eexists. split; eassumption.
Qed.

(** A closure ([P3]: a view λ's domain is a sub-code of its code). *)
Lemma vty_clos_inv {Γ c rho t A} : vty Γ (Tclos c rho) t A ->
  ∑ Δ s t0 A0, vtys Γ rho s Δ × code_at Γ #|Δ| c t0 × (is_lam c = true) × (Σ ;;; Γ ,,, Δ |- t0 : A0).
Proof.
  intros h. remember (Tclos c rho) as v eqn:ev. induction h; try discriminate ev; try exact (IHh ev).
  injection ev as -> ->. do 4 eexists. split; [eassumption|split; [eassumption|split; eassumption]].
Qed.

(** A partial application's head ([P3]: a fixpoint under a [Tpap]). *)
Lemma vty_pap_inv {Γ f args skip t A} : vty Γ (Tpap f args skip) t A -> ∑ tf Tf, vty Γ f tf Tf.
Proof.
  intros h. remember (Tpap f args skip) as v eqn:ev. induction h; try discriminate ev; try exact (IHh ev).
  injection ev as -> -> ->. do 2 eexists. eassumption.
Qed.

(** The arguments of a node, each typed at some term ([P3]: the [vty] half of a child's [gwit]). *)
Local Abbreviation vtyx Γ := (fun v => ∑ t A, vty Γ v t A).

Lemma vspine_All {Γ vs sp} : vspine Σ decls tbd Ld Γ vs sp -> All (vtyx Γ) vs.
Proof. induction 1; constructor; [do 2 eexists; eassumption|assumption]. Qed.

Lemma vargs_All {Γ vs ts} : vargs Σ decls tbd Ld Γ vs ts -> All (vtyx Γ) vs.
Proof. induction 1; constructor; [do 2 eexists; eassumption|assumption]. Qed.

Lemma vty_accu_args {Γ a args t A} : vty Γ (Taccu a args) t A -> All (vtyx Γ) args.
Proof.
  intros h. remember (Taccu a args) as v eqn:ev. induction h; try discriminate ev; try exact (IHh ev);
    injection ev; intros; subst; first [exact (vspine_All ltac:(eassumption)) | exact (vargs_All ltac:(eassumption))].
Qed.

(** The head atom of a neutral that is neither a global nor a constructor. *)
Lemma vty_accu_atom {Γ a args t A} : vty Γ (Taccu a args) t A -> (forall g, a <> TAid g) -> (forall r, a <> TActor r) ->
  ∑ ta, vatom Σ decls tbd Ld Γ a ta.
Proof.
  intros h n1 n2. destruct (ValueTypedUnfold.vty_accu_view_at decls tbd Ld h) as [[(ta & sp & ha & _)|(g & ind & u & e & _)]|(r & e)].
  - exists ta. exact ha.
  - exfalso. exact (n1 g e).
  - exfalso. exact (n2 r e).
Qed.

(** The atom of a typed accumulator, without its arguments, is typed (the head of the typed spine). *)
Lemma vty_accu_head {Γ a args t A} : vty Γ (Taccu a args) t A -> (forall g, a <> TAid g) -> (forall r, a <> TActor r) ->
  ∑ t' A', vty Γ (Taccu a []) t' A'.
Proof.
  intros h n1 n2. remember (Taccu a args) as v eqn:ev. induction h; try discriminate ev; try exact (IHh ev).
  - injection ev as -> ->. destruct (PCUICAnnotatedSpine.annotated_mkApps_head t) as [U hU].
    exists ta, U. exact (vty_accu _ _ _ _ _ a [] ta [] U v (vsp_nil _ _ _ _ _) hU).
  - injection ev as e _. exfalso. exact (n1 g (eq_sym e)).
  - injection ev as e _. exfalso. exact (n2 r (eq_sym e)).
Qed.

(** A typed bare global atom's term is that atom's code. *)
Lemma vty_id_code {Γ g t A} : vty Γ (Taccu (TAid g) []) t A -> code_at Γ 0 (Iatom g) t.
Proof.
  intros h. remember (Taccu (TAid g) []) as v eqn:ev. induction h; try discriminate ev; try exact (IHh ev).
  - injection ev as -> ->. inversion v0; subst. cbn [mkApps]. inversion v; subst. assumption.
  - injection ev as -> ->. inversion v; subst. assumption.
Qed.

Lemma vty_pap_args {Γ f args skip t A} : vty Γ (Tpap f args skip) t A -> All (vtyx Γ) args.
Proof.
  intros h. remember (Tpap f args skip) as v eqn:ev. induction h; try discriminate ev; try exact (IHh ev).
  injection ev as -> -> ->. exact (vspine_All ltac:(eassumption)).
Qed.

(** A product's domain value is typed (at the domain's type annotation, convertible to the code's instance). *)
Lemma vty_prod_dom {Γ na vA cl t A} : vty Γ (Tprod na vA cl) t A -> ∑ cA sA, vty Γ vA cA (tSort sA).
Proof.
  intros h. remember (Tprod na vA cl) as v eqn:ev. induction h; try discriminate ev; try exact (IHh ev).
  injection ev; intros; subst. do 2 eexists. eassumption.
Qed.

(** The [skip] flag of a partial application is not typed. *)
Lemma vty_pap_skip {Γ f args skip t A} skip' : vty Γ (Tpap f args skip) t A -> vty Γ (Tpap f args skip') t A.
Proof.
  intros h. remember (Tpap f args skip) as v eqn:ev. induction h; try discriminate ev.
  - injection ev as -> -> ->. econstructor; eassumption.
  - econstructor; [exact (IHh ev)|eassumption..].
Qed.

Lemma vty_block_fields {Γ r np bt prho fs t A} : vty Γ (Tblock r np bt prho fs) t A -> All (vtyx Γ) fs.
Proof.
  intros h. remember (Tblock r np bt prho fs) as v eqn:ev. induction h; try discriminate ev; try exact (IHh ev).
  injection ev; intros; subst. exact (vargs_All ltac:(eassumption)).
Qed.

End Inv.

(** ** Sub-codes *)

Section Sub.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}.
Context (decls : Ast.Env.global_declarations) (tbd : nat -> LazyFront.tables) (Ld : nat -> LazyFront.leaf -> Prop).

Local Abbreviation code_at := (code_at decls tbd Ld).

Lemma code_at_fix {Γ d mfix i mfix0 j na ty ra b d0} : code_at Γ d (Ifix mfix i) (tFix mfix0 i) ->
  nth_error mfix j = Some (na, ty, ra, b) -> nth_error mfix0 j = Some d0 ->
  code_at Γ d ty d0.(dtype) × code_at Γ (#|mfix| + d) b d0.(dbody).
Proof.
  intros hc hj hj0. pose proof (hl := ValueTypedReadback.code_fix_len hc).
  destruct (ValueTypedRowsCase.code_fix_body decls tbd Ld hc hj) as (d1 & hd1 & _ & hb & ety).
  rewrite hj0 in hd1. injection hd1 as <-. cbn [fd_body fd_type] in hb, ety. rewrite hl.
  split; [|exact hb].
  split; [exact ety|split; [|exact (proj1 (nmh_fix_comp _ _ _ _ _ _ _ (proj2 (proj2 hc)) hj))]].
  destruct hc as [_ [L _]]. cbn [trans] in L. autorewrite with lv in L.
  rewrite Forall_forall in L |- *. intros x hx. apply L. apply in_concat.
  eexists. split.
  - apply in_map_iff. eexists. split; [reflexivity|]. apply in_map_iff. exists d0. split; [reflexivity|].
    exact (nth_error_In _ _ hj0).
  - cbn. apply in_or_app. left. exact hx.
Qed.

Lemma code_at_prod {Γ d na Ac B sA sB A0 B0} : code_at Γ d (Iprod na Ac B) (tProd na sA sB A0 B0) ->
  code_at Γ d Ac A0 × code_at Γ (S d) B B0.
Proof.
  intros hc. destruct (ValueTypedRowsEval.code_prod_sub decls tbd Ld hc)
    as (sA' & sB' & A0' & B0' & e & hA & hB).
  injection e as _ _ <- <-. split; assumption.
Qed.

Lemma code_case_shape {Γ d ci pars pr c brs t0} : code_at Γ d (Icase ci pars pr c brs) t0 ->
  ∑ ci0 p c0 brs0, t0 = tCase ci0 p c0 brs0.
Proof.
  intros hc. destruct (ValueTypedRowsCase.code_case_sub decls tbd Ld hc) as (ci0 & p & c0 & brs0 & e & _).
  exists ci0, p, c0, brs0. exact e.
Qed.

(** The branches of a case code are as many as the term's. *)
Lemma code_case_brs_len {Γ d ci pars pr c brs ci0 p c0 brs0} :
  code_at Γ d (Icase ci pars pr c brs) (tCase ci0 p c0 brs0) -> #|brs| = #|brs0|.
Proof.
  intros [e _]. unfold ValueTyped.tsd in e. cbn [strip trans] in e. rewrite LazyReflect.tr_case in e.
  injection e as _ _ _ _ eb. apply (f_equal (@length _)) in eb.
  rewrite length_map, length_combine, !length_map in eb.
  pose proof (hl := Forall2_length (LazyReflect.case_ctxs_lengths decls (tbd #|Γ|) (LazyFront.front_level decls) ci0
    {| Ast.puinst := puinst p; Ast.pparams := map trans (pparams p);
       Ast.pcontext := map decl_name (pcontext p); Ast.preturn := trans (preturn p);
       Ast.pinvert := Some (map trans (pindices p)) |}
    (map (fun b => {| Ast.bcontext := map decl_name (bcontext b); Ast.bbody := trans (bbody b) |}) brs0))).
  rewrite length_map in hl. rewrite eb, hl. lia.
Qed.

(** A branch code binds as many slots as the branch term. *)
Lemma code_case_brs_ctx {Γ d ci pars pr c brs ci0 p c0 brs0} :
  code_at Γ d (Icase ci pars pr c brs) (tCase ci0 p c0 brs0) ->
  forall i br br0, nth_error brs i = Some br -> nth_error brs0 i = Some br0 -> #|fst br| = #|br0.(bcontext)|.
Proof.
  intros hc i br br0 E1 E2. pose proof hc as [e _]. unfold ValueTyped.tsd in e. cbn [strip trans] in e.
  rewrite LazyReflect.tr_case in e.
  injection e as _ _ _ _ eb. apply (f_equal (fun l => nth_error l i)) in eb.
  rewrite nth_error_map, E1 in eb. cbn in eb.
  destruct (nth_error (combine _ _) i) as [[x y]|] eqn:Ec; [|discriminate].
  injection eb as ex _.
  destruct (LazyReflect.nth_error_combine_inv _ _ _ _ _ Ec) as [Ex _].
  pose proof (hl := LazyReflect.case_ctxs_lengths decls (tbd #|Γ|) (LazyFront.front_level decls) ci0
    {| Ast.puinst := puinst p; Ast.pparams := map trans (pparams p);
       Ast.pcontext := map decl_name (pcontext p); Ast.preturn := trans (preturn p);
       Ast.pinvert := Some (map trans (pindices p)) |}
    (map (fun b => {| Ast.bcontext := map decl_name (bcontext b); Ast.bbody := trans (bbody b) |}) brs0)).
  destruct (Forall2_nth_error_Some_l _ _ _ _ _ _ _ Ex hl) as (b1 & Eb1 & hlb).
  rewrite nth_error_map, E2 in Eb1. injection Eb1 as <-. cbn in hlb.
  apply (f_equal (@length _)) in ex. rewrite length_map in ex. rewrite ex. rewrite hlb. cbn. rewrite length_map.
  reflexivity.
Qed.

Lemma code_at_case {Γ d ci pars pr c brs ci0 p c0 brs0} :
  code_at Γ d (Icase ci pars pr c brs) (tCase ci0 p c0 brs0) ->
  All2 (code_at Γ d) pars (p.(pparams) ++ p.(pindices)) × code_at Γ (#|p.(pcontext)| + d) pr p.(preturn)
  × code_at Γ d c c0
  × All2 (fun br br0 => code_at Γ (#|br0.(bcontext)| + d) (snd br) br0.(bbody)) brs brs0.
Proof.
  intros hc. split; [exact (ValueTypedRowsIota.code_case_pars decls tbd Ld hc)|].
  split; [exact (fst (ValueTypedPlug.code_case_pred hc))|].
  split.
  - destruct (ValueTypedRowsCase.code_case_sub decls tbd Ld hc) as (ci1 & p1 & c1 & brs1 & e & h).
    injection e as _ _ <- _. exact h.
  - apply All2_of_nth; [exact (code_case_brs_len hc)|].
    intros k [ctx b] br0 hk hk0.
    destruct (ValueTypedRowsIota.code_case_branch decls tbd Ld hc hk) as (br1 & hb1 & h).
    rewrite hk0 in hb1. injection hb1 as <-. exact h.
Qed.

End Sub.
