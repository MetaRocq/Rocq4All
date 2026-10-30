(** * The typed plug (W3-HOLDS-PLAN §2, packet W3h-0)

    A stuck case or projection frame re-runs its code with the forced head in the scrutinee slot
    ([ValueSteps]: [FCase] runs [dsubst es 0 (Icase ci pars pr (Irel #|rho|) brs)] on [[h]],
    [FProj p] runs [Iproj p (Irel 0)] on [[h]]).  This file gives the typed side of that re-run,
    stated through [code_at] so that [ceval_sub0] consumes it:
    - [code_case_plug]: the re-run code is the code, under one slot, of the frame's term with the
      environment's instance [s'] substituted and the scrutinee abstracted ([tRel 0]);
    - [code_proj_plug]: the projection code under one slot ([va_proj]'s premise);
    - [code_case_pred]: the predicate code of a case code (case frames, §3);
    - [type_case_abstract], [type_proj_abstract]: the frame's term with its scrutinee abstracted
      is typed in the context extended by the scrutinee's inductive type.

    The plan's [type_case_abstract] concluded at [T ↑1] for an arbitrary scrutinee type [Tc]; that
    is false for a dependent motive (the case's type mentions the scrutinee).  The statement here is
    the weakest true one: the hole is typed at the scrutinee's inductive type, the abstracted case
    at some [B] (its [case_type] with [tRel 0]).

    Placement: after [ValueTypedInst] (it uses [ValueTypedInst.nmh_trans_at]); it reaches no
    instance file. *)
From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICLiftSubst
  PCUICAnnotatedSpine PCUICAlphaAdmissible PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection
  PCUICWfUniverses.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICAlphaCase.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require Import GIdx IL ILDecode.
From MetaRocq.Lazy Require Import LazyGuard ValueTyped.
From MetaRocq.Lazy Require LazyFront LazyReflect OriginSyntactic ValueTypedInst.

Section Codes.
Context {decls : Ast.Env.global_declarations} {tbd : nat -> LazyFront.tables} {Ld : nat -> LazyFront.leaf -> Prop}.
Local Abbreviation tsd := (tsd decls tbd).
Local Abbreviation code_at := (code_at decls tbd Ld).
Local Abbreviation lv := (LazyFront.leaves_at (LazyFront.front_level decls) decls).

Lemma tsd_set_scrut_at Γ d t tv :
  (exists ci p c brs, t = tCase ci p c brs) ->
  tsd Γ d (set_scrut t tv) =
  match tsd Γ d t with Icase ci pars pr _ brs => Icase ci pars pr (tsd Γ d tv) brs | x => x end.
Proof.
  intros (ci & p & c & brs & ->). unfold ValueTyped.tsd. cbn [set_scrut trans].
  rewrite !LazyReflect.tr_case. reflexivity.
Qed.

(** One slot that no code of a depth-0 term mentions: the code of a lifted term. *)
Lemma tsd_lift1 Γ t : tsd Γ 1 (lift0 1 t) = tsd Γ 0 t.
Proof.
  unfold ValueTyped.tsd. rewrite OriginSyntactic.tred_trans_lift.
  apply (LazyReflect.tr_lift0 _ _ _ 1 0). apply LazyReflect.iclosed_tr.
Qed.

Lemma tsd_rel0 Γ : tsd Γ 1 (tRel 0) = Irel 0.
Proof. unfold ValueTyped.tsd. cbn [trans]. rewrite LazyReflect.tr_rel. reflexivity. Qed.

Lemma dsubst_rel_top es n : #|es| = n -> dsubst es 0 (Irel n) = Irel 0.
Proof.
  intros <-. unfold dsubst. cbn [strip isubst].
  destruct (Nat.leb_spec 0 #|es|); [|lia].
  rewrite Nat.sub_0_r. rewrite (proj2 (nth_error_None es #|es|) (le_n _)). f_equal. lia.
Qed.

Lemma strip_dsubst_tsd Γ s k c : strip (dsubst (map (tsd Γ 0) s) k c) = dsubst (map (tsd Γ 0) s) k c.
Proof.
  unfold dsubst. rewrite strip_isubst, strip_idem, map_map. f_equal.
  apply map_ext. intros a. unfold ValueTyped.tsd. apply LazyReflect.strip_tr.
Qed.

Lemma lv_lift1 t : lv 1 (trans (lift0 1 t)) = lv 0 (trans t).
Proof. rewrite OriginSyntactic.tred_trans_lift. apply (LazyReflect.lv_lift0 _ _ 1 0). Qed.

(** The re-run code of a case frame: the environment's instance substituted, the scrutinee slot
    the hole. *)
Lemma code_case_plug {Γ d ci pars pr c brs t0 s'} :
  code_at Γ d (Icase ci pars pr c brs) t0 -> #|s'| = d ->
  Forall (fun a => Forall (Ld #|Γ|) (lv 0 (trans a))) s' ->
  code_at Γ 1 (dsubst (map (tsd Γ 0) s') 0 (Icase ci pars pr (Irel d) brs))
    (set_scrut (lift0 1 (subst0 s' t0)) (tRel 0)).
Proof.
  intros hc hl hs.
  pose proof (ei := code_inst hc hl).
  rewrite dsubst_case in ei.
  destruct (tsd_case_shape _ _ _ _ _ _ _ _ (eq_sym ei)) as (ci0 & p0 & c0 & brs0 & e0).
  assert (eq : dsubst (map (tsd Γ 0) s') 0 (Icase ci pars pr (Irel d) brs) =
               tsd Γ 1 (set_scrut (lift0 1 (subst0 s' t0)) (tRel 0))).
  { rewrite tsd_set_scrut_at by (rewrite e0; cbn; eauto).
    rewrite tsd_lift1, <- ei, tsd_rel0, dsubst_case, dsubst_rel_top by (rewrite length_map; exact hl).
    reflexivity. }
  split; [|split].
  - rewrite strip_dsubst_tsd. exact eq.
  - destruct hc as [_ [L _]].
    assert (LW : Forall (Ld #|Γ|) (lv 1 (trans (lift0 1 (subst0 s' t0))))).
    { rewrite lv_lift1. apply (lv_trans_subst Γ s' 0 t0 hs). rewrite hl. exact L. }
    assert (hW : exists ci p c brs, lift0 1 (subst0 s' t0) = tCase ci p c brs) by (rewrite e0; cbn; eauto).
    destruct hW as (ci1 & p1 & c1 & brs1 & eW). rewrite eW in LW |- *. cbn [set_scrut]. cbn [trans] in LW |- *.
    eapply lv_case_scrut; [exact LW|]. cbn. constructor.
  - rewrite eq. unfold ValueTyped.tsd. apply ValueTypedInst.nmh_trans_at.
Qed.

(** The predicate of a case code is the code of the term's return type, under the predicate
    context's binders. *)
Lemma code_case_pred {Γ d ci pars pr c brs ci0 p0 c0 brs0} :
  code_at Γ d (Icase ci pars pr c brs) (tCase ci0 p0 c0 brs0) ->
  code_at Γ (#|pcontext p0| + d) pr (preturn p0) × (#|ci_pnames ci| = #|pcontext p0|).
Proof.
  intros [e [L N]]. cbn [nmh] in N.
  apply andb_prop in N as [N _]. apply andb_prop in N as [N _]. apply andb_prop in N as [_ N].
  unfold ValueTyped.tsd in e. cbn [strip trans] in e. rewrite LazyReflect.tr_case in e.
  injection e as eci _ epr _ _.
  cbn [trans] in L. rewrite LazyReflect.lv_case in L.
  apply Forall_inv_tail, Forall_inv_tail in L.
  do 2 (apply Stdlib.Lists.List.Forall_app in L as [_ L]). apply Stdlib.Lists.List.Forall_app in L as [L _].
  split.
  - split; [|split; [|exact N]].
    + unfold ValueTyped.tsd. rewrite epr. cbn. rewrite length_map. reflexivity.
    + cbn in L. rewrite length_map in L. exact L.
  - rewrite eci. cbn. rewrite length_map. reflexivity.
Qed.

(** The projection code under one slot does not read the node's parameters or sort. *)
Lemma code_proj_plug {Γ p pr u pars sp pars' sp'} :
  code_at Γ 1 (Iproj p (Irel 0)) (tProj pr u pars sp (tRel 0)) ->
  code_at Γ 1 (Iproj p (Irel 0)) (tProj pr u pars' sp' (tRel 0)).
Proof. intros h. exact h. Qed.


(** W3c-3: the code of a case node with its scrutinee abstracted as the one slot (the plug of a
    case frame whose environment is already substituted, [plug_frame]'s re-run). *)
Lemma code_hole Γ X : (exists ci p c brs, X = tCase ci p c brs) -> Forall (Ld #|Γ|) (lv 0 (trans X)) ->
  code_at Γ 1 (match tsd Γ 0 X with Icase ci pars pr _ brs => Icase ci pars pr (Irel 0) brs | x => x end)
    (set_scrut (lift0 1 X) (tRel 0)).
Proof.
  intros hX L.
  assert (eq : match tsd Γ 0 X with Icase ci pars pr _ brs => Icase ci pars pr (Irel 0) brs | x => x end =
               tsd Γ 1 (set_scrut (lift0 1 X) (tRel 0))).
  { rewrite tsd_set_scrut_at by (destruct hX as (ci & p & c & brs & ->); cbn; eauto).
    rewrite tsd_lift1, tsd_rel0. reflexivity. }
  rewrite eq. split; [|split].
  - unfold ValueTyped.tsd. apply LazyReflect.strip_tr.
  - assert (LW : Forall (Ld #|Γ|) (lv 1 (trans (lift0 1 X)))) by (rewrite lv_lift1; exact L).
    destruct hX as (ci & p & c & brs & ->). cbn [lift set_scrut] in LW |- *. cbn [trans] in LW |- *.
    eapply lv_case_scrut; [exact LW|]. cbn. constructor.
  - unfold ValueTyped.tsd. apply ValueTypedInst.nmh_trans_at.
Qed.

(** W3c-3 (REVIEW-W3h0 S2): the projection code under one slot. *)
Lemma code_proj_at Γ pr u pars sp :
  Ld #|Γ| (LazyFront.Lproj pr) -> Ld #|Γ| (LazyFront.Lind pr.(proj_ind) false) ->
  code_at Γ 1 (Iproj (LazyFront.tb_proj (tbd #|Γ|) pr) (Irel 0)) (tProj pr u pars sp (tRel 0)).
Proof.
  intros h1 h2. split; [|split].
  - unfold ValueTyped.tsd. cbn [trans]. rewrite LazyReflect.tr_proj, LazyReflect.tr_rel. reflexivity.
  - cbn [trans]. rewrite LazyReflect.lv_proj, LazyReflect.lv_rel. cbn. repeat constructor; assumption.
  - reflexivity.
Qed.

(** W3c-3 (REVIEW-W3h0 S1): the abstracted scrutinee hole. *)
Lemma set_scrut_lift_hole X y : set_scrut (lift0 1 (set_scrut X y)) (tRel 0) = set_scrut (lift0 1 X) (tRel 0).
Proof. destruct X; reflexivity. Qed.

Lemma subst_set_scrut_hole X y : subst0 [y] (set_scrut (lift0 1 X) (tRel 0)) = set_scrut X y.
Proof.
  destruct X; try (cbn [set_scrut]; apply simpl_subst_k; reflexivity).
  cbn [set_scrut lift subst]. rewrite ?lift0_p. f_equal.
  - destruct p; unfold map_predicate_k; cbn. f_equal.
    all: first [rewrite map_map; apply map_id_f; intros; apply simpl_subst_k; reflexivity
               | apply simpl_subst_k; reflexivity | reflexivity].
  - cbn. apply lift0_id.
  - induction brs as [|[ctx b] brs IH]; [reflexivity|]. cbn. f_equal; [|exact IH].
    unfold map_branch_k. cbn. f_equal. apply simpl_subst_k. reflexivity.
Qed.

End Codes.

Section Abstract.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma wf_local_hole {Γ na sA A} : Σ ;;; Γ |- A : tSort sA -> isSortRel sA na.(binder_relevance) ->
  wf_local Σ (Γ ,, vass na sA A).
Proof.
  intros hA hr. apply localenv_cons_abs; [exact (typing_wf_local hA)|].
  split; [exact tt|]. exists sA. split; [exact hA|]. split; [reflexivity|exact hr].
Qed.

(** A match with its scrutinee abstracted: the hole is typed at the scrutinee's inductive type
    (the node's parameters and indices), the abstracted match at its [case_type] at [tRel 0]. *)
Lemma type_case_abstract {Γ ci p c brs T} :
  Σ ;;; Γ |- tCase ci p c brs : T ->
  ∑ sA, (Σ ;;; Γ |- tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)) : tSort sA)
    × (Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
    × forall na, isSortRel sA na.(binder_relevance) ->
      ∑ B, Σ ;;; Γ ,, vass na sA (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
             |- set_scrut (lift0 1 (tCase ci p c brs)) (tRel 0) : B.
Proof.
  intros ht.
  destruct (inversion_tCase ht) as [md [id [indices [ps [hd [hret [hc [hs [hb hct]]]]]]]]].
  assert (ei : p.(pindices) = indices) by (destruct hs; assumption). rewrite ei.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [sA hI].
  exists sA. split; [exact hI|split; [exact hc|]]. intros na hr.
  pose proof (wfΓ' := wf_local_hole (na := na) hI hr).
  pose proof (lifted := weakening Σ Γ [vass na sA (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices))] _ _
    wfΣ wfΓ' ht).
  cbn [lift length] in lifted |- *. cbn [set_scrut].
  destruct (inversion_tCase lifted) as [md2 [id2 [indices2 [ps2 [hd2 [hret2 [hc2 [hs2 [hb2 hct2]]]]]]]]].
  assert (ei2 : indices2 = map (lift 1 0) indices).
  { destruct hs2 as [? ? ? ? ? ? ? ? ? ? ei2 ?]. rewrite <- ei2, <- ei. reflexivity. }
  subst indices2.
  assert (r0 : Σ ;;; Γ ,, vass na sA (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) |- tRel 0 :
    tInd ci.(ci_ind) p.(puinst) (map (lift 1 0) p.(pparams) ++ map (lift 1 0) indices)).
  { pose proof (h := type_Rel Σ _ 0 _ wfΓ' eq_refl). unfold vass in h. cbn [decl_type] in h.
    cbn [lift] in h. rewrite ?map_app in h. exact h. }
  eexists. eapply type_Case; [exact hd2|exact hret2|exact r0|exact hs2|exact hb2|].
  exact (case_type_sorting hd2 hret2 hs2 r0).
Qed.

(** A projection with its scrutinee abstracted, at the node's own sort annotation. *)
Lemma type_proj_abstract {Γ pr u pars s c T} :
  Σ ;;; Γ |- tProj pr u pars s c : T ->
  ∑ sA, (Σ ;;; Γ |- tInd pr.(proj_ind) u pars : tSort sA)
    × (Σ ;;; Γ |- c : tInd pr.(proj_ind) u pars)
    × forall na, isSortRel sA na.(binder_relevance) ->
      ∑ B, Σ ;;; Γ ,, vass na sA (tInd pr.(proj_ind) u pars) |- tProj pr u (map (lift0 1) pars) s (tRel 0) : B.
Proof.
  intros ht.
  destruct (annotated_projection_inversion ht) as [md [id [cd [pd [hd [cu [hc [hlen [hi [hsort [hcmp _]]]]]]]]]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [sA hI].
  exists sA. split; [exact hI|split; [exact hc|]]. intros na hr.
  pose proof (wfΓ' := wf_local_hole (na := na) hI hr).
  pose proof (lifted := weakening Σ Γ [vass na sA (tInd pr.(proj_ind) u pars)] _ _ wfΣ wfΓ' ht).
  cbn [lift] in lifted.
  destruct (annotated_projection_inversion lifted)
    as [md2 [id2 [cd2 [pd2 [hd2 [cu2 [_ [hlen2 [hi2 [_ [hcmp2 _]]]]]]]]]]].
  assert (r0 : Σ ;;; Γ ,, vass na sA (tInd pr.(proj_ind) u pars) |- tRel 0 : tInd pr.(proj_ind) u (map (lift 1 0) pars)).
  { exact (type_Rel Σ _ 0 _ wfΓ' eq_refl). }
  pose proof (srt := declared_projection_sorting (wfΣ := wfΣ) hd2 r0 hlen2 hi2).
  assert (srt' : Σ ;;; Γ ,, vass na sA (tInd pr.(proj_ind) u pars) |-
    subst0 (tRel 0 :: List.rev (map (lift 1 0) pars)) pd2.(proj_type)@[u] : tSort s).
  { pose proof (ws := typing_wf_sort wfΣ hsort).
    eapply type_Cumul; [exact srt|apply type_Sort; [exact wfΓ'|exact ws]|].
    apply cumul_Sort; [exact wfΓ'|exact (typing_wf_sort wfΣ srt)|exact ws|exact hcmp2]. }
  eexists. eapply type_Proj; [exact hd2|exact cu2|exact r0|exact hlen2|exact hi2|exact srt'|exact hcmp2].
Qed.

End Abstract.

Section One.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}.
Context {decls : Ast.Env.global_declarations} {tbd : nat -> LazyFront.tables} {Ld : nat -> LazyFront.leaf -> Prop}.

(** W3c-3 (REVIEW-W3h0 S1): one typed slot. *)
Lemma vtys_one {Γ v a A} na sA : vty Σ decls tbd Ld Γ v a A -> vtys Σ decls tbd Ld Γ [v] [a] [vass na sA A].
Proof. intros h. apply vtys_ass; [constructor|]. rewrite subst_empty. exact h. Qed.

End One.
