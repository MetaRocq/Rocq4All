(* Distributed under the terms of the MIT license. *)
(** * LazyEngineFrag.v — the syntactic side of the lazy engine's proofs (WP-D4)

    (The fragment [pfrag] is WP-D2's, [LazyFrontOk.v].)
    (2) [tpos]: the positions of a Template term that D3's [inpos] visits
        on its strict translation (the term, and transitively the
        scrutinee of a match, the argument of a projection, the relevant
        recursive argument of a fixpoint, each at the head of a spine);
        [inpos_tpos]: every [inpos] of the translation is the translation
        of a [tpos].
    (3) The syntactic obligations of [trbw_whnf_t] on the strict
        translation: the atoms at the head of a visited spine are never
        the cofixpoint encoding's hole, applied cofixpoints decode,
        [Hcase]. *)

From Stdlib Require Import List Arith Lia Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast TemplateBasicAst AstUtils.
From IL2 Require Import IL ILRed ILMachine.
From MetaRocq.Lazy Require Import LazyIndex LazyFront TemplateRed LazyAstLemmas LazyReflect
  LazyReadback LazyReadbackFacts LazyReadbackTrans LazyReadbackWhnf LazyFrontOk.
Import ListNotations.

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

Set Default Goal Selector "!".
Open Scope bool_scope.


(** ** (2) Visited positions *)

Inductive tpos (t : T.term) : T.term -> Prop :=
| tp_refl : tpos t t
| tp_case ci p x brs args : tpos t (mkApps (tCase ci p x brs) args) -> tpos t x
| tp_proj pr x args : tpos t (mkApps (tProj pr x) args) -> tpos t x
| tp_fix mfix i df args x : tpos t (mkApps (tFix mfix i) args) -> nth_error mfix i = Some df ->
    tred_fix_relevance mfix i = Some Relevant -> nth_error args df.(B.rarg) = Some x -> tpos t x.

Lemma pfrag_mkApps Σ h args : isApp h = false -> pfrag Σ (mkApps h args) = true ->
  pfrag Σ h = true /\ Forall (fun a => pfrag Σ a = true) args.
Proof.
  intros Hh H. destruct args as [|a args]; [split; [exact H|constructor]|].
  rewrite mkApps_tApp_normal in H by (auto; discriminate). unfold pfrag in H. cbn [htest] in H. bsplit.
  split; [assumption|]. apply forallb_Forall_iff. assumption.
Qed.

Section Pos.
Variables (Σ : E.global_declarations) (lvl : nat) (L : leaf -> Prop).
Local Abbreviation lv := (leaves_at lvl Σ).

Lemma tpos_mkApps_inv h args : isApp h = false -> pfrag Σ (mkApps h args) = true -> Forall L (lv 0 (mkApps h args)) ->
  pfrag Σ h = true /\ Forall L (lv 0 h) /\ Forall (fun a => pfrag Σ a = true /\ Forall L (lv 0 a)) args.
Proof.
  intros Hh Hf HL. destruct (pfrag_mkApps Σ h args Hh Hf) as [H1 H2]. rewrite lv_mkApps in HL.
  apply Forall_app in HL as [HL1 HL2]. split; [exact H1|]. split; [exact HL1|].
  apply Forall_concat_map_inv in HL2. apply Forall_forall. intros a Ha.
  split; [exact (proj1 (Forall_forall _ _) H2 a Ha)|exact (proj1 (Forall_forall _ _) HL2 a Ha)].
Qed.

Theorem tpos_inv t s : tpos t s -> pfrag Σ t = true -> Forall L (lv 0 t) -> pfrag Σ s = true /\ Forall L (lv 0 s).
Proof.
  induction 1 as [|ci p x brs args _ IH|pr x args _ IH|mfix i df args x _ IH Ed _ Ex]; intros Hf HL; [auto| | |].
  all: destruct (IH Hf HL) as [Hf' HL']; edestruct tpos_mkApps_inv as (Hh & HLh & _); [|exact Hf'|exact HL'|]; [reflexivity|].
  - unfold pfrag in Hh. cbn [htest] in Hh. bsplit. fold (pfrag Σ) in *. split; [assumption|].
    rewrite LazyReflect.lv_case in HLh. fsplitL. assumption.
  - unfold pfrag in Hh. cbn [htest] in Hh. bsplit. fold (pfrag Σ) in *. split; [assumption|].
    rewrite LazyReflect.lv_proj in HLh. fsplitL. assumption.
  - destruct (tpos_mkApps_inv (tFix mfix i) args eq_refl Hf' HL') as (_ & _ & Ha).
    eapply Forall_forall in Ha; [exact Ha|]. eapply nth_error_In; exact Ex.
Qed.

End Pos.

(** *** Inverting the strict translation on spines *)

Section TsInv.
Variables (Σ : E.global_declarations) (tb : tables) (lvl : nat).
Local Abbreviation ts := (trans_at Σ tb lvl strict_policy).

Lemma ts_head_inv d x h args : rfrag Σ x = true -> isApp x = false -> nonapp h -> (forall g, h <> Iatom g) ->
  ts d x = mkIApps h args -> args = [] /\ ts d x = h.
Proof.
  intros Hf Ha Hh Hg E. pose proof (ts_nonapp_head Σ tb lvl d x Hf Ha) as Hn.
  destruct x; try (symmetry in E; apply mkIApps_nonapp_eq in E; [destruct E as [-> ->]; auto|exact Hn]).
  destruct Hn as [g Hs]. rewrite E, spine_mkIApps_head in Hs by exact Hh. cbn in Hs. exfalso; exact (Hg g Hs).
Qed.

Lemma ts_spine_inv d t h args : rfrag Σ t = true -> nonapp h -> (forall g, h <> Iatom g) -> ts d t = mkIApps h args ->
  exists th targs, t = mkApps th targs /\ isApp th = false /\ ts d th = h /\ args = map (ts d) targs.
Proof.
  intros Hf Hh Hg E. destruct (isApp t) eqn:Ha.
  2:{ destruct (ts_head_inv d t h args Hf Ha Hh Hg E) as [-> E']. exists t, []. auto. }
  destruct t; try discriminate. unfold rfrag in Hf. cbn [htest rnode napp_node] in Hf. bsplit. fold (rfrag Σ) in *.
  rewrite tr_app_strict in E. pose proof (ts_nonapp_head Σ tb lvl d t H0 H) as Hn.
  assert (Hnc : nonapp (ts d t)).
  { destruct t; try exact Hn. destruct Hn as [g Hs]. exfalso.
    apply (f_equal (fun x => fst (spine x))) in E. rewrite fst_spine_mkIApps, Hs, spine_mkIApps_head in E by exact Hh.
    exact (Hg g (eq_sym E)). }
  apply mkIApps_inj in E as [<- <-]; [|exact Hnc|exact Hh].
  exists t, args0. split; [|auto]. destruct args0; [discriminate|]. symmetry. apply mkApps_tApp_normal; [exact H|discriminate].
Qed.

Lemma ts_inv_case d t ci' pars pr x brs' : rfrag Σ t = true -> ts d t = Icase ci' pars pr x brs' ->
  exists ci p c brs, t = tCase ci p c brs /\ x = ts d c /\ ci' = cinfo_of tb ci p (is_frozen (case_view Σ ci p brs)).
Proof.
  intros Hf E. destruct t; autorewrite with tr in E; try discriminate; cbn in Hf; try discriminate.
  - destruct (Nat.ltb n d); discriminate.
  - bsplit. destruct args; [discriminate|]. apply mkIApps_nonapp_eq in E as [E _]; [discriminate|intros ? ? ?; discriminate].
  - injection E as E1 E2 E3 E4 E5. subst. eauto 7.
  - apply mkIApps_nonapp_eq in E as [_ E]; [discriminate|intros ? ? ?; discriminate].
Qed.

Lemma ts_inv_proj d t q x : rfrag Σ t = true -> ts d t = Iproj q x ->
  exists p c, t = tProj p c /\ x = ts d c /\ q = tb_proj tb p.
Proof.
  intros Hf E. destruct t; autorewrite with tr in E; try discriminate; cbn in Hf; try discriminate.
  - destruct (Nat.ltb n d); discriminate.
  - bsplit. destruct args; [discriminate|]. apply mkIApps_nonapp_eq in E as [E _]; [discriminate|intros ? ? ?; discriminate].
  - injection E as E1 E2. subst. eauto.
  - apply mkIApps_nonapp_eq in E as [_ E]; [discriminate|intros ? ? ?; discriminate].
Qed.

Lemma ts_inv_prod d t na A B : rfrag Σ t = true -> ts d t = Iprod na A B ->
  exists A0 B0, t = tProd na A0 B0.
Proof.
  intros Hf E. destruct t; autorewrite with tr in E; try discriminate; cbn in Hf; try discriminate.
  - destruct (Nat.ltb n d); discriminate.
  - injection E as E1 E2 E3. subst. eauto.
  - bsplit. destruct args; [discriminate|]. apply mkIApps_nonapp_eq in E as [E _]; [discriminate|intros ? ? ?; discriminate].
  - apply mkIApps_nonapp_eq in E as [_ E]; [discriminate|intros ? ? ?; discriminate].
Qed.

(** Every visited position of the translation is the translation of a
    visited position. *)
Theorem inpos_tpos t c : pfrag Σ t = true -> inpos (ts 0 t) c -> exists s, tpos t s /\ c = ts 0 s.
Proof.
  intros Hft. induction 1 as [|ci' pars pr x brs' args _ IH|q x args _ IH|mfix' i d' args x _ IH Ed Hr Ex].
  - exists t. split; [constructor|reflexivity].
  - destruct IH as (s & Hs & E). pose proof (proj1 (tpos_inv Σ lvl (fun _ => True) t s Hs Hft (Forall_True _ (fun _ => I)))) as Hfs.
    destruct (ts_spine_inv 0 s (Icase ci' pars pr x brs') args (pfrag_rfrag _ _ Hfs) ltac:(intros ? ? ?; discriminate) ltac:(intros ? ?; discriminate) (eq_sym E))
      as (th & targs & -> & Hth & Eh & ->).
    destruct (pfrag_mkApps Σ th targs Hth Hfs) as [Hfh _].
    destruct (ts_inv_case 0 th _ _ _ _ _ (pfrag_rfrag _ _ Hfh) Eh) as (ci & p & c & brs & -> & -> & _).
    exists c. split; [|reflexivity]. eapply tp_case; exact Hs.
  - destruct IH as (s & Hs & E). pose proof (proj1 (tpos_inv Σ lvl (fun _ => True) t s Hs Hft (Forall_True _ (fun _ => I)))) as Hfs.
    destruct (ts_spine_inv 0 s (Iproj q x) args (pfrag_rfrag _ _ Hfs) ltac:(intros ? ? ?; discriminate) ltac:(intros ? ?; discriminate) (eq_sym E))
      as (th & targs & -> & Hth & Eh & ->).
    destruct (pfrag_mkApps Σ th targs Hth Hfs) as [Hfh _].
    destruct (ts_inv_proj 0 th _ _ (pfrag_rfrag _ _ Hfh) Eh) as (p & c & -> & -> & _).
    exists c. split; [|reflexivity]. eapply tp_proj; exact Hs.
  - destruct IH as (s & Hs & E). pose proof (proj1 (tpos_inv Σ lvl (fun _ => True) t s Hs Hft (Forall_True _ (fun _ => I)))) as Hfs.
    destruct (ts_spine_inv 0 s (Ifix mfix' i) args (pfrag_rfrag _ _ Hfs) ltac:(intros ? ? ?; discriminate) ltac:(intros ? ?; discriminate) (eq_sym E))
      as (th & targs & -> & Hth & Eh & ->).
    destruct (pfrag_mkApps Σ th targs Hth Hfs) as [Hfh _].
    destruct (ts_inv_fix Σ tb lvl 0 th _ _ (pfrag_rfrag _ _ Hfh) Eh) as (mfix & -> & ->).
    rewrite nth_error_map in Ed. destruct (nth_error mfix i) as [df|] eqn:Edf; [|discriminate]. injection Ed as <-.
    rewrite nth_error_map in Ex. cbn [fd_rarg] in Ex. destruct (nth_error targs (B.rarg df)) as [sx|] eqn:Esx; [|discriminate].
    injection Ex as <-. exists sx. split; [|reflexivity].
    eapply tp_fix; [exact Hs|exact Edf| |exact Esx].
    apply (fix_rel_ok_ts Σ tb lvl 0).
    + pose proof (pfrag_rfrag _ _ Hfh) as Hrf. unfold rfrag in Hrf. cbn [htest] in Hrf. bsplit. fall.
      apply forallb_Forall_iff. eapply Forall_impl; [exact H0|]. intros y Hy. cbn beta in Hy. apply andb_prop in Hy as [Hy _]. exact Hy.
    + unfold fix_rel_ok, fixmap. rewrite nth_error_map, Edf. exact Hr.
Qed.

End TsInv.
