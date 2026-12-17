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

(** *** Atom-headed spines *)

Section AtomInv.
Variables (Σ : E.global_declarations) (tb : tables) (lvl : nat).
Local Abbreviation ts := (trans_at Σ tb lvl strict_policy).

Lemma ts_atom_head d th g : rfrag Σ th = true -> isApp th = false -> (forall mfix i, th <> tCoFix mfix i) ->
  ts d th = Iatom g ->
  (exists k, th = tRel k /\ d <= k /\ g = tb_atom tb (AHyp (k - d))) \/
  (exists s, th = tSort s /\ g = tb_atom tb (ASort s)) \/
  (exists c u, th = tConst c u /\ g = tb_atom tb (AConst c u)) \/
  (exists i u, th = tInd i u /\ g = tb_atom tb (AInd i u)).
Proof.
  intros Hf Ha Hc E. destruct th; autorewrite with tr in E; cbn in Hf, Ha; try discriminate.
  - destruct (Nat.ltb_spec n d); [discriminate|]. injection E as <-. left. eauto.
  - injection E as <-. right; left. eauto.
  - injection E as <-. right; right; left. eauto.
  - injection E as <-. right; right; right. eauto.
  - exfalso. eapply Hc. reflexivity.
Qed.

Definition cofix_comps_of (d : nat) (mfix : B.mfixpoint T.term) : list il :=
  concat (map (fun df => [ts d df.(B.dtype);
                          hole_lams #|mfix| df.(B.dname) (Iatom (tb_atom tb AHole)) (ts (#|mfix| + d) df.(B.dbody))]) mfix).

Lemma ts_atom_spine d t g args : rfrag Σ t = true -> ts d t = mkIApps (Iatom g) args ->
  exists th targs, t = mkApps th targs /\ isApp th = false /\ rfrag Σ th = true /\
    ((ts d th = Iatom g /\ args = map (ts d) targs /\ forall mfix i, th <> tCoFix mfix i) \/
     (exists mfix i, th = tCoFix mfix i /\ g = tb_atom tb (ACofix (cofix_meta mfix) i) /\
        args = cofix_comps_of d mfix ++ map (ts d) targs)).
Proof.
  intros Hf E.
  assert (Hgen : forall th targs, isApp th = false -> rfrag Σ th = true -> t = mkApps th targs ->
     mkIApps (ts d th) (map (ts d) targs) = mkIApps (Iatom g) args ->
     exists th' targs', t = mkApps th' targs' /\ isApp th' = false /\ rfrag Σ th' = true /\
    ((ts d th' = Iatom g /\ args = map (ts d) targs' /\ forall mfix i, th' <> tCoFix mfix i) \/
     (exists mfix i, th' = tCoFix mfix i /\ g = tb_atom tb (ACofix (cofix_meta mfix) i) /\
        args = cofix_comps_of d mfix ++ map (ts d) targs'))).
  { intros th targs Ha Hfh Et E'. exists th, targs. split; [exact Et|]. split; [exact Ha|]. split; [exact Hfh|].
    pose proof (ts_nonapp_head Σ tb lvl d th Hfh Ha) as Hn.
    destruct th; try (left; apply mkIApps_inj in E' as [E1 E2]; [split; [exact E1|split; [auto|intros ? ? ?; discriminate]]
                                                       |exact Hn|intros ? ? ?; discriminate]).
    right. eexists _, _. split; [reflexivity|]. autorewrite with tr in E'. cbn [delay strict_policy] in E'. rewrite <- mkIApps_app in E'.
    apply mkIApps_inj in E' as [E1 E2]; [|intros ? ? ?; discriminate|intros ? ? ?; discriminate].
    injection E1 as <-. split; [reflexivity|]. rewrite <- E2. reflexivity. }
  destruct (isApp t) eqn:Ha.
  - destruct t; try discriminate. unfold rfrag in Hf. cbn [htest rnode napp_node] in Hf. bsplit. fold (rfrag Σ) in *.
    apply (Hgen t args0); auto.
    + destruct args0; [discriminate|]. symmetry. apply mkApps_tApp_normal; [assumption|discriminate].
    + rewrite <- tr_app_strict. exact E.
  - apply (Hgen t []); auto.
Qed.

End AtomInv.

Lemma cofix_comps_some n (meta : list (aname * nat)) : forall l, (2 * #|meta| <= #|l|)%nat ->
  exists r, cofix_comps n meta l = Some r.
Proof.
  induction meta as [|[na ra] meta IH]; intros l Hl; [eexists; reflexivity|].
  destruct l as [|ty [|bd l]]; cbn in Hl; try lia. destruct (IH l ltac:(lia)) as [[ds rest] E].
  cbn. rewrite E. eexists; reflexivity.
Qed.

Lemma length_cofix_comps_of Σ tb lvl d mfix : #|cofix_comps_of Σ tb lvl d mfix| = (2 * #|mfix|)%nat.
Proof.
  unfold cofix_comps_of. generalize #|mfix| at 1 2. intros m. induction mfix as [|df mfix IH]; cbn; [reflexivity|].
  rewrite IH. lia.
Qed.

(** *** [Hneu]: the syntactic half *)

(** The shapes of [whnf_t] that are not neutral (and, for a projection,
    not an applied cofixpoint). *)
Definition bad_shape (k : nkind) (t : T.term) : Prop :=
  match t with tSort _ | tProd _ _ _ | tLambda _ _ _ => True | _ => False end \/
  (exists i u args, t = mkApps (tInd i u) args) \/
  (exists i n u args, t = mkApps (tConstruct i n u) args) \/
  (k <> NKproj /\ exists mfix idx args, t = mkApps (tCoFix mfix idx) args).

Lemma whnf_t_split Σ' Γ' k t : Normalization.whnf_t Σ' Γ' t ->
  (Normalization.whne_t Σ' Γ' t + (k = NKproj × ∑ mfix idx args, t = mkApps (tCoFix mfix idx) args)) + {bad_shape k t}.
Proof.
  intros H. destruct H as [t h|s|na A B|na A b|i u args|i n u args|mfix idx args].
  - left; left; exact h.
  - right. left. exact I.
  - right. left. exact I.
  - right. left. exact I.
  - right. right. left. eauto.
  - right. right. right. left. eauto.
  - destruct k; [right; right; right; right; split; [discriminate|eauto]|left; right; split; [reflexivity|eauto]
                |right; right; right; right; split; [discriminate|eauto]].
Qed.

Lemma ts_case_iwhnf rd F ci pars pr x brs : redex_head rd F (Icase ci pars pr x brs) = false ->
  iwhnf_head rd F (Icase ci pars pr x brs) = true.
Proof. intros H. unfold iwhnf_head. rewrite H. reflexivity. Qed.

Lemma ts_proj_iwhnf rd F q x : redex_head rd F (Iproj q x) = false -> iwhnf_head rd F (Iproj q x) = true.
Proof. intros H. unfold iwhnf_head. rewrite H. reflexivity. Qed.

(** ** (3) The obligations of [trbw_whnf_t]: the syntactic halves *)

Section Obl.
Variables (Σ : E.global_declarations) (Γ : E.context) (lvl : nat) (tb : tables) (rd : readings)
  (glob : gidx -> il) (F : flags) (body : gidx -> option T.term) (L : leaf -> Prop).
Hypothesis HF : front_ok Σ Γ lvl tb rd glob F body L.
Local Abbreviation ts := (trans_at Σ tb lvl strict_policy).
Local Abbreviation lv := (leaves_at lvl Σ).
Variable t : T.term.
Hypothesis Hft : pfrag Σ t = true.
Hypothesis HLt : Forall L (lv 0 t).

Lemma visited c : inpos (ts 0 t) c -> exists s, tpos t s /\ c = ts 0 s /\ pfrag Σ s = true /\ Forall L (lv 0 s).
Proof.
  intros H. destruct (inpos_tpos Σ tb lvl t c Hft H) as (s & Hs & ->). exists s. split; [exact Hs|].
  split; [reflexivity|]. exact (tpos_inv Σ lvl L t s Hs Hft HLt).
Qed.

Lemma visited_spine c h args : inpos (ts 0 t) c -> c = mkIApps h args -> nonapp h -> (forall g, h <> Iatom g) ->
  exists th targs, tpos t (mkApps th targs) /\ isApp th = false /\ ts 0 th = h /\ args = map (ts 0) targs /\
    pfrag Σ th = true /\ Forall L (lv 0 th).
Proof.
  intros Hp -> Hh Hg. destruct (visited _ Hp) as (s & Hs & E & Hfs & HLs).
  destruct (ts_spine_inv Σ tb lvl 0 s h args (pfrag_rfrag _ _ Hfs) Hh Hg (eq_sym E)) as (th & targs & -> & Ha & Eh & ->).
  destruct (tpos_mkApps_inv Σ lvl L th targs Ha Hfs HLs) as (H1 & H2 & _).
  exists th, targs. auto 7.
Qed.

Lemma L_inv l : L l -> leaf_inv tb l.
Proof. intros H. exact (proj1 (fo_leaf _ _ _ _ _ _ _ _ _ HF l H)). Qed.

(** [Hcase]: table facts only. *)
Theorem obl_case : forall c ci pars pr x brs args, inpos (ts 0 t) c -> c = mkIApps (Icase ci pars pr x brs) args ->
  exists md id, tred_inductive Σ (fst (tb_ind_of tb (ci_ind_i ci))) = Some (md, id) /\
    id.(E.ind_relevance) = (if snd (tb_ind_of tb (ci_ind_i ci)) then Irrelevant else Relevant).
Proof.
  intros c ci pars pr x brs args Hp Ec.
  destruct (visited_spine c _ args Hp Ec ltac:(intros ? ? ?; discriminate) ltac:(intros ? ?; discriminate))
    as (th & targs & _ & _ & Eh & _ & Hfh & HLh).
  destruct (ts_inv_case Σ tb lvl 0 th _ _ _ _ _ (pfrag_rfrag _ _ Hfh) Eh) as (ci0 & p & c0 & brs0 & -> & _ & ->).
  rewrite LazyReflect.lv_case in HLh. inversion HLh as [|? ? HLi _]; subst.
  pose proof (pfrag_rfrag _ _ Hfh) as Hr. unfold rfrag in Hr. cbn [htest rnode] in Hr. bsplit.
  exact (front_ok_case Σ Γ lvl tb rd glob F body L ci0 p brs0 HF HLi H).
Qed.

(** [Hprod]: a visited product is not applied (typing, given). *)
Theorem obl_prod : (forall na A B targs, tpos t (mkApps (tProd na A B) targs) -> targs = []) ->
  forall c na A B args, inpos (ts 0 t) c -> c = mkIApps (Iprod na A B) args -> args = [].
Proof.
  intros HP c na A B args Hp Ec.
  destruct (visited_spine c _ args Hp Ec ltac:(intros ? ? ?; discriminate) ltac:(intros ? ?; discriminate))
    as (th & targs & Hs & _ & Eh & -> & Hfh & _).
  destruct (ts_inv_prod Σ tb lvl 0 th _ _ _ (pfrag_rfrag _ _ Hfh) Eh) as (A0 & B0 & ->).
  rewrite (HP _ _ _ _ Hs). reflexivity.
Qed.

(** [Hatoms]: the hole never heads a visited spine, applied cofixpoints
    decode; the context, constant and sort halves are typing facts. *)
Theorem obl_atoms :
  (forall j targs, tpos t (mkApps (tRel j) targs) -> j < #|Γ|) ->
  (forall s targs, tpos t (mkApps (tSort s) targs) -> targs = []) ->
  (forall c u targs, tpos t (mkApps (tConst c u) targs) -> exists cb, tred_constant Σ c = Some cb) ->
  forall c g args, inpos (ts 0 t) c -> c = mkIApps (Iatom g) args -> f_delta F g = false ->
    atom_ok Σ Γ tb (tb_atom_of tb g) args.
Proof.
  intros Hrel Hsort Hconst c g args Hp -> Hd. destruct (visited _ Hp) as (s & Hs & E & Hfs & HLs).
  destruct (ts_atom_spine Σ tb lvl 0 s g args (pfrag_rfrag _ _ Hfs) (eq_sym E))
    as (th & targs & -> & Ha & Hfh & [(Eh & -> & Hnc)|(mfix & i & -> & -> & ->)]).
  - rewrite lv_mkApps in HLs. apply Forall_app in HLs as [HLh _].
    destruct (ts_atom_head Σ tb lvl 0 th g Hfh Ha Hnc Eh) as
      [(k & -> & _ & ->)|[(σ & -> & ->)|[(c0 & u0 & -> & ->)|(i0 & u0 & -> & ->)]]].
    + rewrite lv_rel in HLh. cbn in HLh. inversion HLh as [|? ? HL _]; subst. rewrite Nat.sub_0_r in *.
      rewrite (L_inv _ HL). cbn [atom_ok].
      exact (front_ok_atom_hyp Σ Γ lvl tb rd glob F body L HF k HL Hd (Hrel k targs Hs)).
    + rewrite lv_sort in HLh. inversion HLh as [|? ? HL _]; subst. rewrite (L_inv _ HL). cbn [atom_ok].
      rewrite (Hsort σ targs Hs). reflexivity.
    + rewrite lv_const in HLh. inversion HLh as [|? ? HL _]; subst. rewrite (L_inv _ HL). cbn [atom_ok].
      destruct (Hconst c0 u0 targs Hs) as [cb Ecb]. exists cb. split; [exact Ecb|].
      exact (front_ok_atom_const Σ Γ lvl tb rd glob F body L HF c0 u0 cb HL Hd Ecb).
    + rewrite lv_ind in HLh. inversion HLh as [|? ? HL _]; subst. rewrite (L_inv _ HL). exact I.
  - rewrite lv_mkApps, lv_cofix in HLs. inversion HLs as [|? ? HL _]; subst. rewrite (L_inv _ HL). cbn [atom_ok].
    assert (Hne : mfix <> []).
    { intros ->. unfold pfrag in Hfs. destruct targs as [|a targs]; cbn in Hfs.
      - unfold pnode in Hfs. bsplit. discriminate.
      - unfold pfrag in Hfs. bsplit. unfold pnode in *. bsplit. discriminate. }
    split.
    + destruct mfix as [|df mfix]; [contradiction|]. unfold cofix_comps_of. cbn. discriminate.
    + destruct (cofix_comps_some #|cofix_meta mfix| (cofix_meta mfix) (map (il_to_tterm tb 0) (cofix_comps_of Σ tb lvl 0 mfix ++ map (ts 0) targs)))
        as [[ds rest] E']; [rewrite length_map, length_app, length_cofix_comps_of; unfold cofix_meta; rewrite length_map; lia|].
      exists ds, rest. exact E'.
Qed.

Theorem obl_neu :
  (forall ci p c brs targs, tpos t (mkApps (tCase ci p c brs) targs) -> is_frozen (case_view Σ ci p brs) = false ->
     ~ head_step Σ Γ (tCase ci p c brs) -> bad_shape NKcase c -> False) ->
  (forall pr c targs, tpos t (mkApps (tProj pr c) targs) -> ~ head_step Σ Γ (tProj pr c) -> bad_shape NKproj c -> False) ->
  (forall mfix i df targs x, tpos t (mkApps (tFix mfix i) targs) -> nth_error mfix i = Some df ->
     tred_fix_relevance mfix i = Some Relevant -> nth_error targs df.(B.rarg) = Some x ->
     tred_isConstruct_app x = false -> bad_shape NKfix x -> False) ->
  forall c k x, inpos (ts 0 t) c -> nchild tb rd F k c x -> Normalization.whnf_t Σ Γ (il_to_tterm tb 0 x) ->
    Normalization.whne_t Σ Γ (il_to_tterm tb 0 x) +
    (k = NKproj × ∑ mfix idx args, il_to_tterm tb 0 x = mkApps (tCoFix mfix idx) args).
Proof.
  intros HNc HNp HNf c k x Hp Hc Hw.
  destruct (whnf_t_split Σ Γ k _ Hw) as [ok|bad]; [exact ok|exfalso].
  pose proof (fo_flags _ _ _ _ _ _ _ _ _ HF) as EF.
  pose proof (front_ok_hyps Σ Γ lvl tb rd glob F body L HF) as FH.
  assert (Himg : forall s, pfrag Σ s = true -> Forall L (lv 0 s) -> il_to_tterm tb 0 (ts 0 s) = s).
  { intros s Hs HLs. apply il_to_tterm_trans; [apply (pfrag_tfront_clean _ _ Hs)|].
    apply (front_ok_LIs Σ Γ lvl tb rd glob F body L HF). intros l Hl. eapply Forall_forall; eauto. }
  destruct Hc as [ci' pars pr x' brs' args Hfz Hrh|q x' args Hrh|mfix' i d args x' Ed Hr Ex Hnc].
  - destruct (visited_spine _ _ args Hp eq_refl ltac:(intros ? ? ?; discriminate) ltac:(intros ? ?; discriminate))
      as (th & targs & Hs & _ & Eh & _ & Hfh & HLh).
    destruct (ts_inv_case Σ tb lvl 0 th _ _ _ _ _ (pfrag_rfrag _ _ Hfh) Eh) as (ci0 & p & c0 & brs0 & -> & -> & ->).
    pose proof HLh as HL0. rewrite LazyReflect.lv_case in HL0. apply Forall_cons_iff in HL0 as [HLi _].
    pose proof (L_inv _ HLi) as Ei. cbn [leaf_inv] in Ei. cbn [cinfo_of ci_ind_i] in Hfz. rewrite Ei in Hfz. cbn in Hfz.
    assert (Hf0 : pfrag Σ c0 = true /\ Forall L (lv 0 c0)).
    { refine (tpos_inv Σ lvl L _ c0 (tp_case _ _ _ _ _ [] (tp_refl _)) _ HLh). exact Hfh. }
    rewrite (Himg c0 (proj1 Hf0) (proj2 Hf0)) in bad.
    apply (HNc ci0 p c0 brs0 targs Hs Hfz); [|exact bad].
    intros Hhs. pose proof (head_normal_transfer Σ Γ lvl tb rd glob F L FH _ ltac:(rewrite EF; reflexivity)
      ltac:(rewrite EF; reflexivity) ltac:(rewrite EF; reflexivity) ltac:(rewrite EF; reflexivity)
      ltac:(rewrite EF; reflexivity) (pfrag_rfrag _ _ Hfh) HLh Hhs) as Hn.
    rewrite Eh, ts_case_iwhnf in Hn by exact Hrh. discriminate.
  - destruct (visited_spine _ _ args Hp eq_refl ltac:(intros ? ? ?; discriminate) ltac:(intros ? ?; discriminate))
      as (th & targs & Hs & _ & Eh & _ & Hfh & HLh).
    destruct (ts_inv_proj Σ tb lvl 0 th _ _ (pfrag_rfrag _ _ Hfh) Eh) as (pr & c0 & -> & -> & ->).
    assert (Hf0 : pfrag Σ c0 = true /\ Forall L (lv 0 c0)).
    { refine (tpos_inv Σ lvl L _ c0 (tp_proj _ _ _ [] (tp_refl _)) _ HLh). exact Hfh. }
    rewrite (Himg c0 (proj1 Hf0) (proj2 Hf0)) in bad.
    apply (HNp pr c0 targs Hs); [|exact bad].
    intros Hhs. pose proof (head_normal_transfer Σ Γ lvl tb rd glob F L FH _ ltac:(rewrite EF; reflexivity)
      ltac:(rewrite EF; reflexivity) ltac:(rewrite EF; reflexivity) ltac:(rewrite EF; reflexivity)
      ltac:(rewrite EF; reflexivity) (pfrag_rfrag _ _ Hfh) HLh Hhs) as Hn.
    rewrite Eh, ts_proj_iwhnf in Hn by exact Hrh. discriminate.
  - destruct (visited_spine _ _ args Hp eq_refl ltac:(intros ? ? ?; discriminate) ltac:(intros ? ?; discriminate))
      as (th & targs & Hs & _ & Eh & -> & Hfh & HLh).
    destruct (ts_inv_fix Σ tb lvl 0 th _ _ (pfrag_rfrag _ _ Hfh) Eh) as (mfix & -> & ->).
    rewrite nth_error_map in Ed. destruct (nth_error mfix i) as [df|] eqn:Edf; [|discriminate]. injection Ed as <-.
    rewrite nth_error_map in Ex. cbn [fd_rarg] in Ex. destruct (nth_error targs (B.rarg df)) as [sx|] eqn:Esx; [|discriminate].
    injection Ex as <-.
    assert (Hsx : tpos t sx).
    { eapply tp_fix; [exact Hs|exact Edf| |exact Esx].
      apply (fix_rel_ok_ts Σ tb lvl 0).
      + pose proof (pfrag_rfrag _ _ Hfh) as Hrf. unfold rfrag in Hrf. cbn [htest] in Hrf. bsplit. fall.
        apply forallb_Forall_iff. eapply Forall_impl; [exact H0|]. intros y Hy. cbn beta in Hy. apply andb_prop in Hy as [Hy _]. exact Hy.
      + unfold fix_rel_ok, fixmap. rewrite nth_error_map, Edf. exact Hr. }
    destruct (tpos_inv Σ lvl L t sx Hsx Hft HLt) as [Hf0 HL0].
    rewrite (Himg sx Hf0 HL0) in bad.
    rewrite (iis_ctor_app_ts Σ tb lvl 0 sx (pfrag_rfrag _ _ Hf0)) in Hnc.
    apply (HNf mfix i df targs sx Hs Edf); [| exact Esx | exact Hnc | exact bad].
    apply (fix_rel_ok_ts Σ tb lvl 0).
    + pose proof (pfrag_rfrag _ _ Hfh) as Hrf. unfold rfrag in Hrf. cbn [htest] in Hrf. bsplit. fall.
      apply forallb_Forall_iff. eapply Forall_impl; [exact H0|]. intros y Hy. cbn beta in Hy. apply andb_prop in Hy as [Hy _]. exact Hy.
    + unfold fix_rel_ok, fixmap. rewrite nth_error_map, Edf. exact Hr.
Qed.

End Obl.
