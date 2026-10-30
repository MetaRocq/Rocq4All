(* Distributed under the terms of the MIT license. *)
(** * LazyReflectNb.v — the reflection of [cred_nb] into [red1t_cnb]
      (W2-WIRING-PLAN §3 item 2, packet F1b / urp-cnb)

    A copy of [LazyReflect]'s §Reflect for the non-block fragment: a
    [ILRed.cred_nb] step of the code of [t] is the image of a
    [TemplateRedNb.red1t_cnb] step of [t].  The copy is mechanical
    ([cred] → [cred_nb], [cr_*] → [crn_*], [red1t] → [red1t_cnb],
    [rt_*] → [rtn_*]) except at the two block nodes:
    - [reflect_fix]: [cred_nb] has no [cr_fix_ty]/[cr_fix_body], so a bare
      fixpoint has no step at all (no head step on [Ifix]);
    - [reflect_cofix]: after C0 a cofixpoint's only leaf is [Lbad], excluded
      by [fh_nobad]; no cofixpoint hypothesis beyond [front_hyps].
    The front-end hypotheses are [LazyReflect.front_hyps], unchanged; the
    proof-local helpers live in the module [Cnb], the results are restated
    at top level with [_nb] names. *)

From Stdlib Require Import List Arith Lia Bool Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast TemplateBasicAst AstUtils.
From IL2 Require Import IL ILRed.
From IL2 Require ILDecode.
From MetaRocq.Lazy Require Import LazyIndex LazyFront TemplateRed TemplateRedNb LazyAstLemmas LazyReflect.
Import ListNotations.

Set Default Goal Selector "!".
Open Scope bool_scope.

Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

Section InvNb.
Variables (rd : readings) (glob : gidx -> il) (F : flags).

Lemma cred_nb_spine : forall l h Y, cred_nb rd glob F (mkIApps h l) Y ->
  (exists h', cred_nb rd glob F h h' /\ Y = mkIApps h' l) \/
  (exists l1 a a' l2, l = l1 ++ a :: l2 /\ cred_nb rd glob F a a' /\ Y = mkIApps h (l1 ++ a' :: l2)) \/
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

Lemma cred_nb_atom g Y : cred_nb rd glob F (Iatom g) Y -> f_delta F g = true /\ Y = glob g.
Proof.
  intros H. inversion H; subst. inversion H0; subst; auto.
  match goal with E : mkIApps (Ifix _ _) _ = Iatom _ |- _ =>
    apply mkIApps_nonapp_eq in E; [destruct E; discriminate|intros ? ? ?; discriminate] end.
Qed.

(** [cred_nb] has no rule at a bare fixpoint (no component congruence, no
    head step on an unapplied [Ifix]). *)
Lemma cred_nb_fix_inv mfix i Y : ~ cred_nb rd glob F (Ifix mfix i) Y.
Proof. intros H. inversion H; subst. no_head'. Qed.

End InvNb.



Module Cnb.

Section Reflect.
Variables (Σ : E.global_declarations) (Γ : E.context) (lvl : nat) (tb : tables) (rd : readings)
  (glob : gidx -> il) (F : flags) (L : leaf -> Prop).
Local Abbreviation ts := (trans_at Σ tb lvl strict_policy).

(** The front-end hypotheses are [LazyReflect]'s record, unchanged. *)
Hypothesis FH : LazyReflect.front_hyps Σ Γ lvl tb rd glob F L.
Local Notation fh_nobad H := (LazyReflect.fh_nobad _ _ _ _ _ _ _ _ H).
Local Notation fh_delta H := (LazyReflect.fh_delta _ _ _ _ _ _ _ _ H).
Local Notation fh_ind_inj H := (LazyReflect.fh_ind_inj _ _ _ _ _ _ _ _ H).
Local Notation fh_ctor H := (LazyReflect.fh_ctor _ _ _ _ _ _ _ _ H).
Local Notation fh_proj H := (LazyReflect.fh_proj _ _ _ _ _ _ _ _ H).
Local Notation fh_glob H := (LazyReflect.fh_glob _ _ _ _ _ _ _ _ H).
Local Notation fh_const_closed H := (LazyReflect.fh_const_closed _ _ _ _ _ _ _ _ H).
Local Notation fh_delta_inv H := (LazyReflect.fh_delta_inv _ _ _ _ _ _ _ _ H).
Local Notation fh_decl H := (LazyReflect.fh_decl _ _ _ _ _ _ _ _ H).


(** The invariant carried along the reflected steps: the fragment and the
    leaves in the tables. *)
Definition Inv (d : nat) (u : T.term) : Prop := rfrag Σ u = true /\ Forall L (leaves_at lvl Σ d u).

Definition reflects (t : T.term) : Prop :=
  forall d Δ Y, #|Δ| = d -> rfrag Σ t = true -> Forall L (leaves_at lvl Σ d t) ->
    cred_nb rd glob F (ts d t) Y -> exists u, ∥ red1t_cnb Σ (Δ ++ Γ) t u ∥ /\ Y = ts d u /\ Inv d u.

Ltac use_ih IH Δ' u :=
  match type of IH with reflects ?x =>
    match goal with Hc' : cred_nb _ _ _ (trans_at _ _ _ _ _ x) _ |- _ =>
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

Lemma cred_noatom a Y : L (Latom a) -> atom_body Σ Γ a = None -> ~ cred_nb rd glob F (Iatom (tb_atom tb a)) Y.
Proof. intros Ha Hb Hc. apply cred_nb_atom in Hc as [Hc _]. rewrite nodelta_atom in Hc by auto. discriminate. Qed.

Lemma reflect_rel n : reflects (tRel n).
Proof.
  intros d Δ Y HΔ Hf HL Hc. rewrite tr_rel in Hc. rewrite lv_rel in HL. destruct (Nat.ltb_spec n d).
  - inversion Hc; subst. no_head'.
  - apply cred_nb_atom in Hc as [Hd ->]. inversion HL as [|? ? Ha _]; subst.
    rewrite (fh_delta FH _ Ha) in Hd. destruct (atom_body Σ Γ (AHyp (n - #|Δ|))) as [v|] eqn:Eb; [|discriminate].
    rewrite (fh_glob FH _ _ Ha Eb). destruct (fh_delta_inv FH _ _ Ha Eb) as [Hrv Hlv]. cbn in Eb.
    destruct (nth_error Γ (n - #|Δ|)) as [decl|] eqn:En; [|discriminate].
    destruct (B.decl_body decl) as [b|] eqn:Ed; cbn in Eb; [|discriminate]. injection Eb as <-.
    exists (lift (S n) 0 b). split; [|split].
    + constructor. apply (rtn_rel Σ (Δ ++ Γ) n decl b); [|exact Ed]. rewrite nth_error_app2 by lia. exact En.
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
  apply cred_nb_atom in Hc as [Hd ->]. rewrite (fh_delta FH _ Ha) in Hd.
  destruct (atom_body Σ Γ (AConst c u)) as [v|] eqn:Eb; [|discriminate].
  rewrite (fh_glob FH _ _ Ha Eb). pose proof (fh_const_closed FH _ _ _ Ha Eb) as Hcl.
  destruct (fh_delta_inv FH _ _ Ha Eb) as [Hrv Hlv].
  cbn in Eb. unfold lz_lookup in Eb. destruct (tred_lookup Σ c) as [[cb|]|] eqn:El; try discriminate.
  destruct (E.cst_body cb) as [bd|] eqn:Ebd; cbn in Eb; [|discriminate]. injection Eb as <-.
  exists (subst_instance u bd). split; [|split].
  - constructor. apply (rtn_delta Σ (Δ ++ Γ) c u cb bd); [|exact Ebd]. unfold tred_constant. now rewrite El.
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
      exists arg. split; [constructor; now apply rtn_proj|]. split; [reflexivity|].
      split.
      * apply rfrag_mkApps_inv in Hf. eapply forallb_forall in Hf; [exact Hf|eapply nth_error_In; eauto].
      * match goal with Hl : Forall (fun x => Forall L _) args0 |- _ =>
          eapply Forall_forall in Hl; [exact Hl|eapply nth_error_In; eauto] end.
    + symmetry in E. apply mkIApps_nonapp_eq in E as [? _]; [contradiction|intros ? ? ?; discriminate].
  - use_ih IHc Δ c_1. exists (tProj p c_1). split; [constructor; now constructor|]. split; [now rewrite tr_proj|inv_cong].
Qed.

(** No fixpoint block congruence in [cred_nb]: only a head step, and a
    bare fixpoint has none. *)
Lemma reflect_fix mfix i : reflects (tFix mfix i).
Proof.
  intros d Δ Y HΔ Hf HL Hc. rewrite tr_fix in Hc. inversion Hc; subst. no_head'.
Qed.

Lemma reflect_app f args : reflects f -> Forall reflects args -> reflects (tApp f args).
Proof.
  intros IHf IHa d Δ Y HΔ Hf HL Hc. subst d. rewrite tr_app_strict in Hc. rewrite lv_app in HL. fsplitL.
  cbn in Hf. bsplit. fall.
  match goal with H : isApp f = false |- _ => rename H into Hna end.
  assert (Hne : args <> []) by (destruct args; [discriminate|congruence]).
  apply cred_nb_spine in Hc as [(h' & Hh & ->)|[(l1 & a & a' & l2 & El & Ha & ->)|(l1 & l2 & Z & El & Hn & Hz & Hcl & ->)]].
  - use_ih IHf Δ f_1. exists (mkApps f_1 args). split; [constructor; now constructor|]. split; [now rewrite tr_mkApps|].
    apply Inv_mkApps; [split; assumption|assumption|assumption].
  - destruct (map_eq_app_cons _ _ _ _ _ El) as (A1 & x & A2 & -> & <- & <- & <-). fsplitL.
    match goal with H : reflects x |- _ => use_ih H Δ x_1 end. exists (tApp f (A1 ++ x_1 :: A2)). split; [constructor; now constructor|].
    split; [rewrite tr_app_strict, map_app; reflexivity|].
    apply Inv_tApp; auto; [destruct A1; discriminate| |]; apply List.Forall_app; split; auto.
  - apply map_eq_app in El as (L1 & L2 & -> & E1 & E2). subst l1 l2.
    pose proof (ts_nonapp_head Σ tb lvl #|Δ| f ltac:(assumption) Hna) as Hh.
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
      * constructor. eapply rtn_fix; eauto.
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


(** A cofixpoint's only leaf is [Lbad] (C0; as [LazyReflect.reflect_cofix]). *)
Lemma reflect_cofix mfix i : reflects (tCoFix mfix i).
Proof.
  intros d Δ Y _ _ HL. rewrite lv_cofix in HL. inversion HL. exfalso. apply (fh_nobad FH). assumption.
Qed.

Lemma combine_app {A B} (l1 l2 : list A) (m1 m2 : list B) : #|l1| = #|m1| ->
  combine (l1 ++ l2) (m1 ++ m2) = combine l1 m1 ++ combine l2 m2.
Proof. revert m1; induction l1; intros [|b m1] H; cbn in *; try lia; f_equal; auto. Qed.

Definition head_reflects (t : T.term) : Prop :=
  forall d Δ Y, #|Δ| = d -> rfrag Σ t = true -> Forall L (leaves_at lvl Σ d t) ->
    ihead rd glob F (ts d t) Y -> iclosed 0 (ts d t) = true ->
    exists u, ∥ red1t_cnb Σ (Δ ++ Γ) t u ∥ /\ Y = ts d u /\ Inv d u.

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
      * constructor. eapply rtn_case_par; [exact EP|exact r].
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
      * constructor. eapply rtn_case_ind; [exact Ei|exact r].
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
    match goal with Hc' : cred_nb _ _ _ (trans_at _ _ _ _ _ (T.preturn p)) _ |- _ =>
      edestruct (IHr _ (Δp ++ Δ) _ ltac:(rewrite length_app, (tred_predicate_context_length _ _ _ _ _ Ep); reflexivity)
                   ltac:(eassumption) ltac:(eassumption) Hc') as (r_1 & [r] & -> & [Hu1 Hu2]) end.
    exists (tCase ci (tred_set_preturn p r_1) c brs). split; [|split].
    + constructor. eapply rtn_case_ret; [exact Eind|exact Ep|]. rewrite <- app_assoc in r. exact r.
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
    match goal with Hc' : cred_nb _ _ _ (trans_at _ _ _ _ _ (T.bbody br)) _, IHbr : reflects (T.bbody br) |- _ =>
      edestruct (IHbr _ (Δb ++ Δ) _ ltac:(rewrite length_app, (tred_branch_context_length _ _ _ _ _ _ _ Eb); reflexivity)
                   ltac:(eassumption) ltac:(eassumption) Hc') as (b_1 & [r] & -> & [Hu1 Hu2]) end.
    exists (tCase ci p c (B1 ++ {| T.bcontext := br.(T.bcontext); T.bbody := b_1 |} :: B2)). split; [|split].
    + constructor. eapply rtn_case_br; [exact Eind|exact Ecd|exact Eb|]. rewrite <- app_assoc in r. exact r.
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
  - constructor. rewrite Ei. eapply rtn_iota; rewrite <- ?Ei; eauto.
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

(** Primitive values: like cofixpoints, their only leaf is [Lbad]. *)
Lemma reflect_int i : reflects (tInt i).
Proof. intros d Δ Y _ _ HL. rewrite lv_int in HL. inversion HL. exfalso. apply (fh_nobad FH). assumption. Qed.

Lemma reflect_float f : reflects (tFloat f).
Proof. intros d Δ Y _ _ HL. rewrite lv_float in HL. inversion HL. exfalso. apply (fh_nobad FH). assumption. Qed.

Lemma reflect_string s : reflects (tString s).
Proof. intros d Δ Y _ _ HL. rewrite lv_string in HL. inversion HL. exfalso. apply (fh_nobad FH). assumption. Qed.

Lemma reflect_array u arr def ty : reflects (tArray u arr def ty).
Proof. intros d Δ Y _ _ HL. rewrite lv_array in HL. inversion HL. exfalso. apply (fh_nobad FH). assumption. Qed.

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
  - apply reflect_fix.
  - apply reflect_cofix.
  - apply reflect_int.
  - apply reflect_float.
  - apply reflect_string.
  - apply reflect_array.
Qed.

Theorem red1_trans_gen : forall t, reflects t.
Proof. apply red1_trans_from_iota. apply reflect_case_head. Qed.

(** **The one-step reflection** (WP-D1, [red1_trans]): a [cred_nb F] step of
    the calculus's reading of the front end's code for [t] is the image of a
    [red1t_cnb] step of [t] in [Γ]. *)
Theorem red1_trans π t Y : rfrag Σ t = true -> Forall L (leaves_at lvl Σ 0 t) ->
  cred_nb rd glob F (strip (trans_at Σ tb lvl π 0 t)) Y ->
  exists u, ∥ red1t_cnb Σ Γ t u ∥ /\ Y = strip (trans_at Σ tb lvl π 0 u) /\
    rfrag Σ u = true /\ Forall L (leaves_at lvl Σ 0 u).
Proof.
  intros Hf HL Hc. rewrite strip_tr in Hc.
  destruct (red1_trans_gen t 0 [] Y eq_refl Hf HL Hc) as (u & Hr & -> & HI). exists u. split; [exact Hr|].
  split; [now rewrite strip_tr|exact HI].
Qed.

(** Many [red1t_cnb] steps (squashed: [red1t_cnb] is [Type]-valued). *)
Definition red1t_sq (u v : T.term) : Prop := ∥ red1t_cnb Σ Γ u v ∥.
Definition redt : T.term -> T.term -> Prop := clos_refl_trans T.term red1t_sq.

(** **Many steps** (WP-D1, [ired_trans]). *)
Theorem ired_trans π t v : rfrag Σ t = true -> Forall L (leaves_at lvl Σ 0 t) ->
  ired_nb rd glob F (strip (trans_at Σ tb lvl π 0 t)) v ->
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
    [TransSN.sn_cred_open]): accessibility of the source term for [red1t_cnb]
    (WP-C3's [acc_red1t]) gives accessibility of its code for the IL
    calculus, in the form [ILLazyTerm.eval_halts] consumes. *)
Theorem sn_cred π t : Acc (fun u v => red1t_sq v u) t -> rfrag Σ t = true -> Forall L (leaves_at lvl Σ 0 t) ->
  Acc (fun w v => cred_nb rd glob F v w) (strip (trans_at Σ tb lvl π 0 t)).
Proof.
  induction 1 as [t _ IH]. intros Hf HL. constructor. intros w Hw.
  destruct (red1_trans π t w Hf HL Hw) as (u & R & -> & Hfu & HLu). apply IH; auto.
Qed.

Corollary sn_cred_code π t : Acc (fun u v => red1t_sq v u) t -> rfrag Σ t = true -> Forall L (leaves_at lvl Σ 0 t) ->
  Acc (fun w v => cred_nb rd glob F v w) (ILDecode.dsubst [] 0 (trans_at Σ tb lvl π 0 t)).
Proof. intros. unfold ILDecode.dsubst. rewrite isubst_nil. apply sn_cred; auto. Qed.


End Reflect.

End Cnb.

(** ** The results, at top level *)

Section ReflectNb.
Variables (Σ : E.global_declarations) (Γ : E.context) (lvl : nat) (tb : tables) (rd : readings)
  (glob : gidx -> il) (F : flags) (L : leaf -> Prop).
Hypothesis FH : LazyReflect.front_hyps Σ Γ lvl tb rd glob F L.

Definition reflects_nb (t : T.term) : Prop :=
  forall d Δ Y, #|Δ| = d -> rfrag Σ t = true -> Forall L (leaves_at lvl Σ d t) ->
    cred_nb rd glob F (trans_at Σ tb lvl strict_policy d t) Y ->
    exists u, ∥ red1t_cnb Σ (Δ ++ Γ) t u ∥ /\ Y = trans_at Σ tb lvl strict_policy d u /\
      rfrag Σ u = true /\ Forall L (leaves_at lvl Σ d u).

Theorem reflects_nb_all t : reflects_nb t.
Proof. exact (Cnb.red1_trans_gen Σ Γ lvl tb rd glob F L FH t). Qed.

(** **The one-step reflection** for the non-block fragment. *)
Theorem red1_trans_nb π t Y : rfrag Σ t = true -> Forall L (leaves_at lvl Σ 0 t) ->
  cred_nb rd glob F (strip (trans_at Σ tb lvl π 0 t)) Y ->
  exists u, ∥ red1t_cnb Σ Γ t u ∥ /\ Y = strip (trans_at Σ tb lvl π 0 u) /\
    rfrag Σ u = true /\ Forall L (leaves_at lvl Σ 0 u).
Proof. exact (Cnb.red1_trans Σ Γ lvl tb rd glob F L FH π t Y). Qed.

Definition red1t_cnb_sq (u v : T.term) : Prop := ∥ red1t_cnb Σ Γ u v ∥.
Definition redt_cnb : T.term -> T.term -> Prop := clos_refl_trans T.term red1t_cnb_sq.

(** **Many steps.** *)
Theorem ired_trans_nb π t v : rfrag Σ t = true -> Forall L (leaves_at lvl Σ 0 t) ->
  ired_nb rd glob F (strip (trans_at Σ tb lvl π 0 t)) v ->
  exists u, redt_cnb t u /\ v = strip (trans_at Σ tb lvl π 0 u) /\
    rfrag Σ u = true /\ Forall L (leaves_at lvl Σ 0 u).
Proof. exact (Cnb.ired_trans Σ Γ lvl tb rd glob F L FH π t v). Qed.

(** **Strong normalisation transfers**: accessibility for [red1t_cnb]
    gives accessibility of the code for [cred_nb]. *)
Theorem sn_cred_nb π t : Acc (fun u v => red1t_cnb_sq v u) t -> rfrag Σ t = true -> Forall L (leaves_at lvl Σ 0 t) ->
  Acc (fun w v => cred_nb rd glob F v w) (strip (trans_at Σ tb lvl π 0 t)).
Proof. exact (Cnb.sn_cred Σ Γ lvl tb rd glob F L FH π t). Qed.

Corollary sn_cred_nb_code π t : Acc (fun u v => red1t_cnb_sq v u) t -> rfrag Σ t = true -> Forall L (leaves_at lvl Σ 0 t) ->
  Acc (fun w v => cred_nb rd glob F v w) (ILDecode.dsubst [] 0 (trans_at Σ tb lvl π 0 t)).
Proof. exact (Cnb.sn_cred_code Σ Γ lvl tb rd glob F L FH π t). Qed.

End ReflectNb.
