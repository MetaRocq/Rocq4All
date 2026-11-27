(* Distributed under the terms of the MIT license. *)
(** * Run 140 (L6, T1): the born [hcorr], container case
    The born original constructors ([mvp_original_constructor_sh_ix],
    [NestedMvpShareIx.v]) read a key occurrence of a field as a reference
    to the copy of its key at [mvp_base_in keys k].  The copy of the key
    sits in the emitted block at [mvp_base_in (mvp_bkeys Tf) k]; under the
    born realization of that copy ([hreal], the shape of
    [BornDen.born_fam_realization_kb]) the field denotes its target:
    - [born_container_field_transfer_core]: the analogue of the flat
      [TauSourceG.tau_container_field_transfer_core], through the shared
      reading [TauSourceG.tau_occ_read].
    Nothing here is used by a gate.  No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming PCUICClosed.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelCase ModelRel.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedGenv ModelNestedContainerRealization.
From MetaRocq.SetModel Require Import ModelTelescope NestedMvpCompile NestedMvpTarget NestedMvpXOracle.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualSyntax NestedMvpInfer NestedMvpIContainer.
From MetaRocq.SetModel Require Import NestedMvpBornIx NestedMvpBornNu NestedMvpBornIxK NestedMvpBornBeta2.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelGenericBlockRealization.
From MetaRocq.SetModel Require Import ModelNestedSourceTransfer ModelNestedNewInd ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr.
From MetaRocq.SetModel Require Import ModelNestedTauSource NestedMvpShare NestedMvpBorn NestedMvpBornDen NestedMvpBornDenIn.
From MetaRocq.SetModel Require Import ModelNestedTauNewIndG.
From MetaRocq.SetModel Require Import NestedMvpBornIx NestedMvpBornNu NestedMvpBornIxK NestedMvpBornBeta2 NestedMvpBornDenIn ModelNestedBornTau ModelNestedBornCorrR.
From MetaRocq.PCUIC Require Import PCUICInductiveRenamingFacts.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpIContainerIx NestedMvpShareIx NestedMvpOrigIxChecks NestedMvpOrigIxChecks2 NestedMvpBornTwinsIx ModelNestedBornDen.
From MetaRocq.SetModel Require Import NestedMvpBornNoInner ModelNestedFieldOkG.

Set Default Goal Selector "!".

Section IoccIx.
Context {hxf : mvp_hxf}.

Lemma mvp_iocc_ix_split Σ kn ind u args : mvp_iocc_ix Σ kn (tInd ind u args) ->
  exists cdecl idecl, lookup_global Σ ind.(inductive_mind) = Some (InductiveDecl cdecl) /\
    nth_error cdecl.(ind_bodies) ind.(inductive_ind) = Some idecl /\
    mvp_ind_npars Σ ind args = cdecl.(ind_npars) /\ inductive_mind ind <> kn.
Proof.
  rewrite /mvp_iocc_ix /mvp_ind_npars. case: eqb_spec => //= hne.
  destruct (lookup_global _ _) as [[|cdecl]|] => //.
  destruct (nth_error _ _) as [idecl|] eqn:e => // _. by exists cdecl, idecl.
Qed.

End IoccIx.

Module ModelNestedBornHcorr (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornDen.ModelNestedBornDen Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauGenv.
Import TauCorr.

Module BornHcorr.

Section BornCore.
Context {cf : checker_flags} {hxf : mvp_hxf}.
Context (gt : genv) (hgt : genv_ok gt) (tg : kername) (mt : mutual_inductive_body) (caps : nat -> nat)
  (nopi : tau_nopib tg mt xpredT = true) (sht : iblock_shape mt xpredT) (v : valuation).
Context (Σ : global_declarations) (kn : kername) (md : mutual_inductive_body) (ik keys : list mvp_key) (Tf : mvp_btab).
Context (mt_npars : mt.(ind_npars) = #|md.(ind_params)|) (eu : ind_universes mt = Monomorphic_ctx)
  (hinst : mvp_instance md = []) (ftg : lookup_global Σ tg = None).
Let g' := tau_target_genv_at gt tg mt caps.
Let w := subst_instance_valuation [] v.
Context (Bs : list ZFSet) (hl : #|Bs| = #|md.(ind_params)|).

(** The born realization of the copies of a key of the table. *)
Hypothesis hcu : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd -> closedu_instance 0 k.1.2.
Hypothesis hreal : forall k cmd b cs Is, In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd ->
  b < #|cmd.(ind_bodies)| -> #|cs| = #|mvp_bcaps Tf k| ->
  (forall p B, nth_error (map nb_type (mvp_bcaps Tf k)) p = Some B -> nth p cs ∅ ∈ interp gt w junk B) ->
  tau_img gt tg mt xpredT caps [] v Bs (#|md.(ind_bodies)| + (mvp_base_in Σ (mvp_bkeys Tf) k + b)) (cs ++ Is)
  ≡ iblock_original gt k.1.1 b k.1.2 v (map (interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs cs)) k.2) Is.

Lemma born_container_field_transfer_core oo g q t ind k Es :
  oo = #|md.(ind_bodies)| ->
  mvp_occurrence_k_ix Σ kn tg md ik g q t = Some (ind, k) -> In k (mvp_bkeys Tf) ->
  mvp_base_in Σ keys k = mvp_base_in Σ (mvp_bkeys Tf) k ->
  (forall i, Es (q + i) ≡ penv gt w mt Bs i) ->
  #|mvp_occ_captures Σ q t| = #|mvp_bcaps Tf k| ->
  (forall p B, nth_error (map nb_type (mvp_bcaps Tf k)) p = Some B ->
     nth p (map Es (List.rev (mvp_occ_captures Σ q t))) ∅ ∈ interp gt w junk B) ->
  (forall ind0 u args a n t', t = tInd ind0 u args -> In a (firstn (mvp_ind_npars Σ ind0 args) args) ->
     mvp_inner_view_ix Σ kn q a = Some (n, t') ->
     (forall X, (forall i, i < q -> noccur_between i 1 X) ->
        interp g' w Es X ≡
        interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs (map Es (List.rev (mvp_occ_captures Σ q t))))
          (mvp_abstract (mvp_occ_captures Σ q t) q X)) ->
     interp g' w Es (nested_map_names (mvp_rename kn tg) a) ≡
     interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs (map Es (List.rev (mvp_occ_captures Σ q t))))
       (mvp_arg_k_ix Σ kn tg md ik g q (mvp_occ_captures Σ q t) a)) ->
  interp g' w Es (nested_map_names (mvp_rename kn tg) t) ≡
  interp g' w Es (nested_field_target tg (mvp_instance md) oo
    (mvp_original_field_sh_ix Σ kn tg md ik keys g q t)).
Proof.
  intros hoo hocc hin hbase hγ caplen csfit hinner.
  rewrite /mvp_original_field_sh_ix hocc.
  move: hocc. rewrite /mvp_occurrence_k_ix. destruct (mvp_iocc_ix Σ kn t) eqn:hn; [|discriminate].
  destruct (g <=? q); [|discriminate].
  destruct t; try discriminate.
  have hinner' := fun a n t' => hinner _ _ _ a n t' eq_refl. clear hinner. rename hinner' into hinner.
  destruct (mvp_iocc_ix_split _ _ _ _ _ hn) as (cdecl & body & hlk & hb & hnp' & hneq').
  have hcomp := fun i => proj2 (mvp_occ_captures_spec Σ q ind0 ui args i).
  remember (mvp_occ_captures Σ q (tInd ind0 ui args)) as occ eqn:eocc. clear eocc.
  intros heq; injection heq; clear heq; intros hk hind; subst ind k.
  rewrite /mvp_occ_indices.
  rewrite ?hnp' in hin hbase caplen csfit hcomp hinner |- *.
  set (P := firstn (ind_npars cdecl) args) in *.
  set (I := skipn (ind_npars cdecl) args).
  clear hnp' hn.
  destruct ind0 as [C b]. cbn [inductive_mind inductive_ind fst snd] in *.
  have hneq : negb (C == kn) by destruct (eqb_spec C kn); [contradiction|reflexivity].
  set (k2 := map (fun a => mvp_arg_k_ix Σ kn tg md ik g q occ a) P) in *.
  have hcmd : mvp_container Σ (C, ui, k2) = Some cdecl by rewrite /mvp_container /= hlk.
  have cu := hcu _ _ hin hcmd. cbn [fst snd] in cu.
  set (m := #|mvp_bcaps Tf (C, ui, k2)|) in *.
  set (cs := map Es (List.rev occ)) in *.
  have csl : #|cs| = m by rewrite /cs length_map List.length_rev.
  have Bsl : #|Bs| = ind_npars mt by rewrite mt_npars.
  have hbl : b < #|ind_bodies cdecl| := nth_error_Some_length hb.
  have utl : #|([] : Instance.t)| = #|abstract_instance (ind_universes mt)| by rewrite eu.
  pose (Is := map (interp g' w Es) (map (nested_map_names (mvp_rename kn tg)) I)).
  pose proof (e4 := hreal _ _ b cs Is hin hcmd hbl csl csfit).
  have hCt : (C == tg) = false.
  { destruct (eqb_spec C tg) as [e|]; [|reflexivity]. subst C. congruence. }
  have hrn : mvp_rename kn tg C = C.
  { rewrite /mvp_rename. move: hneq. by case: eqb_spec. }
  cbn [nested_field_target fst snd]. rewrite hinst hoo hbase.
  cbn [nested_map_names].
  change (GR.rename_to kn tg) with (mvp_rename kn tg).
  have hmi : nested_map_inductive (mvp_rename kn tg) (mkInd C b) = mkInd C b by rewrite /nested_map_inductive /= hrn.
  rewrite hmi.
  assert (eS : interp g' w Es (tInd (mkInd C b) ui (map (nested_map_names (mvp_rename kn tg)) args))
    ≡ iblock_original gt C b ui v (map (interp g' w (tau_cap_env gt mt v [] m Bs cs)) k2) Is).
  { refine (TauSourceG.tau_occ_read [] kn tg md gt hgt caps mt mt_npars v C b ui args (ind_npars cdecl) q m occ
      (mvp_arg_k_ix Σ kn tg md ik g q occ) Bs Es cu hCt caplen hγ (fun i h => hcomp i h) _).
    intros a ha.
    destruct (mvp_inner_view_ix Σ kn q a) as [[n' t']|] eqn:einn; [right; constructor; exact (hinner a n' t' ha einn)|].
    left. by rewrite /mvp_arg_k_ix einn. }
  refine (trans eS _). refine (trans (sym e4) _).
  have cnt := ibs_count _ _ sht. have pars := ibs_parameters _ _ sht.
  pose proof (h := tau_rec_interp gt hgt tg mt caps nopi cnt pars [] v utl Bs Bsl q Es
    (#|ind_bodies md| + (mvp_base_in Σ (mvp_bkeys Tf) (C, ui, k2) + b))
    (map tRel (List.rev occ) ++ map (nested_map_names (mvp_rename kn tg)) I) hγ).
  rewrite map_app map_map in h. apply sym.
  rewrite eu mt_npars in h. exact h.
Qed.

(** ** The born field correspondence
    On the ix share ([ik := mvp_inner_keys_ix], [keys := mvp_keys_k_ix ik]),
    the table coherence of a key comes from the gate's
    [mvp_born_oldkeyb_ix] check, the capture length and fit from
    [mvp_caps_ok_ix]/[mvp_caps_closed_ix]/[mvp_deps_gokb_ix]. *)
Section BornCtor.
Context {orc : mvp_orc} {ft : mvp_ftab}.
Context (g0 : genv) (tgof : genv_target_of tg g0 gt).
Let gs := nested_tau_step_at g0 gt kn tg mt caps #|md.(ind_bodies)|.
Context (eik : ik = mvp_inner_keys_ix Σ kn tg md) (ekeys : keys = mvp_keys_k_ix Σ kn tg md ik).
Context (wd : bool) (hold : mvp_born_oldkeyb_ix Σ kn tg md Tf) (hcok : mvp_caps_ok_ix Σ kn tg md ik)
  (hccl : mvp_caps_closed_ix Σ kn tg md ik) (hdeps : mvp_deps_gokb_ix Σ kn tg md ik wd).
Section BornField.
Context (b : one_inductive_body) (hb : In b md.(ind_bodies)) (c : constructor_body) (hc : In c b.(ind_ctors)).
Let Tc := List.rev c.(cstr_args).
Let fo := mvp_first_occ_ix Σ kn Tc.
Let rn := nested_map_names (mvp_rename kn tg).

Lemma born_occ_container g q t ind k : mvp_occurrence_k_ix Σ kn tg md ik g q t = Some (ind, k) ->
  exists cmd, mvp_container Σ k = Some cmd.
Proof.
  rewrite /mvp_occurrence_k_ix. destruct (mvp_iocc_ix Σ kn t) eqn:hn; [|discriminate].
  destruct (g <=? q); [|discriminate]. destruct t; try discriminate.
  destruct (mvp_iocc_ix_split _ _ _ _ _ hn) as (cdecl & body & hlk & _).
  intros [= <- <-]. exists cdecl. by rewrite /mvp_container /= hlk.
Qed.

Lemma born_field_corr q d Es : nth_error Tc q = Some d ->
  src_occb kn tg #|md.(ind_bodies)| (decl_type d) ->
  (forall i, Es (q + i) ≡ penv gt w mt Bs i) ->
  (forall p e, p < q -> nth_error Tc p = Some e -> mvp_fixedb_ix Σ kn tg md ik fo p e.(decl_type) ->
     closedn 0 e.(decl_type) -> Es (q - 1 - p) ∈ interp gt w junk (rn e.(decl_type))) ->
  (forall ind k, mvp_occurrence_k_ix Σ kn tg md ik fo q d.(decl_type) = Some (ind, k) ->
   forall ind0 u args a n t', d.(decl_type) = tInd ind0 u args -> In a (firstn (mvp_ind_npars Σ ind0 args) args) ->
     mvp_inner_view_ix Σ kn q a = Some (n, t') ->
     (forall X, (forall i, i < q -> noccur_between i 1 X) ->
        interp g' w Es X ≡
        interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs (map Es (List.rev (mvp_occ_captures Σ q d.(decl_type)))))
          (mvp_abstract (mvp_occ_captures Σ q d.(decl_type)) q X)) ->
     interp g' w Es (nested_map_names (mvp_rename kn tg) a) ≡
     interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs (map Es (List.rev (mvp_occ_captures Σ q d.(decl_type)))))
       (mvp_arg_k_ix Σ kn tg md ik fo q (mvp_occ_captures Σ q d.(decl_type)) a)) ->
  interp gs w Es d.(decl_type) ≡
  interp g' w Es (nested_field_target tg (mvp_instance md) #|md.(ind_bodies)|
    (mvp_original_field_sh_ix Σ kn tg md ik keys fo q d.(decl_type))).
Proof.
  intros hq htg hEs capinv hinner.
  destruct (mvp_occurrence_k_ix Σ kn tg md ik fo q (decl_type d)) as [[ind k]|] eqn:hocc.
  - destruct (born_occ_container _ _ _ _ _ hocc) as [cmd hcmd].
    have hk : In k keys.
    { rewrite ekeys. exact (mvp_keys_k_ix_complete Σ kn tg md ik b c q d ind k hb hc hq hocc). }
    have hk' := hk. rewrite ekeys eik in hk'.
    destruct (mvp_born_oldkeyb_ix_at _ _ _ _ _ _ _ hold hk' hcmd) as [hin hbase hcp _ _].
    rewrite -eik -ekeys in hbase hcp.
    move: (hdeps) => /forallb_forall /(_ _ hb) /forallb_forall /(_ _ hc) hdeps'.
    have hcaps := mvp_caps_ok_ix_spec Σ kn tg md _ b c q d ind k hcok hb hc hq hocc.
    rewrite hcp in hcaps.
    refine (trans (GR.interp_rename_on _ _ gs g' w Es _ (nested_tau_step_at_rename_on g0 gt kn tg mt caps #|md.(ind_bodies)| tgof)
      (src_occb_ok _ _ _ _ htg)) _).
    pose proof (hcore := born_container_field_transfer_core #|md.(ind_bodies)| fo q (decl_type d) ind k Es eq_refl).
    refine (hcore hocc hin hbase hEs _ _ (hinner ind k eq_refl)).
    + rewrite -(mvp_binders_sim_length _ _ hcaps) mvp_cap_binders_length. reflexivity.
    + intros p B hp. rewrite -(proj2 hcaps) /mvp_cap_binders nth_error_map nth_error_mapi in hp.
      destruct (nth_error (List.rev (mvp_occ_captures Σ q (decl_type d))) p) as [i|] eqn:hi; [|discriminate].
      have hin' : In i (mvp_occ_captures Σ q (decl_type d)) by apply (proj2 (in_rev _ _)), (nth_error_In _ _ hi).
      destruct (mvp_caps_closed_ix_spec Σ kn tg md _ b c q d (ind, k) hccl hb hc hq hocc i hin') as (e & he & hcl).
      destruct (mvp_depsb_capture_ix Σ kn tg md _ _ _ 0 _ hdeps' q d (ind, k) hq hocc i hin') as (hlt & hfix & _).
      cbn [Nat.add] in hlt, hfix.
      destruct (hfix hlt) as (d' & hd' & hfx). fold Tc in he, hd'. rewrite he in hd'. injection hd' as <-.
      have eqi : q - 1 - i = q - S i by lia.
      cbn in hp. fold Tc in hp. rewrite eqi he in hp. cbn in hp. injection hp as <-.
      have elow : mvp_lower (q - S i) (decl_type e) = decl_type e by rewrite /mvp_lower PCUICClosed.subst_closedn.
      rewrite elow. fold rn.
      have elift : lift0 p (rn (decl_type e)) = rn (decl_type e).
      { rewrite /rn -nested_map_names_lift lift_closed //. }
      rewrite elift.
      have hpl := nth_error_Some_length hi.
      rewrite (nth_indep _ ∅ (Es 0)); [rewrite length_map; exact hpl|].
      rewrite (map_nth Es) (nth_error_nth _ _ _ hi).
      have hpos : q - S i < q by lia.
      pose proof (h := capinv (q - S i) e hpos he hfx hcl).
      have eqj : q - 1 - (q - S i) = i by lia.
      rewrite eqj in h. exact h.
  - rewrite /mvp_original_field_sh_ix hocc mvp_view_of_term_target.
    exact (GR.interp_rename_on _ _ gs g' w Es _ (nested_tau_step_at_rename_on g0 gt kn tg mt caps #|md.(ind_bodies)| tgof)
      (src_occb_ok _ _ _ _ htg)).
Qed.

End BornField.

Lemma mvp_orig_sorts_sh_ix_types tbl g q T :
  map decl_type (mvp_orig_sorts_sh_ix Σ kn tg md ik tbl g q T) = map decl_type T.
Proof. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. now rewrite IH. Qed.

(** The born constructor view of the emitted block and its correspondence
    with the source constructors ([hsct] of [NewIndG] at the born block). *)
Definition born_cw (tbl : mvp_ctab) (i : nat) (b : one_inductive_body) (c : constructor_body) : constructor_body :=
  nested_declaration_constructor tg (mvp_instance md) #|md.(ind_bodies)| (mvp_params md) i (ind_sort b)
    (mvp_original_constructor_sh_ix Σ kn tg md ik keys tbl c).

(** The born body view of the emitted block and its syntactic facts
    (the [bv]/[cw] equations of [NewIndG]). *)
Definition born_bv (tbl : mvp_ctab) (i : nat) (b : one_inductive_body) : one_inductive_body :=
  nested_declaration_body tg (mvp_instance md) #|md.(ind_bodies)| (mvp_params md) i
    (mvp_original_body_sh_ix Σ kn tg md ik keys tbl b).

Lemma born_bv_ctors tbl i b : (born_bv tbl i b).(ind_ctors) = map (born_cw tbl i b) b.(ind_ctors).
Proof. rewrite /born_bv /born_cw /= map_map. reflexivity. Qed.

Lemma born_bv_indices tbl i b : List.rev (born_bv tbl i b).(ind_indices) =
  map (fun d => nested_binder_decl (mvp_index_binder kn tg d)) (List.rev b.(ind_indices)).
Proof.
  rewrite /born_bv /= /nested_body_indices /nested_binders_context /mvp_original_indices /=.
  rewrite !map_rev map_map List.rev_involutive. reflexivity.
Qed.

Lemma born_bv_sort tbl i b : (born_bv tbl i b).(ind_sort) = b.(ind_sort).
Proof. reflexivity. Qed.

Lemma born_bv_rel tbl i b : (born_bv tbl i b).(ind_relevance) = b.(ind_relevance).
Proof. reflexivity. Qed.

Lemma born_cw_fields tbl i b c : List.rev (born_cw tbl i b c).(cstr_args) =
  nested_constructor_fields tg (mvp_instance md) #|md.(ind_bodies)|
    (mvp_fields (mvp_original_field_sh_ix Σ kn tg md ik keys (mvp_first_occ_ix Σ kn (List.rev c.(cstr_args)))) 0
      (mvp_orig_sorts_sh_ix Σ kn tg md ik tbl (mvp_first_occ_ix Σ kn (List.rev c.(cstr_args))) 0 (List.rev c.(cstr_args)))
      (fun q => mvp_params_at (mvp_npars md) q ++ map (nested_map_names (mvp_rename kn tg)) c.(cstr_indices))).
Proof. by rewrite /born_cw /= List.rev_involutive. Qed.

Lemma born_cw_assum tbl i b c : forallb is_assumption (born_cw tbl i b c).(cstr_args).
Proof. rewrite -forallb_rev born_cw_fields. apply ST.nested_fields_assumptions. Qed.

Lemma born_orig_sorts_length tbl g q T : #|mvp_orig_sorts_sh_ix Σ kn tg md ik tbl g q T| = #|T|.
Proof. induction T as [|d T IH] in q |- *; cbn; [reflexivity|]. now rewrite IH. Qed.

Lemma born_cw_len tbl i b c : forallb is_assumption c.(cstr_args) ->
  context_assumptions (born_cw tbl i b c).(cstr_args) = context_assumptions c.(cstr_args).
Proof.
  intros hall. rewrite (ST.context_assumptions_forallb _ hall).
  rewrite (ST.context_assumptions_forallb _ (born_cw_assum tbl i b c)).
  rewrite -(List.length_rev (cstr_args (born_cw tbl i b c))) born_cw_fields.
  by rewrite ST.nested_fields_length born_orig_sorts_length List.length_rev.
Qed.

Context (mt_params : mt.(ind_params) = nested_binders_context (mvp_params md))
  (mono : md.(ind_universes) = Monomorphic_ctx)
  (hpa : forallb is_assumption md.(ind_params)) (hnp : md.(ind_npars) = #|md.(ind_params)|).

Lemma born_sctors_corr tbl i b : In b md.(ind_bodies) ->
  (forall c, In c b.(ind_ctors) ->
     tau_fields_okb tg mt 0 [] (List.rev (born_cw tbl i b c).(cstr_args)) (born_cw tbl i b c).(cstr_indices) = true) ->
  (forall c q d, In c b.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) q = Some d ->
     src_occb kn tg #|md.(ind_bodies)| (decl_type d)) ->
  (forall c q d Δ ind' u' args' s', In c b.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) q = Some d ->
     decompose_prods (decl_type d) Sort.sProp = (Δ, tInd ind' u' args', s') -> inductive_mind ind' = kn ->
     forallb (no_ind_occ kn) args') ->
  (forall c t, In c b.(ind_ctors) -> In t c.(cstr_indices) -> src_occb kn tg #|md.(ind_bodies)| t) ->
  (forall c q d Es, In c b.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) q = Some d ->
   let fo := mvp_first_occ_ix Σ kn (List.rev c.(cstr_args)) in
   forall ind k, mvp_occurrence_k_ix Σ kn tg md ik fo q d.(decl_type) = Some (ind, k) ->
   forall ind0 u args a n t', d.(decl_type) = tInd ind0 u args -> In a (firstn (mvp_ind_npars Σ ind0 args) args) ->
     mvp_inner_view_ix Σ kn q a = Some (n, t') ->
     (forall X, (forall i, i < q -> noccur_between i 1 X) ->
        interp g' w Es X ≡
        interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs (map Es (List.rev (mvp_occ_captures Σ q d.(decl_type)))))
          (mvp_abstract (mvp_occ_captures Σ q d.(decl_type)) q X)) ->
     interp g' w Es (nested_map_names (mvp_rename kn tg) a) ≡
     interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs (map Es (List.rev (mvp_occ_captures Σ q d.(decl_type)))))
       (mvp_arg_k_ix Σ kn tg md ik fo q (mvp_occ_captures Σ q d.(decl_type)) a)) ->
  sctors_corr gt tg mt xpredT v [] caps Bs gs md [] Bs kn b.(ind_ctors) (map (born_cw tbl i b) b.(ind_ctors)).
Proof.
  intros hbin hokb hsrc hrarg hidx hinner.
  pose (fo := fun c : constructor_body => mvp_first_occ_ix Σ kn (List.rev c.(cstr_args))).
  apply (TauSourceG.tau_sctors_corr_of [] kn tg md g0 gt hgt caps mt mt_params mt_npars (eq_trans eu (eq_sym mono)) tgof sht mono v nopi
    hpa hnp b Bs hl (mvp_instance md) #|md.(ind_bodies)| (born_cw tbl i b)
    (fun c => mvp_original_field_sh_ix Σ kn tg md ik keys (fo c)) (fun c => mvp_fixedb_ix Σ kn tg md ik (fo c))
    (fun c => mvp_orig_sorts_sh_ix Σ kn tg md ik tbl (fo c) 0 (List.rev c.(cstr_args)))
    (fun c q => mvp_params_at (mvp_npars md) q ++ map (nested_map_names (mvp_rename kn tg)) c.(cstr_indices))).
  - intros c hc.
    have eidx : (born_cw tbl i b c).(cstr_indices) = map (nested_map_names (mvp_rename kn tg)) c.(cstr_indices).
    { rewrite /born_cw /= ST.nested_fields_result skipn_app skipn_all2; [by rewrite mvp_params_at_length /mvp_params List.length_rev length_map|].
      by rewrite mvp_params_at_length /mvp_params List.length_rev length_map Nat.sub_diag skipn_0. }
    split; [by rewrite /born_cw /= List.rev_involutive|split; [exact (mvp_orig_sorts_sh_ix_types tbl _ 0 _)|split; [exact eidx|exact (hokb c hc)]]].
  - intros c hc q d Es hq hEs capinv.
    exact (born_field_corr b hbin c hc q d Es hq (hsrc c q d hc hq) hEs capinv (hinner c q d Es hc hq)).
  - intros c hc q d Δ ind' u' args' s' hq hdec hm.
    split; [exact (hrarg c q d Δ ind' u' args' s' hc hq hdec hm)|split; [exact (hsrc c q d hc hq)|]].
    destruct (mvp_occurrence_k_ix Σ kn tg md ik (fo c) q (decl_type d)) as [[ind k]|] eqn:hocc.
    + destruct (mvp_occurrence_k_ix_inv Σ kn tg md ik _ _ _ _ _ hocc) as (args & et & hmi & hne).
      rewrite et in hdec. cbn in hdec. injection hdec as _ e1 _ _. subst ind'. congruence.
    + by rewrite /mvp_original_field_sh_ix hocc mvp_view_of_term_target.
  - intros c hc q d hq hfx.
    destruct (andb_prop _ _ hfx) as [hnokn hnone].
    destruct (mvp_occurrence_k_ix Σ kn tg md ik (fo c) q (decl_type d)) as [ik'|] eqn:hocc; [discriminate|].
    destruct (andb_prop _ _ (hsrc c q d hc hq)) as [hnotg _].
    split; [by rewrite /mvp_original_field_sh_ix hocc mvp_view_of_term_target|].
    exact (no_ind_occ_mvp_rename_target kn tg _ hnokn hnotg).
  - intros c hc t ht. exact (hidx c t hc ht).
Qed.

(** Under [mvp_noinner_ix] the inner premise is vacuous. *)
Lemma born_sctors_corr_ni tbl i b : mvp_noinner_ix Σ kn tg md ik -> In b md.(ind_bodies) ->
  (forall c, In c b.(ind_ctors) ->
     tau_fields_okb tg mt 0 [] (List.rev (born_cw tbl i b c).(cstr_args)) (born_cw tbl i b c).(cstr_indices) = true) ->
  (forall c q d, In c b.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) q = Some d ->
     src_occb kn tg #|md.(ind_bodies)| (decl_type d)) ->
  (forall c q d Δ ind' u' args' s', In c b.(ind_ctors) -> nth_error (List.rev c.(cstr_args)) q = Some d ->
     decompose_prods (decl_type d) Sort.sProp = (Δ, tInd ind' u' args', s') -> inductive_mind ind' = kn ->
     forallb (no_ind_occ kn) args') ->
  (forall c t, In c b.(ind_ctors) -> In t c.(cstr_indices) -> src_occb kn tg #|md.(ind_bodies)| t) ->
  sctors_corr gt tg mt xpredT v [] caps Bs gs md [] Bs kn b.(ind_ctors) (map (born_cw tbl i b) b.(ind_ctors)).
Proof.
  intros hni hbin hokb hsrc hrarg hidx. apply (born_sctors_corr tbl i b hbin hokb hsrc hrarg hidx).
  intros c q d Es hc hq fo ind k hocc ind0 u args a n t' et ha hv.
  by rewrite (mvp_noinner_ix_spec Σ kn tg md ik b c q d (ind, k) ind0 u args a hni hbin hc hq hocc et ha) in hv.
Qed.

End BornCtor.

End BornCore.

(** ** The born realization in the flat [kx_real] shape
    [born_fam_realization_kb] (BornDen) reads the copies of a table key
    through its index in [born_K]; [born_hreal_of_kb] restates it over
    [In k (mvp_bkeys Tf)] (the shape of [hreal] above). *)
Section BornHreal.
Context {cf : checker_flags} {hxf : mvp_hxf}.
Context (gt : genv) (tg : kername) (mt : mutual_inductive_body) (caps : nat -> nat) (v : valuation).
Context (Σ : global_declarations) (md : mutual_inductive_body) (Tf : mvp_btab) (dk : mvp_key) (Bs : list ZFSet).
Let g' := tau_target_genv_at gt tg mt caps.
Let w := subst_instance_valuation [] v.
Hypothesis hkb : forall (k : BornDen.born_K Tf) cs b j Is,
  BornCorrR.born_fam_adm gt v [] (BornDen.born_K Tf) (BornDen.born_kcapTs Tf dk) k cs ->
  nth_error (BornDen.born_kcopies Σ md Tf dk k) b = Some j ->
  tau_img gt tg mt xpredT caps [] v Bs j (cs ++ Is)
  ≡ iblock_original gt (BornDen.born_key_of Tf dk k).1.1 b (BornDen.born_key_of Tf dk k).1.2 v
      (BornCorrR.born_fam_Kf gt tg mt caps v [] Bs (BornDen.born_K Tf) (BornDen.born_kkey Tf dk)
         (BornDen.born_kcapTs Tf dk) k cs) Is.

Lemma born_hreal_of_kb k cmd b cs Is : In k (mvp_bkeys Tf) -> mvp_container Σ k = Some cmd ->
  b < #|cmd.(ind_bodies)| -> #|cs| = #|mvp_bcaps Tf k| ->
  (forall p B, nth_error (map nb_type (mvp_bcaps Tf k)) p = Some B -> nth p cs ∅ ∈ interp gt w junk B) ->
  tau_img gt tg mt xpredT caps [] v Bs (#|md.(ind_bodies)| + (mvp_base_in Σ (mvp_bkeys Tf) k + b)) (cs ++ Is)
  ≡ iblock_original gt k.1.1 b k.1.2 v (map (interp g' w (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs cs)) k.2) Is.
Proof.
  intros hin hcmd hb hcs hfit.
  destruct (In_nth _ _ dk hin) as (i & hi & ei).
  have hlt : (i <? #|mvp_bkeys Tf|) = true by apply Nat.ltb_lt.
  pose (kk := @Specif.exist nat (fun i => (i <? #|mvp_bkeys Tf|) = true) i hlt : BornDen.born_K Tf).
  have ek : BornDen.born_key_of Tf dk kk = k by exact ei.
  assert (hadm : BornCorrR.born_fam_adm gt v [] (BornDen.born_K Tf) (BornDen.born_kcapTs Tf dk) kk cs).
  { constructor.
    - rewrite /BornDen.born_kcapTs ek length_map hcs. exact (eqS_refl _).
    - intros p B hp. rewrite /BornDen.born_kcapTs ek in hp. exact (hfit p B hp). }
  have hcp : nth_error (BornDen.born_kcopies Σ md Tf dk kk) b = Some (#|md.(ind_bodies)| + (mvp_base_in Σ (mvp_bkeys Tf) k + b)).
  { rewrite /BornDen.born_kcopies /BornDen.born_kcmd ek hcmd /BornDen.mvp_bcopy_idx nth_error_map nth_error_seq.
    case: (Nat.ltb_spec b #|ind_bodies cmd|) => [_|h]; [reflexivity|lia]. }
  pose proof (h := hkb kk cs b _ Is hadm hcp).
  rewrite /BornCorrR.born_fam_Kf /BornDen.born_kkey /BornDen.born_kcapTs ek length_map in h.
  exact h.
Qed.

End BornHreal.

(** ** L6a: the born block is a new inductive of the source environment
    The generic [TauNewIndG.tau_env_model_cons] at the born views
    [born_bv] / [born_cw]; its [hsct] is [born_sctors_corr_ni]. *)
Section BornNewInd.
Context {orc : NestedMvpInfer.mvp_orc} {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf}.
Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) (g0 gt : genv) (caps : nat -> nat).
Context {hup : NestedMvpInfer.mvp_up_sound univs.2}.
Context {hpxs : NestedMvpIContainer.mvp_px_sound hxf}.
Let tg := mvp_target_name rest kn.
Context (mt : mutual_inductive_body)
  (mt_params : mt.(ind_params) = nested_binders_context (mvp_params md))
  (mt_npars : mt.(ind_npars) = #|md.(ind_params)|)
  (mt_univ : mt.(ind_universes) = md.(ind_universes)).
Context (ik keys : list mvp_key) (tbl : NestedMvpShare.mvp_ctab) (Tf : mvp_btab)
  (eik : ik = mvp_inner_keys_ix rest kn tg md) (ekeys : keys = mvp_keys_k_ix rest kn tg md ik)
  (born_mt_orig : forall j b, nth_error md.(ind_bodies) j = Some b ->
     nth_error mt.(ind_bodies) j = Some (born_bv tg rest kn md ik keys tbl j b)).
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let Σr := mk_global_env univs rest retro.
Let Σc := mk_global_env univs ((kn, InductiveDecl md) :: rest) retro.
Let gs := nested_tau_step_at g0 gt kn tg mt caps #|md.(ind_bodies)|.
Context (modeled : realized_env_model Σt gt) (hg0 : genv_ok g0) (hgt : genv_ok gt)
  (tgof : genv_target_of tg g0 gt)
  (wfr : wf Σr) (modeled0 : realized_env_model Σr g0)
  (fkn : fresh_global kn rest)
  (sht : iblock_shape mt xpredT)
  (mono : md.(ind_universes) = Monomorphic_ctx)
  (nopi : tau_nopib tg mt xpredT = true)
  (caps0 : forall i, i < #|md.(ind_bodies)| -> caps i = 0)
  (src : mvp_source_okb md)
  (src_asm : forall b c, In b md.(ind_bodies) -> In c b.(ind_ctors) -> forallb is_assumption (List.rev c.(cstr_args)))
  (fok : mvp_fields_okb_g (mvp_iocc_ix rest kn) kn tg md)
  (bnd : mvp_bounded_okb kn md) (idx : mvp_indices_okb kn tg md)
  (pnoc : mvp_params_noocb kn tg md) (hpa : forallb is_assumption md.(ind_params))
  (hnp : md.(ind_npars) = #|md.(ind_params)|)
  (cls : closedu_mindb md) (clt : closedu_mindb mt) (nop : no_projsb md)
  (udecl : on_udecl univs md.(ind_universes))
  (hnov : md.(ind_variance) = None)
  (inoc : forallb (fun b => forallb (fun d => no_ind_occ kn d.(decl_type)) b.(ind_indices)) md.(ind_bodies)).
(** The born side checks. *)
Context (blk : tau_block_okb tg mt) (wd : bool)
  (hold : mvp_born_oldkeyb_ix rest kn tg md Tf) (hcok : mvp_caps_ok_ix rest kn tg md ik)
  (hccl : mvp_caps_closed_ix rest kn tg md ik) (hdeps : mvp_deps_gokb_ix rest kn tg md ik wd)
  (hni : mvp_noinner_ix rest kn tg md ik).
Hypothesis hcu : forall k cmd, In k (mvp_bkeys Tf) -> mvp_container rest k = Some cmd -> closedu_instance 0 k.1.2.
(** The born realization of the copies (the [kx_real] shape). *)
Hypothesis hreal : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
  forall Bs, #|Bs| = #|md.(ind_params)| -> pars_fit gt mt (subst_instance_valuation [] v) Bs ->
  forall k cmd b cs Is, In k (mvp_bkeys Tf) -> mvp_container rest k = Some cmd ->
  b < #|cmd.(ind_bodies)| -> #|cs| = #|mvp_bcaps Tf k| ->
  (forall p B, nth_error (map nb_type (mvp_bcaps Tf k)) p = Some B ->
     nth p cs ∅ ∈ interp gt (subst_instance_valuation [] v) junk B) ->
  tau_img gt tg mt xpredT caps [] v Bs (#|md.(ind_bodies)| + (mvp_base_in rest (mvp_bkeys Tf) k + b)) (cs ++ Is)
  ≡ iblock_original gt k.1.1 b k.1.2 v
      (map (interp (tau_target_genv_at gt tg mt caps) (subst_instance_valuation [] v)
         (tau_cap_env gt mt v [] #|mvp_bcaps Tf k| Bs cs)) k.2) Is.

Theorem born_newind_env_model_cons (clo : mvp_closedb (declared_name Σc) md) :
  realized_env_model Σc gs.
Proof.
  have ftg : fresh_global tg rest := mvp_target_name_fresh rest kn.
  have hlt : lookup_global rest tg = None by (move: ftg => /fresh_global_iff_lookup_global_None; exact).
  have hinst : mvp_instance md = [] by rewrite /mvp_instance mono.
  have eu : ind_universes mt = Monomorphic_ctx by rewrite mt_univ mono.
  apply (TauNewIndG.tau_env_model_cons univs retro rest kn md g0 gt caps mt mt_params mt_npars mt_univ
    (born_bv tg rest kn md ik keys tbl) (born_cw tg rest kn md ik keys tbl))
    with (io := mvp_iocc_ix rest kn) (io_hd := mvp_iocc_ix_ihead rest kn).
  all: try assumption.
  - exact (born_bv_ctors tg rest kn md ik keys tbl).
  - exact (born_bv_indices tg rest kn md ik keys tbl).
  - intros i b. right. discriminate.
  - intros i b. reflexivity.
  - intros i b. reflexivity.
  - exact (born_cw_assum tg rest kn md ik keys tbl).
  - intros i b c hb hc. apply born_cw_len. rewrite -forallb_rev. exact (src_asm b c hb hc).
  - intros φ v hv i b hb Bs hl fit.
    rewrite born_bv_ctors.
    have hbin := nth_error_In _ _ hb.
    apply (born_sctors_corr_ni gt hgt tg mt caps nopi sht v rest kn md ik keys Tf mt_npars eu hinst hlt Bs hl hcu
      (hreal φ v hv Bs hl fit) g0 tgof eik ekeys wd hold hcok hccl hdeps mt_params mono hpa hnp tbl i b hni hbin).
    + intros c hc. destruct (andb_prop _ _ blk) as [_ hblk].
      have hb' := born_mt_orig i b hb.
      move: (proj1 (forallb_forall _ _) hblk _ (nth_error_In _ _ hb')) => /forallb_forall; apply.
      rewrite born_bv_ctors. exact (in_map _ _ _ hc).
    + intros c q d hc hq. have hd : In d c.(cstr_args) by apply List.in_rev; exact (nth_error_In _ _ hq).
      have h := mvp_fields_okb_g_at _ kn tg md b c d fok hbin hc hd.
      rewrite /src_occb (mvp_bounded_okb_spec kn md bnd b c d hbin hc hd). move: h => /andP [-> _]. reflexivity.
    + intros c q d Δ ind' u' args' s' hc hq hdec hm.
      have hd : In d c.(cstr_args) by apply List.in_rev; exact (nth_error_In _ _ hq).
      exact (proj1 (proj2 (mvp_field_okb_g_rec _ kn tg md _ Δ ind' u' args' _ s' (mvp_iocc_ix_ihead rest kn)
               (mvp_fields_okb_g_at _ kn tg md b c d fok hbin hc hd) hdec hm))).
    + intros c t hc ht. exact (mvp_indices_okb_spec kn tg md idx b c t hbin hc ht).
Qed.

End BornNewInd.

End BornHcorr.
End ModelNestedBornHcorr.
