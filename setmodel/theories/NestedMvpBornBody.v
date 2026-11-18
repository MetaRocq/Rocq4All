(** * Run 69, item 2.1 (layer B): the body checks of the born block of
    [mvp_bshare].

    - [mvp_bshare_hccl], [mvp_bshare_hkx]: the copy facts of the old keys
      that [mvp_original_ncc_typed_gb] / [mvp_original_ncc_indices_gb]
      ([NestedMvpCtorTyping], run 69) take, from the born capture check
      [mvp_copy_capb_bsh] (instead of the old [mvp_copy_capb], which fails
      on Rose/Box);
    - [mvp_born_original_ncc_typed], [mvp_born_original_ncc_indices]: the
      originals of the born block are typed. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualDeclarations NestedMutualSyntax NestedMutualTyping
  NestedMutualChecking NestedStagedTyping NestedMvpCompile NestedMvpCvLead NestedMvpTarget NestedMvpInfer NestedMvpIContainer
  NestedMvpCtorTyping NestedMvpBodyCheck NestedMvpShare NestedMvpShareChecks NestedMvpBorn NestedMvpBornChecks NestedMvpBornKey
  NestedMvpBornCons NestedMvpBornAll NestedMvpBornArity.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section BornBody.
Context {orc : mvp_orc} {ft : mvp_ftab} {hxf : mvp_hxf}.

(** The capture closure of the old keys, from the born capture check. *)
Lemma mvp_bshare_hccl D kn target md :
  mvp_copy_capb_bsh D kn target md (mvp_bshare D kn target md) -> mvp_caps_closedb D kn target md = true.
Proof.
  rewrite /mvp_copy_capb_bsh. move/andP => [_ h]. move: h.
  rewrite /mvp_bshare /mvp_bshare_of. cbn [bsh_sh]. rewrite mvp_share_ik mvp_caps_closedb_k_eq. done.
Qed.

Lemma mvp_bshare_old_in D kn target md k : In k (mvp_keys D kn target md) ->
  In k (mvp_bkeys (mvp_bshare D kn target md).(bsh_T)).
Proof.
  intros hk. have [E e] := mvp_bshare_pre D kn target md. cbv zeta in e. rewrite e.
  apply in_or_app. left. rewrite /mvp_bshare /mvp_bshare_of. cbn [bsh_sh]. by rewrite mvp_share_keys.
Qed.

Lemma mvp_bshare_old_caps D kn target md k : In k (mvp_keys D kn target md) ->
  mvp_bcaps (mvp_bshare D kn target md).(bsh_T) k = mvp_key_caps D kn target md k.
Proof. intros hk. rewrite mvp_bshare_T. exact (mvp_keys_born_caps D kn target md k hk). Qed.

(** ** Universe smallness of a copy constructor at any captures [kc]

    Generalisations of [mvp_copy_universes_smaller(_id)] ([NestedMvpBodyCheck])
    from the old copy constructor at [mvp_key_caps] to any constructor whose
    field sorts are [mvp_copy_sorts_sh] at [kc] (any field function [f], so
    the born copies [mvp_copy_constructor_b] included). *)
Lemma mvp_copy_sorts_sh_nth target C cmd k kc q L i d : nth_error (mvp_copy_sorts_sh target C cmd k kc q L) i = Some d ->
  { d0 : context_decl | nth_error L i = Some d0 /\ d = mvp_set_sort (mvp_copy_sort_sh target C cmd k kc (q + i) d0) d0 }.
Proof.
  induction L as [|d0 L IH] in q, i |- *; [destruct i; discriminate|]. destruct i as [|i]; cbn.
  - intros [= <-]. exists d0. now rewrite Nat.add_0_r.
  - intros h. destruct (IH _ _ h) as [d1 [h1 ->]]. exists d1. split; [exact h1|]. now rewrite -Nat.add_succ_comm.
Qed.

Lemma mvp_copy_universes_smaller_sh {cf : checker_flags} φ D target C cmd k kc bc c l f res :
  mvp_copy_orderb D C cmd -> In bc cmd.(ind_bodies) -> In c bc.(ind_ctors) ->
  mvp_cap_sorts_okb kc k.1.2 cmd = false ->
  (forall i d b, nth_error (List.rev c.(cstr_args)) i = Some d ->
     mvp_beta_src_b target mvp_ssw (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) = Some b ->
     leq_sort φ b d.(decl_sort)@[k.1.2]) ->
  Forall (fun a => constructor_arg_smaller φ a (sType l)) (map (subst_instance k.1.2) (map decl_sort c.(cstr_args))) ->
  Forall (fun a => constructor_arg_smaller φ a (mvp_sort_lift kc (sType l)))
    (nested_constructor_universes (nested_parameters_prepend kc
      (mvp_fields f 0 (mvp_copy_sorts_sh target C cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) res))).
Proof.
  intros hro hb hc eo hupk hs.
  have hsrc : forall d, In d (List.rev c.(cstr_args)) -> constructor_arg_smaller φ d.(decl_sort)@[k.1.2] (sType l).
  { intros d hd. apply in_rev in hd. apply (proj1 (Forall_forall _ _) hs).
    apply (in_map (subst_instance k.1.2)). exact (in_map decl_sort _ _ hd). }
  rewrite nested_parameters_prepend_universes mvp_fields_universes.
  apply (proj2 (List.Forall_app _ _ _)); split.
  - apply Forall_rev. apply Forall_forall. intros a ha. apply in_map_iff in ha as [d [<- hd]].
    apply In_nth_error in hd as [i hi].
    destruct (mvp_copy_sorts_sh_nth _ _ _ _ _ _ _ _ _ hi) as [d0 [hd0 ->]]. cbn [mvp_set_sort decl_sort Nat.add].
    rewrite mvp_inst_sorts_rev' /mvp_inst_sorts nth_error_map in hd0.
    destruct (nth_error (List.rev c.(cstr_args)) i) as [d1|] eqn:hd1; [|discriminate]. cbn in hd0. injection hd0 as <-.
    have hin1 := nth_error_In _ _ hd1.
    rewrite /mvp_copy_sort_sh. cbn [decl_type decl_sort].
    destruct (mvp_classify _ _ _ _ _ _) as [b' idx|na s1 s2 X b' idx|] eqn:hcl.
    + rewrite /mvp_cap_sort eo. apply mvp_arg_smaller_lift_rec. exact (hsrc _ hin1).
    + rewrite /mvp_cap_sort !eo.
      apply nth_error_split in hd1 as (Ξ1 & Ξ2 & eA & el). subst i.
      destruct (mvp_copy_orderb_pi D _ cmd hro bc c hb hc Ξ1 d1 Ξ2 na s1 s2 X b' idx eA hcl) as (_ & cb & _ & _ & hsp).
      apply mvp_arg_smaller_lift_pi. rewrite -PCUICUnivSubst.product_subst_instance hsp. exact (hsrc _ hin1).
    + apply mvp_arg_smaller_lift_fixed. destruct (mvp_beta_src_b target mvp_ssw _) as [b|] eqn:esrc; [|exact (hsrc _ hin1)].
      exact (mvp_arg_smaller_leq _ _ _ _ (hupk i d1 b hd1 esrc) (hsrc _ hin1)).
  - apply Forall_rev. apply Forall_forall. intros a ha. apply in_map_iff in ha as [nb [<- hnb]].
    exact (mvp_sort_lift_cap φ _ l nb hnb).
Qed.

Lemma mvp_copy_universes_smaller_id_sh {cf : checker_flags} φ target C cmd k kc c s f res :
  mvp_cap_sorts_okb kc k.1.2 cmd = true ->
  (forall i d b, nth_error (List.rev c.(cstr_args)) i = Some d ->
     mvp_beta_src_b target mvp_ssw (subst (List.rev k.2) i (subst_instance k.1.2 d.(decl_type))) = Some b ->
     leq_sort φ b d.(decl_sort)@[k.1.2]) ->
  Forall (fun a => constructor_arg_smaller φ a s) (map (subst_instance k.1.2) (map decl_sort c.(cstr_args))) ->
  Forall (fun a => constructor_arg_smaller φ a s) (List.rev (map nb_sort kc)) ->
  Forall (fun a => constructor_arg_smaller φ a s)
    (nested_constructor_universes (nested_parameters_prepend kc
      (mvp_fields f 0 (mvp_copy_sorts_sh target C cmd k kc 0 (List.rev (mvp_inst_sorts k.1.2 c.(cstr_args)))) res))).
Proof.
  intros eo hupk hs hcaps.
  have hsrc : forall d, In d (List.rev c.(cstr_args)) -> constructor_arg_smaller φ d.(decl_sort)@[k.1.2] s.
  { intros d hd. apply in_rev in hd. apply (proj1 (Forall_forall _ _) hs).
    apply (in_map (subst_instance k.1.2)). exact (in_map decl_sort _ _ hd). }
  rewrite nested_parameters_prepend_universes mvp_fields_universes.
  apply (proj2 (List.Forall_app _ _ _)); split; [|exact hcaps].
  apply Forall_rev. apply Forall_forall. intros a ha. apply in_map_iff in ha as [d [<- hd]].
  apply In_nth_error in hd as [i hi].
  destruct (mvp_copy_sorts_sh_nth _ _ _ _ _ _ _ _ _ hi) as [d0 [hd0 ->]]. cbn [mvp_set_sort decl_sort Nat.add].
  rewrite mvp_inst_sorts_rev' /mvp_inst_sorts nth_error_map in hd0.
  destruct (nth_error (List.rev c.(cstr_args)) i) as [d1|] eqn:hd1; [|discriminate]. cbn in hd0. injection hd0 as <-.
  have hin1 := nth_error_In _ _ hd1.
  rewrite /mvp_copy_sort_sh. cbn [decl_type decl_sort].
  destruct (mvp_classify _ _ _ _ _ _) as [b' idx|na s1 s2 X b' idx|] eqn:hcl.
  - rewrite /mvp_cap_sort eo. exact (hsrc _ hin1).
  - rewrite eo. exact (hsrc _ hin1).
  - destruct (mvp_beta_src_b target mvp_ssw _) as [b|] eqn:esrc; [|exact (hsrc _ hin1)].
    exact (mvp_arg_smaller_leq _ _ _ _ (hupk i d1 b hd1 esrc) (hsrc _ hin1)).
Qed.

Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn target : kername) (md : mutual_inductive_body).
Let univs := md.(ind_universes).
Let Σ : global_env_ext := (Σ0, univs).
Let D := Σ0.(declarations).
Let b := mvp_bshare D kn target md.
Let ik := b.(bsh_sh).(msh_ik).
Let keys := b.(bsh_sh).(msh_keys).
Let T := b.(bsh_T).
Let cps := mvp_copies_T D target md ik keys T.
Let mt := nested_declaration_block target univs (mvp_params md) (mvp_originals D kn target md) cps.
Let o := #|mvp_originals D kn target md|.
Let Σt := arities_env Σ target mt.
Let uabs := abstract_ind_instance mt.
Context {hup : mvp_up_sound (global_constraints Σ0)}.
Context (wfp : wf (positivity_criterion := pcuic_positivity_criterion) Σ0)
  (acc : accepts_production_positivity pc).
Let wfΣ0 : wf Σ0 := wf_production_transfer acc Σ0 wfp.
Context (hud : on_udecl Σ0.(universes) univs)
  (fkn : fresh_global kn D) (ftg : fresh_global target D) (ne : kn <> target)
  (onI : on_inductive (lift_typing typing) Σ kn md)
  (hsrc : mvp_source_okb md) (hblk : mvp_block_okb md)
  (hpa : forallb is_assumption md.(ind_params))
  (hidx : mvp_indexed_capb D kn target md)
  (hok : mvp_born_okb_bsh D kn target md b).

Let hcpb : mvp_copy_capb_bsh D kn target md b :=
  proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (mvp_born_okb_bsh_inv D kn target md b hok)))))).

Lemma mvp_bshare_hkx k cmd : In k (mvp_keys D kn target md) -> mvp_container D k = Some cmd ->
  {ue : option LevelSet.t & {mt0 : mutual_inductive_body & mvp_ue_ok ue (global_ext_levels Σ) /\
    mvp_args_capb_mt ue D target md mt0 (mvp_key_caps D kn target md k) k cmd = true /\
    mvp_copy_indices_wb mvp_wx (mvp_copy_cv D) ue D k cmd = true}}.
Proof.
  intros hk hcm.
  have hk' := mvp_bshare_old_in D kn target md k hk.
  have hatl := mvp_bkey_atl D kn target md b k cmd hcpb hk' hcm.
  have [_ [hargs hcix]] := mvp_container_capb_atl_bsh_inv D target md _ _ _ _ _ _ hatl.
  rewrite (mvp_bshare_old_caps D kn target md k hk) in hargs.
  exists (mvp_bkey_ue D target md T b.(bsh_mt) k cmd), b.(bsh_mt).
  split; [exact (mvp_bkey_hue (orc := orc) (ft := ft) (hxf := hxf) (pst := pst) (gcc := gcc) Σ0 kn target md wfΣ0 hud fkn onI
    T b.(bsh_mt) k cmd hcm)|split; [exact hargs|exact hcix]].
Qed.

Let wfΣt : wf Σt.1 := mvp_born_target_arities_wf_pc (pst := pst) (gcc := gcc) Σ0 kn target md (hup := hup) wfp acc hud fkn ftg onI
  hpa hidx hsrc hok.

Theorem mvp_born_original_ncc_typed {wd : bool} (hord : mvp_order_capb D kn target md)
  (hsorts : mvp_copy_sorts_okb D kn target md) (hcaps : mvp_caps_okb D kn target md)
  (hdeps : mvp_deps_gokb wd D kn target md) i bo j c :
  nth_error md.(ind_bodies) i = Some bo -> nth_error bo.(ind_ctors) j = Some c ->
  nested_constructor_typed Σt target uabs o i bo.(ind_sort) (nested_binders_context (mvp_params md))
    (mvp_original_constructor D kn target md c).2.
Proof.
  exact (mvp_original_ncc_typed_gb (pst := pst) (gcc := gcc) (hup := hup) Σ0 kn target md cps wfΣ0 hud fkn ftg ne
    onI hsrc hblk hpa hidx (mvp_bshare_cps0 D kn target md) (mvp_bshare_cpsa D kn target md) wfΣt hord hsorts
    (mvp_bshare_hccl D kn target md hcpb) mvp_bshare_hkx hcaps hdeps i bo j c).
Qed.

Lemma mvp_born_original_ncc_indices {wd : bool} (hord : mvp_order_capb D kn target md)
  (hsorts : mvp_copy_sorts_okb D kn target md) (hcaps : mvp_caps_okb D kn target md)
  (hdeps : mvp_deps_gokb wd D kn target md) i bo j c :
  nth_error md.(ind_bodies) i = Some bo -> nth_error bo.(ind_ctors) j = Some c ->
  ctx_inst (fun Γ t T => lift_typing typing Σt Γ (TermTyp t T))
    (md.(ind_params) ,,, List.rev (nested_constructor_fields target uabs o (mvp_original_constructor D kn target md c).2))
    (skipn #|md.(ind_params)| (nested_constructor_result (mvp_original_constructor D kn target md c).2))
    (List.rev (lift_context #|nested_constructor_fields target uabs o (mvp_original_constructor D kn target md c).2| 0
      bo.(ind_indices))).
Proof.
  exact (mvp_original_ncc_indices_gb (pst := pst) (gcc := gcc) (hup := hup) Σ0 kn target md cps wfΣ0 hud fkn ftg ne
    onI hsrc hblk hpa hidx (mvp_bshare_cps0 D kn target md) (mvp_bshare_cpsa D kn target md) wfΣt hord hsorts
    (mvp_bshare_hccl D kn target md hcpb) mvp_bshare_hkx hcaps hdeps i bo j c).
Qed.

End BornBody.
