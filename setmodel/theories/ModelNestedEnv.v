(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive SupportedDec.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualSyntax NestedMutualDeclarations NestedMvpCompile NestedMvpTarget NestedSupportedTarget ModelNestedGenv ModelNestedEnvCons.
From MetaRocq.SetModel Require Import ModelGenericBlockRealization ModelNestedNewInd ModelTypedOccurrences ConsistencySpec.

Module ModelNestedEnv (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedNewInd.ModelNestedNewInd Z C.

(** * B4: the nested interpretation of a checked environment is a realized model

    [mvp_env_okb decls] is the decidable restriction under which the nested
    set model is built: every inductive block of [decls] is either plain and
    supported ([plain_blockb], interpreted by [block_step] as in [genv_of]),
    or passes [mvp_nested_okb] against the declarations before it
    (interpreted by [nested_step] through the compiled target, see
    [ModelNestedNewInd.v]).  [mvp_nested_okb] bundles every per-block check
    used by [nested_env_model_cons]:
    - [mvp_nested_block_checksb] (source shape, fields, copies, order, copy
      sorts, copy restriction: [mvp_block_checksb] of [ModelNestedStep.v]
      without the closedness conjunct of [mvp_source_okb]);
    - [mvp_transfer_okb] (occurrence certificate, monomorphic source, empty
      key instances; [ModelNestedSourceTransfer.v]);
    - [closedu_mindb] of the source and of the compiled target and
      [no_projsb] ([ModelNestedNewInd.v]).
    [mvp_params_noocb] (parameter types mention neither the block nor its
    target) and [mvp_bounded_okb] (decision (a): block references in
    constructor arguments are in range) are no longer checked: they follow
    from the typing of the block ([mvp_params_noocb_typed] and
    [mvp_bounded_okb_typed], [ModelTypedOccurrences.v]).  Neither is the
    scope closedness [mvp_closedb], derived as on the plain path
    ([mvp_closedb_typed] below, from [ind_closed_typed]), nor the closedness
    conjunct [mvp_source_closedb] of [mvp_source_okb]
    ([mvp_fields_closed_typed]).
    Every check is computed on the syntax of the environment. Chained
    nesting such as Rose (a container that is itself nested) is rejected by
    [mvp_copy_okb] (see the tests at the end). *)

(** [mvp_block_checksb] without the closedness conjunct of [mvp_source_okb]
    ([mvp_source_closedb], derived from typing by [mvp_fields_closed_typed]). *)
Definition mvp_nested_block_checksb (rest : global_declarations) kn (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  mvp_source_shapeb md && mvp_block_okb md && forallb is_assumption md.(ind_params) &&
  mvp_fields_okb rest kn tg md && mvp_copies_validb rest kn tg md &&
  mvp_order_okb rest kn tg md && mvp_copy_sorts_okb rest kn tg md && mvp_copy_okb rest kn tg md.

Lemma mvp_block_checksb_of rest kn md :
  mvp_nested_block_checksb rest kn md -> mvp_source_closedb md -> mvp_block_checksb rest kn md.
Proof.
  rw /mvp_nested_block_checksb /mvp_block_checksb.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [h1 h2] h3] h4] h5] h6] h7] h8] hc.
  rw (mvp_source_okb_of_shape md h1 hc). now rw h2 h3 h4 h5 h6 h7 h8.
Qed.

Definition mvp_nested_okb (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) : bool :=
  let tg := mvp_target_name rest kn in
  let mt := mvp_compile rest kn tg md in
  mvp_nested_block_checksb rest kn md && mvp_transfer_okb rest kn tg md &&
  closedu_mindb md && closedu_mindb mt && no_projsb md.

Fixpoint mvp_env_okb (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl _) :: rest => mvp_env_okb rest
  | (kn, InductiveDecl md) :: rest => (plain_blockb kn md || mvp_nested_okb rest kn md) && mvp_env_okb rest
  end.

(** The propositional reading of [mvp_env_okb]. *)
Fixpoint mvp_env_ok (decls : global_declarations) : Prop :=
  match decls with
  | [] => True
  | (_, ConstantDecl _) :: rest => mvp_env_ok rest
  | (kn, InductiveDecl md) :: rest =>
    ((supported_decl kn md /\ plain_decl kn md) \/ mvp_nested_okb rest kn md) /\ mvp_env_ok rest
  end.

Lemma plain_blockb_spec kn md : plain_blockb kn md <-> supported_decl kn md /\ plain_decl kn md.
Proof.
  rewrite /plain_blockb -supported_declb_spec -plain_declb_spec.
  split; [move/andP; tauto|intros [-> ->]; reflexivity].
Qed.

Lemma mvp_env_okbP decls : reflect (mvp_env_ok decls) (mvp_env_okb decls).
Proof.
  induction decls as [|[kn [cb|md]] rest IH]; cbn; [now constructor|exact IH|].
  destruct IH as [h|h].
  - rewrite andb_true_r. destruct (plain_blockb kn md) eqn:hp; cbn.
    + constructor. split; [left; exact (proj1 (plain_blockb_spec kn md) hp)|exact h].
    + destruct (mvp_nested_okb rest kn md) eqn:hn; constructor; [split; [right; reflexivity|exact h]|].
      intros [[hpl|hn'] _]; [|discriminate]. rewrite (proj2 (plain_blockb_spec kn md) hpl) in hp. discriminate.
  - rewrite andb_false_r. constructor. intros [_ h']. exact (h h').
Qed.

Lemma mvp_nested_okb_spec rest kn md : mvp_nested_okb rest kn md ->
  let tg := mvp_target_name rest kn in
  let mt := mvp_compile rest kn tg md in
  mvp_nested_block_checksb rest kn md /\ mvp_transfer_okb rest kn tg md /\
  closedu_mindb md /\ closedu_mindb mt /\ no_projsb md.
Proof. unfold mvp_nested_okb; cbv zeta. move=> /andP [/andP [/andP [/andP [h1 h2] h3] h4] h5].
  repeat split; assumption.
Qed.

Lemma assumptions_context_length (Γ : context) : forallb is_assumption Γ -> context_assumptions Γ = #|Γ|.
Proof.
  induction Γ as [|d Γ IH]; cbn; [reflexivity|]. rewrite /is_assumption.
  destruct (decl_body d); cbn; [discriminate|]. intros h. now rewrite IH.
Qed.

(** The scope closedness of a typed nested source: [mvp_closedb] follows from
    the typing of the block, as [bo_closed] on the plain path. *)
Lemma mvp_closedb_typed {cf : checker_flags} univs retro rest kn md (g : genv) :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_closedb (declared_name (mk_global_env ContextSet.empty ((kn, InductiveDecl md) :: rest) Retroknowledge.empty)) md.
Proof.
  intros wfr hfresh IH hud hon. rw /mvp_closedb. apply forallb_forall. intros b hin.
  destruct (In_nth_error _ _ hin) as [i hi]. apply ind_closedb_complete.
  eapply ind_closed_impl; [|exact (G.ind_closed_typed (g:=g) univs retro kn md rest wfr hfresh IH hud hon i b hi)].
  intros c h. exact h.
Qed.

(** One nested step, from the checks and the typing of the source block. *)
Theorem nested_cons_checked {cf : checker_flags} univs retro rest kn md (g : genv) :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs md.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, md.(ind_universes)) kn md ->
  mvp_nested_okb rest kn md ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro)
    (nested_step g kn (mvp_target_name rest kn) (mvp_compile rest kn (mvp_target_name rest kn) md) #|md.(ind_bodies)|).
Proof.
  intros wfr hfresh IH hud hon hck.
  destruct (mvp_nested_okb_spec rest kn md hck) as [hb0 [htr [cls [clt nop]]]].
  have hb := mvp_block_checksb_of rest kn md hb0 (mvp_fields_closed_typed univs retro rest kn md wfr hfresh hud hon).
  have clo := mvp_closedb_typed univs retro rest kn md g wfr hfresh IH hud hon.
  have hpn : mvp_params_noocb kn (mvp_target_name rest kn) md
    := mvp_params_noocb_typed univs retro rest kn md wfr hfresh hon.
  have hbd : mvp_bounded_okb kn md := mvp_bounded_okb_typed univs retro rest kn md wfr hfresh hud hon.
  pose proof hb as hb'.
  unfold mvp_block_checksb in hb'.
  move: hb' => /andP [/andP [/andP [/andP [/andP [/andP [/andP [hsrc hblk] hpa] hfo] _] _] _] hcopy].
  destruct (nested_target_step univs retro rest kn md g wfr IH hud hfresh hon hb) as [wft modeled].
  have hnp : md.(ind_npars) = #|md.(ind_params)|.
  { rewrite -(onNpars hon). exact (assumptions_context_length _ hpa). }
  exact (nested_env_model_cons univs retro rest kn md g wft modeled (rm_ok _ _ IH) hfresh
    (fun sel => nested_compiled_target_block_shape _ _ _ _ _ sel
                  (mvp_compile_targetb rest kn (mvp_target_name rest kn) md hsrc))
    htr hcopy hsrc hfo hbd hpn hpa hnp cls clt nop hblk hud clo IH).
Qed.

(** B4: environment induction. *)
Theorem nested_env_model {cf : checker_flags} univs retro decls :
  retro = Retroknowledge.empty ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_env_okb decls ->
  realized_env_model (mk_global_env univs decls retro) (genv_nested decls).
Proof.
  intros -> hu hdecls. induction hdecls as [|rest kn d hrest IH hd]; intros haf hok.
  { apply ordinary_realized_environment. constructor; try reflexivity; intros *; intros hc; exfalso;
      first [exact hc|exact (proj1 hc)]. }
  have wfr : wf (mk_global_env univs rest Retroknowledge.empty) by (split; [exact (MRSquash.box hu)|exact hrest]).
  unfold axiom_free in haf; cbn in haf.
  pose proof (Forall_inv haf) as haf0. pose proof (Forall_inv_tail haf) as haf1. clear haf.
  pose proof (kn_fresh _ _ _ _ _ _ hd) as hfresh. pose proof (on_udecl_udecl _ _ _ _ _ _ hd) as hud.
  pose proof (on_global_decl_d _ _ _ _ _ _ hd) as hon. cbn in hud, hon, haf0.
  destruct d as [cb|md]; cbn in hok |- *.
  - specialize (IH haf1 hok).
    apply (G.realized_cons_const univs Retroknowledge.empty kn cb rest _ _ wfr eq_refl hfresh IH).
    unfold on_constant_decl in hon. destruct hon as [hon [hquot]]. destruct hon as [hbody' [s [hty _]]].
    cbn in hbody', hty.
    destruct (realized_sound_in _ _ (cst_universes cb) _ IH wfr eq_refl) as [snd _].
    destruct (snd [] _ _ hty) as [hwty [_ hhd]].
    have noq : cst_quot cb = None.
    { destruct (cst_quot cb) as [k|] eqn:hk; [|reflexivity].
      destruct (quot_decl_info _ _ _ _ hquot hk) as [_ [hs _]]. cbn in hs. discriminate. }
    destruct (cst_body cb) as [b|] eqn:hb; cbn in hbody'; [|elim (haf0 noq); reflexivity].
    destruct (snd [] _ _ hbody') as [hwb [hsem]].
    split; [exact hud|]. split; [exact hwty|]. split; [intros b' e; rewrite hb in e; injection e as <-; exact hwb|].
    split; [intros k hk; rewrite noq in hk; discriminate|].
    split; [constructor; intros hk; rewrite noq in hk; discriminate|].
    constructor. intros v hv. unfold const_val. rewrite hb. exact (hsem v (fun _ => ∅) hv ttS).
  - move/andP: hok => [hblk hok]. specialize (IH haf1 hok).
    destruct (plain_blockb kn md) eqn:hp.
    + destruct (proj1 (plain_blockb_spec kn md) hp) as [hsup hpl].
      exact (G.realized_cons_block univs Retroknowledge.empty kn md rest _ wfr hfresh IH hud hon hsup hpl).
    + exact (nested_cons_checked univs Retroknowledge.empty rest kn md _ wfr hfresh IH hud hon hblk).
Qed.
End ModelNestedEnv.
