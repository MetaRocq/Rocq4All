(* Distributed under the terms of the MIT license. *)
(** * M6 (B3b): transfer of the source constructor fields to the compiled target

    A nested source block [md] named [kn], declared after [rest], is read by
    [nested_step g0 kn tg mt] through its MVP compilation
    [mt := mvp_compile rest kn tg md], installed as [(tg, mt) :: rest] and
    read by [block_step g0 tg mt] (B2, [nested_target_step]).  This file
    proves that a source constructor field and the corresponding compiled
    field denote the same set:

    - fixed fields are renamed ([GR.nested_step_interp_renamed]);
    - a container occurrence [tInd (C,b) [] args] is compiled to a reference
      to the copy [o + base + b] of the target; both denote the container
      read at the occurrence arguments ([GR.nested_compiled_block_realization],
      certificate [mvp_compile_copies_certb]).

    The transfer is stated for monomorphic source blocks whose nested
    occurrences carry the empty instance, under the decidable
    [mvp_transfer_okb] (see "MVP restriction" in NESTED_MODEL_HANDOFF.md). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICInductiveRenaming PCUICInductiveRenamingFacts PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SetTheory SetLogic SupportedNestedSpec NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import ModelNestedContainerRealization ModelNestedBlockRealization.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpTarget ModelNestedMvpCorr ModelGenericBlockRealization.

Module ModelNestedSourceTransfer (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedMvpCorr.ModelNestedMvpCorr Z C.
Import L.
Set Default Goal Selector "!".

(** The decidable transfer restriction: the occurrence certificates of
    [mvp_compile_copies_certb], a monomorphic source block, and nested
    occurrences at the empty instance. *)
Definition mvp_transfer_okb (rest : global_declarations) kn tg md : bool :=
  mvp_occurrences_okb rest kn tg md && mvp_monomorphicb md &&
  forallb (fun k : mvp_key => is_nil k.1.2) (mvp_keys rest kn tg md).


Module ST.

Lemma map_eqS {A} (f h : A -> ZFSet) (l : list A) :
  (forall a, In a l -> f a ≡ h a) -> map f l ≡ map h l.
Proof.
  induction l as [|a l IH]; cbn; intros e; [reflexivity|].
  refine (transpS (fun x => f a :: map f l ≡ x :: map h l) (e a (or_introl eq_refl)) _).
  exact (transpS (fun y => f a :: map f l ≡ f a :: y) (IH (fun b hb => e b (or_intror hb))) (eqS_refl _)).
Qed.

Lemma wfm_container_args P n : forallb (wfm P n) (container_args n 0).
Proof.
  unfold container_args. apply forallb_forall. intros x hx. apply in_map_iff in hx as [p [<- hp]].
  apply in_seq in hp. cbn. apply Nat.ltb_lt. lia.
Qed.

(** Lowering a term that does not mention the [q] innermost locals. *)
Lemma interp_lower g v γ q b : noccur_between 0 q b ->
  interp g v γ b ≡ interp g v (fun i => γ (q + i)) (mvp_lower q b).
Proof.
  intros hb. unfold mvp_lower. apply sym. refine (trans (interp_subst g v _ 0 b _) _).
  apply (interp_noccur g v b (fun i => i <? q)).
  - intros k hk. apply Nat.ltb_lt in hk. apply (noccur_between_sub b 0 q k 1 hb); lia.
  - intros i hi. apply Nat.ltb_ge in hi. unfold subst_env.
    destruct (Nat.ltb_spec i 0); [lia|].
    rw List.repeat_length Nat.sub_0_r.
    destruct (Nat.ltb_spec i q); [lia|].
    now replace (q + (i - q)) with i by lia.
Qed.

Lemma mvp_lower_rename f q a : mvp_lower q (nested_map_names f a) = nested_map_names f (mvp_lower q a).
Proof. by rw /mvp_lower nested_map_names_subst map_repeat. Qed.

Lemma Forall2_in_left {A B} (P : A -> B -> Prop) l l' x : Forall2 P l l' -> In x l -> exists y, P x y.
Proof. induction 1; cbn; [easy|]. intros [<-|h]; [now eexists|now apply IHForall2]. Qed.

Section Container.
Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn tg : kername) (md : mutual_inductive_body) (g0 : genv).
Let mt := mvp_compile rest kn tg md.
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let gt := block_step g0 tg mt.
Let gs := nested_step g0 kn tg mt.
Context (wft : wf Σt) (modeled : realized_env_model Σt gt) (ne : kn <> tg) (ftg : fresh_global tg rest)
  (sht : forall sel, block_shape tg mt sel) (transfer : mvp_transfer_okb rest kn tg md)
  (copy : mvp_copy_okb rest kn tg md)
  φ v (valid : satisfies v (global_ext_constraints (Σt, φ))).
Let w := subst_instance_valuation [] v.
Let np := #|md.(ind_params)|.

Lemma declared_target : declared_minductive Σt tg mt.
Proof. rw /declared_minductive /lookup_env /=. now left. Qed.

Lemma declared_rest C cmd : lookup_global rest C = Some (InductiveDecl cmd) -> declared_minductive Σt C cmd.
Proof.
  intros hl. rw /declared_minductive /lookup_env /=. right.
  exact (lookup_global_Some_if_In _ _ _ hl).
Qed.

Lemma target_npars : mt.(ind_npars) = np.
Proof. by rw /mt /= /mvp_params List.length_rev length_map. Qed.

Lemma source_mono : md.(ind_universes) = Monomorphic_ctx.
Proof. move: transfer => /andP [/andP [_ /mvp_monomorphicb_spec h] _]. exact h. Qed.

Lemma target_instance : consistent_instance_ext (Σt, φ) mt.(ind_universes) [].
Proof. cbn. rw source_mono. reflexivity. Qed.

Lemma source_instance : consistent_instance_ext (Σt, φ) md.(ind_universes) [].
Proof. rw source_mono. reflexivity. Qed.

(** A container occurrence denotes the copy it is compiled to. *)
Theorem container_field_transfer q t ind k Bs γ :
  mvp_occurrence rest kn tg q t = Some (ind, k) -> In k (mvp_keys rest kn tg md) ->
  noccur_between 0 q t -> no_ind_occ tg t ->
  #|Bs| = np -> pars_fit gt mt w Bs -> (forall i, γ (q + i) ≡ penv gt w mt Bs i) ->
  interp gs w γ t ≡
  interp gt w γ (nested_field_target tg (mvp_instance md) #|mvp_originals rest kn tg md|
    (mvp_original_field rest kn tg md q t)).
Proof.
  intros hocc hin hno htg hl fit hγ.
  rw /mvp_original_field hocc.
  move: hocc. rw /mvp_occurrence. destruct (nested_occ rest kn t) eqn:hn; [|discriminate].
  destruct t; try discriminate.
  intros heq; injection heq; clear heq; intros hk hind; subst ind k.
  destruct ind0 as [C b]. cbn [inductive_mind inductive_ind fst snd] in *.
  set k2 := map (fun a => nested_map_names (mvp_rename kn tg) (mvp_lower q a)) args.
  assert (hfacts : exists cdecl body, negb (C == kn) /\
      lookup_global rest C = Some (InductiveDecl cdecl) /\ nth_error (ind_bodies cdecl) b = Some body /\
      nested_container cdecl #|args|).
  { move: (hn). rw /nested_occ /=. move=> /andP [hneq].
    destruct (lookup_global rest C) as [[|cdecl]|] eqn:hlk; try discriminate.
    destruct (nth_error (ind_bodies cdecl) b) as [body|] eqn:hb; [|discriminate].
    move=> /andP [hcont _]. now exists cdecl, body. }
  destruct hfacts as (cdecl & body & hneq & hlk & hb & hcont).
  assert (hfacts : ind_npars cdecl = #|args| /\ #|ind_params cdecl| = #|args| /\
      forallb is_assumption (ind_params cdecl)).
  { move: (hcont) => /andP [/andP [/andP [/andP [/Nat.eqb_eq hnp _] /Nat.eqb_eq hpl] hass] _]. easy. }
  destruct hfacts as [hnp [hpl hass]].
  have hui : ui = [].
  { move: transfer => /andP [_ /forallb_forall h]. move: (h _ hin). cbn. by destruct ui. }
  subst ui.
  have hcmd : mvp_container rest (C, [], k2) = Some cdecl by rw /mvp_container /= hlk.
  have hocc : mvp_occurrences_okb rest kn tg md by move: transfer => /andP [/andP [h _] _].
  destruct (mvp_compile_copies_certb rest kn tg md hocc _ hin) as (cmd & hc & cert).
  rw hcmd in hc. injection hc as <-.
  destruct (proj1 (mvp_copy_okb_spec rest kn tg md) copy _ _ hin hcmd) as (cmono & hargs & _ & _).
  cbn [fst snd] in cert, hargs.
  have shc : block_shape C cdecl xpredT.
  { apply nested_container_block_shape. by rw hnp. }
  have hlen : #|k2| = ind_npars cdecl by rw /k2 length_map.
  have count : #|ind_params cdecl| = ind_npars cdecl by lia.
  have instc : consistent_instance_ext (Σt, φ) (ind_universes cdecl) [] by rw cmono.
  set As := map (interp gt w (penv gt w mt Bs)) k2.
  have hpars := GR.nested_copy_parameters_of_args gt cdecl mt [] v k2 Bs (bs_parameters _ _ _ shc) count hlen.
  have hAs : #|As| = ind_npars cdecl by rw /As length_map.
  have hok2 : mvp_args_okb tg md (C, [], k2) cdecl by apply/mvp_args_okb_spec.
  pose proof (GR.mvp_copy_pars_fit Σt wft gt modeled rest kn tg md ne (sht xpredT) declared_target φ []
      source_instance v valid (C, [], k2) cdecl Bs count hass hok2 hl fit) as fitA.
  set J := #|ind_bodies md| + (mvp_base rest kn tg md (C, [], k2) + b).
  have hnth : nth_error (mvp_copy_indices rest kn tg md (C, [], k2) cdecl) b = Some J.
  { rw /mvp_copy_indices nth_error_map nth_error_seq.
    have := nth_error_Some_length hb. destruct (Nat.ltb_spec b #|ind_bodies cdecl|); [|lia]. cbn. intros _. f_equal. rw /J. lia. }
  have e4 := GR.nested_compiled_block_realization Σt gt modeled C cdecl xpredT shc (declared_rest C cdecl hlk)
    tg mt (mvp_target_selection md) (sht _) declared_target φ v valid [] instc target_instance
    _ k2 As Bs hlen hpars b J cert hAs fitA (eq_trans hl (eq_sym target_npars)) fit hnth.
  unfold GR.block_original in e4.
  have hok := rm_ok _ _ modeled.
  assert (e3 : forall ind l, g_ind gt ind [] w l ≡ g_ind gt ind [] v l).
  { intros ind l. destruct hok as [_ [hi _]].
    exact (sym (hi ind [] [] v w l (inst_agree_subst_instance [] [] v))). }
  assert (eA : map (interp gt w γ) (map (nested_map_names (mvp_rename kn tg)) args) ≡ As).
  { rw /As /k2 !map_map. apply ST.map_eqS. intros a ha.
    have hnoa : noccur_between 0 q (nested_map_names (mvp_rename kn tg) a).
    { rw noccur_between_nested_map_names. move: hno => /= /forallb_forall h. exact (h _ ha). }
    refine (trans (ST.interp_lower gt w γ q _ hnoa) _). rw ST.mvp_lower_rename.
    have hx : In (nested_map_names (mvp_rename kn tg) (mvp_lower q a)) k2 by (apply in_map_iff; eexists; split; [reflexivity|exact ha]).
    destruct (ST.Forall2_in_left _ _ _ _ hargs hx) as (p & j & body' & hxe & _ & _).
    rw hxe. apply (interp_closed _ _ np _ _ _ xpredT).
    - cbn. exact (ST.wfm_container_args xpredT np).
    - intros n _. exact (hγ n). }
  assert (e6 : map (interp gt w γ) (mvp_params_at np q) ≡ Bs).
  { have := GR.block_args_interp gt tg mt xpredT (sht _) [] v γ Bs q (eq_trans hl (eq_sym target_npars)) hγ.
    rw target_npars. exact. }
  refine (trans (GR.nested_step_interp_renamed g0 kn tg mt w γ _ htg) _).
  have hrn : mvp_rename kn tg C = C.
  { rw /mvp_rename. move: hneq. by case: eqb_spec. }
  have hinst : mvp_instance md = [] by rw /mvp_instance source_mono.
  cbn [nested_map_names nested_field_target nested_map_inductive interp].
  have hmi : nested_map_inductive (mvp_rename kn tg) (mkInd C b) = mkInd C b by rw /nested_map_inductive /= hrn.
  rw hmi hinst app_nil_r mvp_originals_length.
  refine (trans (fequal (g_ind gt (mkInd C b) [] w) eA) _).
  refine (trans (e3 _ _) _). refine (trans (sym e4) _). refine (trans (sym (e3 _ _)) _).
  exact (fequal (g_ind gt _ [] w) (sym e6)).
Qed.

(** Every source field denotes its compiled target field. *)
Theorem field_transfer q t Bs γ :
  noccur_between 0 q t -> no_ind_occ tg t ->
  (forall ind k, mvp_occurrence rest kn tg q t = Some (ind, k) -> In k (mvp_keys rest kn tg md)) ->
  #|Bs| = np -> pars_fit gt mt w Bs -> (forall i, γ (q + i) ≡ penv gt w mt Bs i) ->
  interp gs w γ t ≡
  interp gt w γ (nested_field_target tg (mvp_instance md) #|mvp_originals rest kn tg md|
    (mvp_original_field rest kn tg md q t)).
Proof.
  intros hno htg hkeys hl fit hγ.
  destruct (mvp_occurrence rest kn tg q t) as [[ind k]|] eqn:hocc.
  - exact (container_field_transfer q t ind k Bs γ hocc (hkeys _ _ eq_refl) hno htg hl fit hγ).
  - rw /mvp_original_field hocc mvp_view_of_term_target.
    exact (GR.nested_step_interp_renamed g0 kn tg mt w γ t htg).
Qed.

(** The constructor telescopes agree field by field. *)
Theorem tset_fields_transfer q L res Bs γ :
  (forall i d, nth_error L i = Some d ->
     decl_body d = None /\ noccur_between 0 (q + i) (decl_type d) /\ no_ind_occ tg (decl_type d) /\
     (forall ind k, mvp_occurrence rest kn tg (q + i) (decl_type d) = Some (ind, k) ->
        In k (mvp_keys rest kn tg md))) ->
  #|Bs| = np -> pars_fit gt mt w Bs -> (forall i, γ (q + i) ≡ penv gt w mt Bs i) ->
  tset gs w L γ ≡
  tset gt w (nested_constructor_fields tg (mvp_instance md) #|mvp_originals rest kn tg md|
    (mvp_fields (mvp_original_field rest kn tg md) q L res)) γ.
Proof.
  induction L as [|d L IH] in q, γ |- *; intros hf hl fit hγ; [reflexivity|].
  assert (hd : decl_body d = None /\ noccur_between 0 q (decl_type d) /\ no_ind_occ tg (decl_type d) /\
     (forall ind k, mvp_occurrence rest kn tg q (decl_type d) = Some (ind, k) -> In k (mvp_keys rest kn tg md))).
  { have h := hf 0 d eq_refl. now rw Nat.add_0_r in h. }
  destruct hd as (hb & hno & htg & hkeys).
  cbn [tset mvp_fields nested_constructor_fields vass decl_body]. rw hb.
  refine (fequal ZFunion _). apply repl_ext.
  - exact (field_transfer q _ Bs γ hno htg hkeys hl fit hγ).
  - intros a _. apply repl_ext; [|intros e _; reflexivity].
    apply IH; [|exact hl|exact fit|intros i; exact (hγ i)].
    intros i d' hi. have h := hf (S i) d' hi. now rw -plus_n_Sm in h.
Qed.
End Container.
End ST.
End ModelNestedSourceTransfer.
