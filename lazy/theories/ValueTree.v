(* Distributed under the terms of the MIT license. *)
(** * ValueTree.v — the eager engine's ops as the fuel-free bodies (WP-U7c)

    The op bodies of [VGTree] serve both engines (they dispatch on
    [pp_delta]); an eager program ([ValueInstance.vprog]) is a [VGInstance]
    program at δ on whose δ-on table is its table ([to_vg]; [strip_lazy
    (to_vg P) = strip_eager P] by computation), and the eager ops are the
    [VG] ops there ([vwhnfc_to_vg], [vapply_to_vg], [vplug_to_vg],
    [vload_to_vg]).  Hence every eager equality is literal at every depth
    ([whnf], [apply], [plug], [unfold1] = [Some None]) and
    at the load fuel [N >= 3] ([load], WP-U7e: for a defined answer of the
    tree, [load_some_eager]); no shift on the eager side. *)
From Stdlib Require Import List Arith Lia.
From MetaRocq.Utils Require Import utils.
From IL2 Require IL ILRed ILMachine ILLazyMachine.
From MetaRocq.Lazy Require LazyFront LazyEngine ValueSpec ValueOrigin VGInstance ValueInstance
  VGWhnf VGOps VGSteps ValueWhnf ValueOps ValueSteps.
From MetaRocq.Lazy Require Import PartialLazy PartialLazyFuel ValueCall VGTree.
Import ListNotations.

Set Default Goal Selector "!".

(** ** The eager program as a [VGInstance] program at δ on *)

Definition to_vg (P : ValueInstance.vprog) : VGInstance.vprog :=
  VGInstance.mkvprog' (ValueInstance.vp_P P) (ValueInstance.vp_decls P) (ValueInstance.vp_ctx P)
    (ValueInstance.vp_fuel P) (ValueInstance.vp_goal P) true
    (ValueInstance.vp_G P) (ValueInstance.vp_G_eq P) (ValueInstance.vp_G P) (ValueInstance.vp_G_eq P)
    (ValueInstance.vp_dc P) (ValueInstance.vp_dc_eq P).

Lemma strip_to_vg P : strip_lazy (to_vg P) = strip_eager P.
Proof. reflexivity. Qed.

Lemma vwhnfc_to_vg n P v : ValueWhnf.vwhnfc n P v = VGWhnf.vwhnfc n (to_vg P) v.
Proof.
  unfold ValueWhnf.vwhnfc, VGWhnf.vwhnfc, ValueInstance.vwhnf', VGInstance.vwhnf'.
  reflexivity.
Qed.

Lemma vapply_to_vg n P v vs : ValueOps.vapply n P v vs = VGOps.vapply n (to_vg P) v vs.
Proof. reflexivity. Qed.

Lemma vplug_to_vg n P K h : ValueSteps.vplug n P K h = VGSteps.vplug n (to_vg P) K h.
Proof.
  induction K as [|Fr K IH] in h |- *; [reflexivity|]. cbn [ValueSteps.vplug VGSteps.vplug].
  replace (ValueSteps.plug_frame n P Fr h) with (VGSteps.plug_frame n (to_vg P) Fr h) by reflexivity.
  destruct (ILLazyMachine.is_bot _); [reflexivity|apply IH].
Qed.

Lemma vload_to_vg N decls Γ ts :
  option_map (fun p => (strip_eager (fst p), snd p)) (ValueInstance.vload N decls Γ ts) =
  option_map (fun p => (strip_lazy (fst p), snd p)) (VGInstance.vload true N decls Γ ts).
Proof.
  unfold ValueInstance.vload, VGInstance.vload.
  destruct (LazyEngine.reduce_front N decls Γ _); reflexivity.
Qed.

(** ** The eager equalities *)

Section Eq.
Variables (evb : evbody_t) (f : forall c : ecall, lorec ecall eresult (eresult c)).
Hypothesis Hf_ev : forall F mr c, f (Cev F mr c) = evb F mr c.
Hypothesis Hf_whnf : forall P v, f (Cwhnf P v) = whnf_body P v.
Hypothesis Hf_apply : forall P v vs, f (Capply P v vs) = apply_body evb P v vs.
Hypothesis Hf_plug : forall P K h, f (Cplug P K h) = plug_body evb P K h.
Hypothesis Hf_load : forall delta decls Γ ts, f (Cload delta decls Γ ts) = load_body delta decls Γ ts.
Hypothesis Hf_dc : forall decls P0 F mr G q, f (Cdc decls P0 F mr G q) = dc_body decls P0 F mr G q.
Hypothesis Hf_unfold1 : forall P v, f (Cunfold1 P v) = unfold1_body evb P v.
Hypothesis Hev_eval : forall top n F mr G t env args,
  f_depth f ebot top n (Cev F mr (Eeval G t env args)) = ILLazyMachine.eval F mr ILLazyMachine.gr_none ILLazyMachine.hk_none n G t env args.
Hypothesis Hev_apply : forall top n F mr G v args,
  f_depth f ebot top n (Cev F mr (Eapply G v args)) = ILLazyMachine.apply F mr ILLazyMachine.gr_none ILLazyMachine.hk_none n G v args.
Hypothesis Hev_geval : forall top n F mr G gcode g,
  f_depth f ebot top n (Cev F mr (Egeval G gcode g)) =
  ILLazyMachine.eval F mr ILLazyMachine.gr_none ILLazyMachine.hk_none (pred n) G (gcode g) [] [].

Theorem whnf_fuel_eager N n P v : ValueInstance.vp_fuel P = N ->
  f_fuel f ebot N n (Cwhnf (strip_eager P) v) = ValueWhnf.vwhnfc n P v.
Proof.
  intros HN. rewrite <- strip_to_vg, vwhnfc_to_vg.
  eapply whnf_fuel_lazy; eassumption.
Qed.

Theorem apply_fuel_eager N n P v vs : f_fuel f ebot N n (Capply (strip_eager P) v vs) = ValueOps.vapply n P v vs.
Proof.
  rewrite <- strip_to_vg, vapply_to_vg.
  eapply apply_fuel_lazy; eassumption.
Qed.

Theorem plug_fuel_eager N n P K h : f_fuel f ebot N n (Cplug (strip_eager P) K h) = ValueSteps.vplug n P K h.
Proof.
  rewrite <- strip_to_vg, vplug_to_vg.
  eapply plug_fuel_lazy; eassumption.
Qed.

Theorem unfold1_fuel_eager N n P v : f_fuel f ebot N n (Cunfold1 (strip_eager P) v) = ValueWhnf.vunfold1c n P v.
Proof.
  destruct n as [|n]; [reflexivity|]. unfold f_fuel. cbn [f_depth]. rewrite Hf_unfold1. reflexivity.
Qed.

Theorem load_some_eager N decls Γ ts r : 3 <= N ->
  f_fuel f ebot N N (Cload true decls Γ ts) = Some r ->
  option_map (fun p => (strip_eager (fst p), snd p)) (ValueInstance.vload N decls Γ ts) = Some r.
Proof.
  intros HN E. rewrite vload_to_vg.
  eapply load_some_lazy; eassumption.
Qed.

End Eq.
