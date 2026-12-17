(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SetModel Require Import SetLogic SetTheory ConsistencySpec ModelAxioms NestedDirectConsistency.
From MetaRocq.SetModel Require Import GuardInst PositivityInst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.

(** * Direct consistency for ordinary and nested mutual inductives

    [direct_okb] accepts every [only_supported] environment. The original
    statements in [Consistency.v] specialize the proofs below via this
    implication. Both use the same model and safe-axiom interpretation. *)

(** An environment without axioms has only safe axioms. *)
Lemma axiom_free_safe_axioms_decls em ac (Σ : global_env) :
  axiom_free Σ -> safe_axioms_decls em ac Σ.(declarations).
Proof.
  destruct Σ as [univs decls retro]; unfold axiom_free; cbn.
  induction 1 as [|[kn [cb|mdecl]] decls hd _ IH]; cbn in *; [exact I| |exact IH].
  split; [intros e q; exfalso; exact (hd q e)|exact IH].
Qed.

Module ConsistencyDirectCore (Z : IZFU) (C : ChoiceOp Z).
Import Z.
Module Import M := NestedDirectConsistency.NestedDirectConsistencyCore Z C.
Import L.

Lemma direct_model_safe {cf : checker_flags} em ac (hem : em = true -> em_hyp) (hac : ac = true -> ac_hyp)
    (Σ : global_env) :
  Σ.(retroknowledge) = Retroknowledge.empty ->
  wf Σ -> direct_okb Σ = true -> safe_axioms_decls em ac Σ.(declarations) ->
  env_model Σ.
Proof.
  intros hretro hwf hok hsa.
  refine (direct_model_ax (fun rest T => safe_axiom_type em ac rest T) Σ hretro _ hwf hok (safe_axioms_ok _ _ _ hsa)).
  intros Σr φ T s hm wfr hT hty. exact (safe_axiom_ok Σr hm wfr em ac hem hac φ T s hT hty).
Qed.

Lemma direct_consistency_gen {cf : checker_flags} em ac (hem : em = true -> em_hyp) (hac : ac = true -> ac_hyp)
    (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  wf_ext Σ -> direct_okb Σ.1 = true -> safe_axioms_decls em ac Σ.1.(declarations) ->
  Sort.is_propositional s = true ->
  Σ ⨾ [] ⊢ t : tProd na (Sort.super s) s (tSort s) (tRel 0) -> False.
Proof.
  intros hretro.
  destruct Σ as [Σ1 φ].
  intros [hwf hud] hok hna hs ht. cbn in *.
  pose proof (direct_model_safe em ac hem hac Σ1 hretro hwf hok hna) as hm.
  destruct (sound_in _ φ _ hm hwf eq_refl) as [snd _].
  destruct (snd [] _ _ ht) as [_ [hsem]].
  destruct hud as [[_ [_ [v hv]]]].
  pose proof (hsem v (fun _ => ∅) hv ttS) as h. cbn in h. rw hs in h.
  assert (hempty : ∅ ∈ interp_sort v s).
  { rw interp_sort_prop; [exact hs|]. apply empty_in_power. }
  pose proof (propPi_app _ _ _ ∅ h hempty) as hcontra. cbn in hcontra.
  destruct (ZFinempty _ hcontra).
Qed.

Lemma direct_empty_inductive_gen {cf : checker_flags} em ac (hem : em = true -> em_hyp) (hac : ac = true -> ac_hyp)
    (Σ : global_env_ext) ind u args t mdecl idecl :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  wf_ext Σ -> direct_okb Σ.1 = true -> safe_axioms_decls em ac Σ.1.(declarations) ->
  declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  Σ ⨾ [] ⊢ t : tInd ind u args -> False.
Proof.
  intros hretro.
  destruct Σ as [Σ1 φ].
  intros [hwf hud] hok hna hd hc ht. cbn in *.
  pose proof (direct_model_safe em ac hem hac Σ1 hretro hwf hok hna) as hm.
  destruct (sound_in _ φ _ hm hwf eq_refl) as [snd _].
  destruct (snd [] _ _ ht) as [_ [hsem]].
  destruct hud as [[_ [_ [v hv]]]].
  enough (hF : FalseS) by destruct hF.
  pose proof (hsem v (fun _ => ∅) hv ttS) as h. cbn in h.
  destruct (em_noctors _ hm ind mdecl idecl u v _ _ hd hc h) as [hF]. exact hF.
Qed.

End ConsistencyDirectCore.

(** With safe axioms, no excluded middle and no choice. *)
Module ConsistencyDirectAxioms (Z : IZFU).
Module ZC := NoChoice Z.
Module Import C := ConsistencyDirectCore Z ZC.

Definition no_em : false = true -> M.em_hyp := fun e => match diff_false_true e with end.
Definition no_ac : false = true -> M.ac_hyp := fun e => match diff_false_true e with end.

Definition direct_sprop_consistency Σ na t hretro hwf hok hna ht :=
  @direct_consistency_gen sprop_checker_flags false false no_em no_ac Σ na sSProp t hretro hwf hok hna eq_refl ht.

Definition direct_prop_consistency Σ na t hretro hwf hok hna ht :=
  @direct_consistency_gen prop_checker_flags false false no_em no_ac Σ na sProp t hretro hwf hok hna eq_refl ht.

Definition direct_empty_inductive {cf : checker_flags} Σ ind u args t mdecl idecl :=
  @direct_empty_inductive_gen cf false false no_em no_ac Σ ind u args t mdecl idecl.

End ConsistencyDirectAxioms.

(** Without axioms. *)
Module ConsistencyDirect (Z : IZFU).
Module A := ConsistencyDirectAxioms Z.

Definition direct_sprop_consistency Σ na t hretro hwf hok haf :=
  A.direct_sprop_consistency Σ na t hretro hwf hok (axiom_free_safe_axioms_decls false false Σ.1 haf).

Definition direct_prop_consistency Σ na t hretro hwf hok haf :=
  A.direct_prop_consistency Σ na t hretro hwf hok (axiom_free_safe_axioms_decls false false Σ.1 haf).

Definition direct_empty_inductive {cf : checker_flags} Σ ind u args t mdecl idecl hretro hwf hok haf :=
  @A.direct_empty_inductive cf Σ ind u args t mdecl idecl hretro hwf hok (axiom_free_safe_axioms_decls false false Σ.1 haf).

End ConsistencyDirect.

(** In a model of [IZFU_EM], with excluded middle among the axioms. *)
Module ConsistencyDirectEM (Z : IZFU_EM).
Module ZC := NoChoice Z.
Module Import C := ConsistencyDirectCore Z ZC.

Definition no_ac : false = true -> M.ac_hyp := fun e => match diff_false_true e with end.

Definition direct_sprop_consistency Σ na t hretro hwf hok hna ht :=
  @direct_consistency_gen sprop_checker_flags true false (fun _ => Z.ZFem) no_ac Σ na sSProp t hretro hwf hok hna eq_refl ht.

Definition direct_prop_consistency Σ na t hretro hwf hok hna ht :=
  @direct_consistency_gen prop_checker_flags true false (fun _ => Z.ZFem) no_ac Σ na sProp t hretro hwf hok hna eq_refl ht.

Definition direct_empty_inductive {cf : checker_flags} Σ ind u args t mdecl idecl :=
  @direct_empty_inductive_gen cf true false (fun _ => Z.ZFem) no_ac Σ ind u args t mdecl idecl.

End ConsistencyDirectEM.

(** In a model of [IZFU_AC], with excluded middle and the axiom of choice
    among the axioms. *)
Module ConsistencyDirectAC (Z : IZFU_AC).
Module ZC := ChoiceOf Z.
Module Import C := ConsistencyDirectCore Z ZC.

Definition direct_sprop_consistency Σ na t hretro hwf hok hna ht :=
  @direct_consistency_gen sprop_checker_flags true true (fun _ => Z.ZFem) (fun _ => Z.ZFchoice_spec)
    Σ na sSProp t hretro hwf hok hna eq_refl ht.

Definition direct_prop_consistency Σ na t hretro hwf hok hna ht :=
  @direct_consistency_gen prop_checker_flags true true (fun _ => Z.ZFem) (fun _ => Z.ZFchoice_spec)
    Σ na sProp t hretro hwf hok hna eq_refl ht.

Definition direct_empty_inductive {cf : checker_flags} Σ ind u args t mdecl idecl :=
  @direct_empty_inductive_gen cf true true (fun _ => Z.ZFem) (fun _ => Z.ZFchoice_spec) Σ ind u args t mdecl idecl.

End ConsistencyDirectAC.
