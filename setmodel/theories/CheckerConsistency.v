(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelBlocks ConsistencySpec
  CheckerConsistencySpec.

(** * Consistency of well-formed global environments

    [Consistency.v] is about closed terms typed in a well-formed extended
    environment [wf_ext Σ].  What a checker accepts is a global environment
    [wf Σ], and a proof of [False] in it is a declared constant, typed in the
    declarations before it.  Here: no constant of a well-formed environment
    with supported inductive types and no axioms has type [forall P : s, P]
    for a propositional sort [s] (in either checker mode), or a declared
    inductive type without constructors. *)

(** ** The declarations before a declaration *)

Lemma on_global_decls_split {cf : checker_flags} univs retro pre kn d decls' :
  on_global_decls (lift_typing typing) univs retro (pre ++ (kn, d) :: decls') ->
  on_global_decls (lift_typing typing) univs retro decls' ×
  on_global_decls_data (lift_typing typing) univs retro decls' kn d.
Proof.
  induction pre as [|[kn' d'] pre IH]; cbn; intros h; inversion h; subst; [split; assumption|].
  exact (IH X).
Qed.

Lemma only_supported_suffix univs retro pre d decls :
  only_supported (mk_global_env univs (pre ++ d :: decls) retro) ->
  only_supported (mk_global_env univs decls retro).
Proof. unfold only_supported; cbn. intros h. apply Forall_app in h as [_ h]. now inversion h. Qed.

Lemma no_axioms_suffix univs retro pre d decls :
  no_axioms (mk_global_env univs (pre ++ d :: decls) retro) ->
  no_axioms (mk_global_env univs decls retro).
Proof. unfold no_axioms; cbn. intros h. apply Forall_app in h as [_ h]. now inversion h. Qed.

(** A declared constant of a well-formed environment without axioms has a
    body, typed at its type in the extended environment of the declarations
    before it, which inherit the side conditions. *)
Lemma wf_constant_prefix {cf : checker_flags} (Σ : global_env) kn cb :
  wf Σ -> only_supported Σ -> no_axioms Σ -> In (kn, ConstantDecl cb) Σ.(declarations) ->
  exists pre decls' b,
    Σ.(declarations) = pre ++ (kn, ConstantDecl cb) :: decls' /\ cb.(cst_body) = Some b /\
    let Σ' := mk_global_env Σ.(universes) decls' Σ.(retroknowledge) in
    only_supported Σ' /\ no_axioms Σ' /\
    ∥ wf_ext (Σ', cb.(cst_universes)) × (Σ', cb.(cst_universes)) ;;; [] |- b : cb.(cst_type) ∥.
Proof.
  destruct Σ as [univs decls retro]; cbn.
  intros [hu hdecls] hov hna hin.
  destruct (in_split _ _ hin) as [pre [decls' ->]].
  destruct (on_global_decls_split _ _ _ _ _ _ hdecls) as [hrest hd].
  pose proof (on_udecl_udecl _ _ _ _ _ _ hd) as hud.
  pose proof (on_global_decl_d _ _ _ _ _ _ hd) as hon. cbn in hud, hon.
  have hna' := no_axioms_suffix _ _ _ _ _ hna.
  have hbody : cb.(cst_body) <> None.
  { unfold no_axioms in hna; cbn in hna. apply Forall_app in hna as [_ hna]. now inversion hna. }
  destruct (cst_body cb) as [b|] eqn:hb; [|contradiction].
  exists pre, decls', b. split; [reflexivity|]. split; [reflexivity|]. cbn.
  split; [exact (only_supported_suffix _ _ _ _ _ hov)|]. split; [exact hna'|].
  unfold on_constant_decl in hon. destruct hon as [hbody' _]. cbn in hbody'. rw hb in hbody'.
  constructor. split; [|exact hbody']. split; [split; [exact hu|exact hrest]|exact hud].
Qed.

(** Two declarations of a name in an environment without clashes agree. *)
Lemma In_NoDup_fst_eq (decls : global_declarations) kn d d' :
  NoDup (map fst decls) -> In (kn, d) decls -> In (kn, d') decls -> d = d'.
Proof.
  intros hnd h h'.
  rw (lookup_global_Some_iff_In_NoDup _ _ _ hnd) in h.
  rw (lookup_global_Some_iff_In_NoDup _ _ _ hnd) in h'.
  congruence.
Qed.

Module CheckerConsistency (Z : IZFU) : CheckerConsistencySig.
Import Z.
Module Import M := ModelBlocks.ModelBlocks Z.
Import L.

(** [consistency_gen] at any annotations of the product: whether
    [forall P : s, P] is read as a proposition or as a set of functions,
    applying its denotation to [∅ ∈ ⟦s⟧] lands in [∅]. *)
Lemma consistency_annot {cf : checker_flags} (Σ : global_env_ext) na sA sB s t :
  wf_ext Σ -> only_supported Σ.1 -> no_axioms Σ.1 ->
  Sort.is_propositional s = true ->
  Σ ;;; [] |- t : tProd na sA sB (tSort s) (tRel 0) -> False.
Proof.
  destruct Σ as [[univs decls retro] φ].
  intros [hwf hud] hov hna hs ht.
  have hwf' := hwf. destruct hwf' as [hu hdecls].
  pose proof (env_model_wf univs retro decls hu hdecls hov hna) as hm.
  destruct (sound_in _ φ _ hm hwf eq_refl) as [snd _].
  destruct (snd [] _ _ ht) as [_ [hsem]].
  destruct hud as [_ [_ [v hv]]].
  pose proof (hsem v (fun _ => ∅) hv ttS) as h. cbn in h.
  assert (hempty : ∅ ∈ interp_sort v s).
  { rw interp_sort_prop; [exact hs|]. apply empty_in_power. }
  destruct (Sort.is_propositional sB).
  - pose proof (propPi_app _ _ _ ∅ h hempty) as hcontra. cbn in hcontra.
    destruct (ZFinempty _ hcontra).
  - pose proof (app_in_pi _ _ _ _ ∅ h hempty) as hcontra. cbn in hcontra.
    destruct (ZFinempty _ hcontra).
Qed.

(** An inductive type that is not declared denotes [∅]. *)
Lemma g_ind_undeclared (decls : global_declarations) ind u v args :
  lookup_global decls ind.(inductive_mind) = None ->
  (genv_of decls).(g_ind) ind u v args = ∅.
Proof.
  induction decls as [|[kn [cb|mdecl]] rest IH]; cbn; [reflexivity|..].
  - destruct (eqb_spec ind.(inductive_mind) kn); [discriminate|exact IH].
  - unfold ind_of. destruct (eqb_spec ind.(inductive_mind) kn); [discriminate|exact IH].
Qed.

Theorem wf_env_no_forall_P_P {cf : checker_flags} (Σ : global_env) :
  wf Σ -> only_supported Σ -> no_axioms Σ ->
  forall kn cb na sA sB s, In (kn, ConstantDecl cb) Σ.(declarations) ->
  Sort.is_propositional s = true ->
  cb.(cst_type) = tProd na sA sB (tSort s) (tRel 0) -> False.
Proof.
  intros hwf hov hna kn cb na sA sB s hin hs hty.
  destruct (wf_constant_prefix Σ kn cb hwf hov hna hin) as (pre & decls' & b & _ & _ & hov' & hna' & [[hwf' hb]]).
  rw hty in hb.
  exact (consistency_annot _ na sA sB s b hwf' hov' hna' hs hb).
Qed.

Theorem wf_env_no_empty_constant {cf : checker_flags} (Σ : global_env) :
  wf Σ -> only_supported Σ -> no_axioms Σ ->
  forall kn cb ind u args mdecl idecl, In (kn, ConstantDecl cb) Σ.(declarations) ->
  declared_inductive Σ ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  cb.(cst_type) = tInd ind u args -> False.
Proof.
  intros hwf hov hna kn cb ind u args mdecl idecl hin hdecl hc hty.
  destruct (wf_constant_prefix Σ kn cb hwf hov hna hin)
    as (pre & decls' & b & hsplit & _ & hov' & hna' & [[hwf' hb]]).
  rw hty in hb.
  destruct hwf' as [hwf' hud]. have hwf'' := hwf'. destruct hwf'' as [hu hdecls].
  pose proof (env_model_wf _ _ decls' hu hdecls hov' hna') as hm.
  destruct (sound_in _ cb.(cst_universes) _ hm hwf' eq_refl) as [snd _].
  destruct (snd [] _ _ hb) as [_ [hsem]].
  destruct hud as [_ [_ [v hv]]].
  enough (hF : FalseS) by destruct hF.
  pose proof (hsem v (fun _ => ∅) hv ttS) as h. cbn in h.
  destruct (lookup_global decls' ind.(inductive_mind)) as [d0|] eqn:hl.
  - (* declared before the constant: the same block, by freshness *)
    have hnd : NoDup (map fst Σ.(declarations)) by exact (NoDup_on_global_decls _ _ _ _ hwf.2).
    have hin0 : In (ind.(inductive_mind), d0) decls' by exact (lookup_global_Some_if_In _ _ _ hl).
    have hin0' : In (ind.(inductive_mind), d0) Σ.(declarations)
      by (rw hsplit; apply in_or_app; right; right; exact hin0).
    have e : d0 = InductiveDecl mdecl by exact (In_NoDup_fst_eq _ _ _ _ hnd hin0' (proj1 hdecl)).
    subst d0.
    have hdecl' : declared_inductive (mk_global_env Σ.(universes) decls' Σ.(retroknowledge)) ind mdecl idecl
      by (split; [exact hin0|exact (proj2 hdecl)]).
    destruct (em_noctors _ hm ind mdecl idecl _ v _ _ hdecl' hc h) as [hF]. exact hF.
  - rw (g_ind_undeclared _ ind _ v _ hl) in h. destruct (ZFinempty _ h).
Qed.

End CheckerConsistency.
