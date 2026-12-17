(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ConsistencySpec TypedNames NestedDirectConsistency.

Set Default Goal Selector "!".

(** * The registration check [cont_okbA] follows from typing (item E3 of R311)

    [cont_okbA alt xo decls] asks, at every declaration [kn], that the
    containers registered by the declarations after it are fresh for [kn]
    ([ce_freshb]): their name is not [kn] and the domains of their family
    parameter pass [wfm] for the names other than [kn].  In a well-formed
    environment the name is fresh, and the domains come from the typed
    parameters of a block declared before [kn], so they only mention names
    declared before [kn] ([TypedNames.typed_names_ok]).  What typing does
    not give is the syntactic class of [wfm]; a registered entry has it,
    for its own name, from [reg_okb] or from the alternative ([alt_wfm];
    [valtC] checks it). *)

Module ContFreshTyped (Import Z : IZFU) (Import C : ChoiceOp Z).
Module D := NestedDirectConsistency.NestedDirectConsistencyCore Z C.
Import D.
Import L.

Lemma wfm_names (P Q : kername -> bool) k t : wfm P k t -> names_ok Q t -> wfm Q k t.
Proof.
  induction t using term_forall_list_ind in k |- *; cbn; intros h1 h2; rtoProp; try solve_all.
  all: try (repeat split; solve_all; fail).
  all: try (unfold test_def in *; cbn in *; solve_all; rtoProp; intuition eauto; fail).
Qed.

Lemma names_ok_pidoms Q i t : names_ok Q t -> forallb (names_ok Q) (pidoms i t).
Proof.
  induction t in i |- *; cbn; try reflexivity.
  move/andP => [h1 h2]. rw (IHt2 _ h2) andb_true_r. exact (names_ok_subst_rels Q i 0 _ h1).
Qed.

(** The alternative registers only entries whose domains pass [wfm] for the
    names other than the entry's own. *)
Definition alt_wfm (alt : altT) : Prop :=
  forall rest cs kn md p1 nq s0, alt rest cs kn md p1 nq s0 = true ->
    forallb (wfm (fun c => negb (kn == c)) p1) (ce_doms (mkCE kn md p1 nq s0)) = true.

Lemma valtC_wfm φ : alt_wfm (valtC φ).
Proof. intros rest cs kn md p1 nq s0. rw /valtC. by case: (valtbP _ _ _ _ _ _ _ _ _ _ _ _). Qed.

Lemma noalt_wfm : alt_wfm noalt.
Proof. intros rest cs kn md p1 nq s0. discriminate. Qed.

Section Typed.
Context {cf : checker_flags} {pc : PositivityCriterion} {gc : GuardChecker}.

(** The containers registered in well-formed declarations are fresh for
    every name fresh for these declarations. *)
Lemma cs_ofA_fresh alt xo univs retro decls :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs retro decls -> alt_wfm alt ->
  forall c x, In c (cs_ofA alt xo decls) -> fresh_global x decls -> ce_freshb x c = true.
Proof.
  intros hu h halt. induction h as [|Σ kn d h IH od]; cbn [cs_ofA]; [intros c x []|].
  intros c x hin hx. have hxk : kn <> x by (inversion hx; assumption).
  have hxΣ : fresh_global x Σ by (inversion hx; assumption).
  destruct d as [cb|md]; [exact (IH c x hin hxΣ)|].
  apply in_app_or in hin as [hin|hin]; [|exact (IH c x hin hxΣ)].
  destruct (reg_allA_spec _ _ _ _ _ _ _ _ _ _ hin) as [ec hreg]. clear hin IH.
  rw ec in hreg |- *. unfold ce_freshb. cbn [ce_kn ce_p1].
  apply/andP; split.
  { destruct (eqb_spec x kn) as [e|_]; [exfalso; exact (hxk (eq_sym e))|reflexivity]. }
  have hown : forallb (wfm (fun c0 => negb (kn == c0)) c.(ce_p1)) (ce_doms (mkCE kn md c.(ce_p1) c.(ce_nq) c.(ce_s0))) = true.
  { cbn [ce_p1 ce_nq ce_s0] in hreg. move/orP: hreg => [hr|ha].
    - move: hr. rw /reg_okb. by case: (famc_okgb _ _ _ _ _ _ _ _).
    - exact (halt _ _ _ _ _ _ _ ha). }
  have wfΣ : wf (mk_global_env univs Σ retro) by (split; [constructor; exact hu|exact h]).
  have hon := on_global_decl_d _ _ _ _ _ _ od.
  have hpar := wf_local_names_ok (mk_global_env univs Σ retro, md.(ind_universes)) _ wfΣ (onParams hon).
  have hdn : forallb (names_ok (declb (mk_global_env univs Σ retro))) (ce_doms (mkCE kn md c.(ce_p1) c.(ce_nq) c.(ce_s0))).
  { unfold ce_doms, ce_dP, famdP. cbn [ce_md ce_p1 ce_s0]. apply names_ok_pidoms.
    destruct (nth_in_or_default c.(ce_p1) (ptel md)
      (vass {| binder_name := nAnon; binder_relevance := Relevant |} c.(ce_s0) (tSort c.(ce_s0)))) as [hi| ->]; [|reflexivity].
    unfold ptel in hi. apply In_rev in hi. exact (proj1 (forallb_forall _ _) hpar _ hi). }
  apply forallb_forall. intros dom hdom.
  refine (wfm_names _ _ _ _ (proj1 (forallb_forall _ _) hown _ hdom) _).
  eapply names_ok_impl; [|exact (proj1 (forallb_forall _ _) hdn _ hdom)].
  intros c0 hl. destruct (eqb_spec x c0) as [e|_]; [|reflexivity]. subst c0.
  unfold declb in hl. cbn in hl.
  rw (proj1 (fresh_global_iff_lookup_global_None _ _) hxΣ) in hl. discriminate.
Qed.

(** The registration check of well-formed declarations. *)
Theorem cont_okbA_typed alt xo univs retro decls :
  on_global_univs univs -> on_global_decls (lift_typing typing) univs retro decls -> alt_wfm alt ->
  cont_okbA alt xo decls = true.
Proof.
  intros hu h halt. induction h as [|Σ kn d h IH od]; [reflexivity|].
  change (forallb (ce_freshb kn) (cs_ofA alt xo Σ) && cont_okbA alt xo Σ = true).
  rw IH andb_true_r. apply forallb_forall. intros c hin.
  exact (cs_ofA_fresh alt xo univs retro Σ hu h halt c kn hin (kn_fresh _ _ _ _ _ _ od)).
Qed.

(** [cont_okbA] of the direct route, from the well-formedness of the
    environment. *)
Theorem cont_okbA_wf (Σ : global_env) :
  wf Σ -> cont_okbA (valtC Σ.(universes).2) (Some Σ.(universes).2) Σ.(declarations) = true.
Proof. intros [[hu] hd]. exact (cont_okbA_typed _ _ _ _ _ hu hd (valtC_wfm _)). Qed.

(** With it the direct check is its shape half. *)
Corollary direct_okb_wf (Σ : global_env) :
  wf Σ -> direct_okb Σ = nested_env_okcb Σ.(universes).2 Σ.(declarations).
Proof. intros wfΣ. rw /direct_okb (cont_okbA_wf Σ wfΣ) //. Qed.

Corollary direct_okb_of_shape (Σ : global_env) :
  wf Σ -> nested_env_okcb Σ.(universes).2 Σ.(declarations) = true -> direct_okb Σ = true.
Proof. intros wfΣ h. rw (direct_okb_wf Σ wfΣ). exact h. Qed.

End Typed.

(** The consistency statements of [NestedDirectConsistency.v] with the shape
    half of the direct check only: the registration half follows from
    [wf_ext]. *)
Theorem direct_consistency_shape {cf : checker_flags} (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  axiom_free Σ.1 -> nested_env_okcb Σ.1.(universes).2 Σ.1.(declarations) = true ->
  Sort.is_propositional s = true ->
  @typing cf structural_guard_checker Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  intros hretro hwfe haf hok.
  exact (direct_consistency_gen Σ na s t hretro hwfe haf (direct_okb_of_shape Σ.1 hwfe.1 hok)).
Qed.

Theorem direct_empty_inductive_shape {cf : checker_flags} (Σ : global_env_ext) ind u args t mdecl idecl :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  axiom_free Σ.1 -> nested_env_okcb Σ.1.(universes).2 Σ.1.(declarations) = true ->
  declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
  @typing cf structural_guard_checker Σ [] t (tInd ind u args) -> False.
Proof.
  intros hretro hwfe haf hok.
  exact (direct_empty_inductive Σ ind u args t mdecl idecl hretro hwfe haf (direct_okb_of_shape Σ.1 hwfe.1 hok)).
Qed.

End ContFreshTyped.
