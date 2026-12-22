(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICContextInsertion PCUICGuard PCUICGuardObligations PCUICBodyWeakeningEnv PCUICTyping PCUICAstUtils PCUICFixObligation.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker.ElimGuard Require TemplateFixElimGuardCorrect.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateConversionFoundations.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateNestedStructuralGuard PCUICFixShape.
From MetaRocq.SetModel Require Import SetTheory ModelNestedGlobal ModelLeanGuard ReplayDepth ReplayCases.
From MetaRocq.SetModel Require SetLogic ModelSets.
From MetaRocq.PCUIC Require Import PCUICNamelessDef PCUICUnivSubst PCUICCumulativitySpec PCUICRecursionSyntax.
From MetaRocq.PCUIC.ElimGuard Require Import PCUICFixElimGuardCorrect.
From MetaRocq.PCUIC Require Import PCUICInstDef PCUICSigmaCalculus PCUICClosed PCUICInstConv PCUICRenameConv PCUICGuardSpecification PCUICEquality PCUICContextSubst.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard
  PCUICGuardCorrectProofs PCUICFixShapeSkeleton PCUICFixShapeInst PCUICFixShapeAlpha
  PCUICFixShapeUnivSubst PCUICStructuralGuardCorrect.
From MetaRocq.PCUIC Require Import PCUICAnnotationSkeleton PCUICGuardCorrectSpec.

From MetaRocq.SafeChecker.GuardChecker Require Import PCUICNestedStructural.
Import ClosedBlock.

Set Default Goal Selector "!".

Module LookupReplayF (Z : IZFU) (C : ChoiceOp Z) (G : GlobalT Z C).
Module M := ModelLeanGuardF Z C G.
Import M.

(** A candidate can be tested using a constant depth. Choosing a different
    depth elsewhere cannot change the guard at this block. *)
Section Locality.
Context (Σ Σ' : global_env_ext) (mf mf' : mfixpoint)
  (len : #|mf| = #|mf'|)
  (g g' : GuardChecker)
  (same : @guard_obligations g Σ mf = @guard_obligations g' Σ' mf').

Local Lemma spine_local Δ xs tel :
  @spineb g Σ mf Δ xs tel = @spineb g' Σ' mf' Δ xs tel.
Proof.
  induction xs as [|x xs ih] in tel |- *; destruct tel as [|d tel]; try reflexivity.
  cbn [spineb]. destruct d.(decl_body); [reflexivity|].
  unfold argumentb, entryb. now rw same ih.
Qed.

Context (ds : template_staged_declarations) (defs : B.mfixpoint Ast.term)
  (kn : kername) (md : mutual_inductive_body) (u : Instance.t)
  (m target : nat -> nat) (indices : nat -> list term) (data : bool).

Context (m' target' : nat -> nat) (indices' : nat -> list term)
  (arity : forall k, m k = m' k)
  (member : forall k, target k = target' k)
  (idx : forall k, indices k = indices' k)
  (products : forall k,
  FixShape.strip_prods (m k) (G.fdty mf k) = FixShape.strip_prods (m' k) (G.fdty mf' k)).

Local Lemma atom_local r ctx Δ src t A :
  @atom g Σ mf defs m target indices data r ctx Δ src t A =
  @atom g' Σ' mf' defs m' target' indices' data r ctx Δ src t A.
Proof.
  unfold atom, leafb, entryb. rw same len. destruct src; try reflexivity.
  match goal with |- context [match ?f with Ast.tRel _ => _ | _ => _ end] =>
    destruct f; try reflexivity end.
  unfold verify_call, drop_args, insert_args. rw products len arity member idx. destruct (nth_error _ _); [|reflexivity].
  destruct (FixShape.strip_prods _ _) as [[? ?]|]; [now rw spine_local|reflexivity].
Qed.

Local Lemma basic_local (f f' : visitor)
    (ih : forall r ctx Δ src t A, f r ctx Δ src t A = f' r ctx Δ src t A)
    r ctx Δ src t A :
  @basic_step g Σ mf defs m target indices data f r ctx Δ src t A =
  @basic_step g' Σ' mf' defs m' target' indices' data f' r ctx Δ src t A.
Proof.
  have step : beta_step mf #|ctx| Δ t = beta_step mf' #|ctx| Δ t by unfold beta_step; now rw len.
  unfold basic_step. rw step. clear step. destruct (beta_step _ _ _ _); [apply ih|].
  rw atom_local. f_equal.
  - f_equal. unfold visit_method. destruct src; try reflexivity.
    match goal with |- context [match ?fn with Ast.tRel _ => _ | _ => _ end] =>
      destruct fn; try reflexivity end.
    destruct t; try reflexivity. destruct (nth_error _ _); [|reflexivity].
    unfold entryb, method_body. now rw len same !ih.
  - unfold visit_callback. destruct src; try reflexivity. destruct t; try reflexivity.
    unfold entryb. now rw len same ih.
Qed.

Local Lemma replay_local n r ctx Δ src t A :
  @replay g Σ mf ds defs kn md u m target indices data n r ctx Δ src t A =
  @replay g' Σ' mf' ds defs kn md u m' target' indices' data n r ctx Δ src t A.
Proof.
  induction n as [|n ih] in r, ctx, Δ, src, t, A |- *; [apply atom_local|].
  cbn [replay]. rw len. destruct (avoids_binders #|mf'| _ _); [unfold leafb, entryb; now rw same len|].
  destruct src; try exact (basic_local _ _ ih _ _ _ _ _ _).
  destruct t; try exact (basic_local _ _ ih _ _ _ _ _ _).
  match goal with |- context [tCase _ _ ?c _] => destruct c end;
    try exact (basic_local _ _ ih _ _ _ _ _ _).
  unfold visit_case. rw len.
  destruct (r _) as [[[j a] b]|]; [|reflexivity].
  destruct (nth_error _ j); [|reflexivity].
  destruct (make_context_subst _ _ _); [|reflexivity].
  f_equal. unfold every. apply forallb_ext. intro k.
  destruct (nth_error _ k); [|reflexivity]. unfold arms. cbn zeta. now rw ih.
Qed.

Lemma block_congruent
    (bodies : forall k, G.fdbody mf k = G.fdbody mf' k)
    (rel : forall k, FixShape.relprods (m k) (G.fdty mf k) = FixShape.relprods (m' k) (G.fdty mf' k))
    (prop : forall k, FixShape.proprods (m k) (G.fdty mf k) = FixShape.proprods (m' k) (G.fdty mf' k)) n :
  @blockb g Σ mf ds defs kn md u m target indices data n =
  @blockb g' Σ' mf' ds defs kn md u m' target' indices' data n.
Proof.
  unfold blockb, every. rw len. f_equal. apply forallb_ext. intro k.
  destruct (nth_error _ _); [|reflexivity]. unfold memberb. rw products bodies rel prop arity.
  unfold signatureb, root_marks. rw member idx.
  destruct (peel _ _); [|reflexivity].
  destruct (FixShape.strip_prods _ _) as [[? ?]|]; [|reflexivity].
  destruct (FixShape.strip_lambdas _ _); [now rw replay_local|reflexivity].
Qed.
End Locality.
(** Replay against the declaration of the major argument. A mutual
    declaration includes every component and constructor. No other
    declarations are exported, including unrelated temporary arities.
    Failure to recover this stage is a refusal, so extension cannot switch
    an accepted structural fallback to a different replay decision. *)
Definition major_hint (depth : mfixpoint -> nat) : hints :=
  fun Σ mf =>
    match replay_data Σ mf with
    | Some (kn, md, _) =>
      match md.(ind_bodies) with
      | [] => None
      | _ :: _ =>
      match PCUICToTemplate.trans_minductive_body kn md with
      | Some body => Some (erased_hint
          (stage_completed [(kn, Ast.Env.InductiveDecl body)]) (depth mf) mf)
      | None => None end end
    | None => None end.

Definition lookup_replayb depth Σ Γ mf :=
  match major_hint depth Σ mf with
  | Some _ => replay_guardb (major_hint depth) Σ Γ mf
  | None => false end.

Definition lookup_replay depth : GuardChecker :=
  {| guard := fun b Σ Γ mf => match b with
       | Fix => lookup_replayb depth Σ Γ mf = true
       | CoFix => False end;
     guard_obligations := replay_obligations (major_hint depth) |}.

Definition lookup_semantic_sound {cf : checker_flags} {pc : PositivityCriterion} depth :
    G.semantic_guard_sound cf (lookup_replay depth) pc.
Proof.
  constructor.
  - intros Σ g _ env _.
    apply (replay_solutions_for (major_hint depth) Σ g env (@guard (lookup_replay depth))).
    intros Γ mf. change (lookup_replayb depth Σ Γ mf = true -> replay_guardb (major_hint depth) Σ Γ mf = true).
    unfold lookup_replayb. destruct (major_hint depth Σ mf); [exact id|discriminate].
  - intros Σ g _ Γ mf [_ [impossible _]]. exact impossible.
Defined.

Lemma replay_data_kept (Σ Σ' : global_env_ext) mf kn md u :
  inductive_lookup_agree Σ.1 Σ'.1 ->
  replay_data Σ mf = Some (kn, md, u) ->
  replay_data Σ' mf = Some (kn, md, u).
Proof.
  intros keep. unfold replay_data. destruct (major_type mf 0); try discriminate.
  match goal with |- context [lookup_env Σ.1 ?k] =>
    destruct (lookup_env Σ.1 k) as [[|decl]|] eqn:look; try discriminate end.
  now rw (keep _ _ look).
Qed.

Lemma lookup_replay_transfer depth (Σ Σ' : global_env_ext) Γ mf :
  (forall h, major_hint depth Σ mf = Some h -> replay_data Σ' mf = replay_data Σ mf) ->
  lookup_replayb depth Σ Γ mf = true ->
  lookup_replayb depth Σ' Γ mf = true /\
  replay_obligations (major_hint depth) Σ' mf =
  replay_obligations (major_hint depth) Σ mf.
Proof.
  intros keep. unfold lookup_replayb.
  destruct (major_hint depth Σ mf) as [h|] eqn:hint; [|discriminate].
  destruct (replay_data Σ mf) as [[[kn md] u]|] eqn:data.
  2: { unfold major_hint in hint. now rw data in hint. }
  have data' := keep _ eq_refl.
  have hint' : major_hint depth Σ' mf = Some h.
  { unfold major_hint in hint |- *. rw data in hint. now rw data'. }
  have obs : replay_obligations (major_hint depth) Σ' mf =
             replay_obligations (major_hint depth) Σ mf.
  { unfold replay_obligations. now rw hint hint' data data'. }
  rw hint'. intros accepted. split; [|exact obs].
  unfold replay_guardb in accepted |- *. rw hint data in accepted. rw hint' data'.
  unfold replay_check, alignmentb in accepted |- *. cbn zeta in accepted |- *.
  refine (eq_trans _ accepted). f_equal. f_equal.
  apply block_congruent; first [exact obs | intros; reflexivity].
Qed.

Lemma lookup_replay_kept depth (Σ Σ' : global_env_ext) Γ mf :
  inductive_lookup_agree Σ.1 Σ'.1 ->
  lookup_replayb depth Σ Γ mf = true ->
  lookup_replayb depth Σ' Γ mf = true /\
  replay_obligations (major_hint depth) Σ' mf =
  replay_obligations (major_hint depth) Σ mf.
Proof.
  intros keep. apply lookup_replay_transfer.
  intros h hint. unfold major_hint in hint.
  destruct (replay_data Σ mf) as [[[kn md] u]|] eqn:data; [|discriminate].
  exact (replay_data_kept _ _ _ _ _ _ keep data).
Qed.

(** The major declaration of an accepted block cannot be the pending
    arity. Its components have no elimination permission to translate. *)
Lemma lookup_arities_transfer depth (Σ : global_env_ext) kn md Γ mf :
  lookup_replayb depth (arities_env Σ kn md) Γ mf = true ->
  lookup_replayb depth Σ Γ mf = true /\
  replay_obligations (major_hint depth) Σ mf =
  replay_obligations (major_hint depth) (arities_env Σ kn md) mf.
Proof.
  apply lookup_replay_transfer. intros h.
  unfold major_hint, replay_data.
  destruct (major_type mf 0); try discriminate.
  match goal with |- context [lookup_env (arities_env _ _ _).1 ?c] =>
    change (lookup_env (arities_env Σ kn md).1 c) with
      (if c == kn then Some (InductiveDecl (arities_decl md)) else lookup_env Σ.1 c);
    destruct (c == kn) end; [|reflexivity].
  destruct md as [fin n r pars bodies univs variance].
  destruct bodies; discriminate.
Qed.

Lemma lookup_extends depth (Σ Σ' : global_env_ext) Γ mf :
  positivity_lookup_agree Σ.1 Σ'.1 ->
  @fix_guard (lookup_replay depth) Σ Γ mf ->
  @fix_guard (lookup_replay depth) Σ' Γ mf.
Proof.
  intros [_ keep _ _] ok.
  exact (proj1 (lookup_replay_kept depth Σ Σ' Γ mf (fun k md => keep k _) ok)).
Qed.

Lemma lookup_obligations {cf : checker_flags} depth :
  @GuardObligationsLookup cf (lookup_replay depth).
Proof.
  intros Σ Σ' Γ mf [keep _] ok _.
  exact (proj2 (lookup_replay_kept depth Σ Σ' Γ mf keep ok)).
Qed.


Lemma lookup_body_stable (cf : checker_flags) depth :
  @GuardBodyStable cf (lookup_replay depth).
Proof.
  intros b Σ Σ' Γ mf agree _ accepted. destruct b; [|exact accepted].
  exact (proj1 (lookup_replay_kept depth Σ Σ' Γ mf (ba_inductive _ _ agree) accepted)).
Qed.

Lemma lookup_arities_swap depth (Σ : global_env_ext) kn md md' Γ mf :
  @fix_guard (lookup_replay depth) (arities_env Σ kn md) Γ mf ->
  @guard_obligations (lookup_replay depth) (arities_env Σ kn md') mf =
  @guard_obligations (lookup_replay depth) (arities_env Σ kn md) mf.
Proof.
  intros accepted. refine (proj2 (lookup_replay_transfer depth (arities_env Σ kn md)
    (arities_env Σ kn md') Γ mf _ accepted)).
  intros h. unfold major_hint, replay_data.
  destruct (major_type mf 0); try discriminate.
  match goal with |- context [lookup_env (arities_env _ _ _).1 ?c] =>
    change (lookup_env (arities_env Σ kn md).1 c) with
      (if c == kn then Some (InductiveDecl (arities_decl md)) else lookup_env Σ.1 c);
    change (lookup_env (arities_env Σ kn md').1 c) with
      (if c == kn then Some (InductiveDecl (arities_decl md')) else lookup_env Σ.1 c);
    destruct (c == kn) end; [|reflexivity].
  destruct md as [fin n r pars bodies univs variance].
  destruct bodies; discriminate.
Qed.

Lemma lookup_context depth Σ Γ Γ' mf :
  #|Γ| = #|Γ'| ->
  lookup_replayb depth Σ Γ mf = lookup_replayb depth Σ Γ' mf.
Proof.
  intros len. unfold lookup_replayb, replay_guardb.
  destruct (major_hint _ _ _); [|reflexivity].
  destruct (replay_data _ _) as [[[kn md] u]|]; [|reflexivity].
  unfold replay_check, alignmentb, TemplateGuardSpecification.template_recursive_guard.
  cbn [TemplateGuardSpecification.template_guard TemplateLeanGuard.lean_template_guard
    TemplateDirectListGuard.list_template_guard].
  unfold PCUICToTemplate.trans_local. now rw !length_map len.
Qed.

End LookupReplayF.
