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

Set Default Goal Selector "!".

(** Splitting a case loses information when its scrutinee is a parameter
    other than the major argument. A shorter replay can instead type the
    whole case as a leaf. Select a depth for each closed block. The same
    hint function is used for every typing judgment, including nested
    definitions, and the executable Template guard is unchanged. *)
Module ReplaySelectionF (Z : IZFU) (C : ChoiceOp Z) (G : GlobalT Z C).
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

(** A separate policy for closed recursive blocks. Use an empty source
    context, independently of the ambient typing context. Check closure of
    the emitted telescope as well as of each obligation under that telescope. *)
Definition closed_obligation (o : fix_obligation) :=
  closedn_ctx 0 o.(ob_ctx) &&
  closedn #|o.(ob_ctx)| o.(ob_term) &&
  closedn #|o.(ob_ctx)| o.(ob_type).

(** Check a representative before imposing universe closure. The public
    guard below also normalizes the block and checks every stored sort. *)
Module Representative.
Definition closed_replayb Σ mf :=
  closedn 0 (tFix mf 0) &&
  lookup_replayb ReplayDepth.bound Σ [] mf &&
  forallb closed_obligation (replay_obligations (major_hint ReplayDepth.bound) Σ mf).

Definition closed_replay : GuardChecker :=
  {| guard := fun b Σ _ mf =>
       match b with Fix => closed_replayb Σ mf = true | CoFix => False end;
     guard_obligations := replay_obligations (major_hint ReplayDepth.bound) |}.

Lemma closed_lookup (Σ Σ' : global_env_ext) mf :
  inductive_lookup_agree Σ.1 Σ'.1 ->
  closed_replayb Σ mf = true ->
  closed_replayb Σ' mf = true /\
  @guard_obligations closed_replay Σ' mf = @guard_obligations closed_replay Σ mf.
Proof.
  unfold closed_replayb. intros keep ok.
  apply andb_prop in ok as [ok obs]. apply andb_prop in ok as [cl accepted].
  destruct (lookup_replay_kept _ Σ Σ' _ _ keep accepted) as [gd same].
  split; [now rw cl gd same obs|exact same].
Qed.

Lemma closed_obligation_inst σ o :
  closed_obligation o = true -> inst_ob σ o = o.
Proof.
  destruct o as [Δ t A s]. unfold closed_obligation, inst_ob. cbn [ob_ctx ob_term ob_type ob_sort].
  intros ok. apply andb_prop in ok as [ok hA]. apply andb_prop in ok as [hΔ ht].
  have ctx : inst_context σ Δ = Δ.
  { clear t A ht hA. induction Δ as [|d Δ ih]; [reflexivity|].
    rw closedn_ctx_cons in hΔ. apply andb_prop in hΔ as [rest cl].
    rw inst_context_snoc (ih rest) -up_Upn (inst_closed_decl #|Δ| σ d cl). reflexivity. }
  rw ctx !up_Upn (inst_closed σ _ _ ht) (inst_closed σ _ _ hA). reflexivity.
Qed.

Lemma closed_inst (Σ : global_env_ext) mf σ :
  closed_replayb Σ mf = true ->
  inst_mfix mf σ = mf /\
  @guard_obligations closed_replay Σ (inst_mfix mf σ) =
    map (inst_ob σ) (@guard_obligations closed_replay Σ mf).
Proof.
  unfold closed_replayb. intros ok.
  apply andb_prop in ok as [ok obs]. apply andb_prop in ok as [cl accepted].
  have e := inst_closed0 σ _ cl.
  change (tFix (inst_mfix mf σ) 0 = tFix mf 0) in e. injection e as e.
  split; [exact e|]. rw e. symmetry. cbn [guard_obligations closed_replay].
  induction (replay_obligations _ _ _) as [|o l ih]; [reflexivity|].
  cbn in obs. apply andb_prop in obs as [ho hl].
  cbn. now rw (closed_obligation_inst _ _ ho) (ih hl).
Qed.

Lemma closed_complete Σ kn md mf :
  closed_replayb (arities_env Σ kn md) mf = true ->
  closed_replayb Σ mf = true /\
  @guard_obligations closed_replay Σ mf =
  @guard_obligations closed_replay (arities_env Σ kn md) mf.
Proof.
  unfold closed_replayb. intros ok.
  apply andb_prop in ok as [ok obs]. apply andb_prop in ok as [cl accepted].
  destruct (lookup_arities_transfer _ _ _ _ _ _ accepted) as [gd same].
  split; [now rw cl gd same obs|exact same].
Qed.

End Representative.

(** A signature raise wraps the type, leaving the body unchanged.
    Replay strips at least one product on every successful lookup. *)
Section Raising.
Context (mf mf' : mfixpoint) (raised : raised_mfix mf mf').

Local Lemma raised_member k :
  nargs mf k = nargs mf' k /\
  G.fdbody mf k = G.fdbody mf' k /\
  FixShape.strip_prods (nargs mf k) (G.fdty mf k) =
    FixShape.strip_prods (nargs mf' k) (G.fdty mf' k) /\
  FixShape.relprods (nargs mf k) (G.fdty mf k) =
    FixShape.relprods (nargs mf' k) (G.fdty mf' k) /\
  FixShape.proprods (nargs mf k) (G.fdty mf k) =
    FixShape.proprods (nargs mf' k) (G.fdty mf' k).
Proof.
  unfold nargs, G.fdty, G.fdbody.
  destruct (nth_error mf k) as [d|] eqn:h.
  - destruct (Forall2_nth_error_Some _ _ raised h) as [d' [h' same]].
    rw h'. destruct same as [->|[s ->]]; repeat split; reflexivity.
  - have h' : nth_error mf' k = None by apply nth_error_None; rw -(Forall2_length raised); now apply nth_error_None.
    rw h'. repeat split; reflexivity.
Qed.

Local Lemma raised_major k : major_type mf k = major_type mf' k.
Proof.
  destruct (raised_member k) as [_ [_ [prods _]]]. unfold major_type. now rw prods.
Qed.

Local Lemma raised_depth : ReplayDepth.bound mf = ReplayDepth.bound mf'.
Proof.
  have same := raised_mfix_map (@dbody sort term) mf mf' (fun s d => eq_refl) raised.
  have w := f_equal (list_size ReplayDepth.weight) same.
  now rw !list_size_map in w; symmetry.
Qed.

Local Lemma raised_leaf Δ t A s :
  replay_leaf_obs mf Δ t A s = replay_leaf_obs mf' Δ t A s.
Proof.
  unfold replay_leaf_obs, drop_args. rw (Forall2_length raised).
  destruct (decompose_app t) as [head args]. destruct head; try reflexivity.
  match goal with |- context [FixShape.strip_prods (nargs mf ?k) _] =>
    destruct (raised_member k) as [_ [_ [prods _]]] end.
  now rw prods.
Qed.

Local Lemma raised_branch md n Δ t A s :
  replay_branch_obs mf md n Δ t A s = replay_branch_obs mf' md n Δ t A s.
Proof.
  have len := Forall2_length raised.
  induction n as [|n ih] in Δ, t, A, s |- *.
  - cbn [replay_branch_obs]. unfold nonrecursive_obs. now rw len raised_leaf.
  - cbn [replay_branch_obs]. unfold nonrecursive_obs. rw len.
    destruct (avoids_binders _ _ _); [reflexivity|].
    destruct t; try apply raised_leaf.
    + cbn zeta. now rw ih.
    + have step : forall h Δ t, beta_step mf h Δ t = beta_step mf' h Δ t
        by intros; unfold beta_step; now rw len.
      rw step. destruct (beta_step mf' _ _ _); [apply ih|].
      destruct (fst (decompose_app _)); try apply raised_leaf.
      unfold method_body. rw len. destruct (_ || _); [|apply raised_leaf].
      now rw !ih.
    + match goal with |- context [tCase _ _ ?c _] => destruct c end; try apply raised_leaf.
      destruct (nth_error _ _); [|reflexivity].
      f_equal. apply List.map_ext. intros [cd b]. apply ih.
Qed.

Local Lemma raised_emitted md n : emitted mf md n = emitted mf' md n.
Proof.
  unfold emitted. rw (raised_mfix_map (member_obs mf' md n) mf mf' (fun s d => eq_refl) raised).
  f_equal. apply List.map_ext. intro d. unfold member_obs. cbn zeta.
  destruct (FixShape.strip_prods_s _ _ _) as [[[? ?] ?]|]; [|reflexivity].
  destruct (FixShape.strip_lambdas _ _); [apply raised_branch|reflexivity].
Qed.

Lemma lookup_raise Σ Γ :
  lookup_replayb ReplayDepth.bound Σ Γ mf = true ->
  lookup_replayb ReplayDepth.bound Σ Γ mf' = true /\
  replay_obligations (major_hint ReplayDepth.bound) Σ mf' =
  replay_obligations (major_hint ReplayDepth.bound) Σ mf.
Proof.
  have hd : replay_data Σ mf' = replay_data Σ mf by unfold replay_data; now rw raised_major.
  have hh : major_hint ReplayDepth.bound Σ mf' = major_hint ReplayDepth.bound Σ mf.
  { unfold major_hint, erased_hint. now rw hd raised_depth
      (raised_mfix_map template_erased_definition mf mf' (fun s d => eq_refl) raised). }
  unfold lookup_replayb, replay_guardb. rw hh hd.
  destruct (major_hint ReplayDepth.bound Σ mf) as [h|] eqn:hint; [|discriminate].
  destruct (replay_data Σ mf) as [[[kn md] u]|] eqn:data.
  2: { unfold major_hint in hint. now rw data in hint. }
  have obs : replay_obligations (major_hint ReplayDepth.bound) Σ mf' =
             replay_obligations (major_hint ReplayDepth.bound) Σ mf.
  { unfold replay_obligations. now rw hh hd hint data raised_emitted. }
  intro accepted. split; [|exact obs].
  unfold replay_check, alignmentb in accepted |- *. cbn zeta in accepted |- *.
  refine (eq_trans (eq_sym _) accepted). f_equal. f_equal.
  rw (proj1 (proj2 (proj2 (proj2 (raised_member 0))))).
  apply block_congruent.
  - exact (Forall2_length raised).
  - exact (eq_sym obs).
  - intro k. exact (proj1 (raised_member k)).
  - intro k. unfold replay_member. now rw raised_major.
  - intro k. unfold replay_indices. now rw raised_major.
  - intro k. exact (proj1 (proj2 (proj2 (raised_member k)))).
  - intro k. exact (proj1 (proj2 (raised_member k))).
  - intro k. exact (proj1 (proj2 (proj2 (proj2 (raised_member k))))).
  - intro k. exact (proj2 (proj2 (proj2 (proj2 (raised_member k))))).
Qed.

End Raising.

(** Replaying a nameless representative must justify the original block.
    Transport both components of its equations pointwise, without assuming
    equality of the functions interpreting recursive bodies. *)
Section Canonical.
Import SetLogic ModelSets Z G L.
Definition canonical_def (d : def sort term) :=
  let ty := RecursionSyntax.strip_up_s d.(dtype) d.(dsort) in
  {| dname := d.(dname); dtype := ty.1; dsort := ty.2;
     dbody := d.(dbody); rarg := d.(rarg) |}.

Definition canonical mf := map canonical_def (nl_mfix mf).

Lemma interp_nl g v E t : interp g v E (nl t) ≡ interp g v E t.
Proof. destruct (interp_nl_box g v t) as [h]. apply h. Qed.

Lemma head_nl g v t : forall γ, headok g v γ t -> headok g v γ (nl t).
Proof.
  induction t; intros γ h; cbn [nl headok] in h |- *; try exact h.
  - exact (IHt _ h).
  - destruct h as [hA hB]. split; [exact (IHt1 _ hA)|].
    intros a ha. have ha' := transpS (fun X => a ∈ X) (interp_nl g v γ t1) ha.
    destruct (hB a ha') as [h1 h2].
    split; [exact (transpS (fun X => X ∈ _) (sym (interp_nl _ _ _ _)) h1)|exact (IHt2 _ h2)].
  - apply IHt3. eapply headok_ext; [|exact h].
    apply scons_ext; [exact (sym (interp_nl _ _ _ _))|intro; reflexivity].
  - exact (IHt3 _ h).
  - rw length_map.
    assert (et : fix_tys g v γ (nl_mfix mfix) ≡ fix_tys g v γ mfix).
    { unfold fix_tys, nl_mfix. rw map_map. apply map_eqS. apply All_refl.
      intros d. constructor. apply interp_nl. }
    assert (eb : forall k vals, nth k (fix_bods g v γ (nl_mfix mfix)) (fun _ => ∅) vals ≡
                                nth k (fix_bods g v γ mfix) (fun _ => ∅) vals).
    { unfold fix_bods, nl_mfix. rw length_map map_map.
      apply nth_map_fun_ext. apply All_refl. intros d. constructor. intros vals. apply interp_nl. }
    destruct h as [l [hl hu]]. exists l. split.
    + exact (fix_sol_ext _ _ _ _ _ _ (sym et) (fun k vals => sym (eb k vals)) hl).
    + intros l' hl'. apply hu. exact (fix_sol_ext _ _ _ _ _ _ et eb hl').
  - exact (IHt2 _ h).
Qed.

Lemma interp_strip g v γ t : interp g v γ (strip_up t) ≡ interp g v γ t.
Proof. induction t; try reflexivity. exact IHt. Qed.

Lemma head_strip g v γ t : headok g v γ t -> headok g v γ (strip_up t).
Proof. induction t; try (intros h; exact h). exact IHt. Qed.

Lemma canon_type mf k :
  fdty (canonical mf) k = strip_up (nl (fdty mf k)).
Proof.
  unfold fdty, canonical, nl_mfix. rw !nth_error_map.
  destruct (nth_error mf k); [apply RecursionSyntax.strip_up_s_fst|reflexivity].
Qed.

Lemma canon_body mf k : fdbody (canonical mf) k = nl (fdbody mf k).
Proof.
  unfold fdbody, canonical, nl_mfix. rw !nth_error_map.
  now destruct (nth_error mf k).
Qed.

Lemma canon_len mf : #|canonical mf| = #|mf|.
Proof. unfold canonical, nl_mfix. now rw !length_map. Qed.

Lemma canonical_solution {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) g Γ mf (hp : fix_prems Σ g Γ mf)
    (checked : forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      nested_block g v γ (canonical mf)) :
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf)))).
Proof.
  constructor. intros v γ hv hγ.
  destruct hp as (_ & _ & hty & hbod & _ & _).
  have orig := typed_fix_bodies Σ g Γ mf hbod v γ hv hγ.
  assert (ty : forall k, interp g v γ (fdty (canonical mf) k) ≡ interp g v γ (fdty mf k)).
  { intros k. rw canon_type. exact (trans (interp_strip _ _ _ _) (interp_nl _ _ _ _)). }
  assert (head : forall k, k < #|canonical mf| -> headok g v γ (fdty (canonical mf) k)).
  { rw canon_len. intros k hk. rw canon_type. apply head_strip. apply head_nl.
    exact (typed_fix_headok Σ g Γ mf hty v γ hv hγ k hk). }
  assert (body : forall l, #|l| = #|canonical mf| ->
      (forall k, k < #|canonical mf| -> nth k l ∅ ∈ interp g v γ (fdty (canonical mf) k)) ->
      forall k, k < #|canonical mf| ->
        interp g v (ctx_env #|canonical mf| (List.rev l) γ) (fdbody (canonical mf) k) ∈
          interp g v γ (fdty (canonical mf) k)).
  { rw canon_len. intros l hl mem k hk. rw canon_body.
    refine (transp2S (fun x y => x ∈ y) (sym (interp_nl _ _ _ _)) (sym (ty k)) (orig l hl _ k hk)).
    intros j hj. exact (transpS (fun X => _ ∈ X) (ty j) (mem j hj)). }
  assert (sol : exS (list ZFSet) (uniqueS (fix_sol #|canonical mf| (fix_tys g v γ (canonical mf))
      (fix_bods g v γ (canonical mf))))).
  { destruct (checked v γ hv hγ) as [kn md u n nest m family params major ind cert].
    destruct cert as [inner hm hr hs branches|hm hp' branches].
    - exact (nested_fix_solution g kn md u v n nest γ _ m family params major inner
        ind hm hr branches hs head body).
    - exact (nested_proof_solution g kn md u v n nest γ _ m family params major
        ind hm hp' branches body). }
  assert (et : fix_tys g v γ (canonical mf) ≡ fix_tys g v γ mf).
  { unfold fix_tys, canonical, nl_mfix. rw !map_map. apply map_eqS. apply All_refl.
    intros d. constructor. cbn [canonical_def dtype map_def_anon].
    rw RecursionSyntax.strip_up_s_fst. exact (trans (interp_strip _ _ _ _) (interp_nl _ _ _ _)). }
  assert (eb : forall k vals, nth k (fix_bods g v γ (canonical mf)) (fun _ => ∅) vals ≡
                              nth k (fix_bods g v γ mf) (fun _ => ∅) vals).
  { unfold fix_bods. rw canon_len. unfold canonical, nl_mfix. rw !map_map.
    apply nth_map_fun_ext. apply All_refl. intros d. constructor. intros vals. apply interp_nl. }
  rw canon_len in sol. destruct sol as [l [hl hu]]. exists l. split.
  - exact (fix_sol_ext _ _ _ _ _ _ et eb hl).
  - intros l' hl'. apply hu. exact (fix_sol_ext _ _ _ _ _ _ (sym et) (fun k vals => sym (eb k vals)) hl').
Qed.
End Canonical.
(** Strip only the outer type lifts introduced by signature raising.
    Universe closure is checked after this step, since a raise may use
    a fresh universe even when the underlying block is monomorphic. *)
Lemma canonical_raise mf mf' : raised_mfix mf mf' -> canonical mf' = canonical mf.
Proof.
  unfold canonical, nl_mfix. rw !map_map.
  apply raised_mfix_map. intros s d. reflexivity.
Qed.

Lemma strip_su u t : forall s, RecursionSyntax.strip_up_s (subst_instance u t) (subst_instance_sort u s) =
  (subst_instance u (RecursionSyntax.strip_up_s t s).1,
   subst_instance_sort u (RecursionSyntax.strip_up_s t s).2).
Proof. induction t; intro level; try reflexivity. apply IHt. Qed.

Lemma canonical_su mf u :
  canonical (subst_instance_mfix mf u) = subst_instance_mfix (canonical mf) u.
Proof.
  unfold canonical, nl_mfix, subst_instance_mfix. rw !map_map.
  apply List.map_ext. intros [na A s b r].
  unfold canonical_def, map_def_su, map_def_anon. cbn [dtype dbody dname dsort rarg].
  now rw !nl_subst_instance strip_su.
Qed.

Definition fixed_decl (d : context_decl) :=
  closedu_sort 0 d.(decl_sort) && test_decl (closedu 0) d.

Definition fixed_ob (o : fix_obligation) :=
  forallb fixed_decl o.(ob_ctx) && closedu 0 o.(ob_term) &&
  closedu 0 o.(ob_type) && closedu_sort 0 o.(ob_sort).

Lemma fixed_ob_su u o : fixed_ob o = true -> si_ob u o = o.
Proof.
  destruct o as [Δ t A s]. unfold fixed_ob, si_ob. cbn [ob_ctx ob_term ob_type ob_sort].
  intros ok. repeat rw andb_true_iff in ok. destruct ok as [[[ctx ht] hA] hs].
  assert (same : subst_instance u Δ = Δ).
  { induction Δ as [|[na [b|] T r] Δ ih]; [reflexivity| |].
    all: cbn [forallb] in ctx; apply andb_prop in ctx as [d rest];
      rw subst_instance_context_cons (ih rest); f_equal;
      unfold fixed_decl, test_decl in d; cbn in d; repeat rw andb_true_iff in d;
      destruct d as [sr hT].
    - destruct hT as [hb hT].
      change (vdef na (subst_instance_sort u r) (subst_instance u b) (subst_instance u T) =
              vdef na r b T).
      now rw (closedu_subst_instance u _ hb) (closedu_subst_instance u _ hT) (closedu_subst_instance_univ u _ sr).
    - change (vass na (subst_instance_sort u r) (subst_instance u T) = vass na r T).
      now rw (closedu_subst_instance u _ hT) (closedu_subst_instance_univ u _ sr). }
  now rw same (closedu_subst_instance u _ ht) (closedu_subst_instance u _ hA)
    (closedu_subst_instance_univ u _ hs).
Qed.

Lemma strip_nl t : strip_up (nl t) = nl (strip_up t).
Proof. induction t; try reflexivity. exact IHt. Qed.

Lemma prods_nl n t :
  FixShape.strip_prods n (nl t) =
  option_map (fun p => (nlctx p.1, nl p.2)) (FixShape.strip_prods n t).
Proof.
  induction n as [|n ih] in t |- *; [reflexivity|].
  cbn [FixShape.strip_prods RecursionSyntax.strip_prods]. rw strip_nl.
  destruct (strip_up t); try reflexivity.
  cbn [nl]. rw ih. destruct (FixShape.strip_prods n _) as [[Δ T]|]; [|reflexivity].
  cbn [RecursionSyntax.obind option_map fst snd]. unfold nlctx. now rw map_app.
Qed.

Lemma canonical_data Σ mf : replay_data Σ (canonical mf) = replay_data Σ mf.
Proof.
  assert (ar : nargs (canonical mf) 0 = nargs mf 0).
  { unfold nargs, canonical, nl_mfix. rw !nth_error_map. now destruct (nth_error mf 0). }
  unfold replay_data, major_type. rw ar canon_type.
  destruct (nargs mf 0) as [|n]; [reflexivity|].
  have strip : forall t, FixShape.strip_prods (S n) (strip_up t) =
                         FixShape.strip_prods (S n) t.
  { intros t. cbn [FixShape.strip_prods RecursionSyntax.strip_prods]. now rw strip_up_idem. }
  rw strip prods_nl.
  destruct (FixShape.strip_prods (S n) _) as [[[|[na b A s] Δ] T]|]; try reflexivity.
  now destruct A.
Qed.

(** The guard and its obligation projection always use the same
    representative. The original block is retained by PCUIC typing. *)
Definition closed_replayb Σ mf :=
  let block := canonical mf in
  Representative.closed_replayb Σ block &&
  closedu 0 (tFix block 0) &&
  forallb fixed_ob (@guard_obligations Representative.closed_replay Σ block).

Definition closed_replay : GuardChecker :=
  {| guard := fun b Σ _ mf =>
       match b with Fix => closed_replayb Σ mf = true | CoFix => False end;
     guard_obligations := fun Σ mf => @guard_obligations Representative.closed_replay Σ (canonical mf) |}.

Local Lemma closed_solution {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) g (env : G.guard_environment (cf:=cf) Σ g) Γ mf
    (hp : G.fix_prems Σ g Γ mf) (ok : closed_replayb Σ mf = true)
    (same : @guard_obligations closed_replay Σ mf = @guard_obligations gc Σ mf) :
    ModelSets.Box (forall v γ, satisfies v (global_ext_constraints Σ) -> G.sat_ctx g v γ Γ ->
      SetLogic.exS (list Z.ZFSet) (SetLogic.uniqueS (G.fix_sol #|mf| (G.fix_tys g v γ mf) (G.fix_bods g v γ mf)))).
Proof.
  refine (canonical_solution _ _ _ _ hp _).
  unfold closed_replayb, Representative.closed_replayb in ok. cbn zeta in ok.
  apply andb_prop in ok as [ok _]. apply andb_prop in ok as [ok _].
  apply andb_prop in ok as [ok _]. apply andb_prop in ok as [_ ok].
  unfold lookup_replayb, replay_guardb in ok.
  destruct (major_hint _ _ _) as [h|] eqn:hint; [|discriminate].
  destruct (replay_data Σ (canonical mf)) as [[[kn md] u]|] eqn:hd.
  2: { unfold major_hint in hint. now rw hd in hint. }
  refine (@checked_replay_nested cf Representative.closed_replay Σ g env Γ (canonical mf)
    (gc; (mf; (hp,same))) [] h kn md u hd ok _).
  rw canonical_data in hd. exact (replay_finite _ _ _ _ _ hp.2.2.2.2.1 hd).
Qed.

Definition closed_replay_semantic_sound {cf : checker_flags} {pc : PositivityCriterion} :
    G.semantic_guard_sound cf closed_replay pc.
Proof.
  constructor.
  - intros Σ g _ env _ Γ mf hp. exact (closed_solution Σ g env Γ mf hp hp.2.1 eq_refl).
  - intros Σ g _ Γ mf [_ [impossible _]]. exact impossible.
Defined.

Lemma closed_lookup (Σ Σ' : global_env_ext) mf :
  inductive_lookup_agree Σ.1 Σ'.1 ->
  closed_replayb Σ mf = true ->
  closed_replayb Σ' mf = true /\
  @guard_obligations closed_replay Σ' mf = @guard_obligations closed_replay Σ mf.
Proof.
  unfold closed_replayb. intros keep ok.
  apply andb_prop in ok as [ok obs]. apply andb_prop in ok as [ok cl].
  destruct (Representative.closed_lookup Σ Σ' _ keep ok) as [gd same].
  split; [now rw gd cl same obs|exact same].
Qed.

Lemma closed_complete Σ kn md mf :
  closed_replayb (arities_env Σ kn md) mf = true ->
  closed_replayb Σ mf = true /\
  @guard_obligations closed_replay Σ mf =
  @guard_obligations closed_replay (arities_env Σ kn md) mf.
Proof.
  unfold closed_replayb. intros ok.
  apply andb_prop in ok as [ok obs]. apply andb_prop in ok as [ok cl].
  destruct (Representative.closed_complete Σ kn md _ ok) as [gd same].
  split; [now rw gd cl same obs|exact same].
Qed.

Lemma closed_body_stable (cf : checker_flags) : @GuardBodyStable cf closed_replay.
Proof.
  intros b Σ Σ' Γ mf agree _ accepted. destruct b; [|exact accepted].
  exact (proj1 (closed_lookup Σ Σ' mf (ba_inductive _ _ agree) accepted)).
Qed.

Lemma closed_names Σ mf mf' i : upto_names (tFix mf i) (tFix mf' i) ->
  closed_replayb Σ mf = closed_replayb Σ mf'.
Proof.
  intro same. have eqn := nl_upto_names_gen _ _ _ same.
  change (tFix (nl_mfix mf) i = tFix (nl_mfix mf') i) in eqn.
  injection eqn as eqn. unfold closed_replayb, canonical. now rw eqn.
Qed.

Lemma closed_raise mf mf' (raised : raised_mfix mf mf') Σ :
  closed_replayb Σ mf = true ->
  closed_replayb Σ mf' = true /\
  @guard_obligations closed_replay Σ mf' = @guard_obligations closed_replay Σ mf.
Proof.
  unfold closed_replayb. cbn [guard_obligations closed_replay].
  rw (canonical_raise _ _ raised). now split.
Qed.

Lemma canonical_closed mf :
  closedn 0 (tFix (canonical mf) 0) = closedn 0 (tFix mf 0).
Proof.
  transitivity (closedn 0 (nl (tFix mf 0))); [|apply closedn_nl].
  change (closedn 0 (tFix (canonical mf) 0) = closedn 0 (tFix (nl_mfix mf) 0)).
  cbn [closedn]. unfold canonical. rw length_map forallb_map.
  apply forallb_ext. intros d. unfold test_def. cbn [canonical_def dbody dtype].
  rw RecursionSyntax.strip_up_s_fst. f_equal.
  generalize (dtype d). intro t. induction t; try reflexivity. exact IHt.
Qed.

Lemma closed_inst (Σ : global_env_ext) mf σ :
  closed_replayb Σ mf = true ->
  inst_mfix mf σ = mf /\
  @guard_obligations closed_replay Σ (inst_mfix mf σ) =
    map (inst_ob σ) (@guard_obligations closed_replay Σ mf).
Proof.
  unfold closed_replayb. intros ok.
  apply andb_prop in ok as [ok _]. apply andb_prop in ok as [ok _].
  destruct (Representative.closed_inst Σ _ σ ok) as [same obs]. rw same in obs.
  unfold Representative.closed_replayb in ok.
  apply andb_prop in ok as [ok _]. apply andb_prop in ok as [cl _].
  rw canonical_closed in cl. have e := inst_closed0 σ _ cl.
  change (tFix (inst_mfix mf σ) 0 = tFix mf 0) in e. injection e as e.
  split; [exact e|]. rw e. exact obs.
Qed.

Lemma closed_universes (Σ : global_env_ext) mf u univs :
  closed_replayb Σ mf = true ->
  closed_replayb (Σ.1, univs) (subst_instance_mfix mf u) = true /\
  @guard_obligations closed_replay (Σ.1, univs) (subst_instance_mfix mf u) =
    map (si_ob u) (@guard_obligations closed_replay Σ mf).
Proof.
  intro ok.
  destruct (closed_lookup Σ (Σ.1, univs) mf (fun _ _ h => h) ok) as [ok' same].
  unfold closed_replayb in ok. apply andb_prop in ok as [ok obs].
  apply andb_prop in ok as [_ cl]. have e := closedu_subst_instance u _ cl.
  change (tFix (subst_instance_mfix (canonical mf) u) 0 = tFix (canonical mf) 0) in e.
  injection e as e. split.
  - unfold closed_replayb. now rw canonical_su e.
  - cbn [guard_obligations closed_replay] in same |- *. rw canonical_su e same.
    clear same. induction (@guard_obligations Representative.closed_replay Σ (canonical mf)) as [|o l ih]; [reflexivity|].
    cbn [forallb] in obs. apply andb_prop in obs as [ho hl].
    cbn [map]. rw (fixed_ob_su u _ ho). f_equal. apply ih. exact hl.
Qed.

Lemma closed_rename (Σ : global_env_ext) mf f :
  closed_replayb Σ mf = true ->
  rename_mfix mf f = mf /\
  @guard_obligations closed_replay Σ (rename_mfix mf f) =
    map (inst_ob (ren f)) (@guard_obligations closed_replay Σ mf).
Proof.
  have same : rename_mfix mf f = inst_mfix mf (ren f).
  { unfold rename_mfix, inst_mfix. apply map_ext. intro fi.
    unfold map_def. f_equal.
    - apply rename_inst.
    - rw rename_inst. apply inst_ext. intro i. symmetry. apply ren_shiftn. }
  rw same. apply closed_inst.
Qed.

Section ClosedLaws.
Local Existing Instance closed_replay.
Theorem closed_correct (cf : checker_flags) :
  @GuardCheckerCorrect cf closed_replay.
Proof.
  constructor.
  - constructor.
    + intros Σ Γ mf mf' raised ok. exact (proj1 (closed_raise mf mf' raised Σ ok)).
    + intros Σ Γ mf mf' i same ok.
      change (closed_replayb Σ mf' = true). rw -(closed_names Σ mf mf' i same). exact ok.
    + intros Σ Σ' Γ mf [_ keep _ _] ok.
      exact (proj1 (closed_lookup Σ Σ' mf (fun k md => keep k _) ok)).
    + intros Σ kn md Γ mf _ ok. exact (proj1 (closed_complete Σ kn md mf ok)).
    + intros flags Σ Γ Γ' mf _ ok. exact ok.
    + intros flags Σ Γ mf u decl valid ok. exact (proj1 (closed_universes Σ mf u decl ok)).
    + intros flags pc Σ wfΣ Γ Δ mf σ _ ok. now rw (proj1 (closed_inst Σ mf σ ok)).
    + intros flags pc P Σ wfΣ Γ Δ mf f _ ok. now rw (proj1 (closed_rename Σ mf f ok)).
  - constructor; intros; contradiction.
  - constructor.
    + intros Σ Σ' Γ mf [keep _] ok _. exact (proj2 (closed_lookup Σ Σ' mf keep ok)).
    + intros Σ kn md Γ mf _ ok. exact (proj2 (closed_complete Σ kn md mf ok)).
    + intros Σ kn md md' Γ mf ok.
      change (closed_replayb (arities_env Σ kn md) mf = true) in ok.
      unfold closed_replayb, Representative.closed_replayb in ok. cbn zeta in ok.
      apply andb_prop in ok as [ok _]. apply andb_prop in ok as [ok _].
      apply andb_prop in ok as [ok _]. apply andb_prop in ok as [_ accepted].
      exact (lookup_arities_swap _ Σ kn md md' [] (canonical mf) accepted).
    + intros Σ Γ mf u decl ok _. exact (proj2 (closed_universes Σ mf u decl ok)).
    + intros pc Σ wfΣ Γ mf σ ok _. exact (proj2 (closed_inst Σ mf σ ok)).
    + intros pc Σ wfΣ Γ mf f ok _. exact (proj2 (closed_rename Σ mf f ok)).
    + intros Σ Γ mf mf' ok raised. exact (proj2 (closed_raise mf mf' raised Σ ok)).
Qed.
End ClosedLaws.
(** The two guards read the same major declaration. In particular,
    extending the environment cannot turn a previous structural refusal
    into a success at a block accepted by replay. *)
Section Fallback.
Import FixShape.

Local Lemma read_prod n t :
  strip_prods (S n) t =
    match strip_up t with
    | tProd na s _ A B =>
        obind (strip_prods n B) (fun '(Γ,T) => Some (Γ ++ [vass na s A],T))
    | _ => None end.
Proof. reflexivity. Qed.

Local Lemma last_product n t d Δ T :
  strip_prods (S n) t = Some (d :: Δ,T) ->
  exists Γ U na s r, strip_prods n t = Some (Γ,U) /\
    strip_up U = tProd na s r d.(decl_type) T.
Proof.
  induction n in t, Δ |- *.
  - cbn [strip_prods RecursionSyntax.strip_prods].
    destruct (strip_up t) eqn:prod; try discriminate.
    intros h. inversion h; subst. exists [], t, na, sA, sB. split; [reflexivity|exact prod].
  - rw (read_prod (S n)) (read_prod n t).
    destruct (strip_up t) eqn:prod; try discriminate.
    match goal with |- context [strip_prods (S n) ?B] => let body := fresh "tail" in rename B into body end.
    destruct (strip_prods (S n) tail) as [[[|arg ctx] X]|] eqn:inner; try discriminate.
    + intro h. have len := strip_prods_length _ _ _ _ inner. discriminate.
    + intro h. inversion h; subst. destruct (IHn tail ctx inner) as (Γ & U & a & j & k & pr & endp).
      eexists. exists U, a, j, k. split; [|exact endp].
      now rw pr.
Qed.

Local Lemma rejection_kept Σ Σ' d rest kn :
  def_kn d = Some kn ->
  lookup_env Σ' kn = lookup_env Σ kn ->
  skeleton_accepted Σ (d :: rest) = false ->
  skeleton_accepted Σ' (d :: rest) = false.
Proof.
  intros key same no. destruct (skeleton_accepted Σ' _) eqn:ok; [|reflexivity].
  destruct (skeleton_accepted_block _ _ ok) as (k & m & i & _ & _ & _ & all).
  have first := all d (or_introl eq_refl).
  rw (def_kn_guard_skeleton _ _ key) in first. injection first as <-.
  unfold skeleton_accepted in ok.
  rw (fix_obligations_lk_lookups (skeleton_lookup_ind Σ) (skeleton_lookup_ind Σ') _ kn) in ok.
  - intros e he. apply in_map_iff in he as [x [<- hx]]. exact (all x hx).
  - unfold skeleton_lookup_ind, lookup_ind. now rw same.
  - unfold skeleton_accepted in no. congruence.
Qed.
Local Lemma structural_map {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ mf mf' (f : fix_obligation -> fix_obligation) :
  All (on_obligation (typing Σ) Γ) (fix_obligation_list Σ.1 mf) ->
  (forall obs, fix_obligations Σ.1 mf = Some obs ->
               fix_obligations Σ.1 mf' = Some (map f obs)) ->
  fix_obligation_list Σ.1 mf' = map f (fix_obligation_list Σ.1 mf).
Proof.
  unfold fix_obligation_list.
  destruct (fix_obligations Σ.1 mf) as [obs|] eqn:e.
  - intros _ transfer. now rw (transfer _ eq_refl).
  - intros typed _. inversion typed as [|? ? [ty _]]. exact (False_rect _ (typing_annotation_mismatch ty)).
Qed.
Local Lemma rejection_data (Σ Σ' : global_env_ext) mf kn md u :
  replay_data Σ mf = Some (kn, md, u) ->
  replay_data Σ' mf = Some (kn, md, u) ->
  skeleton_accepted Σ.1 mf = false -> skeleton_accepted Σ'.1 mf = false.
Proof.
  destruct mf as [|d rest]; [discriminate|].
  unfold replay_data, major_type. cbn [nargs G.fdty nth_error].
  destruct (strip_prods (S (rarg d)) (dtype d)) as [[[|arg ctx] T]|] eqn:prod; try discriminate.
  destruct (last_product _ _ _ _ _ prod) as (Γ & U & a & j & k & pr & endp).
  destruct (decl_type arg) eqn:ty; try discriminate.
  match goal with |- context [lookup_env Σ.1 ?c] =>
    destruct (lookup_env Σ.1 c) as [[|m]|] eqn:x; try discriminate;
    destruct (lookup_env Σ'.1 c) as [[|m']|] eqn:y; try discriminate end.
  intros p q. inversion p; inversion q; subst.
  eapply rejection_kept.
  - unfold def_kn. rw pr endp. reflexivity.
  - congruence.
Qed.

(** Normalization already removes the names and root lifts ignored by
    the structural guard. Thus a substitution that fixes the replay
    representative cannot switch the source of the obligations. *)
Lemma canonical_skeleton mf :
  map guard_skeleton_def mf = map skeleton_def (canonical mf).
Proof.
  unfold canonical, nl_mfix. rw !map_map.
  apply List.map_ext. intros d.
  unfold guard_skeleton_def, canonical_def, skeleton_def, map_def_su, map_def_anon.
  cbn [dtype dbody dname dsort rarg].
  rw RecursionSyntax.strip_up_s_fst skeleton_strip_up.
  now rw !TemplateFixElimGuardCorrect.TemplateFixElimGuardLayout.SyntaxReadback.annotation_skeleton_nl.
Qed.

(** Structural acceptance has priority. Otherwise use closed replay. *)
Definition fallbackb (Σ : global_env_ext) mf :=
  if skeleton_accepted Σ.1 mf then true else closed_replayb Σ mf.

Lemma fallback_accepts Σ mf :
  fallbackb Σ mf = true <->
  skeleton_accepted Σ.1 mf = true \/ closed_replayb Σ mf = true.
Proof.
  unfold fallbackb. destruct (skeleton_accepted Σ.1 mf); intuition discriminate.
Qed.

Lemma closed_replay_skeleton Σ mf :
  closed_replayb Σ mf = true ->
  closedn 0 (tFix (map guard_skeleton_def mf) 0) = true.
Proof.
  unfold closed_replayb, Representative.closed_replayb. cbn zeta.
  intro ok. do 4 apply andb_prop in ok as [ok _].
  rw canonical_skeleton. exact (PCUICFixShapeSkeleton.closedn_annotation_skeleton _ _ ok).
Qed.

Definition fallback_obs (Σ : global_env_ext) mf :=
  if skeleton_accepted Σ.1 mf then fix_obligation_list Σ.1 mf else
    @guard_obligations closed_replay Σ mf.

Definition fallback : GuardChecker :=
  {| guard := fun b Σ _ mf =>
       match b with Fix => fallbackb Σ mf = true | CoFix => False end;
     guard_obligations := fallback_obs |}.

Local Lemma fallback_transfer (Σ Σ' : global_env_ext) mf :
  answers_alike Σ.1 Σ'.1 lookup_ind ->
  (forall h, major_hint ReplayDepth.bound Σ (canonical mf) = Some h ->
    replay_data Σ' (canonical mf) = replay_data Σ (canonical mf)) ->
  fallbackb Σ mf = true ->
  fallbackb Σ' mf = true /\ fallback_obs Σ' mf = fallback_obs Σ mf.
Proof.
  intros alike keep. unfold fallbackb, fallback_obs.
  destruct (skeleton_accepted Σ.1 mf) eqn:old.
  - intros _. have yes := skeleton_accepted_lookups _ _ _ old (answers_alike_skeleton _ _ alike).
    rw yes. split; [reflexivity|].
    unfold fix_obligation_list. now rw (fix_obligations_lookups _ _ _ old alike).
  - unfold closed_replayb, Representative.closed_replayb. cbn zeta.
    intros ok. assert (accepted := ok).
    do 3 apply andb_prop in accepted as [accepted _].
    apply andb_prop in accepted as [_ accepted].
    destruct (lookup_replay_transfer _ _ _ [] _ keep accepted) as [yes obs].
    unfold lookup_replayb in accepted.
    destruct (major_hint _ _ _) as [h|] eqn:hint; [|discriminate].
    have same := keep _ eq_refl.
    destruct (replay_data Σ (canonical mf)) as [[[kn md] u]|] eqn:hd.
    2: { unfold major_hint in hint. now rw hd in hint. }
    rw canonical_data in same. rw canonical_data in hd.
    rw (rejection_data Σ Σ' mf kn md u hd same old).
    cbn [guard_obligations closed_replay Representative.closed_replay] in ok |- *.
    rw obs. split; [|reflexivity].
    rw yes. unfold lookup_replayb in ok. rw hint in ok.
    now rw accepted in ok.
Qed.

Lemma fallback_lookup (Σ Σ' : global_env_ext) mf :
  inductive_lookup_agree Σ.1 Σ'.1 ->
  fallbackb Σ mf = true ->
  fallbackb Σ' mf = true /\ fallback_obs Σ' mf = fallback_obs Σ mf.
Proof.
  intros keep. apply fallback_transfer; [exact (answers_alike_inductive _ _ keep)|].
  intros h hint. unfold major_hint in hint.
  destruct (replay_data Σ (canonical mf)) as [[[kn md] u]|] eqn:data; [|discriminate].
  exact (replay_data_kept _ _ _ _ _ _ keep data).
Qed.

Lemma fallback_pending Σ kn md mf (Σ' : global_env_ext) :
  answers_alike (arities_env Σ kn md).1 Σ'.1 lookup_ind ->
  (forall c, (c == kn) = false -> lookup_env Σ'.1 c = lookup_env Σ.1 c) ->
  fallbackb (arities_env Σ kn md) mf = true ->
  fallbackb Σ' mf = true /\ fallback_obs Σ' mf = fallback_obs (arities_env Σ kn md) mf.
Proof.
  intros alike other. apply fallback_transfer; [exact alike|].
  intros h. unfold major_hint, replay_data.
  destruct (major_type (canonical mf) 0); try discriminate.
  match goal with |- context [lookup_env (arities_env _ _ _).1 ?c] =>
    change (lookup_env (arities_env Σ kn md).1 c) with
      (if c == kn then Some (InductiveDecl (arities_decl md)) else lookup_env Σ.1 c);
    destruct (c == kn) eqn:cmp; [|now rw (other _ cmp)] end.
  destruct md as [fin n r pars bodies univs variance]. destruct bodies; discriminate.
Qed.

Lemma fallback_raise Σ mf mf' (raised : raised_mfix mf mf') :
  fallbackb Σ mf = true ->
  fallbackb Σ mf' = true /\ fallback_obs Σ mf' = fallback_obs Σ mf.
Proof.
  have e : map guard_skeleton_def mf' = map guard_skeleton_def mf.
  { now rw !map_guard_skeleton (raised_mfix_skeleton _ _ raised). }
  unfold fallbackb, fallback_obs, skeleton_accepted. rw e (fix_obligation_list_raise _ _ _ raised).
  unfold closed_replayb. cbn [guard_obligations closed_replay].
  rw (canonical_raise _ _ raised). now split.
Qed.

Section Laws.
Local Existing Instance fallback.
Local Lemma fallback_su Σ mf u decl :
  fallbackb Σ mf = true ->
  fallbackb (Σ.1,decl) (subst_instance_mfix mf u) = true /\
  forall (cf : checker_flags) Γ,
    All (on_obligation (@typing cf fallback Σ) Γ) (fallback_obs Σ mf) ->
    fallback_obs (Σ.1,decl) (subst_instance_mfix mf u) = map (si_ob u) (fallback_obs Σ mf).
Proof.
  unfold fallbackb, fallback_obs. cbn [fst].
  destruct (skeleton_accepted Σ.1 mf) eqn:old.
  - intros _. have gd : @fix_guard structural_guard_checker Σ [] mf.
    { apply structural_guard_spec. exact old. }
    have new := structural_fix_guard_subst_instance Σ [] mf u decl gd.
    apply structural_guard_spec in new.
    change (skeleton_accepted Σ.1 (subst_instance_mfix mf u) = true) in new.
    rw new. split; [reflexivity|]. intros cf Γ ty.
    eapply structural_map; [exact ty|]. intros obs eqn. exact (fix_obligations_lk_si _ _ _ _ eqn).
  - intros ok. destruct (closed_universes Σ mf u decl ok) as [new obs].
    unfold closed_replayb in ok.
    apply andb_prop in ok as [ok _]. apply andb_prop in ok as [_ fixed].
    have same := closedu_subst_instance u _ fixed.
    change (tFix (subst_instance_mfix (canonical mf) u) 0 = tFix (canonical mf) 0) in same.
    injection same as same.
    unfold skeleton_accepted in old |- *.
    rw canonical_skeleton in old. rw canonical_skeleton canonical_su same old new obs. now split.
Qed.

Local Lemma fallback_inst {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) (well : wf Σ) mf σ :
  fallbackb Σ mf = true ->
  fallbackb Σ (inst_mfix mf σ) = true /\
  forall Γ, All (on_obligation (typing Σ) Γ) (fallback_obs Σ mf) ->
    fallback_obs Σ (inst_mfix mf σ) = map (inst_ob σ) (fallback_obs Σ mf).
Proof.
  unfold fallbackb, fallback_obs. destruct (skeleton_accepted Σ.1 mf) eqn:old.
  - intros _. have yes := skeleton_accepted_inst Σ.1 (wfΣ := well) mf σ old.
    rw yes. split; [reflexivity|]. intros Γ ty.
    eapply structural_map; [exact ty|]. intros obs eqn.
    exact (fix_obligations_inst (wfΣ := well) mf σ obs eqn).
  - intros ok. destruct (closed_inst Σ mf σ ok) as [same obs].
    rw same old. rw same in obs. split; [exact ok|intros; exact obs].
Qed.

Theorem fallback_correct (cf : checker_flags) : @GuardCheckerCorrect cf fallback.
Proof.
  constructor.
  - constructor.
    + intros Σ Γ mf mf' raised ok. exact (proj1 (fallback_raise Σ mf mf' raised ok)).
    + intros Σ Γ mf mf' i same ok.
      change (fallbackb Σ mf' = true).
      unfold fallbackb, skeleton_accepted.
      rw -(guard_skeleton_upto_names _ _ _ same) -(closed_names Σ _ _ _ same). exact ok.
    + intros Σ Σ' Γ mf [_ keep _ _] ok.
      exact (proj1 (fallback_lookup Σ Σ' mf (fun k md => keep k _) ok)).
    + intros Σ kn md Γ mf _ ok.
      exact (proj1 (fallback_pending Σ kn md mf Σ (answers_alike_arities _ _ _) (fun _ _ => eq_refl) ok)).
    + intros flags Σ Γ Γ' mf _ ok. exact ok.
    + intros flags Σ Γ mf u decl _ ok. exact (proj1 (fallback_su Σ mf u decl ok)).
    + intros flags pc Σ well Γ Δ mf σ _ ok. exact (proj1 (fallback_inst Σ well mf σ ok)).
    + intros flags pc P Σ well Γ Δ mf f _ ok. rw rename_mfix_inst.
      exact (proj1 (fallback_inst Σ well mf (ren f) ok)).
  - constructor; intros; contradiction.
  - constructor.
    + intros Σ Σ' Γ mf [keep _] ok _. exact (proj2 (fallback_lookup Σ Σ' mf keep ok)).
    + intros Σ kn md Γ mf _ ok.
      exact (proj2 (fallback_pending Σ kn md mf Σ (answers_alike_arities _ _ _) (fun _ _ => eq_refl) ok)).
    + intros Σ kn md md' Γ mf ok.
      refine (proj2 (fallback_pending Σ kn md mf (arities_env Σ kn md')
        (answers_alike_arities_swap _ _ _ _) _ ok)).
      intros c other. change ((if c == kn then Some (InductiveDecl (arities_decl md'))
                               else lookup_env Σ.1 c) = lookup_env Σ.1 c). now rw other.
    + intros Σ Γ mf u decl ok ty. exact (proj2 (fallback_su Σ mf u decl ok) cf Γ ty).
    + intros pc Σ well Γ mf σ ok ty. exact (proj2 (fallback_inst Σ well mf σ ok) Γ ty).
    + intros pc Σ well Γ mf f ok ty. rw rename_mfix_inst.
      exact (proj2 (fallback_inst Σ well mf (ren f) ok) Γ ty).
    + intros Σ Γ mf mf' ok raised. exact (proj2 (fallback_raise Σ mf mf' raised ok)).
Qed.
End Laws.

Lemma fallback_body_stable (cf : checker_flags) : @GuardBodyStable cf fallback.
Proof.
  intros b Σ Σ' Γ mf agree _ accepted. destruct b; [|exact accepted].
  exact (proj1 (fallback_lookup Σ Σ' mf (ba_inductive _ _ agree) accepted)).
Qed.

Definition fallback_semantic_sound {cf : checker_flags} {pc : PositivityCriterion} :
    G.semantic_guard_sound cf fallback pc.
Proof.
  constructor.
  - intros Σ g _ env _ Γ mf hp.
    have ok : fallbackb Σ mf = true := hp.2.1.
    unfold fallbackb in ok. destruct (skeleton_accepted Σ.1 mf) eqn:route.
    + have premises : G.structural_prems (gc:=fallback) Σ g Γ mf.
      { destruct hp as (ctx & gd & ty & bd & wff & obs).
        refine (ctx, (gd, (ty, (bd, (wff, _))))).
        cbn [guard_obligations fallback] in obs. unfold fallback_obs in obs. now rw route in obs. }
      apply (G.structural_solution_of_environment Σ g env Γ mf premises).
      intros obs bf. destruct (G.fix_prems_obligations_real _ _ _ _ premises) as [obs' ho].
      exact (G.kernel_fix_checks_ok Σ.1 mf obs' _ _ _ ho (G.bf_map _ _ _ bf)
        (G.bf_lookup _ _ _ bf) (G.bf_kn_eq _ _ _ bf)).
    + refine (closed_solution Σ g env Γ mf hp ok _).
      change (@guard_obligations closed_replay Σ mf = fallback_obs Σ mf).
      unfold fallback_obs. now rw route.
  - intros Σ g _ Γ mf [_ [impossible _]]. exact impossible.
Defined.
End Fallback.

Lemma hints_local (a b : hints) Σ Γ mf (same : a Σ mf = b Σ mf) :
  replay_guardb a Σ Γ mf = replay_guardb b Σ Γ mf /\
  replay_obligations a Σ mf = replay_obligations b Σ mf.
Proof.
  have obs : replay_obligations a Σ mf = replay_obligations b Σ mf.
  { unfold replay_obligations. now rw same. }
  split; [|exact obs]. unfold replay_guardb. rw same.
  destruct (b Σ mf); [|reflexivity].
  destruct (replay_data Σ mf) as [[[kn md] u]|]; [|reflexivity].
  unfold replay_check, alignmentb. cbn zeta. f_equal. f_equal.
  apply block_congruent; first [exact obs | intros; reflexivity].
Qed.

(** Try the usual bound first. Smaller depths stop before one or more
    case splits. Always check the obligations generated at that depth. *)
Fixpoint search (test : nat -> bool) (n : nat) : option nat :=
  if test n then Some n else
  match n with 0 => None | S k => search test k end.

Lemma search_spec test n :
  match search test n with
  | Some k => k <= n /\ test k = true
  | None => forall k, k <= n -> test k = false
  end.
Proof.
  induction n as [|n ih]; cbn [search].
  - destruct (test 0) eqn:t; [now split|]. intros k le. replace k with 0 by lia. exact t.
  - destruct (test (S n)) eqn:t; [now split|].
    destruct (search test n) as [k|].
    + split; [lia|exact (proj2 ih)].
    + intros k le. destruct (Nat.eq_dec k (S n)) as [->|ne]; [exact t|apply ih; lia].
Qed.

Section Selection.
Context {cf : checker_flags}
  (stage : global_env_ext -> option template_staged_declarations).

Definition resolved (find : hints) Σ mf :=
  replay_guardb find Σ [] mf &&
  match ReplayCases.remaining Σ [] mf (replay_obligations find Σ mf) with
  | [] => true | _ => false end.

Definition candidate Σ mf n := resolved (from_stages n stage) Σ mf.

Definition depth Σ mf :=
  let bound := ReplayDepth.bound mf in
  if closedn 0 (tFix mf 0) then
    match search (candidate Σ mf) bound with
    | Some n => n | None => bound end
  else bound.

Definition selected : hints :=
  fun Σ mf => from_stages (depth Σ mf) stage Σ mf.

Lemma depth_bound Σ mf : depth Σ mf <= ReplayDepth.bound mf.
Proof.
  unfold depth. cbn zeta. destruct (closedn _ _); [|apply Nat.le_refl].
  have h := search_spec (candidate Σ mf) (ReplayDepth.bound mf).
  destruct (search _ _); [exact (proj1 h)|apply Nat.le_refl].
Qed.

Theorem resolved_iff Σ mf (closed : closedn 0 (tFix mf 0) = true) :
  resolved selected Σ mf = true <->
  exists n, n <= ReplayDepth.bound mf /\ candidate Σ mf n = true.
Proof.
  have [guard obs] := hints_local selected (from_stages (depth Σ mf) stage) Σ [] mf eq_refl.
  unfold resolved at 1. rw guard obs.
  change (candidate Σ mf (depth Σ mf) = true <-> exists n, n <= ReplayDepth.bound mf /\ candidate Σ mf n = true).
  split; [intro h; exists (depth Σ mf); exact (conj (depth_bound _ _) h)|].
  intros [n [le ok]]. unfold depth. rw closed.
  have h := search_spec (candidate Σ mf) (ReplayDepth.bound mf).
  destruct (search _ _); [exact (proj2 h)|].
  specialize (h n le). congruence.
Qed.

Local Instance selected_guard : GuardChecker := replay_guard selected.

(** One guard for the entire environment. No typing premise below needs
    to change its guard to the one used for the successful test. *)
Theorem selected_fix Σ mf i d n :
  closedn 0 (tFix mf 0) = true ->
  n <= ReplayDepth.bound mf -> candidate Σ mf n = true ->
  wf_fixpoint Σ mf -> nth_error mf i = Some d ->
  All_def_type_c (typing Σ) [] mf ->
  All_def_body_c (typing Σ) (fix_context mf) [] mf ->
  Σ ⨾ [] ⊢ tFix mf i : d.(dtype).
Proof.
  intros closed le done shape sel ty bd.
  have h := proj2 (resolved_iff Σ mf closed) (ex_intro _ n (conj le done)).
  unfold resolved in h. apply andb_true_iff in h as [guard obs].
  have gd : @fix_guard selected_guard Σ [] mf := guard.
  apply (type_Fix Σ [] mf i d localenv_nil gd sel ty bd shape).
  apply (ReplayCases.complete Σ [] mf _ localenv_nil (All_def_body_of_c bd)).
  change (All (on_obligation (typing Σ) []) (ReplayCases.remaining Σ [] mf (replay_obligations selected Σ mf))).
  destruct (ReplayCases.remaining _ _ _ _); [constructor|discriminate].
Qed.
End Selection.
End ReplaySelectionF.
