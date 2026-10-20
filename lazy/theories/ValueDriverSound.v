(* Distributed under the terms of the MIT license. *)
(** * WP-V4: soundness of the value-level conversion driver

    A functor over [ValueSpec.VALUE_ENGINE] (spec v5).  Part 0 lists the
    clauses the driver's soundness proof needs and v5 does not state (the
    gaps found by this WP, [VALUE_ENGINE_GAPS]); Part 1 is the invariant
    ("every value the driver holds means a typed term at the driver's
    context") and its preservation by each engine operation the driver
    calls; later parts are the driver steps. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICClosedTyp
  PCUICWfUniverses PCUICGlobalEnv PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedTypingUnique
  PCUICLiftSubst PCUICConversionBoundary PCUICCtxInst PCUICSubstitution PCUICContextSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICDeepNormalDeterminism
  PCUICNormalSound PCUICComputationalNormalComparison PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionComparison TemplateConversionSimulation PCUICConversionCongruence
  TemplateConversionPositive TemplateConversionWorkerPositive.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** Part 0 — what spec v5 does not state

    Found while stating the driver's steps against [VALUE_ENGINE]; each is
    needed by a step of plan §2.3 and none follows from v5's clauses.  They
    are stated here as a second functor parameter so that the proofs below
    are complete relative to them; they are PROPOSALS for spec v6 (to be
    reviewed as a spec change), not facts. *)
Module Type VALUE_ENGINE_GAPS (Import L : VALUE_ENGINE).

(** G1.  Weakening of [decode].  [decode] is stated at a depth, and every
    clause is stated at ONE depth; but the driver carries values under
    binders: η applies [v1]/[v2] (values at depth [d]) to the fresh level
    of depth [d] and needs their meaning at depth [d+1] ([apply_means] is
    stated at [#|Γ ,, vass …|]); the codomain closure of a product, the
    domain stored in the driver's value context, the bodies of a recursive
    block, the predicate and branches of a case: all are values created at
    [d] and used at [d + k].  A level [l] reads back as [tRel (d - 1 - l)],
    so one more binder lifts every free index by one; a level [l >= d] must
    not decode at [d] (as [decode_head]'s [HLevel] clause), otherwise this
    clause fails at [l = d].  Instance: the level clause of [il_to_tterm']
    is the only depth-dependent clause (plan §2.1). *)
Axiom decode_lift : forall P d v t,
  decode P d v = Some t -> decode P (S d) v = Some (Ast.lift 1 0 t).

Section Gaps.
Context {cf : checker_flags} {Σ : global_env_ext}
  {declarations : Ast.Env.global_declarations}.

(** G2.  Applying a CLOSURE of the view.  [view] exposes closures
    (a product's codomain, a λ's body, a recursive block's bodies, a case's
    predicate and branches) only through [decode_closure], the body under
    its [k] binders: the λ-nest's domains are not said to be the ones of
    the node.  [apply_means] needs a TYPED function [f] with [means v f];
    a λ-nest whose domains are unknown cannot be typed, so v5 gives no
    meaning to [apply cod [x]] (the codomain at an argument: η at a
    product, the domains of an application spine, the product case of
    [vrigid]) nor to the bodies of a block or the branches of a case under
    fresh levels.  The clause: a closure applied to the values of [ts]
    means its body instantiated (the β-reduct), with the origin certificate
    of [apply_means].  Instance: [apply] of a [Tclos] is [eval] of the body
    under the extended environment ([apply_sound]); [trbw]'s [td_clos]. *)
Axiom apply_closure_means : @spec_env cf Σ declarations -> forall n P Γ k c b ts B vs v',
  decode_closure P #|Γ| k c = Some (trans b) ->
  #|ts| = k -> Forall2 (fun v t => means P #|Γ| v t) vs ts ->
  typing Σ Γ (subst0 (List.rev ts) b) B ->
  apply n P c vs = Some v' ->
  ∥ @origin cf Σ P Γ (subst0 (List.rev ts) b) B v' ∥.
End Gaps.

(** G3.  The case frame's predicate.  v5's [decode_case] builds
    [pcontext := []] and [preturn := decode P d pred] (the whole λ-nest),
    while [trans] of a PCUIC case has [pcontext := map decl_name
    p.(pcontext)] (never empty on a typed case: the self binder) and
    [preturn := trans p.(preturn)] (the body).  So no value meaning a typed
    case has a view satisfying [view_means] (its decode would contain a
    [tCase] with [pcontext = []]); [view_means] is unprovable for any
    instance that loads a typed case.  The frame does not carry the
    predicate context's names, so [decode_case] cannot be fixed without
    them.  Proposal for v6: [FCase]/[HCase] carry [pnames : list aname]
    and [decode_case] uses [pcontext := pnames] and [preturn :=
    decode_closure P d #|pnames| pred].  Stated here without changing the
    view types: [pred_names P pred] are the names of the predicate
    closure's binders (instance: read off the predicate's [Ilam] nest), and
    [view_means_x] is [view_means] with the corrected case decoding; the
    driver's proofs use [view_means_x] only. *)
Parameter pred_names : prog -> value -> list aname.

Definition decode_case_x (P : prog) (d : nat) (ci : case_info) (u : Instance.t)
  (pars : list value) (pinv : option (list value)) (pred : value)
  (c : Ast.term) (brs : list (list aname * value)) : option Ast.term :=
  let names := pred_names P pred in
  match decodes P d pars, decode_closure P d #|names| pred, decode_branches P d brs with
  | Some pars', Some pred', Some brs' =>
    let pinv' := match pinv with Some l => decodes P d l | None => Some [] end in
    match pinv' with
    | Some pinv'' =>
      Some (Ast.tCase ci {| Ast.pparams := pars'; Ast.puinst := u; Ast.pcontext := names;
                            Ast.preturn := pred'; Ast.pinvert := option_map (fun _ => pinv'') pinv |}
              c brs')
    | None => None
    end
  | _, _, _ => None
  end.

Definition decode_head_x (P : prog) (d : nat) (h : vhead value) : option Ast.term :=
  match h with
  | HCase ci u pars pinv pred c brs =>
    match decode P d c with Some c' => decode_case_x P d ci u pars pinv pred c' brs | None => None end
  | _ => decode_head P d h
  end.

Definition decode_frame_x (P : prog) (d : nat) (F : vframe value) (x : Ast.term) : option Ast.term :=
  match F with
  | FCase ci u pars pinv pred brs => decode_case_x P d ci u pars pinv pred x brs
  | _ => decode_frame P d F x
  end.

Fixpoint decode_frames_x (P : prog) (d : nat) (K : list (vframe value)) (x : Ast.term) : option Ast.term :=
  match K with
  | [] => Some x
  | F :: K => match decode_frame_x P d F x with Some y => decode_frames_x P d K y | None => None end
  end.

Axiom view_means_x : forall P d v u h K,
  decode P d v = Some u ->
  view P v = (h, K) ->
  exists x, decode_head_x P d h = Some x /\ decode_frames_x P d K x = Some u.

End VALUE_ENGINE_GAPS.

(** ** Part 1 — the invariant and the operations *)
Module ValueDriverSound (L : VALUE_ENGINE) (X : VALUE_ENGINE_GAPS L).

Section Invariant.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Let env : @L.spec_env cf Σ declarations := (wfΣ, (hInj, translated)).
Local Abbreviation origin := (@L.origin cf Σ).

(** Weakening of the meaning (G1). *)
Lemma means_lift P d v t : L.means P d v t -> L.means P (S d) v (lift 1 0 t).
Proof.
  unfold L.means. intro decoded. rw trans_lift. exact (X.decode_lift _ _ _ _ decoded).
Qed.

Lemma means_lift_n P d v t k : L.means P d v t -> L.means P (k + d) v (lift k 0 t).
Proof.
  induction k as [|k ih] in |- *; intro meant.
  - cbn. rw lift0_id. exact meant.
  - change (S k + d)%nat with (S (k + d)). rw simpl_lift0.
    exact (means_lift _ _ _ _ (ih meant)).
Qed.

(** Transitivity of the conversion certificates the operations return. *)
Lemma value_trans_chain {Γ t u v A}
  (first : cumulSpec0 typing Σ Γ Conv t u A) (second : cumulSpec0 typing Σ Γ Conv u v A) :
  cumulSpec0 typing Σ Γ Conv t v A.
Proof.
  eapply cumul_Trans; [|exact first|exact second].
  exact (typing_closed_context (wfΣ := wfΣ) (cumul_typing wfΣ _ Conv _ _ _ first).1).
Qed.

Lemma origin_before {P Γ t u A v'}
  (first : cumulSpec0 typing Σ Γ Conv t u A) (rest : origin P Γ u A v') :
  origin P Γ t A v'.
Proof.
  destruct rest as [w [meant converted]]. exists w. split; [exact meant|].
  exact (value_trans_chain first converted).
Qed.

(** [whnf] keeps the invariant (VL1, its head shape dropped: soundness
    reads only the conversion). *)
Lemma whnf_conv delta n P {Γ t A v v'}
  (typed : typing Σ Γ t A) (meant : L.means P #|Γ| v t)
  (computed : L.whnf delta n P v = Some v') : ∥ origin P Γ t A v' ∥.
Proof.
  destruct (L.whnf_origin env delta n P Γ t A v v' typed meant computed) as [[u [m [c _]]]].
  sq. exists u. exact (m, c).
Qed.

(** [unfold1] keeps the invariant (VL1c). *)
Lemma unfold1_conv n P {Γ t A v v'}
  (typed : typing Σ Γ t A) (meant : L.means P #|Γ| v t)
  (computed : L.unfold1 n P v = Some v') : ∥ origin P Γ t A v' ∥.
Proof.
  destruct (L.unfold1_means env n P Γ t A v v' typed meant computed) as [[u [m [c _]]]].
  sq. exists u. exact (m, c).
Qed.

(** [fresh]: the binder entered at depth [d] is [tRel 0] one level down. *)
Lemma means_fresh P d : L.means P (S d) (L.fresh P d) (tRel 0).
Proof.
  unfold L.means. rw (L.fresh_means P d (S d)); [lia|]. cbn [trans]. do 2 f_equal. lia.
Qed.

(** η on a value (VL1b + G1): a function value applied to the fresh level
    of its depth means the η-expansion's body. *)
Lemma eta_apply n P {Γ na sa sb A B t s v w}
  (sorted : typing Σ Γ (tProd na sa sb A B) (tSort s))
  (typed : typing Σ Γ t (tProd na sa sb A B))
  (meant : L.means P #|Γ| v t)
  (computed : L.apply n P v [L.fresh P #|Γ|] = Some w) :
  ∥ origin P (Γ ,, vass na sa A)
      (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0)) B w ∥.
Proof.
  destruct (eta_expansion_typing (sq wfΣ) (sq sorted) (sq typed)) as [body].
  exact (L.apply_means env n P (Γ ,, vass na sa A) (lift0 1 t)
    [mk_app_annot na sa sb (lift0 1 A) (lift 1 1 B) (tRel 0)] B v [L.fresh P #|Γ|] w
    body (means_lift _ _ _ _ meant) ltac:(constructor; [exact (means_fresh P #|Γ|)|constructor]) computed).
Qed.

(** A closure of one argument at the fresh level (G1 + G2): the codomain of
    a product, at the product's own binder. *)
Lemma closure_fresh1 n P {Γ d0 B T c w}
  (body : L.decode_closure P #|Γ| 1 c = Some (trans B))
  (typed : typing Σ (Γ ,, d0) B T)
  (computed : L.apply n P c [L.fresh P #|Γ|] = Some w) :
  ∥ origin P (Γ ,, d0) B T w ∥.
Proof.
  unfold L.decode_closure in body.
  destruct (L.decode P #|Γ| c) as [T0|] eqn:decoded; [|discriminate].
  destruct T0; try discriminate body. cbn in body. injection body as erased.
  pose proof (lifted := X.decode_lift _ _ _ _ decoded). cbn [Ast.lift] in lifted.
  assert (body' : L.decode_closure P #|Γ ,, d0| 1 c = Some (trans (lift 1 1 B))).
  { unfold L.decode_closure. cbn [length]. rw lifted. cbn. now rw trans_lift erased. }
  pose proof (inst := ComputationalComparison.comp_subst_rel0_lift_id B). unfold subst1 in inst.
  assert (typed' : typing Σ (Γ ,, d0) (subst0 (List.rev [tRel 0]) (lift 1 1 B)) T).
  { cbn [List.rev app]. now rw inst. }
  pose proof (X.apply_closure_means env n P (Γ ,, d0) 1 c (lift 1 1 B) [tRel 0] T
    [L.fresh P #|Γ|] w body' eq_refl
    ltac:(constructor; [exact (means_fresh P #|Γ|)|constructor]) typed' computed) as res.
  cbn [List.rev app] in res. now rw inst in res.
Qed.

(** The conversion certificates compose: a step on each side and a
    conversion of the results (at any type of the left result). *)
Lemma conv_chain {Γ t t' u u' T U T'}
  (lt : cumulSpec0 typing Σ Γ Conv t t' T) (ru : cumulSpec0 typing Σ Γ Conv u u' U)
  (mid : cumulSpec0 typing Σ Γ Conv t' u' T') : cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  pose proof (t'T := (cumul_typing wfΣ _ Conv _ _ _ lt).2).
  pose proof (midT := conv_retarget (wfΣ := wfΣ) mid t'T).
  pose proof (u'T := (cumul_typing wfΣ _ Conv _ _ _ midT).2).
  pose proof (back := conv_retarget (wfΣ := wfΣ) (cumul_Sym _ _ _ Conv _ _ _ ru) u'T).
  exact (value_trans_chain lt (value_trans_chain midT back)).
Qed.

(** The driver's context of values: entry [i] is the type of [tRel i],
    meant at the current depth (the PCUIC typing of [tRel i]). *)
Definition vctx_ok (P : L.prog) (Γv : list L.value) (Γ : context) : Prop :=
  (#|Γv| = #|Γ|) /\
  (forall i v decl, nth_error Γv i = Some v -> nth_error Γ i = Some decl ->
    L.means P #|Γ| v (lift0 (S i) decl.(decl_type))).

Lemma vctx_ok_push P {Γv Γ dom na sa A}
  (ok : vctx_ok P Γv Γ) (meant : L.means P #|Γ| dom A) :
  vctx_ok P (dom :: Γv) (Γ ,, vass na sa A).
Proof.
  destruct ok as [same entries]. split; [cbn; lia|].
  intros [|i] v decl; cbn [nth_error].
  - intros [= <-] [= <-]. exact (means_lift _ _ _ _ meant).
  - intros fv fd. rw simpl_lift0. exact (means_lift _ _ _ _ (entries _ _ _ fv fd)).
Qed.

(** The view of a product (G3's [view_means_x]). *)
Lemma vprod_view P {Γ : context} {U v na dom cod}
  (meant : L.means P #|Γ| v U) (viewed : L.view P v = (HProd na dom cod, [])) :
  exists sa sb A B, U = tProd na sa sb A B /\ L.means P #|Γ| dom A /\
    L.decode_closure P #|Γ| 1 cod = Some (trans B).
Proof.
  destruct (X.view_means_x _ _ _ _ _ _ meant viewed) as [x [head frames]].
  cbn [X.decode_frames_x] in frames. injection frames as ->.
  cbn [X.decode_head_x L.decode_head] in head.
  destruct (L.decode P #|Γ| dom) as [A'|] eqn:mdom; [|discriminate].
  destruct (L.decode_closure P #|Γ| 1 cod) as [B'|] eqn:mcod; [|discriminate].
  injection head as shape.
  destruct (template_trans_product_inv _ _ _ _ (eq_sym shape)) as [sa [sb [A [B [[-> eA] eB]]]]].
  exists sa, sb, A, B. split; [reflexivity|split].
  - unfold L.means. now rw mdom eA.
  - now rw eB.
Qed.

End Invariant.

(** ** Part 2 — the driver, over [VALUE_ENGINE]

    The block of plan §2.3, function by function as WP-V1's prototype
    ([lv-V1]'s [ValueDriver.v], written on the instance's own types), but
    on [VALUE_ENGINE]'s operations only, so that its soundness is a
    functor.  Where the prototype uses an instance operation the interface
    does not have, the functor uses the interface's equivalent ([inject]
    for a value built from a term, [apply] of a closure for a value built
    from code and an environment, [fresh] for a level's value, [plug] for
    an accumulator built on a neutral); see the packet's table.  [None] is
    undecided; the branches this version leaves undecided are marked
    LIMIT and listed in the packet. *)
Abbreviation vview := (vhead L.value * list (vframe L.value))%type.

Section Driver.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).
Local Notation "x &&? y" := (template_and x (fun _ => y)) (at level 45, right associativity).

(** The kernel's flex heads: a constant (`ConstKey`) or a variable
    (`RelKey`); [unfold1] decides whether it unfolds. *)
Definition vflex (h : vhead L.value) : option (kername + nat) :=
  match h with HConst c _ => Some (inl c) | HLevel l => Some (inr l) | _ => None end.

Definition vkey_eqb (k k' : kername + nat) : bool :=
  match k, k' with
  | inl c, inl c' => eqb c c' | inr l, inr l' => Nat.eqb l l' | _, _ => false
  end.

(** The value of the type of level [l] (de Bruijn index [#|Γv| - 1 - l]). *)
Definition level_type (Γv : list L.value) (l : nat) : option L.value := nth_error Γv (#|Γv| - 1 - l).

(** The projections of a record value ([template_record_projections]),
    built by [inject] of [tProj p (tRel 0)] closed by the value. *)
Definition vprojs (d : nat) (ind : inductive) (npars count : nat) (v : L.value) : option (list L.value) :=
  monad_map (fun k => L.inject P d [v] (Ast.tProj (mkProjection ind npars k) (Ast.tRel 0))) (seq 0 count).

Definition vsplit_args (K : list (vframe L.value)) : option (list L.value) :=
  match K with [] => Some [] | [FApp a] => Some a | _ => None end.

Fixpoint vreduce (fuel : nat) (Γv : list L.value) (delta : bool) (v : L.value) {struct fuel} : option L.value :=
  match fuel with
  | 0 => None
  | S n =>
    let* w := L.whnf delta n P v in
    match L.view P w with
    | (HCase _ _ _ _ _ _ _, _) => Some w   (* LIMIT: the singleton step (plan §2.5) *)
    | (HProjCoFix _ _, _) => None          (* LIMIT, gap G6: no interface operation unfolds a cofixpoint *)
    | _ => Some w
    end
  end

(** [ccnv] at a type ([template_compare_with] + [template_compare_step]). *)
with vcompare (fuel : nat) (Γv : list L.value) (A : L.value) (s : sort) (v1 v2 : L.value) {struct fuel}
  : option bool :=
  match fuel with
  | 0 => None
  | S n =>
    if Sort.is_sprop s then Some true else
    let* A' := vreduce n Γv true A in
    match L.view P A' with
    | (HProd na dom cod, []) =>
      let x := L.fresh P #|Γv| in
      let* w1 := L.apply n P v1 [x] in
      let* w2 := L.apply n P v2 [x] in
      let* c := L.apply n P cod [x] in
      vcompare n (dom :: Γv) c s w1 w2
    | (HInd i u, K) =>
      let* (md, id) := template_inductive declarations i in
      if template_eta_record id then
        let* cd := nth_error id.(Ast.Env.ind_ctors) 0 in
        let* args := vsplit_args K in
        let* p1 := vprojs #|Γv| i md.(Ast.Env.ind_npars) #|id.(Ast.Env.ind_projs)| v1 in
        let* p2 := vprojs #|Γv| i md.(Ast.Env.ind_npars) #|id.(Ast.Env.ind_projs)| v2 in
        vtelescope n Γv [] (template_constructor_telescope i u md cd) (args ++ p1) (args ++ p2)
      else veqappr n Γv v1 v2
    | _ => veqappr n Γv v1 v2
    end
  end

(** Types as types ([template_compare_types]): their type is a sort, so
    neither η nor record η applies. *)
with vtypes (fuel : nat) (Γv : list L.value) (A B : L.value) {struct fuel} : option bool :=
  match fuel with
  | 0 => None
  | S n => veqappr n Γv A B
  end

(** [template_compare_telescope] on values: each argument at its
    declaration's type under the left values before it ([inject]). *)
with vtelescope (fuel : nat) (Γv : list L.value) (values : list L.value) (tel : Ast.Env.context)
    (xs ys : list L.value) {struct fuel} : option bool :=
  match fuel with
  | 0 => None
  | S n =>
    match tel with
    | [] => match xs, ys with [], [] => Some true | _, _ => Some false end
    | d :: tel =>
      match d.(TemplateBasicAst.decl_body) with
      | Some b => let* bv := L.inject P #|Γv| values b in vtelescope n Γv (bv :: values) tel xs ys
      | None =>
        match xs, ys with
        | x :: xs, y :: ys =>
          let* ty := L.inject P #|Γv| values d.(TemplateBasicAst.decl_type) in
          vcompare n Γv ty (template_relevance_sort d.(TemplateBasicAst.decl_name).(binder_relevance)) x y &&?
          vtelescope n Γv (x :: values) tel xs ys
        | _, _ => Some false
        end
      end
    end
  end

(** [eqappr]: both sides at δ off (driver heads stepped), then [eqwhnf]. *)
with veqappr (fuel : nat) (Γv : list L.value) (v1 v2 : L.value) {struct fuel} : option bool :=
  match fuel with
  | 0 => None
  | S n =>
    let* w1 := vreduce n Γv false v1 in
    let* w2 := vreduce n Γv false v2 in
    veqwhnf n Γv w1 w2
  end

(** [eqwhnf]'s lazy δ ([conversion.ml:440-481], [:583-603]): two flex
    heads with the same key compare their stacks first; on anything but
    [Some true] the oracle's side is unfolded one step (the other if it
    declines); a flex head against a rigid one is fully reduced. *)
with veqwhnf (fuel : nat) (Γv : list L.value) (w1 w2 : L.value) {struct fuel} : option bool :=
  match fuel with
  | 0 => None
  | S n =>
    let hk1 := L.view P w1 in
    let hk2 := L.view P w2 in
    match vflex (fst hk1), vflex (fst hk2) with
    | Some k1, Some k2 =>
      let left _ := match L.unfold1 n P w1 with
        | Some w1' => let* w1'' := vreduce n Γv false w1' in Some (veqwhnf n Γv w1'' w2)
        | None => None end in
      let right _ := match L.unfold1 n P w2 with
        | Some w2' => let* w2'' := vreduce n Γv false w2' in Some (veqwhnf n Γv w1 w2'')
        | None => None end in
      let unfold_one _ :=
        match (if oracle k1 k2 then left tt else right tt) with
        | Some r => r
        | None => match (if oracle k1 k2 then right tt else left tt) with
          | Some r => r
          | None => vneutral n Γv hk1 hk2
          end
        end in
      if vkey_eqb k1 k2 then
        match vneutral n Γv hk1 hk2 with Some true => Some true | _ => unfold_one tt end
      else unfold_one tt
    | Some _, None =>
      let* w1' := vreduce n Γv true w1 in vfinal n Γv (L.view P w1') hk2
    | None, Some _ =>
      let* w2' := vreduce n Γv true w2 in vfinal n Γv hk1 (L.view P w2')
    | None, None => vrigid n Γv hk1 hk2
    end
  end

(** After full δ on one side: heads only, no more unfolding. *)
with vfinal (fuel : nat) (Γv : list L.value) (hk1 hk2 : vview) {struct fuel} : option bool :=
  match fuel with
  | 0 => None
  | S n =>
    match vflex (fst hk1), vflex (fst hk2) with
    | None, None => vrigid n Γv hk1 hk2
    | Some _, Some _ => vneutral n Γv hk1 hk2
    | _, _ => Some false
    end
  end

(** [eqwhnf]'s rigid cases ([compare_heads]): sorts, products, else the
    neutral comparison. *)
with vrigid (fuel : nat) (Γv : list L.value) (hk1 hk2 : vview) {struct fuel} : option bool :=
  match fuel with
  | 0 => None
  | S n =>
    match hk1, hk2 with
    | (HSort s1, []), (HSort s2, []) => universes.(template_sort_compare) s1 s2
    | (HProd na dom cod, []), (HProd na' dom' cod', []) =>
      if eqb na.(binder_relevance) na'.(binder_relevance) then
        vtypes n Γv dom dom' &&?
        (let x := L.fresh P #|Γv| in
         let* c1 := L.apply n P cod [x] in
         let* c2 := L.apply n P cod' [x] in
         vtypes n (dom :: Γv) c1 c2)
      else Some false
    | _, _ => vneutral n Γv hk1 hk2
    end
  end

(** [convert_stacks]: the heads, then the frames from the head outwards,
    the arguments at the domains of the head's type.  Inductives and
    constructors are saturated nodes (PCUIC [tInd]/[tConstruct] carry their
    arguments): their arguments walk the declared telescope, as
    [cumul_Ind]/[cumul_Construct] compare them. *)
with vneutral (fuel : nat) (Γv : list L.value) (hk1 hk2 : vview) {struct fuel} : option bool :=
  match fuel with
  | 0 => None
  | S n =>
    match hk1, hk2 with
    | (HLevel l, K1), (HLevel l', K2) =>
      if Nat.eqb l l' then
        let* ty := level_type Γv l in vframes n Γv ty (L.fresh P l) K1 K2
      else Some false
    | (HConst c u, K1), (HConst c' u', K2) =>
      if eqb c c' then
        universes.(template_instance_compare) u u' &&?
        (let* d := template_lookup declarations c in
         match d with
         | Ast.Env.ConstantDecl cb =>
           let* ty := L.inject P #|Γv| [] (subst_instance u cb.(Ast.Env.cst_type)) in
           let* cur := L.inject P #|Γv| [] (Ast.tConst c u) in
           vframes n Γv ty cur K1 K2
         | _ => None
         end)
      else Some false
    | (HInd i u, K1), (HInd i' u', K2) =>
      if eqb i i' then
        universes.(template_instance_compare) u u' &&?
        (let* (md, id) := template_inductive declarations i in
         let* a1 := vsplit_args K1 in
         let* a2 := vsplit_args K2 in
         vtelescope n Γv [] (template_inductive_telescope u md id) a1 a2)
      else Some false
    | (HConstruct i k u, K1), (HConstruct i' k' u', K2) =>
      if eqb i i' && Nat.eqb k k' then
        universes.(template_instance_compare) u u' &&?
        (let* (md, cd) := template_constructor declarations i k in
         let* a1 := vsplit_args K1 in
         let* a2 := vsplit_args K2 in
         vtelescope n Γv [] (template_constructor_telescope i u md cd) a1 a2)
      else Some false
    | (HSort s1, []), (HSort s2, []) => universes.(template_sort_compare) s1 s2
    | _, _ => None   (* LIMIT: recursive blocks, the driver heads, mismatched heads *)
    end
  end

(** The frames of two neutral spines, from the head outwards; [ty] is the
    type of the spine so far and [cur] its value. *)
with vframes (fuel : nat) (Γv : list L.value) (ty cur : L.value) (K1 K2 : list (vframe L.value)) {struct fuel}
  : option bool :=
  match fuel with
  | 0 => None
  | S n =>
    match K1, K2 with
    | [], [] => Some true
    | FApp xs :: K1, FApp ys :: K2 =>
      if Nat.eqb #|xs| #|ys| then
        match vargs n Γv ty cur xs ys with
        | Some (Some (ty', cur')) => vframes n Γv ty' cur' K1 K2
        | Some None => Some false
        | None => None
        end
      else Some false
    | _, _ => None   (* LIMIT: projection, case and fixpoint frames *)
    end
  end

(** The arguments of an application frame at the products of [ty]:
    [Some (Some (ty', cur'))] all convertible, with the type and value
    after them; [Some None] a pair is not. *)
with vargs (fuel : nat) (Γv : list L.value) (ty cur : L.value) (xs ys : list L.value) {struct fuel}
  : option (option (L.value * L.value)) :=
  match fuel with
  | 0 => None
  | S n =>
    match xs, ys with
    | [], [] => Some (Some (ty, cur))
    | x :: xs, y :: ys =>
      let* ty' := vreduce n Γv true ty in
      match L.view P ty' with
      | (HProd na dom cod, []) =>
        match vcompare n Γv dom (template_relevance_sort na.(binder_relevance)) x y with
        | Some true =>
          let* ty2 := L.apply n P cod [x] in
          let* cur2 := L.apply n P cur [x] in
          vargs n Γv ty2 cur2 xs ys
        | Some false => Some None
        | None => None
        end
      | _ => None
      end
    | _, _ => Some None
    end
  end.

(** The entry point: the term-level fast test, proof irrelevance, ONE
    load of the problem (the type, both sides and the context's types, at
    depth [#|Γ|]: [value_goals], as the prototype), then [vcompare]. *)
Definition value_goals (Γ : Ast.Env.context) (A t u : Ast.term) : list Ast.term :=
  A :: t :: u :: mapi (fun j d => Ast.lift (S j) 0 d.(TemplateBasicAst.decl_type)) Γ.
End Driver.

Definition value_compare (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison) (oracle : kername + nat -> kername + nat -> bool)
  (fuel : nat) (Γ : Ast.Env.context) (A : Ast.term) (s : sort) (t u : Ast.term) : option bool :=
  if TemplateSyntacticComparison.template_syntax_equal fuel t u then Some true else
  if Sort.is_sprop s then Some true else
  match L.load fuel declarations Γ (value_goals Γ A t u) with
  | Some (P, vA :: vt :: vu :: hyps) => vcompare declarations universes oracle P fuel hyps vA s vt vu
  | _ => None
  end.

(** ** Part 3 — the level facts: one per function of the block, at one
    budget, on values meaning typed terms (the value-level analogue of
    [TemplateConversionLevelSpec]); [vsound_at fuel] collects them, and
    every fact at [S n] follows from [vsound_at n] (the proof files). *)
Section Levels.
Context {cf : checker_flags} {Σ : global_env_ext} (declarations : Ast.Env.global_declarations)
  (oracle : kername + nat -> kername + nat -> bool) (P : L.prog).
Local Abbreviation universes := (template_constraint_universes Σ).

Definition lv_reduce (fuel : nat) : Prop :=
  forall delta Γ Γv t A v v', vctx_ok P Γv Γ ->
  typing Σ Γ t A -> L.means P #|Γ| v t ->
  vreduce declarations universes oracle P fuel Γv delta v = Some v' -> ∥ @L.origin cf Σ P Γ t A v' ∥.

Definition lv_terms (compare : list L.value -> L.value -> sort -> L.value -> L.value -> option bool) : Prop :=
  forall Γ Γv A s r t u vA vt vu, vctx_ok P Γv Γ ->
  typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s ->
  typing Σ Γ t A -> typing Σ Γ u A ->
  L.means P #|Γ| vA A -> L.means P #|Γ| vt t -> L.means P #|Γ| vu u ->
  compare Γv vA r vt vu = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

(** An untyped comparison: accepted values are convertible at every type
    of the left one ([level_neutrals]). *)
Definition lv_neutrals (cmp : list L.value -> L.value -> L.value -> option bool) : Prop :=
  forall Γ Γv t u T U vt vu, vctx_ok P Γv Γ ->
  typing Σ Γ t T -> typing Σ Γ u U ->
  L.means P #|Γ| vt t -> L.means P #|Γ| vu u ->
  cmp Γv vt vu = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.

(** The same, read through the views of two values. *)
Definition lv_views (cmp : list L.value -> vview -> vview -> option bool) : Prop :=
  forall Γ Γv t u T U w1 w2, vctx_ok P Γv Γ ->
  typing Σ Γ t T -> typing Σ Γ u U ->
  L.means P #|Γ| w1 t -> L.means P #|Γ| w2 u ->
  cmp Γv (L.view P w1) (L.view P w2) = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.

(** [template_compare_prefix_sound] on values. *)
Definition lv_telescope (fuel : nat) : Prop :=
  forall Γ Γv tel Δ s s' args args' vals xs ys, vctx_ok P Γv Γ ->
  ∥ PCUICSubstCongr.conv_subslet2 (Σ := Σ) Γ s s' Δ Δ ∥ ->
  ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥ ->
  ∥ ctx_inst (typing Σ) Γ args (subst_telescope s 0 tel) ∥ ->
  ∥ ctx_inst (typing Σ) Γ args' (subst_telescope s' 0 tel) ∥ ->
  L.decodes P #|Γ| vals = Some (map trans s) ->
  Forall2 (fun v t => L.means P #|Γ| v t) xs args ->
  Forall2 (fun v t => L.means P #|Γ| v t) ys args' ->
  vtelescope declarations universes oracle P fuel Γv vals (trans_local tel) xs ys = Some true ->
  ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' (subst_telescope s 0 tel) ∥.

(** The arguments of two application spines, at the products of a type of
    the left function ([template_compare_argument_spine_accepts]). *)
Definition lv_args (fuel : nat) : Prop :=
  forall Γ Γv f g F zs1 zs2 T U ty cur xs ys ty' cur', vctx_ok P Γv Γ ->
  typing Σ Γ f F -> L.means P #|Γ| ty F -> cumulSpec0 typing Σ Γ Conv f g F ->
  typing Σ Γ (mkApps f zs1) T -> typing Σ Γ (mkApps g zs2) U ->
  Forall2 (fun v t => L.means P #|Γ| v t) xs (map aa_arg zs1) ->
  Forall2 (fun v t => L.means P #|Γ| v t) ys (map aa_arg zs2) ->
  vargs declarations universes oracle P fuel Γv ty cur xs ys = Some (Some (ty', cur')) ->
  ∥ cumulSpec0 typing Σ Γ Conv (mkApps f zs1) (mkApps g zs2) T ∥ /\
  exists T', L.means P #|Γ| ty' T' /\ ∥ typing Σ Γ (mkApps f zs1) T' ∥.

(** The application frames of two neutral spines. *)
Fixpoint vfapps (K : list (vframe L.value)) : option (list L.value) :=
  match K with
  | [] => Some []
  | FApp xs :: K => option_map (app xs) (vfapps K)
  | _ :: _ => None
  end.

Definition lv_frames (fuel : nat) : Prop :=
  forall Γ Γv f g F T U ty cur K1 K2, vctx_ok P Γv Γ ->
  vframes declarations universes oracle P fuel Γv ty cur K1 K2 = Some true ->
  exists xs ys, vfapps K1 = Some xs /\ vfapps K2 = Some ys /\
  forall zs1 zs2,
  typing Σ Γ f F -> L.means P #|Γ| ty F -> cumulSpec0 typing Σ Γ Conv f g F ->
  typing Σ Γ (mkApps f zs1) T -> typing Σ Γ (mkApps g zs2) U ->
  Forall2 (fun v t => L.means P #|Γ| v t) xs (map aa_arg zs1) ->
  Forall2 (fun v t => L.means P #|Γ| v t) ys (map aa_arg zs2) ->
  ∥ cumulSpec0 typing Σ Γ Conv (mkApps f zs1) (mkApps g zs2) T ∥.

Record vsound_at (fuel : nat) : Prop := {
  vs_reduce : lv_reduce fuel;
  vs_compare : lv_terms (vcompare declarations universes oracle P fuel);
  vs_types : lv_neutrals (vtypes declarations universes oracle P fuel);
  vs_telescope : lv_telescope fuel;
  vs_eqappr : lv_neutrals (veqappr declarations universes oracle P fuel);
  vs_eqwhnf : lv_neutrals (veqwhnf declarations universes oracle P fuel);
  vs_final : lv_views (vfinal declarations universes oracle P fuel);
  vs_rigid : lv_views (vrigid declarations universes oracle P fuel);
  vs_neutral : lv_views (vneutral declarations universes oracle P fuel);
  vs_frames : lv_frames fuel;
  vs_args : lv_args fuel
}.
End Levels.

End ValueDriverSound.
