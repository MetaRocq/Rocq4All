(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Conversion by a view and shallow reduction

    Reflexivity and SProp proof irrelevance conclude immediately. Otherwise
    the view exposes certified computational head steps on either side. The
    public entry point first reduces both heads using accessibility from deep
    normalization. Its structural comparison budget bounds recursive
    congruence; exhaustion invokes the complete deep checker. *)
From MetaRocq.Utils Require Import utils.
From Equations Require Import Equations.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICReflect PCUICEquality
  PCUICCtxInst
  PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICClosedTyp
  PCUICAnnotatedCumulTyping PCUICWfUniverses PCUICOnFreeVars.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr
  PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalCertificate PCUICNormalSound
  PCUICNormalInjectivity PCUICComputationalNormalSound PCUICComputationalNormalComparison
  PCUICDeepNormalDeterminism PCUICNormalComplete PCUICComputationalNormalCertification.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Export PCUICSafeConversion.
From MetaRocq.SafeChecker Require Import PCUICConversionCongruence.
From Stdlib Require Import Init.Wf.

Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Views.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** The nonproof normalization constructor exposes a weak-head reduction and
    leaves a deep normalization certificate at its weak-head endpoint. *)
Lemma deep_normal_head_certificate {Γ t n A nA s}
    (normal : deep_normal Σ Γ t n A nA s)
    (nonproof : Sort.is_sprop s = false) :
    {u : term & whred Σ Γ t u * whnf Σ Γ u *
      {A' : term & deep_normal_whnf Σ Γ u n A' nA s}}.
Proof.
  unfold deep_normal in normal. depelim normal; [|discriminate nonproof].
  match goal with
  | h : normal_derivation Σ (nj_red_term _ _ _ _ _) |- _ =>
      depelim h
  end.
  exists t'. split; [split; [exact normal2_1|exact normal2_2]|].
  exists A'. exact normal3.
Defined.

(** Determinism and the impossibility of stepping from a weak-head normal
    form turn any certified terminating path into accessibility for every
    computational weak-head step from its source. *)
Definition weak_head_accessibility_statement (j : normalization_judgment) :
    Type :=
  match j with
  | nj_red Γ t u => whnf Σ Γ u ->
      Acc (fun x y => inhabited (whred1 Σ Γ y x)) t
  | _ => unit
  end.

Lemma normal_derivation_weak_head_accessible (wfΣ : wf Σ) j
    (h : normal_derivation Σ j) : weak_head_accessibility_statement j.
Proof.
  induction h; cbn [weak_head_accessibility_statement] in *; try exact tt.
  - intro normal. constructor. intros successor [step].
    exfalso. exact (PCUICDeepNormalDeterminism.deep_whnf_nostep wfΣ normal step).
  - intro normal. constructor. intros successor [step].
    pose proof (PCUICDeepNormalDeterminism.weak_head_step_unique
      wfΣ _ _ _ _ h1 step) as same.
    subst successor. exact (IHh2 normal).
Qed.

Lemma deep_normal_weak_head_accessible (wfΣ : wf Σ) {Γ t n A nA s}
    (normal : deep_normal Σ Γ t n A nA s)
    (nonproof : Sort.is_sprop s = false) :
    Acc (fun x y => inhabited (whred1 Σ Γ y x)) t.
Proof.
  destruct (deep_normal_head_certificate normal nonproof)
    as [u [[red head] [A' deep]]].
  exact (normal_derivation_weak_head_accessible wfΣ _ red head).
Qed.

(** The same accessibility can be obtained from the assumed certified
    normalization, without calling the computational normalizer. *)
Definition certified_weak_head_accessibility_statement (j : C.normalization_judgment) :
    Type :=
  match j with
  | C.nj_red Γ t u => C.whnf Σ Γ u ->
      Acc (fun x y => inhabited (C.whred1 Σ Γ y x)) t
  | _ => unit
  end.

Lemma certified_derivation_weak_head_accessible
    (wfΣ : wf Σ) (hNorm : C.DeepNormalizationIn Σ)
    (hInj : Property1 Σ) j (h : C.certified_derivation Σ j) :
    certified_weak_head_accessibility_statement j.
Proof.
  induction h; cbn [certified_weak_head_accessibility_statement] in *;
    try exact tt.
  - intro normal. constructor. intros successor [step].
    exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj normal step).
  - intro normal. constructor. intros successor [step].
    pose proof (PCUICNormalComplete.weak_head_step_unique wfΣ _ _ _ _ h1 step)
      as same.
    subst successor. exact (IHh2 normal).
Qed.

Lemma certified_deep_normal_head {Γ t n A nA s}
    (normal : C.deep_normal Σ Γ t n A nA s)
    (nonproof : Sort.is_sprop s = false) :
    {u : term & C.whred Σ Γ t u * C.whnf Σ Γ u}.
Proof.
  unfold C.deep_normal in normal. depelim normal; [|discriminate nonproof].
  match goal with
  | h : C.certified_derivation Σ (C.nj_red_term _ _ _ _ _) |- _ =>
      depelim h
  end.
  exists t'. split; assumption.
Defined.

Lemma certified_normal_weak_head_accessible
    (wfΣ : wf Σ) (hNorm : C.DeepNormalizationIn Σ)
    (hInj : Property1 Σ) {Γ t A s}
    (typed : typing Σ Γ t A) (sorted : typing Σ Γ A (tSort s))
    (nonproof : Sort.is_sprop s = false) :
    Acc (fun x y => inhabited (C.whred1 Σ Γ y x)) t.
Proof.
  destruct (C.deep_type_normalization_in typed sorted) as [nA [n normal]].
  destruct (certified_deep_normal_head normal nonproof) as [u [red head]].
  exact (certified_derivation_weak_head_accessible wfΣ hNorm hInj _ red head).
Qed.

(** Computational evidence for a shallow step, with the residual condition
    used by the existing reduction soundness theorem. No typing is stored. *)
Record shallow_step (Γ : context) (t u : term) : Type := {
  shallow_derivation : normal_derivation Σ (nj_step Γ t u);
  shallow_elementary : ComputationalSoundness.elementary_reduction shallow_derivation
}.
Arguments shallow_derivation {Γ t u} _.
Arguments shallow_elementary {Γ t u} _.

Definition shallow_beta Γ na sA sB A B na' sA' sB' A' B' b a :
    shallow_step Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a) (b{0 := a}) :=
  {| shallow_derivation := dn_beta Σ Γ na sA sB A B na' sA' sB' A' B' b a;
     shallow_elementary := tt |}.

Definition shallow_zeta Γ na sB b B t T :
    shallow_step Γ (tLetIn na sB b B t T) (t{0 := b}) :=
  {| shallow_derivation := dn_zeta Σ Γ na sB b B t T;
     shallow_elementary := tt |}.

Definition direct_head_step Γ (t : term) : option ({ u : term & shallow_step Γ t u }).
Proof.
  refine (match t as t0 return option ({ u : term & shallow_step Γ t0 u }) with
  | tRel i => _
  | tLetIn na sB b B body T => Some (existT _ _ (shallow_zeta Γ na sB b B body T))
  | tApp na sA sB A B f a => _
  | tConst c inst => _
  | _ => None
  end).
  - destruct (nth_error Γ i) as [decl|] eqn:lookup; [|exact None].
    destruct decl as [na [body|] A sd]; [|exact None].
    refine (Some (existT _ (lift0 (S i) body) _)).
    unshelve refine {| shallow_derivation := dn_rel Σ Γ i body _;
      shallow_elementary := tt |}.
    rewrite lookup. reflexivity.
  - exact (match f as f0 return option ({ u : term & shallow_step Γ (tApp na sA sB A B f0 a) u }) with
    | tLambda na' sa sb A' B' b =>
      Some (existT _ _ (shallow_beta Γ na sA sB A B na' sa sb A' B' b a))
    | _ => None end).
  - destruct (lookup_env Σ c) as [decl|] eqn:lookup; [|exact None].
    destruct decl as [decl|decl]; [|exact None].
    destruct decl.(cst_body) as [body|] eqn:body_eq; [|exact None].
    refine (Some (existT _ (body@[inst]) _)).
    unshelve refine {| shallow_derivation := dn_delta Σ Γ c decl body inst _ body_eq;
      shallow_elementary := tt |}.
    apply declared_constant_from_gen. exact lookup.
Defined.

Definition shallow_app Γ na sA sB A B f f' a (h : shallow_step Γ f f') :
    shallow_step Γ (tApp na sA sB A B f a) (tApp na sA sB A B f' a) :=
  {| shallow_derivation := dn_step_app Σ Γ na sA sB A B f f' a h.(shallow_derivation);
     shallow_elementary := h.(shallow_elementary) |}.

Definition shallow_proj Γ p inst pars s c c' (h : shallow_step Γ c c') :
    shallow_step Γ (tProj p inst pars s c) (tProj p inst pars s c') :=
  {| shallow_derivation := dn_step_proj Σ Γ p inst pars s c c' h.(shallow_derivation);
     shallow_elementary := h.(shallow_elementary) |}.

(** A step inside a match's SCRUTINEE, which is what exposes its iota. Unlike
    the projection's iota this one fits the step record: [dn_step_case]
    inherits its premise from the step it carries, and its two side conditions
    are a lookup and a relevance, neither of which needs [wf Σ]. The
    irrelevant case has its own rule and is not taken here. *)
Definition shallow_case_step Γ ci p brs c c' (h : shallow_step Γ c c') :
    option (shallow_step Γ (tCase ci p c brs) (tCase ci p c' brs)).
Proof.
  destruct (lookup_inductive Σ ci.(ci_ind)) as [[md id]|] eqn:lookup; [|exact None].
  destruct id.(ind_relevance) eqn:relevant; [|exact None].
  unshelve refine (Some {| shallow_derivation :=
      dn_step_case Σ Γ ci p c c' brs md id _ relevant h.(shallow_derivation);
    shallow_elementary := h.(shallow_elementary) |}).
  apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen.
Defined.

(** Frames retain the annotations of a head spine while its focus moves
    inward. A step is lifted through them only once, after finding the redex. *)
Inductive shallow_frame : Type :=
| ShallowApp (na : aname) (sA sB : sort) (A B a : term)
| ShallowProj (p : projection) (inst : Instance.t) (pars : list term) (s : sort)
| ShallowCase (ci : case_info) (p : predicate term) (brs : list (branch term)).

Definition plug_frame (frame : shallow_frame) (t : term) : term :=
  match frame with
  | ShallowApp na sA sB A B a => tApp na sA sB A B t a
  | ShallowProj p inst pars s => tProj p inst pars s t
  | ShallowCase ci p brs => tCase ci p t brs
  end.

Fixpoint plug_frames (frames : list shallow_frame) (t : term) : term :=
  match frames with
  | [] => t
  | frame :: rest => plug_frames rest (plug_frame frame t)
  end.

Definition lift_frame_step Γ (frame : shallow_frame) {t u}
    (h : shallow_step Γ t u) :
    option (shallow_step Γ (plug_frame frame t) (plug_frame frame u)) :=
  match frame with
  | ShallowApp na sA sB A B a =>
      Some (shallow_app Γ na sA sB A B t u a h)
  | ShallowProj p inst pars s =>
      Some (shallow_proj Γ p inst pars s t u h)
  | ShallowCase ci p brs => shallow_case_step Γ ci p brs t u h
  end.

Fixpoint lift_frames_step Γ (frames : list shallow_frame) {t u}
    (h : shallow_step Γ t u) {struct frames} :
    option (shallow_step Γ (plug_frames frames t) (plug_frames frames u)) :=
  match frames with
  | [] => Some h
  | frame :: rest =>
      match lift_frame_step Γ frame h with
      | Some lifted => lift_frames_step Γ rest lifted
      | None => None
      end
  end.

Fixpoint shallow_head_step_at Γ (frames : list shallow_frame) (t : term)
    {struct t} : option ({ u : term & shallow_step Γ (plug_frames frames t) u }) :=
  match direct_head_step Γ t with
  | Some (existT t' step) =>
      option_map (fun lifted => existT _ (plug_frames frames t') lifted)
        (lift_frames_step Γ frames step)
  | None =>
      match t as t0 return
          option ({ u : term & shallow_step Γ (plug_frames frames t0) u }) with
      | tApp na sA sB A B f a =>
          shallow_head_step_at Γ (ShallowApp na sA sB A B a :: frames) f
      | tProj p inst pars s c =>
          shallow_head_step_at Γ (ShallowProj p inst pars s :: frames) c
      | tCase ci p c brs =>
          shallow_head_step_at Γ (ShallowCase ci p brs :: frames) c
      | _ => None
      end
  end.

Definition shallow_head_step Γ (t : term) :
    option ({ u : term & shallow_step Γ t u }) :=
  shallow_head_step_at Γ [] t.

(** Keep the frame stack while several direct head redexes are contracted at
    the same focus.  The fuel counts contractions, not searches down the
    spine.  If a contraction exposes a redex in a surrounding frame, the
    caller can start another search on the resulting term. *)
Fixpoint shallow_direct_steps_at (fuel : nat) Γ (frames : list shallow_frame)
    (t : term) :
    option ({ u : term & whred Σ Γ (plug_frames frames t) u }) :=
  match fuel with
  | 0 => None
  | S fuel =>
      match direct_head_step Γ t with
      | None => None
      | Some (existT t' step) =>
          match lift_frames_step Γ frames step with
          | None => None
          | Some lifted =>
              match (match t' with
                     | tLetIn _ _ _ _ _ _ => shallow_direct_steps_at fuel Γ frames t'
                     | tApp _ _ _ _ _ (tLambda _ _ _ _ _ _) _ =>
                         shallow_direct_steps_at fuel Γ frames t'
                     | _ => None
                     end) with
              | Some (existT u rest) =>
                  Some (existT _ u
                    (dn_red_step Σ Γ _ _ _ lifted.(shallow_derivation) rest))
              | None => Some (existT _ (plug_frames frames t')
                  (dn_red_step Σ Γ _ _ _ lifted.(shallow_derivation)
                    (dn_red_refl Σ Γ _)))
              end
          end
      end
  end.

Fixpoint shallow_head_steps_at (fuel : nat) Γ (frames : list shallow_frame)
    (t : term) {struct t} :
    option ({ u : term & whred Σ Γ (plug_frames frames t) u }) :=
  match shallow_direct_steps_at fuel Γ frames t with
  | Some result => Some result
  | None =>
      match t as t0 return
          option ({ u : term & whred Σ Γ (plug_frames frames t0) u }) with
      | tApp na sA sB A B f a =>
          shallow_head_steps_at fuel Γ (ShallowApp na sA sB A B a :: frames) f
      | tProj p inst pars s c =>
          shallow_head_steps_at fuel Γ (ShallowProj p inst pars s :: frames) c
      | tCase ci p c brs =>
          shallow_head_steps_at fuel Γ (ShallowCase ci p brs :: frames) c
      | _ => None
      end
  end.

Definition shallow_head_steps fuel Γ (t : term) :
    option ({ u : term & whred Σ Γ t u }) :=
  shallow_head_steps_at fuel Γ [] t.

Inductive conversion_view (Γ : context) (A t u : term) : Type :=
| ViewReflexive : t = u -> conversion_view Γ A t u
| ViewProof : ∥ is_irrelevant typing Σ Γ A ∥ -> conversion_view Γ A t u
| ViewReduceLeft : forall t', whred Σ Γ t t' -> conversion_view Γ A t u
| ViewReduceRight : forall u', whred Σ Γ u u' -> conversion_view Γ A t u
(** Projection of a constructor, which the shallow step relation cannot carry:
    its specification premise is the projected argument's typing, a [Type] that
    the squashed [wf Σ] cannot yield and that the step record would have to
    store. The view stores the decidable syntax instead, and the loop builds
    the certificate under the squash. Only a redex at the TOP of a side is
    recognized, since a redex under a spine would need the step record. *)
| ViewProjLeft : forall p inst pars s ind inst' args arg,
    t = tProj p inst pars s (tConstruct ind 0 inst' args) ->
    ind = p.(proj_ind) ->
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    normal_form_eqb Σ (normal_instance inst) (normal_instance inst') = true ->
    conversion_view Γ A t u
| ViewProjRight : forall p inst pars s ind inst' args arg,
    u = tProj p inst pars s (tConstruct ind 0 inst' args) ->
    ind = p.(proj_ind) ->
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    normal_form_eqb Σ (normal_instance inst) (normal_instance inst') = true ->
    conversion_view Γ A t u
| ViewSort : forall sl sr, t = tSort sl -> u = tSort sr -> conversion_view Γ A t u
(** At a product type a pair converts as soon as its applications to a fresh
    variable do.  No condition on the two sides: two lambdas expand and then
    beta reduce, which is the abstraction congruence for free. *)
| ViewEta : forall na sA sB dom cod, A = tProd na sA sB dom cod ->
    conversion_view Γ A t u
(** Two stuck applications descend into their four components.  The stored
    annotations are compared, which is what the typed congruence needs, and
    the decidable parts of that comparison are settled here. *)
| ViewApp : forall na sA sB dom cod f a na' sA' sB' dom' cod' f' a',
    t = tApp na sA sB dom cod f a -> u = tApp na' sA' sB' dom' cod' f' a' ->
    eq_binder_annot na na' ->
    compare_sort Σ Conv sA sA' -> wf_sort Σ sA -> wf_sort Σ sA' ->
    compare_sort Σ Conv sB sB' -> wf_sort Σ sB -> wf_sort Σ sB' ->
    conversion_view Γ A t u
(** Two products descend into domain and codomain.  This is the pair a
    checker meets most often, since comparing a function's domain against its
    argument's type is a conversion between two types. *)
| ViewProd : forall na sA sB dom cod na' sA' sB' dom' cod',
    t = tProd na sA sB dom cod -> u = tProd na' sA' sB' dom' cod' ->
    eq_binder_annot na na' ->
    compare_sort Σ Conv sA sA' -> wf_sort Σ sA -> wf_sort Σ sA' ->
    compare_sort Σ Conv sB sB' -> wf_sort Σ sB -> wf_sort Σ sB' ->
    conversion_view Γ A t u
(** At a record type a pair descends into its FIELDS: the rule compares the two
    eta expansions, which are constructor nodes built from each side's own
    projections. Keyed on the inductive being a record and not on a projection
    existing, so a record with no fields is covered. *)
| ViewRecord : forall ind inst args md id cd,
    A = tInd ind inst args ->
    declared_constructor Σ (ind, 0) md id cd ->
    eta_record id = true ->
    conversion_view Γ A t u
(** Two saturated inductive nodes of the same block descend into their
    arguments, which are walked along the declared telescope. The node's
    arguments are plain terms, so this is where the measurement said the
    remaining deep checks were going. *)
| ViewInd : forall ind inst args ind' inst' args' md id,
    t = tInd ind inst args -> u = tInd ind' inst' args' ->
    ind' = ind ->
    declared_inductive Σ ind md id ->
    cmp_universe_instance (compare_universe Σ Conv) inst inst' ->
    ind_telescope md id inst' = ind_telescope md id inst ->
    conversion_view Γ A t u
(** Two saturated constructor nodes of the same constructor, walked along its
    own telescope: the block's parameters and the constructor's arguments. *)
| ViewConstruct : forall ind k inst args ind' k' inst' args' md id cd,
    t = tConstruct ind k inst args -> u = tConstruct ind' k' inst' args' ->
    ind' = ind -> k' = k ->
    declared_constructor Σ (ind, k) md id cd ->
    cmp_universe_instance (compare_universe Σ Conv) inst inst' ->
    cstr_telescope ind md cd inst' = cstr_telescope ind md cd inst ->
    conversion_view Γ A t u
(** Two lets that agree on their binder's relevance, their stored sort, their
    BODY and their result type, and whose body MENTIONS the bound variable:
    the definition and its type are compared, and the step the reduction view
    would take is declined, because it would copy the definition into every
    one of those occurrences. The body and the result type are asked to be the
    same term because the node does not store the sort of the result type, so
    nothing names the sort a call on either of them would be made at. *)
| ViewLetIn : forall na sB b B x T na' sB' b' B' x' T',
    t = tLetIn na sB b B x T -> u = tLetIn na' sB' b' B' x' T' ->
    eq_binder_annot na na' -> sB' = sB -> x' = x -> T' = T ->
    conversion_view Γ A t u
(** Two matches on the same inductive whose predicates agree on their FRAME,
    the parameters, instance, sort and context names, and whose branches agree
    on their CONTEXTS. The predicate's indices, its RETURN, the scrutinee and
    every branch's body may differ: the walk compares the parameters and
    indices along the declared telescope, the two returns in the predicate's
    own context, the scrutinees, and the branch bodies. *)
| ViewCase : forall ci p c brs ci' p' c' brs' md id,
    t = tCase ci p c brs -> u = tCase ci' p' c' brs' ->
    ci' = ci -> pred_frame p' = pred_frame p ->
    map bcontext brs' = map bcontext brs ->
    declared_inductive Σ ci.(ci_ind) md id ->
    conversion_view Γ A t u
(** Two matches whose predicates differ in their PARAMETERS, and so in their
    contexts: the two predicate contexts instantiate the declared one with
    the two parameter blocks, and are therefore only convertible. Everything
    a branch's type reads moves with them, so this shape asks for the
    branches to be the same list, and compares the parameters and indices,
    the two returns and the scrutinees. The cached binder names are not
    compared at all: both caches are alpha equal to the declared predicate
    context, hence to each other. *)
| ViewCaseFrame : forall ci p c brs ci' p' c' brs' md id,
    t = tCase ci p c brs -> u = tCase ci' p' c' brs' ->
    ci' = ci -> p'.(puinst) = p.(puinst) -> p'.(psort) = p.(psort) ->
    brs' = brs ->
    declared_inductive Σ ci.(ci_ind) md id ->
    conversion_view Γ A t u
(** The same, with the branch BODIES walked as well. That needs the two branch
    types related, which the parameters' difference leaves only convertible;
    the relation holds, and what proves it is the INJECTIVITY this view already
    assumes, read at the two constructor nodes' own conclusions. *)
| ViewCaseFrameBody : forall ci p c brs ci' p' c' brs' md id,
    t = tCase ci p c brs -> u = tCase ci' p' c' brs' ->
    ci' = ci -> p'.(puinst) = p.(puinst) -> p'.(psort) = p.(psort) ->
    map bcontext brs' = map bcontext brs ->
    declared_inductive Σ ci.(ci_ind) md id ->
    conversion_view Γ A t u
(** Two projection nodes of the same field: the stored PARAMETERS are walked
    along the declared parameter context and the scrutinees are compared. *)
| ViewProjection : forall p inst pars ps c p' inst' pars' ps' c' md id cd pd,
    t = tProj p inst pars ps c -> u = tProj p' inst' pars' ps' c' ->
    p' = p -> inst' = inst ->
    declared_projection Σ p md id cd pd ->
    compare_sort Σ Conv ps ps' -> wf_sort Σ ps' ->
    conversion_view Γ A t u
(** Two occurrences of one constant at instances that agree modulo the
    constraints. Syntactically equal instances make the two terms equal, which
    reflexivity settles, so this is the only congruence whose instance
    comparison is the semantic one. *)
| ViewConst : forall c inst c' inst' decl,
    t = tConst c inst -> u = tConst c' inst' ->
    c' = c ->
    declared_constant Σ c decl ->
    cmp_universe_instance (compare_universe Σ Conv) inst inst' ->
    conversion_view Γ A t u
(** Two blocks of definitions that agree on everything but their BODIES: the
    pair a checker meets when one body has taken a step the other has not.
    Then the block's context is the same on both sides and only the bodies are
    compared. *)
| ViewFix : forall mfix idx mfix' idx',
    t = tFix mfix idx -> u = tFix mfix' idx' ->
    idx' = idx -> map def_frame mfix' = map def_frame mfix ->
    conversion_view Γ A t u
| ViewCoFix : forall mfix idx mfix' idx',
    t = tCoFix mfix idx -> u = tCoFix mfix' idx' ->
    idx' = idx -> map def_frame mfix' = map def_frame mfix ->
    conversion_view Γ A t u
| ViewDeep : conversion_view Γ A t u.
Arguments ViewReflexive {Γ A t u} _.
Arguments ViewProof {Γ A t u} _.
Arguments ViewReduceLeft {Γ A t u} _ _.
Arguments ViewReduceRight {Γ A t u} _ _.
Arguments ViewProjLeft {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewProjRight {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewSort {Γ A t u} _ _ _ _.
Arguments ViewEta {Γ A t u} _ _ _ _ _ _.
Arguments ViewApp {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewProd {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewLetIn {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewRecord {Γ A t u} _ _ _ _ _ _ _ _ _.
Arguments ViewInd {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewConstruct {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewCase {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewCaseFrame {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewCaseFrameBody {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewProjection {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewConst {Γ A t u} _ _ _ _ _ _ _ _ _ _.
Arguments ViewFix {Γ A t u} _ _ _ _ _ _ _ _.
Arguments ViewCoFix {Γ A t u} _ _ _ _ _ _ _ _.
Arguments ViewDeep {Γ A t u}.

Definition shape_view Γ A t u : conversion_view Γ A t u :=
  match t as t0 return conversion_view Γ A t0 u with
  | tSort sl => match u as u0 return conversion_view Γ A (tSort sl) u0 with
    | tSort sr => ViewSort sl sr eq_refl eq_refl
    | _ => ViewDeep end
  | _ => ViewDeep end.

(** The decidable part of comparing two binder-carrying nodes' annotations,
    which [tApp] and [tProd] store in the same shape: the binder annotation,
    the two sort comparisons, and the well formedness of all four sorts. An
    equal sort may still mention a level the environment does not declare, so
    both sides are checked; the unprimed halves are what lets a recursive call
    sort [tSort sA] on its own. *)
Definition binder_sorts_agree (na : aname) (sA sB : sort)
    (na' : aname) (sA' sB' : sort) :
    option (eq_binder_annot na na' × compare_sort Σ Conv sA sA'
      × wf_sort Σ sA × wf_sort Σ sA'
      × compare_sort Σ Conv sB sB' × wf_sort Σ sB × wf_sort Σ sB').
Proof.
  destruct (eq_binder_annot_dec na na') as [annots|]; [|exact None].
  destruct (normal_sort_eqb Σ sA sA') eqn:sortsA; [|exact None].
  destruct (normal_sort_eqb Σ sB sB') eqn:sortsB; [|exact None].
  destruct (wf_sort_dec (Σ := Σ) sA) as [wsA|]; [|exact None].
  destruct (wf_sort_dec (Σ := Σ) sA') as [wsA'|]; [|exact None].
  destruct (wf_sort_dec (Σ := Σ) sB) as [wsB|]; [|exact None].
  destruct (wf_sort_dec (Σ := Σ) sB') as [wsB'|]; [|exact None].
  apply Some. repeat split; try eassumption.
  - now apply normal_sort_eqb_spec.
  - now apply normal_sort_eqb_spec.
Defined.

(** Two applications descend only if the decidable part of the annotation
    comparison holds: the binder annotations, the two sort comparisons, and
    the well formedness of the four sorts.  A sort an equal sort mentions may
    still be undeclared, which is why both sides are checked. *)
Definition congruence_app Γ A na sA sB dom cod f a na' sA' sB' dom' cod' f' a' :
    conversion_view Γ A
      (tApp na sA sB dom cod f a) (tApp na' sA' sB' dom' cod' f' a') :=
  match binder_sorts_agree na sA sB na' sA' sB' with
  | Some (annots, (sortsA, (wsA, (wsA', (sortsB, (wsB, wsB')))))) =>
      ViewApp na sA sB dom cod f a na' sA' sB' dom' cod' f' a'
        eq_refl eq_refl annots sortsA wsA wsA' sortsB wsB wsB'
  | None => ViewDeep
  end.

Definition congruence_prod Γ A na sA sB dom cod na' sA' sB' dom' cod' :
    conversion_view Γ A (tProd na sA sB dom cod) (tProd na' sA' sB' dom' cod') :=
  match binder_sorts_agree na sA sB na' sA' sB' with
  | Some (annots, (sortsA, (wsA, (wsA', (sortsB, (wsB, wsB')))))) =>
      ViewProd na sA sB dom cod na' sA' sB' dom' cod'
        eq_refl eq_refl annots sortsA wsA wsA' sortsB wsB wsB'
  | None => ViewDeep
  end.

(** Prefer literal instance equality: it proves both conditions without
    normalizing the instance or comparing the telescope. *)
Definition instance_telescope_agree (telescope : Instance.t -> context)
    (inst inst' : Instance.t) :
    option (cmp_universe_instance (compare_universe Σ Conv) inst inst'
      × telescope inst' = telescope inst).
Proof.
  destruct (eq_dec inst' inst) as [same|different].
  - exact (Some (instance_comparison_refl same,
      f_equal telescope same)).
  - destruct (normal_form_eqb Σ (normal_instance inst) (normal_instance inst'))
      eqn:instances; [|exact None].
    destruct (eqb (telescope inst') (telescope inst)) eqn:telescopes;
      [|exact None].
    apply normal_instance_eqb_spec in instances.
    apply eqb_eq in telescopes.
    exact (Some (instances, telescopes)).
Defined.

(** Two inductive nodes descend if they name the same declared block, their
    instances agree modulo the ambient constraints, and the instantiated
    argument telescopes are syntactically equal. *)
Definition congruence_ind Γ A ind inst args ind' inst' args' :
    conversion_view Γ A (tInd ind inst args) (tInd ind' inst' args').
Proof.
  destruct (eq_dec ind' ind) as [family|]; [|exact ViewDeep].
  destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup; [|exact ViewDeep].
  destruct (instance_telescope_agree (ind_telescope md id) inst inst')
    as [[instances telescopes]|]; [|exact ViewDeep].
  refine (ViewInd ind inst args ind' inst' args' md id eq_refl eq_refl family _
    instances telescopes).
  apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen.
Defined.

(** Constructor congruence has the same instance and telescope checks. *)
Definition congruence_construct Γ A ind k inst args ind' k' inst' args' :
    conversion_view Γ A
      (tConstruct ind k inst args) (tConstruct ind' k' inst' args').
Proof.
  destruct (eq_dec ind' ind) as [family|]; [|exact ViewDeep].
  destruct (eq_dec k' k) as [index|]; [|exact ViewDeep].
  destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup; [|exact ViewDeep].
  destruct (nth_error id.(ind_ctors) k) as [cd|] eqn:ctor; [|exact ViewDeep].
  destruct (instance_telescope_agree (cstr_telescope ind md cd) inst inst')
    as [[instances telescopes]|]; [|exact ViewDeep].
  refine (ViewConstruct ind k inst args ind' k' inst' args' md id cd
    eq_refl eq_refl family index _ instances telescopes).
  - split; [|exact ctor].
    apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen.
Defined.

(** The predicate is compared only by its FRAME and the branches only by their
    CONTEXTS, so the returns and the bodies may differ and the walk compares
    them. Both comparisons use the BOOLEAN equality: a predicate's frame and a
    branch context each carry a context, whose [eq_dec] is derived through an
    opaque reflection proof and does not reduce. *)
Definition congruence_case Γ A ci p c brs ci' p' c' brs' :
    conversion_view Γ A (tCase ci p c brs) (tCase ci' p' c' brs').
Proof.
  destruct (eqb ci' ci) eqn:einfo; [|exact ViewDeep].
  destruct (lookup_inductive Σ ci.(ci_ind)) as [[md id]|] eqn:lookup;
    [|exact ViewDeep].
  assert (declared : declared_inductive Σ ci.(ci_ind) md id).
  { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
  destruct (eqb (pred_frame p') (pred_frame p)) eqn:eframe.
  - destruct (eqb (map bcontext brs') (map bcontext brs)) eqn:ebranches;
      [|exact ViewDeep].
    exact (ViewCase ci p c brs ci' p' c' brs' md id eq_refl eq_refl
      (eqb_eq _ _ einfo) (eqb_eq _ _ eframe) (eqb_eq _ _ ebranches) declared).
  - (* the frames differ: the parameters are walked instead, which moves the
       predicate's context, so the branches have to be the same list *)
    destruct (eqb p'.(puinst) p.(puinst)) eqn:einst; [|exact ViewDeep].
    destruct (eqb p'.(psort) p.(psort)) eqn:esorts; [|exact ViewDeep].
    destruct (eqb brs' brs) eqn:ebrs.
    + exact (ViewCaseFrame ci p c brs ci' p' c' brs' md id eq_refl eq_refl
        (eqb_eq _ _ einfo) (eqb_eq _ _ einst) (eqb_eq _ _ esorts)
        (eqb_eq _ _ ebrs) declared).
    + (* the bodies differ too: they can be walked when the return reads
         nothing of the predicate's context *)
      destruct (eqb (map bcontext brs') (map bcontext brs)) eqn:ebranches;
        [|exact ViewDeep].
      exact (ViewCaseFrameBody ci p c brs ci' p' c' brs' md id eq_refl eq_refl
        (eqb_eq _ _ einfo) (eqb_eq _ _ einst) (eqb_eq _ _ esorts)
        (eqb_eq _ _ ebranches) declared).
Defined.

Definition congruence_proj Γ A p inst pars ps c p' inst' pars' ps' c' :
    conversion_view Γ A (tProj p inst pars ps c) (tProj p' inst' pars' ps' c').
Proof.
  destruct (eqb p' p) eqn:family; [|exact ViewDeep].
  destruct (eq_dec inst' inst) as [einst|]; [|exact ViewDeep].
  destruct (normal_sort_eqb Σ ps ps') eqn:sorts; [|exact ViewDeep].
  destruct (wf_sort_dec (Σ := Σ) ps') as [ws'|]; [|exact ViewDeep].
  destruct (lookup_inductive Σ p.(proj_ind)) as [[md id]|] eqn:lookup;
    [|exact ViewDeep].
  destruct (nth_error id.(ind_ctors) 0) as [cd|] eqn:ctor; [|exact ViewDeep].
  destruct (nth_error id.(ind_projs) p.(proj_arg)) as [pd|] eqn:field;
    [|exact ViewDeep].
  destruct (eq_dec p.(proj_npars) md.(ind_npars)) as [npars|]; [|exact ViewDeep].
  refine (ViewProjection p inst pars ps c p' inst' pars' ps' c' md id cd pd
    eq_refl eq_refl (eqb_eq _ _ family) einst _ _ ws').
  - split; [split; [|exact ctor]|split; [exact field|exact (eq_sym npars)]].
    apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen.
  - now apply normal_sort_eqb_spec.
Defined.

Definition congruence_const Γ A c inst c' inst' :
    conversion_view Γ A (tConst c inst) (tConst c' inst').
Proof.
  destruct (eq_dec c' c) as [family|]; [|exact ViewDeep].
  destruct (lookup_env Σ c) as [gd|] eqn:lookup; [|exact ViewDeep].
  destruct gd as [decl|]; [|exact ViewDeep].
  destruct (normal_form_eqb Σ (normal_instance inst) (normal_instance inst'))
    eqn:instances; [|exact ViewDeep].
  refine (ViewConst c inst c' inst' decl eq_refl eq_refl family _ _).
  - apply declared_constant_from_gen. exact lookup.
  - now apply (normal_instance_eqb_spec Σ).
Defined.

Definition congruence_fix Γ A mfix idx mfix' idx' :
    conversion_view Γ A (tFix mfix idx) (tFix mfix' idx').
Proof.
  destruct (eq_dec idx' idx) as [eidx|]; [|exact ViewDeep].
  destruct (eqb (map def_frame mfix') (map def_frame mfix)) eqn:frames;
    [|exact ViewDeep].
  exact (ViewFix mfix idx mfix' idx' eq_refl eq_refl eidx (eqb_eq _ _ frames)).
Defined.

Definition congruence_cofix Γ A mfix idx mfix' idx' :
    conversion_view Γ A (tCoFix mfix idx) (tCoFix mfix' idx').
Proof.
  destruct (eq_dec idx' idx) as [eidx|]; [|exact ViewDeep].
  destruct (eqb (map def_frame mfix') (map def_frame mfix)) eqn:frames;
    [|exact ViewDeep].
  exact (ViewCoFix mfix idx mfix' idx' eq_refl eq_refl eidx
    (eqb_eq _ _ frames)).
Defined.

Definition congruence_view Γ A t u : conversion_view Γ A t u :=
  match t as t0, u as u0 return conversion_view Γ A t0 u0 with
  | tApp na sA sB dom cod f a, tApp na' sA' sB' dom' cod' f' a' =>
      congruence_app Γ A na sA sB dom cod f a na' sA' sB' dom' cod' f' a'
  | tProd na sA sB dom cod, tProd na' sA' sB' dom' cod' =>
      congruence_prod Γ A na sA sB dom cod na' sA' sB' dom' cod'
  | tInd ind inst args, tInd ind' inst' args' =>
      congruence_ind Γ A ind inst args ind' inst' args'
  | tConstruct ind k inst args, tConstruct ind' k' inst' args' =>
      congruence_construct Γ A ind k inst args ind' k' inst' args'
  | tCase ci p c brs, tCase ci' p' c' brs' =>
      congruence_case Γ A ci p c brs ci' p' c' brs'
  | tProj p inst pars ps c, tProj p' inst' pars' ps' c' =>
      congruence_proj Γ A p inst pars ps c p' inst' pars' ps' c'
  | tConst c inst, tConst c' inst' => congruence_const Γ A c inst c' inst'
  | tFix mfix idx, tFix mfix' idx' => congruence_fix Γ A mfix idx mfix' idx'
  | tCoFix mfix idx, tCoFix mfix' idx' =>
      congruence_cofix Γ A mfix idx mfix' idx'
  | t0, u0 => shape_view Γ A t0 u0
  end.

(** Eta is tried at a product type before congruence, since a function's
    components are not the node's: the pair may be any two terms. *)
(** Against one constructor, eta exposes projections that reduce by iota.
    For a record with no fields, eta also settles two stuck values directly. *)
Definition record_side (v : term) : bool :=
  match v with tConstruct _ _ _ _ => true | _ => false end.

Definition record_expand (id : one_inductive_body) (t u : term) : bool :=
  xorb (record_side t) (record_side u) ||
    (negb (record_side t) && negb (record_side u) &&
      Nat.eqb #|id.(ind_projs)| 0).

(** A record type, looked up: the inductive must declare one constructor and
    carry the eta flag. Nothing else of the declaration is read here. *)
Definition record_view Γ ind inst args t u :
    conversion_view Γ (tInd ind inst args) t u.
Proof.
  destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup;
    [|exact (congruence_view Γ (tInd ind inst args) t u)].
  destruct (record_expand id t u) eqn:expandable;
    [|exact (congruence_view Γ (tInd ind inst args) t u)].
  destruct (nth_error id.(ind_ctors) 0) as [cd|] eqn:ctor;
    [|exact (congruence_view Γ (tInd ind inst args) t u)].
  destruct (eta_record id) eqn:record;
    [|exact (congruence_view Γ (tInd ind inst args) t u)].
  refine (ViewRecord ind inst args md id cd eq_refl _ record).
  split; [|exact ctor].
  apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen.
Defined.

Definition eta_view Γ A t u : conversion_view Γ A t u :=
  match A as A0 return conversion_view Γ A0 t u with
  | tProd na sA sB dom cod => ViewEta na sA sB dom cod eq_refl
  | tInd ind inst args => record_view Γ ind inst args t u
  | A0 => congruence_view Γ A0 t u
  end.

(** The projected field, when a side is a projection of a constructor of the
    projection's own inductive. Everything checked here is syntax, except the
    universe instances, which are compared modulo the ambient constraints as
    the reduction rule asks. *)
Definition proj_iota_left Γ A t u : option (conversion_view Γ A t u).
Proof.
  refine (match t as t0 return option (conversion_view Γ A t0 u) with
  | tProj p inst pars s (tConstruct ind k inst' args) => _
  | _ => None
  end).
  destruct (eq_dec ind p.(proj_ind)) as [same|]; [|exact None].
  destruct k as [|k]; [|exact None].
  destruct (nth_error args (p.(proj_npars) + p.(proj_arg))) as [arg|] eqn:hnth;
    [|exact None].
  destruct (normal_form_eqb Σ (normal_instance inst) (normal_instance inst'))
    eqn:hinst; [|exact None].
  exact (Some (ViewProjLeft p inst pars s ind inst' args arg
    eq_refl same hnth hinst)).
Defined.

Definition proj_iota_right Γ A t u : option (conversion_view Γ A t u).
Proof.
  refine (match u as u0 return option (conversion_view Γ A t u0) with
  | tProj p inst pars s (tConstruct ind k inst' args) => _
  | _ => None
  end).
  destruct (eq_dec ind p.(proj_ind)) as [same|]; [|exact None].
  destruct k as [|k]; [|exact None].
  destruct (nth_error args (p.(proj_npars) + p.(proj_arg))) as [arg|] eqn:hnth;
    [|exact None].
  destruct (normal_form_eqb Σ (normal_instance inst) (normal_instance inst'))
    eqn:hinst; [|exact None].
  exact (Some (ViewProjRight p inst pars s ind inst' args arg
    eq_refl same hnth hinst)).
Defined.

(** Iota at a projection comes after the shallow steps and before eta, since
    it is a reduction: a redex is cheaper to reduce than to decompose. *)
Definition iota_view Γ A t u : conversion_view Γ A t u :=
  match proj_iota_left Γ A t u with
  | Some view => view
  | None => match proj_iota_right Γ A t u with
    | Some view => view
    | None => eta_view Γ A t u end
  end.

(** Head steps first, as a kernel does: congruence is for terms that are
    stuck, and a redex is cheaper to reduce than to decompose. *)
Definition reduction_steps_view Γ A t u : conversion_view Γ A t u :=
  match shallow_head_steps 8 Γ t with
  | Some (existT t' h) => ViewReduceLeft t' h
  | None => match shallow_head_steps 8 Γ u with
    | Some (existT u' h) => ViewReduceRight u' h
    | None => iota_view Γ A t u end
  end.

(** The one redex a step is NOT cheaper than a congruence for: a let copies
    its definition into every occurrence of the bound variable, so when there
    is an occurrence and the two nodes agree on everything the copy would
    touch, the definition and its type are compared instead. With no
    occurrence the step deletes the definition, which no congruence beats, and
    then the step is taken. *)
Definition congruence_letin Γ A na sB b B x T na' sB' b' B' x' T' :
    conversion_view Γ A (tLetIn na sB b B x T) (tLetIn na' sB' b' B' x' T').
Proof.
  destruct (noccur_between 0 1 x) eqn:unused;
    [exact (reduction_steps_view Γ A _ _)|].
  destruct (eqb na'.(binder_relevance) na.(binder_relevance)) eqn:erel;
    [|exact (reduction_steps_view Γ A _ _)].
  destruct (eqb sB' sB) eqn:esort;
    [|exact (reduction_steps_view Γ A _ _)].
  destruct (eqb x' x) eqn:ebody;
    [|exact (reduction_steps_view Γ A _ _)].
  destruct (eqb T' T) eqn:ecodom;
    [|exact (reduction_steps_view Γ A _ _)].
  exact (ViewLetIn na sB b B x T na' sB' b' B' x' T' eq_refl eq_refl
    (eq_sym (eqb_eq _ _ erel)) (eqb_eq _ _ esort) (eqb_eq _ _ ebody)
    (eqb_eq _ _ ecodom)).
Defined.

Definition reduction_view Γ A t u : conversion_view Γ A t u :=
  match t as t0, u as u0 return conversion_view Γ A t0 u0 with
  | tLetIn na sB b B x T, tLetIn na' sB' b' B' x' T' =>
      congruence_letin Γ A na sB b B x T na' sB' b' B' x' T'
  | t0, u0 => reduction_steps_view Γ A t0 u0
  end.

(** Equality is checked before inspecting the type or looking for reductions.
    Equality of the Template views alone does not justify this branch. *)
Definition conversion_viewc {Γ A s}
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) (t u : term) : conversion_view Γ A t u.
Proof.
  destruct (eq_dec t u) as [same|different].
  - exact (ViewReflexive same).
  - destruct s.
    + apply ViewProof. sq. exists sSProp. exact (hAs, eq_refl).
    + exact (reduction_view Γ A t u).
    + exact (reduction_view Γ A t u).
Defined.

Definition reflexivity_conversion {Γ t u A}
    (ht : ∥ typing Σ Γ t A ∥) (same : t = u) :
    ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof. subst u. sq. now apply cumul_Refl. Defined.

Context (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥).

(** The step itself stays computational: it is built from syntax and costs no
    assumption.  What it JUSTIFIES is a proposition, which is where the
    injectivity assumption is used and therefore erased. *)
Definition shallow_step_sound {Γ t u A} (h : shallow_step Γ t u)
    (ht : ∥ typing Σ Γ t A ∥) :
    ∥ typing Σ Γ u A * cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  sq.
  pose proof (ComputationalSoundness.normal_derivation_elementary_reduction_sound
    wfΣ hInj _ h.(shallow_derivation) h.(shallow_elementary) A ht) as hc.
  exact ((cumul_typing wfΣ _ _ _ _ _ hc).2, hc).
Defined.

(** This reducer consumes accessibility derived from certified deep
    normalization. Its execution follows only the shallow step search; the
    accessibility proof and the certified conversion premises are erased. *)
Definition typed_head_step_rel Γ A (x y : term) : Prop :=
  inhabited (C.whred1 Σ Γ y x) /\ inhabited (typing Σ Γ x A).

Fixpoint shallow_head_closure_certified {Γ t A}
    (typed : ∥ typing Σ Γ t A ∥)
    (accessible : Acc (typed_head_step_rel Γ A) t)
    {struct accessible} :
    { u : term & whred Σ Γ t u * ∥ typing Σ Γ u A ∥ *
      (shallow_head_step Γ u = None) }.
Proof.
  destruct accessible as [later].
  destruct (shallow_head_step Γ t) as [[u step]|] eqn:computed.
  - pose (next_typed := map_squash fst (shallow_step_sound step typed)).
    assert (certified : typed_head_step_rel Γ A u t).
    { split.
      - sq. constructor. exact
        (ComputationalCertification.computational_derivation_certification
          wfΣ hInj step.(shallow_derivation) A typed).
      - destruct next_typed as [next]. constructor. exact next. }
    destruct (@shallow_head_closure_certified Γ u A next_typed (later u certified))
      as [v [[red typed_v] stopped]].
    exists v. split; [split|]; [|exact typed_v|exact stopped].
    exact (dn_red_step Σ Γ t u v step.(shallow_derivation) red).
  - exists t. split; [split|]; [apply dn_red_refl|exact typed|exact computed].
Defined.

Definition shallow_steps_sound {Γ t u A} (h : whred Σ Γ t u)
    (ht : ∥ typing Σ Γ t A ∥) :
    ∥ typing Σ Γ u A * cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  sq. exact (ComputationalComparison.comp_whred_comparison_sound wfΣ hInj h ht).
Defined.

(** Sorts compare directly under the universe constraints at the canonical
    right-hand type. A type transported by conversion uses the fallback. *)
Definition sort_conversion {Γ sl sr A}
    (ht : ∥ typing Σ Γ (tSort sl) A ∥) (hu : ∥ typing Σ Γ (tSort sr) A ∥)
    (canonical : A = tSort (Sort.super sr))
    (equal : normal_sort_eqb Σ sl sr = true) :
    ∥ cumulSpec0 typing Σ Γ Conv (tSort sl) (tSort sr) A ∥.
Proof.
  subst A. sq. apply cumul_Sort.
  - exact (typing_wf_local ht).
  - exact (typing_sort_wf wfΣ ht).
  - exact (typing_sort_wf wfΣ hu).
  - apply normal_sort_eqb_spec in equal. exact equal.
Defined.

Definition check_sort_conversion {Γ sl sr A}
    (ht : ∥ typing Σ Γ (tSort sl) A ∥) (hu : ∥ typing Σ Γ (tSort sr) A ∥) :
    option (∥ cumulSpec0 typing Σ Γ Conv (tSort sl) (tSort sr) A ∥).
Proof.
  destruct (eq_dec A (tSort (Sort.super sr))) as [canonical|other]; [|exact None].
  destruct (normal_sort_eqb Σ sl sr) eqn:equal; [|exact None].
  exact (Some (sort_conversion ht hu canonical equal)).
Defined.

Context (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

Lemma certified_weak_head_accessible_sq {Γ t A s}
    (typed : ∥ typing Σ Γ t A ∥)
    (sorted : ∥ typing Σ Γ A (tSort s) ∥)
    (nonproof : Sort.is_sprop s = false) :
    Acc (fun x y => inhabited (C.whred1 Σ Γ y x)) t.
Proof.
  sq. exact (certified_normal_weak_head_accessible
    wfΣ hNorm hInj typed sorted nonproof).
Qed.

Lemma typed_head_accessible_from_cert Γ A t
    (accessible : Acc (fun x y => inhabited (C.whred1 Σ Γ y x)) t) :
    Acc (typed_head_step_rel Γ A) t.
Proof.
  induction accessible as [t earlier ih]. constructor.
  intros u [step typed]. exact (ih u step).
Qed.

Lemma typed_head_well_founded Γ A s
    (sorted : ∥ typing Σ Γ A (tSort s) ∥)
    (nonproof : Sort.is_sprop s = false) :
    well_founded (typed_head_step_rel Γ A).
Proof.
  intro t. constructor. intros u [step [typed]].
  exact (typed_head_accessible_from_cert Γ A u
    (certified_weak_head_accessible_sq (sq typed) sorted nonproof)).
Qed.

Definition transparent_typed_head_accessible Γ A s
    (sorted : ∥ typing Σ Γ A (tSort s) ∥)
    (nonproof : Sort.is_sprop s = false) t :
    Acc (typed_head_step_rel Γ A) t :=
  Acc_intro_generator 1000 (typed_head_well_founded Γ A s sorted nonproof) t.

(** Retain the caller's translated terms in error reports after head reduction. *)
Definition original_error t u (e : conversion_error) : conversion_error :=
  {| error_left := trans t; error_right := trans u;
     error_left_normal := e.(error_left_normal);
     error_right_normal := e.(error_right_normal) |}.

(** ** A telescope walked with the two substitutions it builds

    This is the walk without the restriction the one above carries. The state
    is the DECLARED telescope together with the prefix already consumed and the
    two substitutions built from the two argument lists, related by
    [conv_subslet2]. Each side's head type is read off its own substitution, so
    the two tails stay where they are and only the right endpoint's HEAD is
    moved, by the substitution congruence along the relation the earlier
    comparisons built. The relation is extended by each step's own comparison.

    The measure is fuel again: the telescope is consumed one declaration at a
    time, but what the recursion passes is a substituted telescope. *)
Section PrefixWalk.
Context (Γ : context).

Definition prefix_comparator : Type :=
  forall a b B sB, ∥ typing Σ Γ a B ∥ -> ∥ typing Σ Γ b B ∥ ->
    ∥ typing Σ Γ B (tSort sB) ∥ ->
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv a b B ∥).

Fixpoint isconv_prefix (compare : prefix_comparator) (fuel : nat)
    (Δ tel : context) (s s' args args' : list term)
    (hsub : ∥ conv_subslet2 (Σ := Σ) Γ s s' Δ Δ ∥)
    (hwf : ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥)
    (hleft : ∥ ctx_inst (typing Σ) Γ args (subst_telescope s 0 tel) ∥)
    (hright : ∥ ctx_inst (typing Σ) Γ args' (subst_telescope s' 0 tel) ∥)
    {struct fuel} :
    option (∥ cumul_ctx_inst (typed_cumul (Σ := Σ))
      Γ args args' (subst_telescope s 0 tel) ∥).
Proof.
  destruct fuel as [|fuel]; [exact None|].
  destruct tel as [|decl tel].
  - exact (Some (cumul_ctx_inst_done hleft hright)).
  - pose proof (hleftc := ctx_inst_cons_move hleft).
    pose proof (hrightc := ctx_inst_cons_move hright).
    destruct decl as [na [body|] T sd].
    + (* a let consumes no argument and contributes its body on each side *)
      destruct (isconv_prefix compare fuel (Δ ,, vdef na sd body T) tel
        (subst0 s body :: s) (subst0 s' body :: s') args args'
        (prefix_extend_def wfΣ hsub (prefix_head_let hwf))
        (prefix_tail_wf hwf)
        (ctx_inst_prefix_move (ctx_inst_def_tail hleftc))
        (ctx_inst_prefix_move (ctx_inst_def_tail hrightc))) as [rest|];
        [|exact None].
      refine (Some (cumul_ctx_inst_cons_move _)).
      destruct (cumul_ctx_inst_prefix_move rest) as [r].
      exact (sq (cumul_ctx_inst_def _ _ na sd (subst s 0 body) (subst s 0 T)
        _ _ _ r)).
    + destruct args as [|a args]; [exact None|].
      destruct args' as [|a' args']; [exact None|].
      pose proof (hT := prefix_head_sorted hwf).
      pose proof (ha := ctx_inst_ass_head hleftc).
      destruct (compare a a' (subst s 0 T) sd ha
        (prefix_right_head wfΣ hsub hT (ctx_inst_ass_head hrightc))
        (prefix_left_sorting wfΣ hsub hT)) as [conv|e no]; [|exact None].
      destruct (isconv_prefix compare fuel (Δ ,, vass na sd T) tel
        (a :: s) (a' :: s') args args'
        (prefix_extend hsub ha (ctx_inst_ass_head hrightc) conv)
        (prefix_tail_wf hwf)
        (ctx_inst_prefix_move (ctx_inst_ass_tail hleftc))
        (ctx_inst_prefix_move (ctx_inst_ass_tail hrightc))) as [rest|];
        [|exact None].
      refine (Some (cumul_ctx_inst_cons_move _)).
      destruct (cumul_ctx_inst_prefix_move rest) as [r].
      destruct (prefix_typed_step ha
        (prefix_right_head wfΣ hsub hT (ctx_inst_ass_head hrightc)) conv) as [c].
      exact (sq (cumul_ctx_inst_ass _ _ na sd (subst s 0 T) a a' _ _ _ c r)).
Defined.

(** The walk as a declared telescope's consumer: the prefix is empty and the
    two substitutions start empty, so the two sides' walks are the declared
    one and nothing needs moving yet. *)
Definition isconv_telescope (compare : prefix_comparator) (fuel : nat)
    (tel : context) (args args' : list term)
    (hwf : ∥ wf_local Σ (Γ ,,, List.rev tel) ∥)
    (hleft : ∥ ctx_inst (typing Σ) Γ args tel ∥)
    (hright : ∥ ctx_inst (typing Σ) Γ args' tel ∥) :
    option (∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' tel ∥) :=
  option_map cumul_ctx_inst_empty_move
    (isconv_prefix compare fuel [] tel [] [] args args'
      conv_subslet2_empty hwf
      (ctx_inst_empty_move hleft) (ctx_inst_empty_move hright)).
End PrefixWalk.

(** ** The definitions of a block, compared pairwise

    The two blocks agree on their FRAMES, the recursive argument, the sort and
    the name's relevance, and their declared TYPES and bodies are compared.
    The walk is a plain lockstep recursion on the left list with no measure
    beyond it: nothing is substituted. The frames are carried as an EQUALITY
    of the two blocks' frame lists rather than as a pairwise relation, because
    the proof of a decided equality does not compute and so must never be
    matched on; each step projects the head's and the tail's equations out of
    it.

    It runs in two passes, since a body is checked under the block's own
    types, lifted: the TYPES first, whose comparisons the two blocks'
    contexts' relation is built from, and the bodies after. *)
Section FixpointDefinitions.
Context (Γ types : context).

Definition definition_comparator : Type :=
  forall a b B sB, ∥ typing Σ (Γ ,,, types) a B ∥ ->
    ∥ typing Σ (Γ ,,, types) b B ∥ ->
    ∥ typing Σ (Γ ,,, types) B (tSort sB) ∥ ->
    conversion_result (∥ cumulSpec0 typing Σ (Γ ,,, types) Conv a b B ∥).

(** The first pass: the declared TYPES, compared in the ambient context at
    the sort the LEFT definition stores. Their comparisons are what the two
    blocks' CONTEXTS' relation is built from, so they all have to be in hand
    before any body is looked at. *)
Definition type_comparator : Type :=
  forall a b B sB, ∥ typing Σ Γ a B ∥ -> ∥ typing Σ Γ b B ∥ ->
    ∥ typing Σ Γ B (tSort sB) ∥ ->
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv a b B ∥).

Fixpoint isconv_def_types (compare : type_comparator) (ds ds' : mfixpoint)
    (frames : map def_frame ds' = map def_frame ds)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (htypes' : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds' ∥)
    {struct ds} :
    option (∥ All2 (fun d d' =>
      (cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)))
      × (typing Σ Γ d'.(dtype) (tSort d.(dsort)))
      × eq_binder_annot d.(dname) d'.(dname)
      × compare_sort Σ Conv d.(dsort) d'.(dsort)) ds ds' ∥).
Proof.
  destruct ds as [|d ds]; destruct ds' as [|d' ds'].
  - exact (Some (sq All2_nil)).
  - exact None.
  - exact None.
  - pose proof (ehead := f_equal
      (fun l => match l with [] => def_frame d' | x :: _ => x end) frames).
    pose proof (etail := f_equal
      (fun l => match l with [] => @nil _ | _ :: r => r end) frames).
    cbn in ehead, etail.
    pose proof (htype := def_type_typing (head_squash htypes).1).
    pose proof (htype' := def_type_typing (head_squash htypes').1).
    destruct (compare d.(dtype) d'.(dtype) (tSort d.(dsort))
      (Sort.super d.(dsort)) htype (def_type_moved ehead htype')
      (def_sort_typing wfΣ htype)) as [conv|e no]; [|exact None].
    destruct (isconv_def_types compare ds ds' etail (head_squash htypes).2
      (head_squash htypes').2) as [rest|]; [|exact None].
    refine (Some _).
    destruct (def_type_relation ehead conv htype') as [c].
    destruct rest as [r].
    exact (sq (All2_cons c r)).
Defined.
End FixpointDefinitions.

(** ** The bodies of a block, compared pairwise

    The second pass. Each body is compared in the LEFT block's context at the
    LEFT definition's lifted type, and the right one is moved there twice: the
    two contexts are convertible, which carries its typing, and the two
    declared types are convertible, which retypes it. *)
Section FixpointBodies.
Context (Γ : context) (mfix mfix' : mfixpoint)
  (ccfix : ∥ cumul_ctx Σ (Γ ,,, fix_context mfix)
    (Γ ,,, fix_context mfix') ∥)
  (hwfix : ∥ wf_local Σ (Γ ,,, fix_context mfix) ∥)
  (elen : #|fix_context mfix'| = #|fix_context mfix|).

Fixpoint isconv_def_bodies
    (compare : definition_comparator Γ (fix_context mfix))
    (ds ds' : mfixpoint)
    (frames : map def_frame ds' = map def_frame ds)
    (relation : ∥ All2 (fun d d' =>
      (cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)))
      × (typing Σ Γ d'.(dtype) (tSort d.(dsort)))
      × eq_binder_annot d.(dname) d'.(dname)
      × compare_sort Σ Conv d.(dsort) d'.(dsort)) ds ds' ∥)
    (htypes : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
    (hbodies : ∥ All (on_def_body (lift_typing1 (typing Σ))
      (fix_context mfix) Γ) ds ∥)
    (hbodies' : ∥ All (on_def_body (lift_typing1 (typing Σ))
      (fix_context mfix') Γ) ds' ∥)
    {struct ds} :
    option (∥ All2 (fun d d' =>
      cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort))
      × cumulSpec0 typing Σ (Γ ,,, fix_context mfix) Conv d.(dbody) d'.(dbody)
          (lift0 #|fix_context mfix| d.(dtype))
      × d.(rarg) = d'.(rarg)
      × eq_binder_annot d.(dname) d'.(dname)
      × compare_sort Σ Conv d.(dsort) d'.(dsort)) ds ds' ∥).
Proof.
  destruct ds as [|d ds]; destruct ds' as [|d' ds'].
  - exact (Some (sq All2_nil)).
  - exact None.
  - exact None.
  - pose proof (ehead := f_equal
      (fun l => match l with [] => def_frame d' | x :: _ => x end) frames).
    pose proof (etail := f_equal
      (fun l => match l with [] => @nil _ | _ :: r => r end) frames).
    cbn in ehead, etail.
    pose proof (htype := def_type_typing (head_squash htypes).1).
    pose proof (hbody := def_body_typing (head_squash hbodies).1).
    pose proof (types := map_squash (fun x => x.1)
      (all2_head_squash relation).1).
    destruct (compare d.(dbody) d'.(dbody)
      (lift0 #|fix_context mfix| d.(dtype)) d.(dsort) hbody
      (def_body_moved wfΣ ehead ccfix hwfix elen htype hbody types
        (def_body_typing (head_squash hbodies').1))
      (def_lifted_sorting wfΣ hbody htype)) as [conv|e no]; [|exact None].
    destruct (isconv_def_bodies compare ds ds' etail
      (all2_head_squash relation).2 (head_squash htypes).2
      (head_squash hbodies).2 (head_squash hbodies').2) as [rest|];
      [|exact None].
    refine (Some _).
    destruct (def_comparison_types ehead types conv) as [c].
    destruct rest as [r].
    exact (sq (All2_cons c r)).
Defined.
End FixpointBodies.


(** ** The return of a match's predicate

    The two returns are compared in the predicate's own context, at the sort
    the predicate stores. Returns that are the SAME term are not compared at
    all: that is the shape a checker meets when a match is applied to two
    convertible terms, and it must not pay for a call. *)
Section CaseReturn.
Context (Γ Δ : context) (ps : sort) (r r' : term).

Definition return_comparator : Type :=
  forall a b B sB, ∥ typing Σ (Γ ,,, Δ) a B ∥ -> ∥ typing Σ (Γ ,,, Δ) b B ∥ ->
    ∥ typing Σ (Γ ,,, Δ) B (tSort sB) ∥ ->
    conversion_result (∥ cumulSpec0 typing Σ (Γ ,,, Δ) Conv a b B ∥).

Definition isconv_return (compare : return_comparator)
    (same : r' = r -> ∥ cumulSpec0 typing Σ (Γ ,,, Δ) Conv r r' (tSort ps) ∥)
    (hL : ∥ typing Σ (Γ ,,, Δ) r (tSort ps) ∥)
    (hR : ∥ typing Σ (Γ ,,, Δ) r' (tSort ps) ∥)
    (hs : ∥ typing Σ (Γ ,,, Δ) (tSort ps) (tSort (Sort.super ps)) ∥) :
    option (∥ cumulSpec0 typing Σ (Γ ,,, Δ) Conv r r' (tSort ps) ∥).
Proof.
  destruct (eqb r' r) eqn:ereturn.
  - exact (Some (same (eqb_eq _ _ ereturn))).
  - destruct (compare r r' (tSort ps) (Sort.super ps) hL hR hs) as [c|_ _].
    + exact (Some c).
    + exact None.
Defined.
End CaseReturn.

(** ** The branches of a match, compared pairwise

    The two nodes agree on the predicate's frame and on every branch's
    CONTEXT. A branch's type reads its context and the predicate's frame and
    not its body, so the two sides' branch contexts are the same term; their
    TYPES differ only through the predicate's return, so the right branch's
    body is retyped at the left's type across the conversion the returns give
    ([branch_body_moved_frame]). The walk itself is a lockstep recursion that
    compares the bodies, each in its own branch context. *)
Section CaseBranches.
Context (Γ : context) (ci : case_info) (md : mutual_inductive_body)
  (id : one_inductive_body) (p p' : predicate term)
  (eframe : pred_frame p' = pred_frame p)
  (cache : ∥ eq_context_upto_names p.(pcontext)
    (ind_predicate_context ci.(ci_ind) md id) ∥)
  (hL : ∥ typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    p.(preturn) (tSort p.(psort)) ∥)
  (hR : ∥ typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    p'.(preturn) (tSort p.(psort)) ∥)
  (returns : ∥ cumulSpec0 typing Σ
    (Γ ,,, case_predicate_context ci.(ci_ind) md id p) Conv
    p.(preturn) p'.(preturn) (tSort p.(psort)) ∥).

Abbreviation left_motive :=
  (case_motive (case_predicate_context ci.(ci_ind) md id p) p).
Abbreviation right_motive :=
  (case_motive (case_predicate_context ci.(ci_ind) md id p') p').

Definition branch_comparator : Type :=
  forall Δ a b B sB, ∥ typing Σ (Γ ,,, Δ) a B ∥ -> ∥ typing Σ (Γ ,,, Δ) b B ∥ ->
    ∥ typing Σ (Γ ,,, Δ) B (tSort sB) ∥ ->
    conversion_result (∥ cumulSpec0 typing Σ (Γ ,,, Δ) Conv a b B ∥).

Fixpoint isconv_branches (compare : branch_comparator) (n : nat)
    (ctors : list constructor_body) (brs brs' : list (branch term))
    (econtexts : map bcontext brs' = map bcontext brs)
    (hleft : ∥ All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
        left_motive) n ctors brs ∥)
    (hright : ∥ All2i (branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
        right_motive) n ctors brs' ∥)
    {struct brs} :
    option (∥ ∑ typs, All3 (cumul_branch
      (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p) brs brs' typs ∥).
Proof.
  destruct brs as [|br brs]; destruct brs' as [|br' brs'].
  - exact (Some (sq (existT _ [] All3_nil))).
  - exact None.
  - exact None.
  - destruct ctors as [|cdecl ctors]; [exact None|].
    pose proof (ehead := f_equal
      (fun l => match l with [] => br.(bcontext) | x :: _ => x end) econtexts).
    pose proof (etail := f_equal
      (fun l => match l with [] => @nil _ | _ :: r => r end) econtexts).
    cbn in ehead, etail.
    pose proof (hdecl := map_squash fst (all2i_head_squash hleft).1).
    pose proof (hjudge := map_squash snd (all2i_head_squash hleft).1).
    pose proof (hbody := (branch_body_typing hjudge).1).
    pose proof (hsort := (branch_body_typing hjudge).2.1).
    pose proof (hcontext := (branch_body_typing hjudge).2.2).
    destruct (compare _ br.(bbody) br'.(bbody)
      (case_branch_type ci.(ci_ind) md id p br left_motive n cdecl).2 p.(psort)
      hbody
      (branch_body_moved_frame wfΣ eframe ehead hdecl cache hL hR returns
        hcontext (branch_context_wf hjudge) hsort
        (branch_body_typing (all2i_head_squash hright).1).1)
      hsort) as [bodies|e no]; [|exact None].
    destruct (isconv_branches compare (S n) ctors brs brs' etail
      (all2i_head_squash hleft).2 (all2i_head_squash hright).2) as [rest|];
      [|exact None].
    refine (Some _).
    destruct (branch_comparison wfΣ ehead bodies hcontext) as [c].
    destruct rest as [[typs r]].
    exact (sq (existT _ (_ :: typs) (All3_cons c r))).
Defined.
End CaseBranches.

(** ** The branches of a match whose predicates differ in their PARAMETERS

    The same lockstep walk, with the right body moved TWICE: the two branch
    contexts are convertible, which carries its typing, and the two branch
    types are convertible, which retypes it. The second relation is the one
    injectivity gives, so the return is left free. *)
Section CaseBranchesParams.
Context (Γ : context) (ci : case_info) (md : mutual_inductive_body)
  (id : one_inductive_body) (p p' : predicate term) (c c' : term)
  (brs0 brs0' : list (branch term)) (A : term)
  (einst : p'.(puinst) = p.(puinst)) (esorts : p'.(psort) = p.(psort))
  (ht : ∥ typing Σ Γ (tCase ci p c brs0) A ∥)
  (hu : ∥ typing Σ Γ (tCase ci p' c' brs0') A ∥)
  (indices : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
      (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
      (List.rev (ind_telescope md id p.(puinst))) ∥)
  (returns : ∥ cumulSpec0 typing Σ
      (Γ ,,, case_predicate_context ci.(ci_ind) md id p) Conv
      p.(preturn) p'.(preturn) (tSort p.(psort)) ∥).

Fixpoint isconv_branches_params (compare : branch_comparator Γ) (n : nat)
    (ctors : list constructor_body) (brs brs' : list (branch term))
    (econtexts : map bcontext brs' = map bcontext brs)
    (hleft : ∥ All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p))
        n ctors brs ∥)
    (hright : ∥ All2i (branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
        (case_motive (case_predicate_context ci.(ci_ind) md id p') p'))
        n ctors brs' ∥)
    {struct brs} :
    option (∥ ∑ typs, All3 (cumul_branch
      (fun Ξ x y B => cumulSpec0 typing Σ Ξ Conv x y B) Γ p) brs brs' typs ∥).
Proof.
  destruct brs as [|br brs]; destruct brs' as [|br' brs'].
  - exact (Some (sq (existT _ [] All3_nil))).
  - exact None.
  - exact None.
  - destruct ctors as [|cdecl ctors]; [exact None|].
    pose proof (ehead := f_equal
      (fun l => match l with [] => br.(bcontext) | x :: _ => x end) econtexts).
    pose proof (etail := f_equal
      (fun l => match l with [] => @nil _ | _ :: r => r end) econtexts).
    cbn in ehead, etail.
    pose proof (hdecl := map_squash fst (all2i_head_squash hleft).1).
    pose proof (hjudge := map_squash snd (all2i_head_squash hleft).1).
    pose proof (hbody := (branch_body_typing hjudge).1).
    pose proof (hsort := (branch_body_typing hjudge).2.1).
    pose proof (hcontext := (branch_body_typing hjudge).2.2).
    destruct (compare _ br.(bbody) br'.(bbody)
      (case_branch_type ci.(ci_ind) md id p br
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p) n cdecl).2
      p.(psort) hbody
      (branch_body_moved_dep wfΣ hInj einst esorts hdecl ht hu indices returns
        hjudge (all2i_head_squash hright).1
        (branch_body_typing (all2i_head_squash hright).1).1)
      hsort) as [bodies|e no]; [|exact None].
    destruct (isconv_branches_params compare (S n) ctors brs brs' etail
      (all2i_head_squash hleft).2 (all2i_head_squash hright).2) as [rest|];
      [|exact None].
    refine (Some _).
    destruct (branch_comparison wfΣ ehead bodies hcontext) as [cmp].
    destruct rest as [[typs r]].
    exact (sq (existT _ (_ :: typs) (All3_cons cmp r))).
Defined.
End CaseBranchesParams.


Fixpoint isconv_view_at (budget : nat) (normalize : normalization_function (Σ := Σ))
    {Γ t u A s} (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) {struct budget} :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
  destruct (conversion_viewc hAs t u) as
    [same|irrel|t' step|u' step
    |p inst pars ps ind inst' args arg left_eq family selected instances
    |p inst pars ps ind inst' args arg right_eq family selected instances
    |sl sr left_eq right_eq
    |na sA sB dom cod type_eq
    |na sA sB dom cod f a na' sA' sB' dom' cod' f' a'
     left_eq right_eq annots sortsA wsA wsA' sortsB wsB wsB'
    |na sA sB dom cod na' sA' sB' dom' cod'
     left_eq right_eq annots sortsA wsA wsA' sortsB wsB wsB'
    |ind inst args md id cd type_eq declared record
    |ind inst args ind' inst' args' md id left_eq right_eq family declared
     instances telescopes
    |ind k inst args ind' k' inst' args' md id cd left_eq right_eq family index
     declared instances telescopes
    |na sB b B x T na' sB' b' B' x' T' left_eq right_eq ename esort ebody
     ecodom
    |ci p c brs ci' p' c' brs' md id left_eq right_eq einfo eframe ebranches
     declared
    |ci p c brs ci' p' c' brs' md id left_eq right_eq einfo einst esorts ebrs
     declared
    |ci p c brs ci' p' c' brs' md id left_eq right_eq einfo einst esorts
     ebranches declared
    |pj inst pars ps c pj' inst' pars' ps' c' md id cd pd left_eq right_eq
     family einst declared sorts ws'
    |knc inst knc' inst' decl left_eq right_eq family declared instances
    |mfix idx mfix' idx' left_eq right_eq eidx frames
    |mfix idx mfix' idx' left_eq right_eq eidx frames|].
  - exact (ConvSuccess (reflexivity_conversion ht same)).
  - apply ConvSuccess. sq. apply cumul_PI; assumption.
  - destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + pose proof (hstep := shallow_steps_sound step ht).
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (map_squash fst hstep) hu hAs) as [yes|e no].
      * apply ConvSuccess. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact hstep.2|exact yes].
      * refine (ConvError (original_error t u e) _).
        intro conv. apply no. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) hstep.1)
          | |exact conv].
        now apply cumul_Sym.
  - destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + pose proof (hstep := shallow_steps_sound step hu).
      destruct (isconv_view_at budget normalize _ _ _ _ _
        ht (map_squash fst hstep) hAs) as [yes|e no].
      * apply ConvSuccess. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact yes|].
        now apply cumul_Sym.
      * refine (ConvError (original_error t u e) _).
        intro conv. apply no. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact conv|exact hstep.2].
  - (* the projected field, on the left *)
    destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + subst t.
      pose proof (hstep := proj_iota_reduct wfΣ hInj family selected instances ht).
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (map_squash fst hstep) hu hAs) as [yes|e no].
      * apply ConvSuccess. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact hstep.2|exact yes].
      * refine (ConvError (original_error
          (tProj p inst pars ps (tConstruct ind 0 inst' args)) u e) _).
        intro conv. apply no. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) hstep.1)
          | |exact conv].
        now apply cumul_Sym.
  - (* the projected field, on the right *)
    destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + subst u.
      pose proof (hstep := proj_iota_reduct wfΣ hInj family selected instances hu).
      destruct (isconv_view_at budget normalize _ _ _ _ _
        ht (map_squash fst hstep) hAs) as [yes|e no].
      * apply ConvSuccess. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact yes|].
        now apply cumul_Sym.
      * refine (ConvError (original_error t
          (tProj p inst pars ps (tConstruct ind 0 inst' args)) e) _).
        intro conv. apply no. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact conv|exact hstep.2].
  - subst t u. destruct (check_sort_conversion ht hu) as [hc|].
    + exact (ConvSuccess hc).
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
  - (* eta: compare the two applications to a fresh variable *)
    destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + subst A.
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (eta_expansion_typing wfΣ hAs ht) (eta_expansion_typing wfΣ hAs hu)
        (eta_codomain wfΣ hAs)) as [bodies|e no].
      * exact (ConvSuccess (eta_fun_conversion wfΣ hAs ht hu bodies)).
      * exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
  - (* congruence: descend into the two applications *)
    destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + subst t u.
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (app_domain wfΣ ht) (app_right_domain wfΣ hu sortsA wsA)
        (sort_of_sort_typing (typing_context ht) wsA)) as [domains|e no];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (app_codomain wfΣ ht)
        (app_right_codomain wfΣ hu (app_binder wfΣ ht) annots sortsA sortsB wsB domains)
        (sort_of_sort_typing (typing_context (app_codomain wfΣ ht)) wsB))
        as [codomains|e no];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (app_head wfΣ ht)
        (app_right_head wfΣ hu (app_binder wfΣ ht) (app_codomain wfΣ ht)
          annots sortsA wsA' sortsB wsB' domains codomains)
        (app_product_sorting wfΣ ht)) as [heads|e no];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (app_argument wfΣ ht)
        (app_right_argument wfΣ hu (app_domain wfΣ ht) domains)
        (app_domain wfΣ ht)) as [arguments|e no];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess (app_conversion wfΣ ht annots sortsA wsA' sortsB wsB'
        domains codomains heads arguments)).
  - (* congruence: descend into the two products *)
    destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + subst t u.
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (prod_domain wfΣ ht) (prod_right_domain wfΣ hu sortsA wsA)
        (sort_of_sort_typing (typing_context ht) wsA)) as [domains|e no];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (prod_codomain wfΣ ht)
        (prod_right_codomain wfΣ hu (prod_binder wfΣ ht)
          annots sortsA sortsB wsB domains)
        (sort_of_sort_typing (typing_context (prod_codomain wfΣ ht)) wsB))
        as [codomains|e no];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess (prod_conversion wfΣ ht annots sortsA wsA' sortsB wsB'
        domains codomains)).
  - (* record eta: walk parameters and fields together, so a later field's
       type may depend on the earlier fields' comparisons *)
    destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + subst A.
      destruct (isconv_telescope Γ
        (fun a b B sB ha hb hBs =>
          isconv_view_at budget normalize _ _ _ _ _ ha hb hBs)
        (S #|List.rev (cstr_telescope ind md cd inst)|)
        (List.rev (cstr_telescope ind md cd inst))
        (args ++ PCUICCumulativitySpec.record_projections ind md id inst args t)
        (args ++ PCUICCumulativitySpec.record_projections ind md id inst args u)
        (record_eta_telescope_wf wfΣ declared ht)
        (record_eta_walk wfΣ declared record ht)
        (record_eta_walk wfΣ declared record hu)) as [walk|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess (record_eta_conversion_walk wfΣ declared record ht hu walk)).
  - (* congruence: walk the two inductive nodes' arguments *)
    destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + subst t u.
      destruct (isconv_telescope Γ
        (fun a b B sB ha hb hBs =>
           isconv_view_at budget normalize _ _ _ _ _ ha hb hBs)
        (S #|List.rev (ind_telescope md id inst)|)
        (List.rev (ind_telescope md id inst)) args args'
        (ind_telescope_wf wfΣ declared ht)
        (map_squash snd (ind_node_data wfΣ declared ht))
        (ctx_inst_move (f_equal (@List.rev context_decl) (eq_sym telescopes))
           (map_squash snd (ind_right_data wfΣ family declared hu)))) as [walk|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess
        (ind_conversion wfΣ family declared ht hu instances (map_squash (fun w => cumul_ctx_inst_impl w
          (fun _ _ _ d => d.1)) walk))).
  - (* congruence: walk the two constructor nodes' arguments *)
    destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + subst t u.
      destruct (isconv_telescope Γ
        (fun a b B sB ha hb hBs =>
           isconv_view_at budget normalize _ _ _ _ _ ha hb hBs)
        (S #|List.rev (cstr_telescope ind md cd inst)|)
        (List.rev (cstr_telescope ind md cd inst)) args args'
        (construct_telescope_wf wfΣ declared ht)
        (map_squash snd (construct_node_data wfΣ declared ht))
        (ctx_inst_move (f_equal (@List.rev context_decl) (eq_sym telescopes))
           (map_squash snd (construct_right_data wfΣ family index declared hu))))
        as [walk|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess
        (construct_conversion wfΣ family index declared ht hu instances (map_squash (fun w => cumul_ctx_inst_impl w
          (fun _ _ _ d => d.1)) walk))).
  - (* congruence: the two lets' definitions, rather than a step that would
       copy them into every occurrence of the bound variable *)
    destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + subst t u.
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (letin_type_typing wfΣ ht)
        (letin_right_type_typing wfΣ esort hu)
        (letin_type_sorting wfΣ ht)) as [types|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (letin_definition_typing wfΣ ht)
        (letin_right_definition_moved wfΣ esort ht hu types)
        (letin_type_typing wfΣ ht)) as [defs|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess (letin_conversion wfΣ ename esort ebody ecodom ht hu
        defs types)).
  - (* congruence: the two matches differ only in the scrutinee *)
    destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + subst t u.
      destruct (isconv_telescope Γ
        (fun a b B sB ha hb hBs =>
           isconv_view_at budget normalize _ _ _ _ _ ha hb hBs)
        (S #|List.rev (ind_telescope md id p.(puinst))|)
        (List.rev (ind_telescope md id p.(puinst)))
        (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
        (case_telescope_wf wfΣ declared ht)
        (case_parameters wfΣ declared ht)
        (case_right_parameters wfΣ einfo (pred_frame_inst eframe) declared hu))
        as [indices|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (case_scrutinee wfΣ declared ht)
        (case_right_scrutinee_moved wfΣ einfo (pred_frame_inst eframe)
          declared ht hu
          (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1))
            indices))
        (case_scrutinee_sorting wfΣ declared ht)) as [scrutinees|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_return Γ (case_predicate_context ci.(ci_ind) md id p)
        p.(psort) p.(preturn) p'.(preturn)
        (fun a b B sB ha hb hBs =>
           isconv_view_at budget normalize _ _ _ _ _ ha hb hBs)
        (fun e => case_returns_refl wfΣ e declared ht)
        (case_return wfΣ declared ht)
        (case_right_return wfΣ einfo eframe declared hu)
        (case_return_sorting wfΣ declared ht)) as [returns|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_branches Γ ci md id p p' eframe
        (case_predicate_cache wfΣ declared ht)
        (case_return wfΣ declared ht)
        (case_right_return wfΣ einfo eframe declared hu)
        returns
        (fun Δ a b B sB ha hb hBs =>
           isconv_view_at budget normalize _ _ _ _ _ ha hb hBs)
        0 id.(ind_ctors) brs brs' ebranches
        (case_branches_declared declared
          (case_branches_judgements (map_squash (fun d => d.2.2.2)
            (case_node_data wfΣ declared ht))))
        (case_right_branches wfΣ einfo declared hu)) as [branches|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess (case_node_conversion wfΣ einfo eframe
        declared ht hu indices scrutinees returns branches)).
  - (* congruence: the two predicates' PARAMETERS differ, which moves their
       contexts; the branches are the same list *)
    destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + subst t u.
      destruct (isconv_telescope Γ
        (fun a b B sB ha hb hBs =>
           isconv_view_at budget normalize _ _ _ _ _ ha hb hBs)
        (S #|List.rev (ind_telescope md id p.(puinst))|)
        (List.rev (ind_telescope md id p.(puinst)))
        (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
        (case_telescope_wf wfΣ declared ht)
        (case_parameters wfΣ declared ht)
        (case_right_parameters wfΣ einfo einst declared hu)) as [indices|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (case_scrutinee wfΣ declared ht)
        (case_right_scrutinee_moved wfΣ einfo einst declared ht hu
          (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1))
            indices))
        (case_scrutinee_sorting wfΣ declared ht)) as [scrutinees|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_return Γ (case_predicate_context ci.(ci_ind) md id p)
        p.(psort) p.(preturn) p'.(preturn)
        (fun a b B sB ha hb hBs =>
           isconv_view_at budget normalize _ _ _ _ _ ha hb hBs)
        (fun e => case_returns_refl wfΣ e declared ht)
        (case_return wfΣ declared ht)
        (case_right_return_frame wfΣ einfo einst esorts declared ht hu indices)
        (case_return_sorting wfΣ declared ht)) as [returns|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess (case_frame_node_conversion wfΣ einfo einst esorts
        declared ht hu indices scrutinees returns
        (case_branches_same wfΣ ebrs declared ht))).
  - (* congruence: the PARAMETERS differ and the return reads nothing of the
       predicate's context, so the branch BODIES are walked too *)
    destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + subst t u.
      destruct (isconv_telescope Γ
        (fun a b B sB ha hb hBs =>
           isconv_view_at budget normalize _ _ _ _ _ ha hb hBs)
        (S #|List.rev (ind_telescope md id p.(puinst))|)
        (List.rev (ind_telescope md id p.(puinst)))
        (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
        (case_telescope_wf wfΣ declared ht)
        (case_parameters wfΣ declared ht)
        (case_right_parameters wfΣ einfo einst declared hu)) as [indices|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (case_scrutinee wfΣ declared ht)
        (case_right_scrutinee_moved wfΣ einfo einst declared ht hu
          (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1))
            indices))
        (case_scrutinee_sorting wfΣ declared ht)) as [scrutinees|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_return Γ (case_predicate_context ci.(ci_ind) md id p)
        p.(psort) p.(preturn) p'.(preturn)
        (fun a b B sB ha hb hBs =>
           isconv_view_at budget normalize _ _ _ _ _ ha hb hBs)
        (fun e => case_returns_refl wfΣ e declared ht)
        (case_return wfΣ declared ht)
        (case_right_return_frame wfΣ einfo einst esorts declared ht hu indices)
        (case_return_sorting wfΣ declared ht)) as [returns|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_branches_params Γ ci md id p p' c c' brs brs' A
        einst esorts ht (case_node_moved einfo hu) indices returns
        (fun Δ a b B sB ha hb hBs =>
           isconv_view_at budget normalize _ _ _ _ _ ha hb hBs)
        0 id.(ind_ctors) brs brs' ebranches
        (case_branches_declared declared
          (case_branches_judgements (map_squash (fun d => d.2.2.2)
            (case_node_data wfΣ declared ht))))
        (case_right_branches wfΣ einfo declared hu)) as [branches|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess (case_frame_node_conversion wfΣ einfo einst esorts
        declared ht hu indices scrutinees returns branches)).
  - (* congruence: walk a projection's parameters, then its scrutinee *)
    destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + subst t u.
      destruct (isconv_telescope Γ
        (fun a b B sB ha hb hBs =>
           isconv_view_at budget normalize _ _ _ _ _ ha hb hBs)
        (S #|List.rev (subst_instance inst md.(ind_params))|)
        (List.rev (subst_instance inst md.(ind_params))) pars pars'
        (proj_telescope_wf wfΣ declared ht)
        (map_squash (fun d => d.2.2.2.1) (proj_node_data wfΣ declared ht))
        (map_squash (fun d => d.2.2)
          (proj_right_data wfΣ family einst declared hu))) as [walk|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (proj_scrutinee wfΣ declared ht)
        (proj_right_scrutinee wfΣ family einst declared ht hu
          (map_squash (fun w => cumul_ctx_inst_impl w (fun _ _ _ d => d.1)) walk))
        (proj_scrutinee_sorting wfΣ declared ht)) as [scrutinees|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess (proj_conversion wfΣ family einst declared ht hu
        sorts ws' (map_squash (fun w => cumul_ctx_inst_impl w
          (fun _ _ _ d => d.1)) walk) scrutinees)).
  - (* congruence: one constant at two instances the constraints identify *)
    subst t u.
    exact (ConvSuccess (const_conversion wfΣ family declared ht hu instances)).
  - (* congruence: the two blocks' declared TYPES, then their bodies *)
    destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + subst t u.
      destruct (isconv_def_types Γ
        (fun a b B sB ha hb hBs =>
           isconv_view_at budget normalize _ _ _ _ _ ha hb hBs)
        mfix mfix' frames
        (map_squash fst (fix_block_data wfΣ ht))
        (map_squash fst (fix_block_data_at wfΣ eidx hu))) as [relation|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_def_bodies Γ mfix mfix'
        (fix_contexts_conv wfΣ (fix_block_context_wf wfΣ ht) relation)
        (fix_block_context_wf wfΣ ht) (frames_fix_context_length frames)
        (fun a b B sB ha hb hBs =>
           isconv_view_at budget normalize _ _ _ _ _ ha hb hBs)
        mfix mfix' frames relation
        (map_squash fst (fix_block_data wfΣ ht))
        (map_squash snd (fix_block_data wfΣ ht))
        (map_squash snd (fix_block_data_at wfΣ eidx hu))) as [defs|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess (fix_conversion wfΣ eidx ht hu defs)).
  - (* congruence: the same for a cofixpoint block *)
    destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + subst t u.
      destruct (isconv_def_types Γ
        (fun a b B sB ha hb hBs =>
           isconv_view_at budget normalize _ _ _ _ _ ha hb hBs)
        mfix mfix' frames
        (map_squash fst (cofix_block_data wfΣ ht))
        (map_squash fst (cofix_block_data_at wfΣ eidx hu))) as [relation|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_def_bodies Γ mfix mfix'
        (fix_contexts_conv wfΣ (cofix_block_context_wf wfΣ ht) relation)
        (cofix_block_context_wf wfΣ ht) (frames_fix_context_length frames)
        (fun a b B sB ha hb hBs =>
           isconv_view_at budget normalize _ _ _ _ _ ha hb hBs)
        mfix mfix' frames relation
        (map_squash fst (cofix_block_data wfΣ ht))
        (map_squash snd (cofix_block_data wfΣ ht))
        (map_squash snd (cofix_block_data_at wfΣ eidx hu))) as [defs|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess (cofix_conversion wfΣ eidx ht hu defs)).
  - exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
Defined.

(** Shallow head reduction consumes accessibility from certified
    normalization. The remaining budget belongs to structural congruence;
    no numeric bound limits the weak-head reduction on either input. *)
Definition isconv_view_head_unbounded (budget : nat)
    (normalize : normalization_function (Σ := Σ))
    {Γ t u A s} (ht : ∥ typing Σ Γ t A ∥)
    (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
  destruct (Sort.is_sprop s) eqn:proof_sort.
  - exact (isconv_view_at budget normalize ht hu hAs).
  - destruct (shallow_head_closure_certified ht
      (transparent_typed_head_accessible Γ A s hAs proof_sort t))
      as [t' [[red_t ht'] stopped_t]].
    destruct (shallow_head_closure_certified hu
      (transparent_typed_head_accessible Γ A s hAs proof_sort u))
      as [u' [[red_u hu'] stopped_u]].
    destruct (isconv_view_at budget normalize ht' hu' hAs) as [yes|e no].
    + pose proof (left := shallow_steps_sound red_t ht).
      pose proof (right := shallow_steps_sound red_u hu).
      apply ConvSuccess. sq.
      eapply cumul_Trans;
        [exact (typing_closed_context (wfΣ := wfΣ) ht)|exact left.2|].
      eapply cumul_Trans;
        [exact (typing_closed_context (wfΣ := wfΣ) ht')|exact yes|].
      now apply cumul_Sym.
    + pose proof (left := shallow_steps_sound red_t ht).
      pose proof (right := shallow_steps_sound red_u hu).
      refine (ConvError (original_error t u e) _).
      intro converted. apply no. sq.
      eapply cumul_Trans;
        [exact (typing_closed_context (wfΣ := wfΣ) ht')| |].
      * now apply cumul_Sym.
      * eapply cumul_Trans;
          [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact converted|exact right.2].
Defined.

(** Check reflexivity even before asking typing validity for the type's sort. *)
(** The sort of the common type is supplied by the caller: reading it off a
    typing derivation would make that derivation computational. *)
Definition isconv_term_view (budget : nat) (normalize : normalization_function (Σ := Σ))
    {Γ t u A s} (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
  destruct (eq_dec t u) as [same|different].
  - exact (ConvSuccess (reflexivity_conversion ht same)).
  - exact (isconv_view_head_unbounded budget normalize ht hu hAs).
Defined.

Definition isconv_template_view (budget : nat) (normalize : normalization_function (Σ := Σ))
    {Γ A v w} (left : typed_translation (Σ := Σ) Γ A v)
    (right : typed_translation (Σ := Σ) Γ A w) :
    conversion_result (∥ translated_conversion left right ∥) :=
  isconv_term_view budget normalize left.(translation_typing)
    right.(translation_typing) left.(translation_sorted).

(** These equations hold for an arbitrary backend: the fast branches do not
    evaluate it, even when the shallow reduction budget is zero. *)
Theorem isconv_term_view_reflexive budget normalize {Γ t A s}
    (ht hu : ∥ typing Σ Γ t A ∥) (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view budget normalize ht hu hAs) = true.
Proof.
  unfold isconv_term_view. destruct (eq_dec t t) as [same|different].
  - reflexivity.
  - exfalso. apply different. reflexivity.
Qed.

Theorem isconv_view_at_proof budget normalize {Γ t u A}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort sSProp) ∥) :
  conversion_answer (isconv_view_at budget normalize ht hu hAs) = true.
Proof.
  destruct budget; cbn [isconv_view_at]; unfold conversion_viewc at 1;
    destruct (eq_dec t u) as [same|different]; reflexivity.
Qed.

Theorem isconv_term_view_iff budget normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  (conversion_answer (isconv_term_view budget normalize ht hu hAs) = true) <~>
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  split; [apply conversion_result_sound|].
  intro hc. destruct (isconv_term_view budget normalize ht hu hAs) as [yes|e no]; cbn.
  - reflexivity.
  - exfalso. exact (no hc).
Qed.

(** Equivalence also holds when the caller supplies the sort of the common
    type instead of recovering it through typing validity. *)
Theorem isconv_view_at_iff budget normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  (conversion_answer (isconv_view_at budget normalize ht hu hAs) = true) <~>
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  split; [apply conversion_result_sound|].
  intro hc. destruct (isconv_view_at budget normalize ht hu hAs) as [yes|e no]; cbn.
  - reflexivity.
  - exfalso. exact (no hc).
Qed.

(** Rejection is exactly the absence of declarative conversion, rather than
    exhaustion of the optimization budget or failure of a shallow check. *)
Theorem isconv_term_view_rejection_iff budget normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  (conversion_answer (isconv_term_view budget normalize ht hu hAs) = false) <~>
  (∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> False).
Proof.
  split; [apply conversion_result_rejects|].
  intro no. destruct (isconv_term_view budget normalize ht hu hAs) as [yes|e rejected]; cbn.
  - exfalso. exact (no yes).
  - reflexivity.
Qed.

Theorem isconv_template_view_iff budget normalize {Γ A v w}
    (left : typed_translation (Σ := Σ) Γ A v)
    (right : typed_translation (Σ := Σ) Γ A w) :
  (conversion_answer (isconv_template_view budget normalize left right) = true) <~>
  ∥ translated_conversion left right ∥.
Proof.
  exact (isconv_term_view_iff budget normalize
    left.(translation_typing) right.(translation_typing)
    left.(translation_sorted)).
Qed.

(** Fully expanded specification for the Template translations of two
    well-typed PCUIC terms. The right side is the original [cumulSpec0]
    judgment, with no intermediate conversion alias. *)
Theorem isconv_translated_terms_view_iff budget normalize {Γ t u A s}
    (ht : typing Σ Γ t A) (hu : typing Σ Γ u A) (hAs : typing Σ Γ A (tSort s)) :
  (conversion_answer (isconv_template_view budget normalize
    (translate_typed ht hAs) (translate_typed hu hAs)) = true) <~>
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof. exact (isconv_term_view_iff budget normalize (sq ht) (sq hu) (sq hAs)). Qed.

Theorem isconv_term_view_agrees budget normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view budget normalize ht hu hAs) =
  conversion_answer (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
Proof.
  destruct (isconv_term_view budget normalize ht hu hAs) as [yes|e no];
    destruct (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs) as [yes'|e' no']; cbn.
  - reflexivity.
  - exfalso. exact (no' yes).
  - exfalso. exact (no yes').
  - reflexivity.
Qed.

Theorem isconv_term_view_budget_independent first second normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view first normalize ht hu hAs) =
  conversion_answer (isconv_term_view second normalize ht hu hAs).
Proof. rewrite !isconv_term_view_agrees. reflexivity. Qed.

End Views.

Arguments shallow_derivation {cf Σ Γ t u} _.
Arguments shallow_elementary {cf Σ Γ t u} _.
Arguments ViewReflexive {cf Σ Γ A t u} _.
Arguments ViewProof {cf Σ Γ A t u} _.
Arguments ViewReduceLeft {cf Σ Γ A t u} _ _.
Arguments ViewReduceRight {cf Σ Γ A t u} _ _.
Arguments ViewProjLeft {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewProjRight {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewSort {cf Σ Γ A t u} _ _ _ _.
Arguments ViewEta {cf Σ Γ A t u} _ _ _ _ _ _.
Arguments ViewApp {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewProd {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewLetIn {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewRecord {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _.
Arguments ViewInd {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewConstruct {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewCase {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewCaseFrame {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewCaseFrameBody {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewProjection {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewConst {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _.
Arguments ViewFix {cf Σ Γ A t u} _ _ _ _ _ _ _ _.
Arguments ViewCoFix {cf Σ Γ A t u} _ _ _ _ _ _ _ _.
Arguments ViewDeep {cf Σ Γ A t u}.
