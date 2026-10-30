(* Distributed under the terms of the MIT license. *)
(** * The direct Template conversion block on an external reduction engine

    The same five mutually recursive operations as [TemplateConversion.v]'s
    block (weak-head reduction, type reading, sort reading, comparison
    worker, neutral comparison), with ONE change: the weak-head reducer is
    an engine [reduce], a Section variable, instead of the block's own
    [template_whnf].  The engine REPLACES the block's reduction: no step of
    [template_whnf] (cast, ζ, δ, β, fix, ι, projection) is run here.  The
    four other operations are the block's own steps
    ([template_infer_step], [template_sort_step], [template_compare_step],
    [template_compare_neutral_level]), applied to this block's operations
    at the smaller budget, so every reduction they ask for goes to the
    engine.

    What stays in the driver is what no reducer can do alone, the two
    "driver heads" of the lazy-engine port ([lazy/theories/EngineSpec.v],
    [whne_s]): a case on an [Irrelevant] inductive, whose singleton ι step
    is a conversion question (Rocq4All's [cumul_iota_irrel]), and a
    projection of a cofixpoint, which the engine keeps inert (plan §10, Q2).
    An engine answer is weak-head normal up to such a head at the bottom of
    its neutral spine.  [engine_focus] finds that head and its spine
    context; [engine_driver_step] performs the driver's step (the singleton
    guard of [template_case_step]'s [Irrelevant] branch, or the cofixpoint
    unfolding of [template_whnf]'s projection rule); the stepped term is
    plugged back and handed to the engine again.  A head whose step does
    not apply (the guard rejects, or a non-singleton irrelevant case) is
    neutral and the engine's answer is returned as it is.

    The engine's answer is returned only when it is [template_head_ready]
    (a syntactic check of its head spine).  On typed input the check always
    passes (the engine's origin is [whnf_s], [lazy/theories/Normalization.v]
    [head_ready_of_whnf_s]); it makes the block's readiness invariant
    unconditional, as the comparison proofs use it
    ([TemplateConversionSimulations.TemplateConversionReadiness.template_whnf_head_ready]).

    A sort is returned at once, without calling the engine (a sort is its
    own weak head; the comparison of two types reads the sort of [tSort]
    this way, [template_compare_step_sorted_heads]).

    [Some]/[None] mean what they mean for the block: [None] is "undecided"
    (budget, engine fuel, or an unsupported view), never a rejection. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Common Require Environment.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.SafeChecker Require TemplateSyntaxEquality TemplateConversion
  TemplateConversionSimulations.
From MetaRocq.LazyLegacy Require TemplateConversionFuel TemplateConversionSimulationsFuel
  TemplateConversionLevel.
Import TemplateSyntaxEquality TemplateConversion TemplateConversionFuel
  TemplateConversionSimulations.TemplateConversionReadiness
  TemplateConversionSimulationsFuel.TemplateConversionReadiness TemplateConversionLevel.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateSyntacticComparison.
Local Notation "x &&? y" := (template_and x (fun _ => y)) (at level 45, right associativity).
Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

(** ** Readiness, decided *)
Fixpoint template_head_readyb (t : T.term) : bool :=
 match t with
 | T.tCast _ _ _ | T.tLetIn _ _ _ _ => false
 | T.tApp f args => negb (T.isApp f) && negb (match args with [] => true | _ => false end) &&
     template_head_readyb f && negb (T.isLambda f)
 | T.tProj _ c => template_head_readyb c
 | _ => true
 end.

Lemma template_head_readyb_spec t : template_head_readyb t = true -> template_head_ready t.
Proof.
 induction t; cbn [template_head_readyb template_head_ready]; try done.
 - move/andP => [/andP [/andP [notapp nonempty] ready] notlambda].
   repeat split.
   + now apply negbTE.
   + destruct args; discriminate.
   + exact (IHt ready).
   + now apply negbTE.
Qed.

(** ** The spine context of a driver head *)
Inductive engine_frame :=
(** the head of an application spine: [fill x = mkApps x args] *)
| ef_app (args : list T.term)
(** the recursive argument of a fixpoint application *)
| ef_fix (f : T.term) (before after : list T.term)
(** the scrutinee of a case on a relevant inductive *)
| ef_case (ci : case_info) (p : T.predicate T.term) (brs : list (T.branch T.term))
(** the record of a projection *)
| ef_proj (pr : projection).

Definition engine_fill (F : engine_frame) (x : T.term) : T.term :=
 match F with
 | ef_app args => T.mkApps x args
 | ef_fix f before after => T.tApp f (before ++ x :: after)
 | ef_case ci p brs => T.tCase ci p x brs
 | ef_proj pr => T.tProj pr x
 end.

(** Outermost frame first. *)
Fixpoint engine_plug (K : list engine_frame) (x : T.term) : T.term :=
 match K with
 | [] => x
 | F :: K => engine_fill F (engine_plug K x)
 end.

Section Focus.
Context (Σ : E.global_declarations).

(** The bottom of the neutral spine of [t], when it is a driver head, with
    its context.  The spine follows [whne_s]: the head of an application
    that is not a fixpoint, the recursive argument of a fixpoint whose
    recursive binder is relevant ([template_fix_relevance], the block's own
    test), the scrutinee of a relevant case, the record of a projection.
    It ends at an irrelevant case or a projection of a cofixpoint (driver
    heads: [Some]) or anywhere else ([None]). *)
Fixpoint engine_focus (t : T.term) : option (T.term * list engine_frame) :=
 match t with
 | T.tApp f args =>
   match f with
   | T.tFix ds idx =>
     match template_unfold false ds idx, template_fix_relevance ds idx with
     | Some (rarg, _), Some Relevant =>
       match nth_error (List.map engine_focus args) rarg with
       | Some (Some (h, K)) => Some (h, ef_fix f (firstn rarg args) (skipn (S rarg) args) :: K)
       | _ => None
       end
     | _, _ => None
     end
   | _ => option_map (fun '(h, K) => (h, ef_app args :: K)) (engine_focus f)
   end
 | T.tCase ci p c brs =>
   match template_inductive Σ ci.(ci_ind) with
   | Some (_, id) =>
     match id.(E.ind_relevance) with
     | Irrelevant => Some (t, [])
     | Relevant => option_map (fun '(h, K) => (h, ef_case ci p brs :: K)) (engine_focus c)
     end
   | None => None
   end
 | T.tProj pr c =>
   match AstUtils.decompose_app c with
   | (T.tCoFix _ _, _) => Some (t, [])
   | _ => option_map (fun '(h, K) => (h, ef_proj pr :: K)) (engine_focus c)
   end
 | _ => None
 end.

(** WP-Q Q4 (PR #8 quotients): a quotient eliminator applied to its matched
    node ([Quot.lift] with at least six arguments, [Quot.ind] with at least
    five, by the declared kind) at the bottom of the spine [engine_focus]
    follows.  This wrapper has no quotient step (the value engines'
    [ValueDriverBlock.vquot] is not mirrored here): it DECLINES on such an
    engine answer ([engine_whnf_step] answers [None]), so that its verdicts
    need no quotient freedom of the environment. *)
Fixpoint engine_quot_bottom (t : T.term) : bool :=
 match t with
 | T.tApp f args =>
   match f with
   | T.tFix ds idx =>
     match template_unfold false ds idx, template_fix_relevance ds idx with
     | Some (rarg, _), Some Relevant =>
       match nth_error (List.map engine_quot_bottom args) rarg with
       | Some b => b
       | None => false
       end
     | _, _ => false
     end
   | T.tConst c _ =>
     match template_lookup Σ c with
     | Some (E.ConstantDecl cb) =>
       match cb.(E.cst_quot) with
       | Some Environment.QuotLift => Nat.ltb 5 (List.length args)
       | Some Environment.QuotInd => Nat.ltb 4 (List.length args)
       | _ => false
       end
     | _ => false
     end
   | _ => engine_quot_bottom f
   end
 | T.tCase ci p c brs =>
   match template_inductive Σ ci.(ci_ind) with
   | Some (_, id) =>
     match id.(E.ind_relevance) with
     | Irrelevant => false
     | Relevant => engine_quot_bottom c
     end
   | None => false
   end
 | T.tProj pr c => engine_quot_bottom c
 | _ => false
 end.

(** The driver's step at a driver head.  [Some (Some h')]: the head steps
    to [h']; [Some None]: the head is neutral (the singleton guard rejects,
    or the case is not a singleton elimination); [None]: undecided.  The
    singleton branch is [template_case_step]'s [Irrelevant] branch, with
    the reduct returned instead of reduced; the cofixpoint branch is
    [template_whnf]'s projection rule. *)
Definition engine_driver_step
 (compare : E.context -> T.term -> sort -> T.term -> T.term -> option bool)
 (Γ : E.context) (h : T.term) : option (option T.term) :=
 match h with
 | T.tCase ci p c brs =>
   let* (md,id) := template_inductive Σ ci.(ci_ind) in
   match id.(E.ind_relevance) with
   | Irrelevant =>
     match id.(E.ind_ctors),brs,id.(E.ind_kelim) with
     | [cd],[br],IntoAny =>
       let* indices := p.(T.pinvert) in
       let* result := template_motive_application ci md id p indices c in
       let* (fields,branchType) := template_branch_application ci md id p cd 0 br.(T.bcontext) in
       let branchΓ := fields ++ Γ in
       let result := T.lift (List.length fields) 0 result in
       let* guard := template_compare_types compare branchΓ result branchType in
       if template_constructor_fields_are_proofs cd && guard then
         let projections := template_make_projections ci p c (List.map B.decl_name cd.(E.cstr_args)) (List.length fields) fields in
         let* values := template_context_values fields (List.rev projections) in
         Some (Some (T.subst0 values br.(T.bbody)))
       else Some None
     | _,_,_ => Some None
     end
   | Relevant => None
   end
 | T.tProj pr c =>
   let '(head,args) := AstUtils.decompose_app c in
   match head with
   | T.tCoFix ds idx =>
     let* (_,body) := template_unfold true ds idx in
     Some (Some (T.tProj pr (T.mkApps body args)))
   | _ => None
   end
 | _ => None
 end.
End Focus.

(** ** The block *)
Section EngineAlgorithm.
Variable reduce : nat -> E.global_declarations -> E.context -> T.term -> option T.term.
Context (Σ : E.global_declarations) (universes : template_universe_comparison).

(** The wrapper around the engine at budget [S n]: the engine runs with fuel
    [n]; the driver's own operations (the singleton guard's comparison, the
    next engine round) run at budget [n]. *)
Definition engine_whnf_step (n : nat)
 (whnf : E.context -> T.term -> option T.term)
 (compare : E.context -> T.term -> sort -> T.term -> T.term -> option bool)
 (Γ : E.context) (t : T.term) : option T.term :=
 match t with
 | T.tSort _ => Some t
 | _ =>
   let* t' := reduce n Σ Γ t in
   if template_head_readyb t' && negb (engine_quot_bottom Σ t') then
     match engine_focus Σ t' with
     | None => Some t'
     | Some (h, K) =>
       match engine_driver_step Σ compare Γ h with
       | Some (Some h') => whnf Γ (engine_plug K h')
       | Some None => Some t'
       | None => None
       end
     end
   else None
 end.

Fixpoint engine_whnf (fuel : nat) (Γ : E.context) (t : T.term) {struct fuel} : option T.term :=
 match fuel with
 | 0 => None
 | S n => engine_whnf_step n (engine_whnf n)
     (template_compare_with n (engine_compare_worker n)) Γ t
 end
with engine_infer (fuel : nat) (Γ : E.context) (t : T.term) {struct fuel} : option T.term :=
 match fuel with
 | 0 => None
 | S n => template_infer_step Σ (engine_whnf n) (engine_sort n) (engine_infer n) Γ t
 end
with engine_sort (fuel : nat) (Γ : E.context) (A : T.term) {struct fuel} : option sort :=
 match fuel with
 | 0 => None
 | S n => template_sort_step (engine_whnf n) (engine_infer n) Γ A
 end
with engine_compare_worker (fuel : nat) (Γ : E.context) (A : T.term) (s : sort)
 (t u : T.term) {struct fuel} : option bool :=
 match fuel with
 | 0 => None
 | S n => template_compare_step Σ universes (engine_whnf n)
     (template_compare_with n (engine_compare_worker n)) (engine_compare_neutral n) Γ A s t u
 end
with engine_compare_neutral (fuel : nat) (Γ : E.context) (t u : T.term) {struct fuel} : option bool :=
 match fuel with
 | 0 => if template_syntax_equal 0 t u then Some true else None
 | S n => template_compare_neutral_level Σ universes n (engine_whnf n) (engine_infer n)
     (engine_sort n) (engine_compare_worker n) (engine_compare_neutral n) Γ t u
 end.

Definition engine_compare fuel Γ A s t u : option bool :=
 template_compare_with fuel (engine_compare_worker fuel) Γ A s t u.

(** The entry points, as [isconv_template_direct] and
    [infer_template_conversion]. *)
Definition isconv_template_direct_engine := engine_compare.

Definition infer_template_conversion_engine fuel Γ t u : option bool :=
 let* A := engine_infer fuel Γ t in
 let* s := engine_sort fuel Γ A in
 engine_compare fuel Γ A s t u.

(** *** Equations *)
Lemma engine_whnf_next n Γ t :
 engine_whnf (S n) Γ t =
 engine_whnf_step n (engine_whnf n) (template_compare_with n (engine_compare_worker n)) Γ t.
Proof. reflexivity. Qed.

Lemma engine_infer_next n Γ t :
 engine_infer (S n) Γ t = template_infer_step Σ (engine_whnf n) (engine_sort n) (engine_infer n) Γ t.
Proof. reflexivity. Qed.

Lemma engine_sort_next n Γ A :
 engine_sort (S n) Γ A = template_sort_step (engine_whnf n) (engine_infer n) Γ A.
Proof. reflexivity. Qed.

Lemma engine_compare_worker_step n Γ A s t u :
 engine_compare_worker (S n) Γ A s t u =
 template_compare_step Σ universes (engine_whnf n)
   (template_compare_with n (engine_compare_worker n)) (engine_compare_neutral n) Γ A s t u.
Proof. reflexivity. Qed.

Lemma engine_compare_neutral_next n Γ t u :
 engine_compare_neutral (S n) Γ t u =
 template_compare_neutral_level Σ universes n (engine_whnf n) (engine_infer n)
   (engine_sort n) (engine_compare_worker n) (engine_compare_neutral n) Γ t u.
Proof. reflexivity. Qed.

Lemma engine_compare_neutral_zero Γ t u :
 engine_compare_neutral 0 Γ t u = if template_syntax_equal 0 t u then Some true else None.
Proof. reflexivity. Qed.

Lemma engine_whnf_sort n Γ s : engine_whnf (S n) Γ (T.tSort s) = Some (T.tSort s).
Proof. reflexivity. Qed.

(** Readiness of every answer, whatever the input. *)
Theorem engine_whnf_head_ready fuel : forall Γ t raw,
 engine_whnf fuel Γ t = Some raw -> template_head_ready raw.
Proof.
 induction fuel as [|n ih]; intros Γ t raw computed; [discriminate|].
 rw engine_whnf_next /engine_whnf_step in computed.
 destruct t; try solve [
   destruct (reduce n Σ Γ _) as [t'|]; [|discriminate];
   destruct (template_head_readyb t') eqn:ready; [|discriminate];
   destruct (engine_quot_bottom Σ t'); [discriminate|]; cbn [andb negb] in computed;
   destruct (engine_focus Σ t') as [[h K]|];
   [destruct (engine_driver_step Σ _ Γ h) as [[h'|]|];
     [exact (ih _ _ _ computed)|injection computed as <-; now apply template_head_readyb_spec|discriminate]
   |injection computed as <-; now apply template_head_readyb_spec]].
 injection computed as <-. exact I.
Qed.

(** The comparison reads its sort only to decide proof irrelevance
    ([template_compare_relevance_only] for this block). *)
Lemma engine_compare_type_sort_irrelevant fuel Γ s r A B :
 template_compare_with fuel (engine_compare_worker fuel) Γ (T.tSort s) (Sort.super s) A B =
 template_compare_with fuel (engine_compare_worker fuel) Γ (T.tSort r) (Sort.super r) A B.
Proof.
 unfold template_compare_with.
 destruct (template_syntax_equal fuel A B); [reflexivity|].
 assert (super_relevant : forall u, Sort.is_sprop (Sort.super u) = false) by (intros []; reflexivity).
 rw !super_relevant. destruct fuel as [|[|fuel]]; [reflexivity|reflexivity|].
 rw !engine_compare_worker_step. reflexivity.
Qed.

Lemma engine_compare_relevance_only fuel Γ A s r t u :
 Sort.is_sprop s = Sort.is_sprop r ->
 template_compare_with fuel (engine_compare_worker fuel) Γ A s t u =
 template_compare_with fuel (engine_compare_worker fuel) Γ A r t u.
Proof.
 induction fuel as [|n ih] in Γ, A, s, r, t, u |- *; intro same; unfold template_compare_with; rw same.
 all: destruct (template_syntax_equal _ t u); [reflexivity|].
 all: destruct (Sort.is_sprop r) eqn:relevance; [reflexivity|].
 - reflexivity.
 - rw !engine_compare_worker_step. unfold template_compare_step.
   destruct (engine_whnf n Γ A) as [A'|]; [|reflexivity].
   destruct A'; try reflexivity. apply ih; congruence.
Qed.

Lemma engine_compare_types_at_sort fuel Γ s A B :
 template_compare_types (template_compare_with fuel (engine_compare_worker fuel)) Γ A B =
 template_compare_with fuel (engine_compare_worker fuel) Γ (T.tSort s) (Sort.super s) A B.
Proof. apply engine_compare_type_sort_irrelevant. Qed.
End EngineAlgorithm.
