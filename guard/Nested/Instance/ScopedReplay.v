(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGuard PCUICTyping
  PCUICGuardSpecification PCUICRecursionSyntax PCUICContextInsertion.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateStaged
  TemplateConversionDeltaHeights.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelNestedGlobal
  GuardShape GuardInst ScopedDescent ScopedFields ScopedIteration ReplayObligations.
Import TemplateConversionContexts.
Set Default Goal Selector "!".

Module ScopedReplay (Import Z : IZFU) (C : ChoiceOp Z) (Import D : GlobalT Z C).
Module F := ScopedFields.ScopedFields Z D.
Module I := F.I.
Import D.L TemplateConversionTranslation.

Section Replay.
Context {cf : checker_flags} (Σ : global_env_ext) (g : genv)
  (env : guard_environment (cf:=cf) Σ g).

(** This derivation uses the structural checker's rules even when the
    declarations and the block were checked by the scoped policy. *)
Lemma structural_typing Γ t T :
    @typing cf structural_guard_checker Σ Γ t T -> Pty Σ g Γ t T.
Proof.
  have sound := @shape_guard_sound cf structural_guard_checker structural_guard_shape.
  refine ((ge_replay Σ g env structural_guard_checker _ _).1.1 Γ t T).
  - intros Δ mf hp.
    exact (structural_solution_of_environment Σ g env Δ mf
      (shape_prems _ _ _ _ hp) (gs_fix sound Σ g Δ mf hp)).
  - intros Δ mf [_ [accepted _]]. exact (gs_cofix sound Σ Δ mf accepted).
Qed.

(** The witness may be any term of the member's type. In particular
    it need not compute the recursive function or have the same body. *)
Definition witnesses Γ (mf : mfixpoint) :=
  forall d, In d mf -> ∥ ∑ t, @typing cf structural_guard_checker Σ Γ t d.(dtype) ∥.

Lemma replay_vector Γ mf (terms : witnesses Γ mf) v γ
    (hv : satisfies v (global_ext_constraints Σ)) (hγ : sat_ctx g v γ Γ) :
    exS (list ZFSet) (fun l =>
      #|l| ≡ #|mf| ∧ forall k, k < #|mf| -> nth k l ∅ ∈ interp g v γ (fdty mf k)).
Proof.
  induction mf as [|d ds ih].
  - exists []. split; [reflexivity|intros k hk; cbn in hk; lia].
  - destruct (terms d (or_introl eq_refl)) as [[t ok]].
    destruct (ih (fun d hd => terms d (or_intror hd))) as [l [len members]].
    exists (interp g v γ t :: l). split; [exact (fequal S len)|].
    intros [|k] hk.
    + destruct (structural_typing _ _ _ ok) as [_ [sem _]]. exact (sem v γ hv hγ).
    + exact (members k (proj2 (Nat.succ_lt_mono _ _) hk)).
Qed.

(** Try the lowered body and the branches of a leading case which
    bind no fields. Rebuild all surrounding lambdas. A branch might
    contain recursive references or have a dependent result, so check
    the resulting term against the full signature in the outer context. *)
Fixpoint alternatives (t : term) : list term :=
  match t with
  | tLambda na s r A B b => map (tLambda na s r A B) (alternatives b)
  | tCase _ _ _ brs =>
      map (fun b => b.(bbody)) (filter (fun b => Nat.eqb #|b.(bcontext)| 0) brs)
  | _ => []
  end.

Definition candidates Γ (mf : mfixpoint) :=
  forallb (fun d => let t := remove_binders #|mf| 0 d.(BasicAst.dbody) in
    existsb (fun b => ReplayObligations.exactb Σ Γ b d.(dtype) ||
      ReplayObligations.under_lambdas Σ Γ b d.(dtype)) (t :: alternatives t)) mf.

Lemma checked_witnesses Γ mf :
    wf_local Σ Γ -> candidates Γ mf -> witnesses Γ mf.
Proof.
  intros wf. unfold candidates. move/forallb_forall => checks d hd.
  destruct (proj1 (existsb_exists _ _) (checks d hd)) as [t [_ ok]].
  move/orP: ok => [exact_ty|beta]; constructor; exists t.
  - exact (ReplayObligations.exactb_sound _ _ _ _ wf exact_ty).
  - exact (ReplayObligations.under_lambdas_sound _ _ _ _ wf beta).
Qed.

(** Direct fields give a concrete locality proof. Replay is performed
    at the final signatures, so substitutions and changes of universe
    need no typing derivations in the recovered source context. *)
Theorem field_solution kn md id
    (decl : declared_minductive Σ.1 kn md)
    (finite : check_recursivity_kind (lookup_env Σ.1) kn Finite)
    (single : md.(ind_bodies) = [id])
    (zero : md.(ind_npars) = 0)
    (mono : #|abstract_instance md.(ind_universes)| = 0)
    (computes : Sort.is_propositional id.(ind_sort) = false)
    Γ final (hp : @fix_prems cf ScopedDescent.policy Σ g Γ final)
    prefix ds original (evidence : ScopedDescent.evidence Fix prefix ds original)
    (path : ScopedDescent.family Fix prefix original Σ.1 final)
    (syntax : forall d, In d (F.I.inspected original) ->
       F.shape kn id (F.I.inspected original) d)
    (terms : witnesses Γ final) :
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      exS (list ZFSet) (uniqueS (fix_sol #|final| (fix_tys g v γ final) (fix_bods g v γ final)))).
Proof.
  constructor. intros v γ hv hγ.
  apply (sndS (F.scoped_fields_iff Σ g env kn md id decl finite single zero mono computes
    Γ final hp prefix ds original evidence path syntax v γ hv hγ)).
  destruct (replay_vector Γ final terms v γ hv hγ) as [l [len members]].
  exists l. split; [exact len|]. intros k hk. cbn [F.T.types F.T.equations].
  rw (nth_tys g v γ final k hk). exact (members k hk).
Qed.

(** The certificate supplies the well-founded order. Replay supplies
    the initial typed table for every mutually recursive member. *)
Theorem local_solution Γ mf (hp : @fix_prems cf ScopedDescent.policy Σ g Γ mf)
    (terms : witnesses Γ mf) v γ
    (hv : satisfies v (global_ext_constraints Σ)) (hγ : sat_ctx g v γ Γ)
    (ar : nat -> nat)
    (rel : forall k, k < #|mf| -> FixShape.relprods (ar k) (fdty mf k))
    {J : Set} (render : J -> Ast.term) (rep : fnode -> J -> SProp)
    (represented : forall t, fnodes g v γ mf ar t -> exS J (rep t))
    (local : forall prefix ds original depth w δ,
      ∥ staged_declarations_translation prefix.(declarations) ds ∥ ->
      ScopedDescent.family Fix prefix original Σ.1 mf ->
      ScopedDescent.certificate depth ds (I.raw (I.inspected original)) ->
      I.T.revalued v w ->
      I.T.same (I.T.equations g v γ mf) (I.T.equations g w δ (I.inspected original)) ->
      I.T.maps (I.T.equations g w δ (I.inspected original)) ->
      I.local_on_calls (fnodes g v γ mf ar) (fconcl g v γ mf ar) render rep
        (I.raw (I.inspected original)) (I.observe g v γ mf ar (I.T.equations g w δ (I.inspected original)))) :
    exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf))).
Proof.
  exact (sndS (I.scoped_iff Σ g Γ mf hp env v γ hv hγ ar rel render rep represented local)
    (replay_vector Γ mf terms v γ hv hγ)).
Qed.

End Replay.
End ScopedReplay.
