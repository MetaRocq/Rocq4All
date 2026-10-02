(* Distributed under the terms of the MIT license. *)
(** Renaming a normalization certificate: the judgement a renaming carries one
    to, and the facts its rules read off renamed syntax.

    This is layer three of the renaming transport the completeness proof of
    [PCUICNormalComplete.v] needs, and the only one that mentions
    [certified_derivation].  Layer one, the renaming of deep normal forms and
    the invariance of their comparison, and layer two, the renaming [nren] a
    derivation may be moved along, are both in
    [Conversion/PCUICNormalRenaming.v].

    What is here is the statement.  [nj_rename] fixes which renaming each
    component of a judgement travels by, and that is the design content: a term
    by [rename], a normal form by [rename_nf], a context form by
    [rename_nf_ctx], a block's form by [rename_nf_mfix] at the block's length,
    an application spine's annotations by [map_annot_shift rename shiftn], which
    shifts the codomain alone since it lives under the binder the domain
    introduces and which is the form the existing [rename_app_spine] is stated
    with, and a telescope by [rename_telescope], because the tail of a telescope
    is not a context extension and its declarations are not in scope for one
    another the way a context's are.

    What is NOT here is the induction

      certified_derivation Σ j ->
      forall Δ f, nren (nj_ctx j) Δ f -> certified_derivation Σ (nj_rename Δ f j)

    and the weakening corollary the congruences call,
    [whred Σ Γ t t' -> whred Σ (Γ ,, d) (lift0 1 t) (lift0 1 t')].  The
    relation has seventy-two constructors; twenty-nine of them fall to
    transporting the typing premises by [nren_typing], the conversion
    decorations by [nren_cumul], and rebuilding the node, and forty-one need
    their own argument: the binder extensions through [nren_snoc] and
    [nren_app], the record [irrelevant_case_data] with its two type
    derivations and its normal-form DISEQUALITY, which is where layer one is
    used, the declaration lookups, and the commutations of renaming with
    [case_predicate_context], [case_branch_type] and the closed declared
    types.  [Legacy/Conversion/PCUICNormalRename.v] carries that induction out
    for the retired relation, over a different set of constructors. *)
From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICCases PCUICSigmaCalculus PCUICRenameDef PCUICTyping PCUICCumulativitySpec
  PCUICGlobalEnv PCUICOnFreeVars PCUICClosed PCUICClosedTyp PCUICEquality.
From MetaRocq.PCUIC.Conversion Require Import PCUICRenameConv PCUICWeakeningConv
  PCUICInstConv PCUICNormalForms PCUICNormalRenaming PCUICNormalCertificate.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp.
Import TypingCertificates.

Set Default Goal Selector "!".

Definition nj_ctx (j : normalization_judgment) : context :=
  match j with
  | nj_step Γ _ _ | nj_red Γ _ _ | nj_red_type Γ _ _ _ | nj_red_term Γ _ _ _ _
  | nj_whne Γ _ | nj_whnf Γ _ | nj_type Γ _ _ _ | nj_type_whnf Γ _ _ _
  | nj_normal Γ _ _ _ _ _ | nj_normal_whnf Γ _ _ _ _ _ | nj_neutral Γ _ _ _ _
  | nj_spine Γ _ _ _ _ _ | nj_args Γ _ _ _ | nj_context Γ _ _
  | nj_branches Γ _ _ _ _ _ _ _ _ | nj_mfix Γ _ _ _ => Γ
  end.

(** The judgement a renaming carries one to.  Each component travels by the
    renaming of its own syntax: a term by [rename], a normal form by
    [rename_nf], a context form by [rename_nf_ctx], a block's form by
    [rename_nf_mfix] at the block's length, and a telescope by
    [rename_telescope], since a telescope's tail is not a context extension. *)
Definition nj_rename (Δ : context) (f : nat -> nat)
    (j : normalization_judgment) : normalization_judgment :=
  match j with
  | nj_step _ t u => nj_step Δ (rename f t) (rename f u)
  | nj_red _ t u => nj_red Δ (rename f t) (rename f u)
  | nj_red_type _ A A' s => nj_red_type Δ (rename f A) (rename f A') s
  | nj_red_term _ t t' A s =>
      nj_red_term Δ (rename f t) (rename f t') (rename f A) s
  | nj_whne _ t => nj_whne Δ (rename f t)
  | nj_whnf _ t => nj_whnf Δ (rename f t)
  | nj_type _ A nA s => nj_type Δ (rename f A) (rename_nf f nA) s
  | nj_type_whnf _ A nA s => nj_type_whnf Δ (rename f A) (rename_nf f nA) s
  | nj_normal _ t n A nA s =>
      nj_normal Δ (rename f t) (rename_nf f n) (rename f A) (rename_nf f nA) s
  | nj_normal_whnf _ t n A nA s =>
      nj_normal_whnf Δ (rename f t) (rename_nf f n) (rename f A)
        (rename_nf f nA) s
  | nj_neutral _ t n A s =>
      nj_neutral Δ (rename f t) (rename_nf f n) (rename f A) s
  | nj_spine _ h T args n T' =>
      nj_spine Δ (rename f h) (rename f T)
        (map (map_annot_shift rename shiftn f) args)
        (rename_nf f n) (rename f T')
  | nj_args _ args Ξ n =>
      nj_args Δ (map (rename f) args) (rename_telescope f Ξ) (rename_nf f n)
  | nj_context _ Ξ n => nj_context Δ (rename_context f Ξ) (rename_nf_ctx f n)
  | nj_branches _ ci mdecl idecl p k ctors brs n =>
      nj_branches Δ ci mdecl idecl (rename_predicate f p) k ctors
        (map (rename_branch f) brs) (rename_nf f n)
  | nj_mfix _ Ξ defs n =>
      nj_mfix Δ (rename_context f Ξ)
        (map (map_def (rename f) (rename (shiftn #|Ξ| f))) defs)
        (rename_nf_mfix #|Ξ| f n)
  end.

Section Facts.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** A context form's length is the length of the context it normalizes, and a
    block's is the number of definitions.  The renaming preserves both, which
    is what lets the shifts inside the forms be read off either side. *)
Lemma certified_derivation_nf_len {j} (h : certified_derivation Σ j) :
  match j with
  | nj_context _ Ξ n => nf_len n = #|Ξ|
  | nj_mfix _ _ defs n => nf_len n = #|defs|
  | _ => True
  end.
Proof. induction h; cbn; auto; congruence. Qed.

Lemma nf_len_context {Γ Ξ n} :
  certified_derivation Σ (nj_context Γ Ξ n) -> nf_len n = #|Ξ|.
Proof. intro h. exact (certified_derivation_nf_len h). Qed.

Lemma nf_len_mfix {Γ Ξ defs n} :
  certified_derivation Σ (nj_mfix Γ Ξ defs n) -> nf_len n = #|defs|.
Proof. intro h. exact (certified_derivation_nf_len h). Qed.

(** Whether a head is a fixpoint application is a test on the head alone, and
    renaming does not change which constructor a head is. *)
Lemma head_tApp na sa sb A B t u : head (tApp na sa sb A B t u) = head t.
Proof. exact (head_tapp (mk_app_annot na sa sb A B u) t). Qed.

Lemma isFixApp_rename f t : isFixApp (rename f t) = isFixApp t.
Proof.
  unfold isFixApp. induction t; cbn [rename]; rw ?head_tApp; auto.
Qed.

End Facts.

(* ===================================================================== *)
(** * What the rules read off renamed syntax                              *)
(* ===================================================================== *)

Section Commutations.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The declared types a rule looks up are closed, so renaming leaves them
    alone.  Each rule that performs a lookup reads one of these. *)
Lemma rename_closed_ind_type f ind mdecl idecl u :
  declared_inductive Σ ind mdecl idecl ->
  rename f (idecl.(ind_type)@[u]) = idecl.(ind_type)@[u].
Proof.
  intro hd. apply rename_closed. rw closedn_subst_instance.
  exact (declared_inductive_closed_type Σ mdecl ind idecl wfΣ hd).
Qed.

Lemma rename_closed_type_of_constructor f c mdecl idecl cdecl u :
  declared_constructor Σ c mdecl idecl cdecl ->
  rename f (type_of_constructor mdecl cdecl c u)
    = type_of_constructor mdecl cdecl c u.
Proof. intro hd. apply rename_closed. exact (declared_constructor_closed_type hd). Qed.

(** A projection's declared type is closed under the parameters and the
    scrutinee, so renaming it is renaming that substitution's arguments. *)
Lemma rename_proj_type f p mdecl idecl cdecl pdecl c args u :
  declared_projection Σ p mdecl idecl cdecl pdecl -> #|args| = mdecl.(ind_npars) ->
  rename f (subst0 (c :: List.rev args) pdecl.(proj_type)@[u]) =
  subst0 (rename f c :: List.rev (map (rename f) args)) pdecl.(proj_type)@[u].
Proof.
  intros hd hl. rw rename_subst0 /= map_rev. f_equal.
  rw List.length_rev hl. apply rename_closedn.
  rw closedn_subst_instance. exact (declared_projection_closed_type hd).
Qed.

(** The predicate's own term and the type a match concludes at commute with the
    renaming, which is what the neutral case rules need in order to rebuild
    their conclusion type. *)
Lemma rename_case_predicate_term f ci mdecl idecl p :
  declared_inductive Σ ci.(ci_ind) mdecl idecl -> wf_predicate mdecl idecl p ->
  rename f (case_predicate_term ci mdecl idecl p) =
  case_predicate_term ci mdecl idecl (rename_predicate f p).
Proof.
  intros hd wfp. rw /case_predicate_term rename_it_mkLambda_or_LetIn.
  rw (rename_case_predicate_context hd wfp).
  rw case_predicate_context_length //.
Qed.

Lemma rename_case_result_type f ci mdecl idecl p indices c :
  declared_inductive Σ ci.(ci_ind) mdecl idecl -> wf_predicate mdecl idecl p ->
  rename f (case_result_type ci mdecl idecl p indices c) =
  case_result_type ci mdecl idecl (rename_predicate f p)
    (map (rename f) indices) (rename f c).
Proof.
  intros hd wfp. rw /case_result_type /case_type rename_mkApps.
  rw (rename_case_predicate_term f ci mdecl idecl p hd wfp).
  rw rename_app_spine (rename_case_predicate_context hd wfp) /=.
  rw map_app /=. reflexivity.
Qed.

End Commutations.
