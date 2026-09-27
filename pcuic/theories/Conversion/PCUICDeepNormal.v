(* Distributed under the terms of the MIT license. *)
(** Deep normal forms for the fully annotated syntax. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Export PCUICNormalForms.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** [annotated_nf] reifies every annotation stored in a normal term.  In
    particular the sorts on products, lambdas, applications and projections
    are part of the resulting [normal_form].  Applications, cases and
    projections are normal only when their head is neutral. *)
Inductive annotated_nf : term -> normal_form -> Type :=
| anf_ne t n : annotated_ne t n -> annotated_nf t n
| anf_sort s : annotated_nf (tSort s) (nfSort s)
| anf_prod na sA sB A B nA nB :
    annotated_nf A nA -> annotated_nf B nB ->
    annotated_nf (tProd na sA sB A B)
      (nfProd na.(binder_relevance) sA sB nA nB)
| anf_lambda na sA sB A B t nA nB nt :
    annotated_nf A nA -> annotated_nf B nB -> annotated_nf t nt ->
    annotated_nf (tLambda na sA sB A B t)
      (nfLambda na.(binder_relevance) sA sB nA nB nt)
| anf_ind i u args nargs :
    annotated_terms args nargs ->
    annotated_nf (tInd i u args) (nfInd i (normal_instance u) nargs)
| anf_construct i k u args nargs :
    annotated_terms args nargs ->
    annotated_nf (tConstruct i k u args)
      (nfConstruct i k (normal_instance u) nargs)
| anf_cofix mfix idx ndefs :
    annotated_defs mfix ndefs ->
    annotated_nf (tCoFix mfix idx) (nfCoFix idx ndefs nfNil)
with annotated_ne : term -> normal_form -> Type :=
| ane_rel i : annotated_ne (tRel i) (nfRel i)
| ane_const c u : annotated_ne (tConst c u) (nfConst c (normal_instance u))
| ane_app na sA sB A B f a nA nB nf na' :
    annotated_nf A nA -> annotated_nf B nB -> annotated_ne f nf ->
    annotated_nf a na' ->
    annotated_ne (tApp na sA sB A B f a)
      (nfApp na.(binder_relevance) sA sB nf nA nB na')
| ane_case ci p c brs nargs nctx nret nc nbrs :
    annotated_terms (p.(pparams) ++ p.(pindices)) nargs ->
    annotated_context p.(pcontext) nctx -> annotated_nf p.(preturn) nret ->
    annotated_ne c nc -> annotated_branches brs nbrs ->
    annotated_ne (tCase ci p c brs)
      (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
        (normal_instance p.(puinst)) nargs nctx nret nbrs nc nfNil)
| ane_proj p u params s c nparams nc :
    annotated_terms params nparams -> annotated_ne c nc ->
    annotated_ne (tProj p u params s c)
      (nfProj p (normal_instance u) nparams s nc)
| ane_fix mfix idx ndefs :
    annotated_defs mfix ndefs ->
    annotated_ne (tFix mfix idx) (nfFix idx ndefs nfNil)
with annotated_terms : list term -> normal_form -> Type :=
| anfs_nil : annotated_terms [] nfNil
| anfs_cons t ts nt nts :
    annotated_nf t nt -> annotated_terms ts nts ->
    annotated_terms (t :: ts) (nfCons nt nts)
with annotated_context : context -> normal_form -> Type :=
| anfc_nil : annotated_context [] nfNil
| anfc_ass na s A Γ nA nΓ :
    annotated_nf A nA -> annotated_context Γ nΓ ->
    annotated_context (vass na s A :: Γ)
      (nfCons (nfAssum na.(binder_relevance) nA) nΓ)
| anfc_def na s b A Γ nb nA nΓ :
    annotated_nf b nb -> annotated_nf A nA -> annotated_context Γ nΓ ->
    annotated_context (vdef na s b A :: Γ)
      (nfCons (nfDef na.(binder_relevance) nA nb) nΓ)
with annotated_branches : list (branch term) -> normal_form -> Type :=
| anfb_nil : annotated_branches [] nfNil
| anfb_cons br brs nctx nb nbrs :
    annotated_context br.(bcontext) nctx -> annotated_nf br.(bbody) nb ->
    annotated_branches brs nbrs ->
    annotated_branches (br :: brs) (nfCons (nfBranch nctx nfNil nb) nbrs)
with annotated_defs : mfixpoint -> normal_form -> Type :=
| anfd_nil : annotated_defs [] nfNil
| anfd_cons d ds nty nb nds :
    annotated_nf d.(dtype) nty -> annotated_nf d.(dbody) nb ->
    annotated_defs ds nds ->
    annotated_defs (d :: ds)
      (nfCons (nfMfix d.(dname).(binder_relevance) d.(rarg) nty nb) nds).

Scheme annotated_nf_ind' := Induction for annotated_nf Sort Prop
with annotated_ne_ind' := Induction for annotated_ne Sort Prop
with annotated_terms_ind' := Induction for annotated_terms Sort Prop
with annotated_context_ind' := Induction for annotated_context Sort Prop
with annotated_branches_ind' := Induction for annotated_branches Sort Prop
with annotated_defs_ind' := Induction for annotated_defs Sort Prop.
Combined Scheme annotated_normal_mutind from annotated_nf_ind', annotated_ne_ind',
  annotated_terms_ind', annotated_context_ind', annotated_branches_ind',
  annotated_defs_ind'.

(** A deep type normal form is a typed type together with a convertible,
    syntactically deep-normal representative. *)
Record deep_type {cf : checker_flags} (Σ : global_env_ext) (Γ : context)
    (A : term) (nA : normal_form) (s : sort) : Type := {
  deep_type_typing : typing Σ Γ A (tSort s);
  deep_type_term : term;
  deep_type_conversion : cumulSpec0 typing Σ Γ Conv A deep_type_term (tSort s);
  deep_type_reification : annotated_nf deep_type_term nA
}.

Inductive deep_term_form (t : term) (n nA : normal_form) (s : sort) : Type :=
| deep_term_proof : Sort.is_prop s = true -> n = nfProof nA ->
    deep_term_form t n nA s
| deep_term_reified : annotated_nf t n -> deep_term_form t n nA s.

(** The corresponding notion for an inhabitant retains the normal form of its
    type as part of the index. *)
Record deep_normal {cf : checker_flags} (Σ : global_env_ext) (Γ : context)
    (t : term) (n : normal_form) (A : term) (nA : normal_form) (s : sort) : Type := {
  deep_normal_type : deep_type Σ Γ A nA s;
  deep_normal_typing : typing Σ Γ t A;
  deep_normal_term : term;
  deep_normal_conversion : cumulSpec0 typing Σ Γ Conv t deep_normal_term A;
  deep_normal_reification : deep_term_form deep_normal_term n nA s
}.

Lemma deep_normal_boundary {cf : checker_flags} Σ Γ t n A nA s :
  deep_normal Σ Γ t n A nA s -> deep_type Σ Γ A nA s.
Proof. intro h. exact (deep_normal_type Σ Γ t n A nA s h). Qed.

Lemma deep_type_has_type {cf : checker_flags} Σ Γ A nA s :
  deep_type Σ Γ A nA s -> typing Σ Γ A (tSort s).
Proof. intro h. exact (deep_type_typing Σ Γ A nA s h). Qed.

(** This is the only normalization hypothesis used by completeness. *)
Class DeepNormalizationIn {cf : checker_flags} (Σ : global_env_ext) := {
  deep_type_normalization_in : forall Γ A s, typing Σ Γ A (tSort s) ->
    { nA : normal_form & deep_type Σ Γ A nA s }
}.

Arguments deep_type_normalization_in {cf Σ _ Γ A s} _.
