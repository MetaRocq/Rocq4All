(* Distributed under the terms of the MIT license. *)
(** Deep normal forms for the fully annotated syntax. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedValidity PCUICCases PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Export PCUICNormalForms.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** [annotated_nf] reifies every annotation stored in a normal term.  In
    particular the sorts on products, lambdas, applications and projections
    are part of the resulting [normal_form].  A case can retain a normal
    constructor scrutinee when its irrelevant comparison guard fails. *)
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
    annotated_nf c nc -> annotated_branches brs nbrs ->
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

(** The motive and branch type are computed from the annotations of the
    predicate and from the declared inductive telescope. *)
Definition case_predicate_term ci mdecl idecl (p : predicate term) :=
  case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p.

Definition case_result_type ci mdecl idecl p indices c :=
  case_type (case_predicate_context ci.(ci_ind) mdecl idecl p) p indices c.

Definition case_branch_result ci mdecl idecl p br cdecl :=
  case_branch_type ci.(ci_ind) mdecl idecl p br
    (case_predicate_term ci mdecl idecl p) 0 cdecl.

Definition case_comparison_left ci mdecl idecl p br cdecl indices c :=
  lift0 #|(case_branch_result ci mdecl idecl p br cdecl).1|
    (case_result_type ci mdecl idecl p indices c).

(** All declaration and typing information required by an irrelevant
    singleton elimination is fixed before testing the two deep type forms. *)
Record irrelevant_case_data {cf : checker_flags} (Σ : global_env_ext)
    (Γ : context) (ci : case_info) (p : predicate term) (c : term)
    (brs : list (branch term)) : Type := {
  ic_mdecl : mutual_inductive_body;
  ic_idecl : one_inductive_body;
  ic_cdecl : constructor_body;
  ic_branch : branch term;
  ic_sort : sort;
  ic_declared : declared_inductive Σ ci.(ci_ind) ic_mdecl ic_idecl;
  ic_relevance : ic_idecl.(ind_relevance) = Irrelevant;
  ic_elimination : forall s, is_allowed_elimination ic_idecl.(ind_kelim) s;
  ic_scrutinee : typing Σ Γ c
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)));
  ic_irrelevant : is_irrelevant typing Σ Γ
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)));
  ic_one_constructor : ic_idecl.(ind_ctors) = [ic_cdecl];
  ic_one_branch : brs = [ic_branch];
  ic_case_typing : typing Σ Γ (tCase ci p c brs)
    (case_result_type ci ic_mdecl ic_idecl p p.(pindices) c);
  ic_context_wf : wf_local Σ
    (Γ ,,, (case_branch_result ci ic_mdecl ic_idecl p ic_branch ic_cdecl).1);
  ic_left_typing : typing Σ
    (Γ ,,, (case_branch_result ci ic_mdecl ic_idecl p ic_branch ic_cdecl).1)
    (case_comparison_left ci ic_mdecl ic_idecl p ic_branch ic_cdecl p.(pindices) c)
    (tSort ic_sort);
  ic_right_typing : typing Σ
    (Γ ,,, (case_branch_result ci ic_mdecl ic_idecl p ic_branch ic_cdecl).1)
    (case_branch_result ci ic_mdecl ic_idecl p ic_branch ic_cdecl).2
    (tSort ic_sort)
}.

Arguments ic_mdecl {cf Σ Γ ci p c brs} _.
Arguments ic_idecl {cf Σ Γ ci p c brs} _.
Arguments ic_cdecl {cf Σ Γ ci p c brs} _.
Arguments ic_branch {cf Σ Γ ci p c brs} _.
Arguments ic_sort {cf Σ Γ ci p c brs} _.

Section IrrelevantCase.
Context {cf : checker_flags} {Σ : global_env_ext} {Γ : context}
  {ci : case_info} {p : predicate term} {c : term}
  {brs : list (branch term)}.
Context (d : irrelevant_case_data Σ Γ ci p c brs).

Definition ic_context :=
  Γ ,,, (case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
    d.(ic_branch) d.(ic_cdecl)).1.
Definition ic_left := case_comparison_left ci d.(ic_mdecl) d.(ic_idecl) p
  d.(ic_branch) d.(ic_cdecl) p.(pindices) c.
Definition ic_right := (case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
  d.(ic_branch) d.(ic_cdecl)).2.
Definition ic_reduct :=
  let cbty := case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p
    d.(ic_branch) d.(ic_cdecl) in
  let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
  let arguments := List.rev (make_projections ci_br c p.(pparams) p.(pindices)
    p.(puinst) p.(pcontext)
    (cstr_branch_context ci.(ci_ind) d.(ic_mdecl) d.(ic_cdecl))
    cbty.1 cbty.1) in
  iota_red 0 p arguments d.(ic_branch).
End IrrelevantCase.

(** All mutually recursive normalization judgments share one index, as in
    the normalization development for the unannotated syntax.  Application
    spines contain [app_annot] entries and fixpoint definitions contain their
    stored sorts. *)
Inductive normalization_judgment : Type :=
| nj_step (Γ : context) (t u : term)
| nj_red (Γ : context) (t u : term)
| nj_red_type (Γ : context) (A A' : term) (s : sort)
| nj_red_term (Γ : context) (t t' A : term) (s : sort)
| nj_whne (Γ : context) (t : term)
| nj_whnf (Γ : context) (t : term)
| nj_type (Γ : context) (A : term) (nA : normal_form) (s : sort)
| nj_type_whnf (Γ : context) (A : term) (nA : normal_form) (s : sort)
| nj_normal (Γ : context) (t : term) (n : normal_form)
    (A : term) (nA : normal_form) (s : sort)
| nj_normal_whnf (Γ : context) (t : term) (n : normal_form)
    (A : term) (nA : normal_form) (s : sort)
| nj_neutral (Γ : context) (t : term) (n : normal_form) (A : term) (s : sort)
| nj_spine (Γ : context) (T : term) (args : list app_annot)
    (n : normal_form) (T' : term)
| nj_context (Γ Δ : context) (n : normal_form)
| nj_branches (Γ : context) (brs : list (branch term)) (n : normal_form)
| nj_mfix (Γ Ξ : context) (defs : mfixpoint) (n : normal_form).

Derive NoConfusion for normalization_judgment.

Inductive deep_term_form (t : term) (n nA : normal_form) (s : sort) : Type :=
| deep_term_proof : Sort.is_prop s = true -> n = nfProof nA ->
    deep_term_form t n nA s
| deep_term_reified : annotated_nf t n -> deep_term_form t n nA s.

Section Derivations.
Context {cf : checker_flags} (Σ : global_env_ext).

(** The operational layer uses the annotations on the node.  The matches
    generated by irrelevant iota read their annotations from the declared
    constructor telescope. *)
Inductive normal_derivation : normalization_judgment -> Type :=
| dn_beta Γ na sA sB A B na' sA' sB' A' B' b a :
    normal_derivation (nj_step Γ
      (tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a) (b{0 := a}))
| dn_zeta Γ na sB b B t T :
    normal_derivation (nj_step Γ (tLetIn na sB b B t T) (t{0 := b}))
| dn_rel Γ i body :
    option_map decl_body (nth_error Γ i) = Some (Some body) ->
    normal_derivation (nj_step Γ (tRel i) (lift0 (S i) body))
| dn_delta Γ c decl body u :
    declared_constant Σ c decl -> decl.(cst_body) = Some body ->
    normal_derivation (nj_step Γ (tConst c u) body@[u])
| dn_iota Γ ci k u args p brs br mdecl idecl T :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Relevant ->
    typing Σ Γ (tConstruct ci.(ci_ind) k u args)
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
    typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T ->
    nth_error brs k = Some br ->
    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
    normal_derivation (nj_step Γ
      (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
      (iota_red ci.(ci_npar) p args br))
| dn_iota_irrel Γ ci p c brs
    (d : irrelevant_case_data Σ Γ ci p c brs) nl nr :
    normal_derivation (nj_type (ic_context d) (ic_left d) nl d.(ic_sort)) ->
    normal_derivation (nj_type (ic_context d) (ic_right d) nr d.(ic_sort)) ->
    normal_form_eqb Σ nl nr = true ->
    normal_derivation (nj_step Γ (tCase ci p c brs) (ic_reduct d))
| dn_proj Γ p u pars s args arg :
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    normal_derivation (nj_step Γ
      (tProj p u pars s (tConstruct p.(proj_ind) 0 u args)) arg)
| dn_step_app Γ na sA sB A B f f' a :
    normal_derivation (nj_step Γ f f') ->
    normal_derivation (nj_step Γ (tApp na sA sB A B f a)
      (tApp na sA sB A B f' a))
| dn_step_case Γ ci p c c' brs T mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Relevant -> typing Σ Γ c T ->
    normal_derivation (nj_step Γ c c') ->
    normal_derivation (nj_step Γ (tCase ci p c brs) (tCase ci p c' brs))
| dn_step_proj Γ p u pars s c c' :
    normal_derivation (nj_step Γ c c') ->
    normal_derivation (nj_step Γ (tProj p u pars s c) (tProj p u pars s c'))

| dn_red_refl Γ t : normal_derivation (nj_red Γ t t)
| dn_red_step Γ t u v :
    normal_derivation (nj_step Γ t u) -> normal_derivation (nj_red Γ u v) ->
    normal_derivation (nj_red Γ t v)

| dn_whne_rel Γ i :
    option_map decl_body (nth_error Γ i) = Some None ->
    normal_derivation (nj_whne Γ (tRel i))
| dn_whne_const Γ c u decl :
    declared_constant Σ c decl -> decl.(cst_body) = None ->
    normal_derivation (nj_whne Γ (tConst c u))
| dn_whne_app Γ na sA sB A B f a :
    normal_derivation (nj_whne Γ f) ->
    normal_derivation (nj_whne Γ (tApp na sA sB A B f a))
| dn_whne_case Γ ci p c brs T mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Relevant -> typing Σ Γ c T ->
    normal_derivation (nj_whne Γ c) ->
    normal_derivation (nj_whne Γ (tCase ci p c brs))
| dn_whne_case_irrel Γ ci p c brs
    (d : irrelevant_case_data Σ Γ ci p c brs) nl nr :
    normal_derivation (nj_type (ic_context d) (ic_left d) nl d.(ic_sort)) ->
    normal_derivation (nj_type (ic_context d) (ic_right d) nr d.(ic_sort)) ->
    normal_form_eqb Σ nl nr = false ->
    normal_derivation (nj_whne Γ (tCase ci p c brs))
| dn_whne_case_empty Γ ci p c brs mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_relevance) = Irrelevant ->
    idecl.(ind_ctors) = [] -> brs = [] ->
    typing Σ Γ c
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
    normal_derivation (nj_whne Γ (tCase ci p c brs))
| dn_whne_proj Γ p u pars s c :
    normal_derivation (nj_whne Γ c) ->
    normal_derivation (nj_whne Γ (tProj p u pars s c))
| dn_whne_fix Γ mfix idx :
    unfold_fix mfix idx = None -> normal_derivation (nj_whne Γ (tFix mfix idx))

| dn_whnf_ne Γ t : normal_derivation (nj_whne Γ t) -> normal_derivation (nj_whnf Γ t)
| dn_whnf_sort Γ s : normal_derivation (nj_whnf Γ (tSort s))
| dn_whnf_prod Γ na sA sB A B : normal_derivation (nj_whnf Γ (tProd na sA sB A B))
| dn_whnf_lambda Γ na sA sB A B t :
    normal_derivation (nj_whnf Γ (tLambda na sA sB A B t))
| dn_whnf_ind Γ i u args : normal_derivation (nj_whnf Γ (tInd i u args))
| dn_whnf_construct Γ i k u args :
    normal_derivation (nj_whnf Γ (tConstruct i k u args))
| dn_whnf_cofix Γ mfix idx : normal_derivation (nj_whnf Γ (tCoFix mfix idx))

| dn_red_type Γ A A' s :
    typing Σ Γ A (tSort s) -> normal_derivation (nj_red Γ A A') ->
    normal_derivation (nj_whnf Γ A') ->
    cumulSpec0 typing Σ Γ Conv A A' (tSort s) ->
    normal_derivation (nj_red_type Γ A A' s)
| dn_red_term Γ t t' A s :
    typing Σ Γ A (tSort s) -> typing Σ Γ t A ->
    normal_derivation (nj_red Γ t t') -> normal_derivation (nj_whnf Γ t') ->
    cumulSpec0 typing Σ Γ Conv t t' A ->
    normal_derivation (nj_red_term Γ t t' A s)

(** Deep type normalization first exposes a weak-head representative and then
    reifies all of its stored annotations. *)
| dn_type_red Γ A A' nA s :
    normal_derivation (nj_red_type Γ A A' s) ->
    normal_derivation (nj_type_whnf Γ A' nA s) ->
    normal_derivation (nj_type Γ A nA s)
| dn_type_whnf Γ A nA s :
    typing Σ Γ A (tSort s) -> normal_derivation (nj_whnf Γ A) ->
    annotated_nf A nA -> normal_derivation (nj_type_whnf Γ A nA s)

| dn_normal_red Γ t t' A A' n nA s :
    normal_derivation (nj_red_type Γ A A' s) ->
    normal_derivation (nj_red_term Γ t t' A' s) ->
    normal_derivation (nj_normal_whnf Γ t' n A' nA s) ->
    normal_derivation (nj_normal Γ t n A nA s)
| dn_normal_whnf Γ t n A nA s :
    normal_derivation (nj_type_whnf Γ A nA s) -> typing Σ Γ t A ->
    normal_derivation (nj_whnf Γ t) -> deep_term_form t n nA s ->
    normal_derivation (nj_normal_whnf Γ t n A nA s)
| dn_normal_proof Γ t A nA :
    typing Σ Γ t A -> normal_derivation (nj_type Γ A nA sProp) ->
    normal_derivation (nj_normal Γ t (nfProof nA) A nA sProp)

| dn_neutral Γ t n A s :
    typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
    normal_derivation (nj_whne Γ t) -> annotated_ne t n ->
    normal_derivation (nj_neutral Γ t n A s)

| dn_spine_nil Γ T : normal_derivation (nj_spine Γ T [] nfNil T)
| dn_spine_cons Γ a args nA nB narg nargs T' :
    normal_derivation (nj_type Γ a.(aa_dom) nA a.(aa_sdom)) ->
    normal_derivation (nj_type (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom))
      a.(aa_cod) nB a.(aa_scod)) ->
    normal_derivation (nj_normal Γ a.(aa_arg) narg a.(aa_dom) nA a.(aa_sdom)) ->
    normal_derivation (nj_spine Γ (a.(aa_cod){0 := a.(aa_arg)}) args nargs T') ->
    normal_derivation (nj_spine Γ
      (tProd a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod))
      (a :: args)
      (nfCons (nfArg a.(aa_name).(binder_relevance) nA nB narg) nargs) T')

| dn_context Γ Δ nΔ : annotated_context Δ nΔ ->
    normal_derivation (nj_context Γ Δ nΔ)
| dn_branches Γ brs nbs : annotated_branches brs nbs ->
    normal_derivation (nj_branches Γ brs nbs)
| dn_mfix Γ Ξ defs ndefs : annotated_defs defs ndefs ->
    normal_derivation (nj_mfix Γ Ξ defs ndefs).

Derive Signature for normal_derivation.
End Derivations.

Definition whred1 {cf : checker_flags} Σ Γ t u :=
  @normal_derivation cf Σ (nj_step Γ t u).
Definition whred {cf : checker_flags} Σ Γ t u :=
  @normal_derivation cf Σ (nj_red Γ t u).
Definition whne {cf : checker_flags} Σ Γ t :=
  @normal_derivation cf Σ (nj_whne Γ t).
Definition whnf {cf : checker_flags} Σ Γ t :=
  @normal_derivation cf Σ (nj_whnf Γ t).
Definition deep_type {cf : checker_flags} Σ Γ A nA s :=
  @normal_derivation cf Σ (nj_type Γ A nA s).
Definition deep_type_whnf {cf : checker_flags} Σ Γ A nA s :=
  @normal_derivation cf Σ (nj_type_whnf Γ A nA s).
Definition deep_normal {cf : checker_flags} Σ Γ t n A nA s :=
  @normal_derivation cf Σ (nj_normal Γ t n A nA s).
Definition deep_normal_whnf {cf : checker_flags} Σ Γ t n A nA s :=
  @normal_derivation cf Σ (nj_normal_whnf Γ t n A nA s).
Definition deep_neutral {cf : checker_flags} Σ Γ t n A s :=
  @normal_derivation cf Σ (nj_neutral Γ t n A s).
Definition deep_spine {cf : checker_flags} Σ Γ T args n T' :=
  @normal_derivation cf Σ (nj_spine Γ T args n T').
Definition deep_red_type {cf : checker_flags} Σ Γ A A' s :=
  @normal_derivation cf Σ (nj_red_type Γ A A' s).
Definition deep_red_term {cf : checker_flags} Σ Γ t t' A s :=
  @normal_derivation cf Σ (nj_red_term Γ t t' A s).
Definition deep_context {cf : checker_flags} Σ Γ Δ n :=
  @normal_derivation cf Σ (nj_context Γ Δ n).
Definition deep_branches {cf : checker_flags} Σ Γ brs n :=
  @normal_derivation cf Σ (nj_branches Γ brs n).
Definition deep_mfix {cf : checker_flags} Σ Γ Ξ defs n :=
  @normal_derivation cf Σ (nj_mfix Γ Ξ defs n).

(** The same pair of deep type forms decides whether an irrelevant singleton
    case takes its iota step or remains weak-head neutral.  The scrutinee is
    not normalized to make this decision. *)
Definition irrelevant_case_guard_decision {cf : checker_flags}
    (Σ : global_env_ext) (Γ : context) ci p c brs
    (d : irrelevant_case_data Σ Γ ci p c brs) nl nr
    (hl : deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort))
    (hr : deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort)) :
  whred1 Σ Γ (tCase ci p c brs) (ic_reduct d) +
  whne Σ Γ (tCase ci p c brs).
Proof.
  destruct (normal_form_eqb Σ nl nr) eqn:h.
  - left. eapply dn_iota_irrel; eassumption.
  - right. eapply dn_whne_case_irrel; eassumption.
Defined.

Definition normalization_boundary {cf : checker_flags} Σ j : Type :=
  match j with
  | nj_normal Γ _ _ A nA s => deep_type Σ Γ A nA s
  | nj_normal_whnf Γ _ _ A nA s => deep_type_whnf Σ Γ A nA s
  | _ => unit
  end.

Lemma normal_derivation_boundary {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : normalization_boundary Σ j.
Proof.
  induction h; cbn [normalization_boundary] in *; try exact tt.
  - eapply dn_type_red; eassumption.
  - assumption.
  - assumption.
Qed.

Lemma deep_normal_boundary {cf : checker_flags} Σ Γ t n A nA s :
  deep_normal Σ Γ t n A nA s -> deep_type Σ Γ A nA s.
Proof. exact (normal_derivation_boundary Σ (nj_normal Γ t n A nA s)). Qed.

Lemma deep_normal_whnf_boundary {cf : checker_flags} Σ Γ t n A nA s :
  deep_normal_whnf Σ Γ t n A nA s -> deep_type_whnf Σ Γ A nA s.
Proof. exact (normal_derivation_boundary Σ (nj_normal_whnf Γ t n A nA s)). Qed.

Definition normalization_type_sorting {cf : checker_flags} Σ j : Type :=
  match j with
  | nj_red_type Γ A _ s | nj_type Γ A _ s | nj_type_whnf Γ A _ s =>
      typing Σ Γ A (tSort s)
  | _ => unit
  end.

Lemma normal_derivation_type_sorting {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : normalization_type_sorting Σ j.
Proof.
  induction h; cbn [normalization_type_sorting] in *; try exact tt; assumption.
Qed.

Lemma deep_type_has_type {cf : checker_flags} Σ Γ A nA s :
  deep_type Σ Γ A nA s -> typing Σ Γ A (tSort s).
Proof. exact (normal_derivation_type_sorting Σ (nj_type Γ A nA s)). Qed.

(** Normalize any typed term together with its type.  The sort is returned
    with the derivation rather than requested from the caller. *)
Class DeepNormalizationIn {cf : checker_flags} (Σ : global_env_ext)
    {wfΣ : wf Σ} := {
  deep_type_normalization_in : forall Γ t A, typing Σ Γ t A ->
    { s : sort & { nA : normal_form &
      { n : normal_form & deep_normal Σ Γ t n A nA s } } }
}.

Arguments deep_type_normalization_in {cf Σ wfΣ _ Γ t A} _.

(** Validity discharges the sorting input of a normalizer stated at a fixed
    sort.  This bridge shows that the simpler interface demands no new
    normalization principle. *)
Definition deep_normalization_from_sorted {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    (normalize : forall Γ t A s, typing Σ Γ t A ->
      typing Σ Γ A (tSort s) ->
      { nA : normal_form & { n : normal_form &
        deep_normal Σ Γ t n A nA s } }) :
    @DeepNormalizationIn cf Σ wfΣ.
Proof.
  constructor. intros Γ t A ht.
  destruct (annotated_validity (wfΣ := wfΣ) ht) as [s hA].
  destruct (normalize Γ t A s ht hA) as [nA [n hn]].
  exact (existT _ s (existT _ nA (existT _ n hn))).
Defined.
