(* Distributed under the terms of the MIT license. *)
(** * What a checked environment gives the exporter

    The export format has no node for [tVar], [tEvar] and the primitive
    literals [tInt], [tFloat], [tString] and [tArray].  This file shows that
    nothing the checker returns needs one:

    - [template_supported] is the syntactic test, recursing through every
      subterm a Template term stores, and [template_env_supported] lifts it to
      every term of an environment's declarations;
    - a typed PCUIC term has none of the excluded nodes, because no typing rule
      concludes on them ([type_Prim] is commented out), and [trans] keeps it
      so ([typing_trans_supported]);
    - so the Template translation of a well-formed PCUIC environment is
      supported ([wf_trans_global_env_supported]);
    - and the translation of an environment the checker returns always exists,
      because [block_readback] fixes every body's elimination permissions
      ([checked_trans_global_env]). *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction
  PCUICTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateBidirectional TemplateEnvWalk
  TemplateIndCheck.
From MetaRocq.Template Require Ast TemplateBasicAst.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** The test, on Template syntax *)

Fixpoint template_supported (t : Ast.term) : bool :=
  match t with
  | Ast.tVar _ | Ast.tEvar _ _
  | Ast.tInt _ | Ast.tFloat _ | Ast.tString _ | Ast.tArray _ _ _ _ => false
  | Ast.tRel _ | Ast.tSort _ | Ast.tConst _ _ | Ast.tInd _ _
  | Ast.tConstruct _ _ _ => true
  | Ast.tCast t _ A => template_supported t && template_supported A
  | Ast.tProd _ A B | Ast.tLambda _ A B =>
      template_supported A && template_supported B
  | Ast.tLetIn _ b A t =>
      template_supported b && template_supported A && template_supported t
  | Ast.tApp f args => template_supported f && forallb template_supported args
  | Ast.tCase _ p c brs =>
      forallb template_supported p.(Ast.pparams)
      && template_supported p.(Ast.preturn)
      && option_default (forallb template_supported) p.(Ast.pinvert) true
      && template_supported c
      && forallb (fun b => template_supported b.(Ast.bbody)) brs
  | Ast.tProj _ c => template_supported c
  | Ast.tFix defs _ | Ast.tCoFix defs _ =>
      forallb (fun d => template_supported d.(TemplateBasicAst.dtype)
        && template_supported d.(TemplateBasicAst.dbody)) defs
  end.

Definition template_decl_supported (d : Ast.Env.context_decl) : bool :=
  option_default template_supported d.(TemplateBasicAst.decl_body) true
  && template_supported d.(TemplateBasicAst.decl_type).

Definition template_context_supported (Γ : Ast.Env.context) : bool :=
  forallb template_decl_supported Γ.

Definition template_constructor_supported (c : Ast.Env.constructor_body) : bool :=
  template_context_supported c.(Ast.Env.cstr_args)
  && forallb template_supported c.(Ast.Env.cstr_indices)
  && template_supported c.(Ast.Env.cstr_type).

Definition template_projection_supported (p : Ast.Env.projection_body) : bool :=
  template_supported p.(Ast.Env.proj_type).

Definition template_one_inductive_supported (b : Ast.Env.one_inductive_body) : bool :=
  template_context_supported b.(Ast.Env.ind_indices)
  && template_supported b.(Ast.Env.ind_type)
  && forallb template_constructor_supported b.(Ast.Env.ind_ctors)
  && forallb template_projection_supported b.(Ast.Env.ind_projs).

Definition template_mutual_inductive_supported (m : Ast.Env.mutual_inductive_body) : bool :=
  template_context_supported m.(Ast.Env.ind_params)
  && forallb template_one_inductive_supported m.(Ast.Env.ind_bodies).

Definition template_constant_supported (c : Ast.Env.constant_body) : bool :=
  template_supported c.(Ast.Env.cst_type)
  && option_default template_supported c.(Ast.Env.cst_body) true.

Definition template_global_decl_supported (d : Ast.Env.global_decl) : bool :=
  match d with
  | Ast.Env.ConstantDecl c => template_constant_supported c
  | Ast.Env.InductiveDecl m => template_mutual_inductive_supported m
  end.

Definition template_env_supported (Σ : Ast.Env.global_env) : bool :=
  forallb (fun kd => template_global_decl_supported kd.2) Σ.(Ast.Env.declarations).

(** ** The test, on the PCUIC syntax [trans] keeps

    Only what [trans] retains is tested: an annotation [trans] drops cannot
    reach the output. *)

Fixpoint pcuic_supported (t : term) : bool :=
  match t with
  | tVar _ | tEvar _ _ | tPrim _ => false
  | tRel _ | tSort _ | tConst _ _ => true
  | tProd _ _ _ A B => pcuic_supported A && pcuic_supported B
  | tLambda _ _ _ A _ b => pcuic_supported A && pcuic_supported b
  | tLetIn _ _ b B t _ => pcuic_supported b && pcuic_supported B && pcuic_supported t
  | tApp _ _ _ _ _ f a => pcuic_supported f && pcuic_supported a
  | tInd _ _ args | tConstruct _ _ _ args => forallb pcuic_supported args
  | tCase _ p c brs =>
      forallb pcuic_supported p.(pparams) && pcuic_supported p.(preturn)
      && forallb pcuic_supported p.(pindices) && pcuic_supported c
      && forallb (fun b => pcuic_supported b.(bbody)) brs
  | tProj _ _ _ _ c => pcuic_supported c
  | tFix defs _ | tCoFix defs _ =>
      forallb (fun d => pcuic_supported d.(dtype) && pcuic_supported d.(dbody)) defs
  end.

Definition pcuic_decl_supported (d : context_decl) : bool :=
  option_default pcuic_supported d.(decl_body) true && pcuic_supported d.(decl_type).

Definition pcuic_context_supported (Γ : context) : bool :=
  forallb pcuic_decl_supported Γ.

Lemma template_supported_mkApps f args :
  template_supported (Ast.mkApps f args) =
  template_supported f && forallb template_supported args.
Proof.
  destruct args as [|a args]; [cbn; now rw andb_true_r|].
  destruct f; cbn; try reflexivity.
  rw forallb_app. now rw andb_assoc.
Qed.

Lemma trans_supported t : template_supported (trans t) = pcuic_supported t.
Proof.
  induction t using term_forall_list_ind;
    cbn [trans pcuic_supported template_supported];
    try rw template_supported_mkApps;
    cbn [template_supported option_default forallb]; autorewrite with map;
    unfold test_def in *; cbn in *; solve_all; try easy;
    try (repeat (f_equal; solve_all)).
  - now rw andb_true_r IHt4.
  - destruct p as [tag value]. now destruct value.
Qed.

(** An induction principle on Template terms through the lists they store. *)
Lemma template_term_ind (P : Ast.term -> Type) :
  (forall n, P (Ast.tRel n)) ->
  (forall i, P (Ast.tVar i)) ->
  (forall n l, All P l -> P (Ast.tEvar n l)) ->
  (forall s, P (Ast.tSort s)) ->
  (forall t k A, P t -> P A -> P (Ast.tCast t k A)) ->
  (forall na A B, P A -> P B -> P (Ast.tProd na A B)) ->
  (forall na A b, P A -> P b -> P (Ast.tLambda na A b)) ->
  (forall na b A t, P b -> P A -> P t -> P (Ast.tLetIn na b A t)) ->
  (forall f args, P f -> All P args -> P (Ast.tApp f args)) ->
  (forall c u, P (Ast.tConst c u)) ->
  (forall ind u, P (Ast.tInd ind u)) ->
  (forall ind i u, P (Ast.tConstruct ind i u)) ->
  (forall ci p c brs, Ast.tCasePredProp P P p -> P c ->
     All (fun b => P b.(Ast.bbody)) brs -> P (Ast.tCase ci p c brs)) ->
  (forall pr c, P c -> P (Ast.tProj pr c)) ->
  (forall defs n, All (fun d => P d.(TemplateBasicAst.dtype) *
     P d.(TemplateBasicAst.dbody)) defs -> P (Ast.tFix defs n)) ->
  (forall defs n, All (fun d => P d.(TemplateBasicAst.dtype) *
     P d.(TemplateBasicAst.dbody)) defs -> P (Ast.tCoFix defs n)) ->
  (forall i, P (Ast.tInt i)) ->
  (forall f, P (Ast.tFloat f)) ->
  (forall s, P (Ast.tString s)) ->
  (forall u l d ty, All P l -> P d -> P ty -> P (Ast.tArray u l d ty)) ->
  forall t, P t.
Proof.
  intros until t. revert t.
  fix auxt 1. move auxt at top.
  destruct t; match goal with H : _ |- _ => apply H end; try apply auxt.
  all: try (match goal with |- All _ ?l => revert l end;
    fix auxl 1; intros []; constructor; [|apply auxl]; try split; apply auxt).
  split; [|split; [apply auxt|]].
  - generalize (Ast.pparams type_info). fix auxl 1.
    intros []; constructor; [|apply auxl]. apply auxt.
  - destruct (Ast.pinvert type_info) as [l|]; cbn; [|exact I].
    revert l. fix auxl 1. intros []; constructor; [|apply auxl]. apply auxt.
Defined.

Lemma abstract_inductive_block_supported kn ninds k u t :
  template_supported (abstract_inductive_block kn ninds k u t) = template_supported t.
Proof.
  induction t in k |- * using template_term_ind;
    cbn [abstract_inductive_block template_supported];
    try rw template_supported_mkApps; cbn [template_supported]; try reflexivity.
  all: try solve [now rw ?IHt ?IHt1 ?IHt2 ?IHt3].
  - rw IHt forallb_map. f_equal. solve_all.
  - now destruct (_ && _ && _).
  - destruct X as [hpar [hret hinv]]. cbn.
    rw IHt hret !forallb_map.
    assert (hpar' : forallb (fun x => template_supported (abstract_inductive_block kn ninds k u x)) (T.pparams p) = forallb template_supported (T.pparams p)) by solve_all.
    assert (hbrs : forallb (fun x => template_supported (abstract_inductive_block kn ninds (#|T.bcontext x| + k) u (T.bbody x))) brs = forallb (fun b => template_supported (T.bbody b)) brs) by solve_all.
    assert (hinv' : option_default (forallb template_supported) (option_map (map (abstract_inductive_block kn ninds k u)) (T.pinvert p)) true = option_default (forallb template_supported) (T.pinvert p) true).
    { destruct (T.pinvert p) as [l|]; cbn in *; [|reflexivity].
      rw forallb_map. solve_all. }
    cbn. now rw hpar' hbrs hinv'.
  - rw forallb_map. solve_all. unfold TB.map_def; cbn. now rw a b.
  - rw forallb_map. solve_all. unfold TB.map_def; cbn. now rw a b.
Qed.

(** ** Typed terms are supported

    No typing rule concludes on [tVar], [tEvar] or [tPrim], and every
    subterm [trans] keeps is the subject of a premise. *)

Definition supported_judgment (j : judgment) : bool :=
  lift_wfb_term pcuic_supported j.

Lemma ctx_inst_supported {P : context -> term -> term -> Type} {Γ args Δ} :
  (forall Γ t T, P Γ t T -> pcuic_supported t) ->
  ctx_inst P Γ args Δ -> forallb pcuic_supported args.
Proof.
  intros hP inst. induction inst; cbn; [reflexivity| |assumption].
  rw IHinst andb_true_r. exact (hP _ _ _ t0).
Qed.

Theorem typing_supported {cf : checker_flags} :
  env_prop (fun _ _ t _ => pcuic_supported t)
    (fun _ _ j => supported_judgment j) (fun _ _ => unit).
Proof.
  apply typing_ind_env; intros; cbn [pcuic_supported]; rw ?andb_true_r;
    unfold supported_judgment, lift_wfb_term in *; cbn in *; rtoProp.
  all: try solve [intuition auto].
  - destruct X as (Htm & s & (_ & Hty) & _).
    destruct j as [[tm|] ty u r]; cbn in *; rtoProp.
    + split; [exact Htm.2|exact Hty].
    + split; [reflexivity|exact Hty].
  - match goal with h : ctx_inst _ _ _ _ |- _ =>
      exact (ctx_inst_supported (fun _ _ _ h => h.2) h) end.
  - match goal with h : ctx_inst _ _ _ _ |- _ =>
      exact (ctx_inst_supported (fun _ _ _ h => h.2) h) end.
  - match goal with h : ctx_inst _ _ (_ ++ _) _ |- _ =>
      pose proof (ctx_inst_supported (fun _ _ _ h => h.2) h) as hargs end.
    rw forallb_app in hargs. rtoProp. subst indices.
    repeat split; try assumption.
    match goal with h : All2i _ _ _ brs |- _ =>
      apply (All2i_All_right (Q := fun b => is_true (pcuic_supported (bbody b)))) in h end.
    + now apply All_forallb.
    + intros i cd br [_ [_ [[_ hb] _]]]. exact hb.
  - solve_all. unfold on_def_type, on_def_body in *; cbn in *. now rtoProp.
  - solve_all. unfold on_def_type, on_def_body in *; cbn in *. now rtoProp.
Qed.

Corollary typed_supported {cf : checker_flags} {Σ : global_env_ext} {Γ t T} :
  wf Σ.1 -> Σ ;;; Γ |- t : T -> pcuic_supported t.
Proof. intros wfΣ ty. exact (env_prop_typing typing_supported Σ wfΣ Γ t T ty). Qed.

Corollary typing_trans_supported {cf : checker_flags} {Σ : global_env_ext} {Γ t T} :
  wf Σ.1 -> Σ ;;; Γ |- t : T -> template_supported (trans t).
Proof. rw trans_supported. apply typed_supported. Qed.

(** ** Substitution, lifting and contexts *)

Lemma lift_supported n k t : pcuic_supported (lift n k t) = pcuic_supported t.
Proof.
  induction t in k |- * using term_forall_list_ind;
    cbn [lift pcuic_supported]; autorewrite with map;
    unfold test_def in *; cbn in *; solve_all; try easy;
    try (repeat (f_equal; solve_all)).
Qed.

Lemma subst_supported s k t :
  forallb pcuic_supported s -> pcuic_supported t -> pcuic_supported (subst s k t).
Proof.
  intros hs. induction t in k |- * using term_forall_list_ind;
    cbn [subst pcuic_supported]; intros ht; try easy.
  1: { destruct (Nat.leb k n); [|reflexivity].
    destruct (nth_error s (n - k)) eqn:e; [|reflexivity].
    rw lift_supported. exact (nth_error_forallb e hs). }
  all: rtoProp; cbn; rw ?forallb_map; unfold test_def in *; cbn in *;
    solve_all.
Qed.

Lemma mapi_rec_context_supported (f : nat -> term -> term) Γ n :
  (forall i t, pcuic_supported t -> pcuic_supported (f i t)) ->
  pcuic_context_supported Γ ->
  pcuic_context_supported (mapi_rec (fun i d => map_decl (f i) d) Γ n).
Proof.
  intros hf. induction Γ as [|[na [b|] ty s] Γ ih] in n |- *; cbn; [easy| |];
    unfold pcuic_decl_supported; cbn; intros h; rtoProp;
    repeat split; auto.
Qed.

Lemma subst_context_supported s k Γ :
  forallb pcuic_supported s -> pcuic_context_supported Γ ->
  pcuic_context_supported (subst_context s k Γ).
Proof.
  intros hs hΓ. rw /subst_context fold_context_k_alt.
  apply mapi_rec_context_supported; [|exact hΓ].
  intros i t ht. now apply subst_supported.
Qed.

Lemma pcuic_context_supported_app Γ Δ :
  pcuic_context_supported (Γ ++ Δ) =
  pcuic_context_supported Γ && pcuic_context_supported Δ.
Proof. apply forallb_app. Qed.

Lemma smash_context_supported Γ Δ :
  pcuic_context_supported Γ -> pcuic_context_supported Δ ->
  pcuic_context_supported (smash_context Γ Δ).
Proof.
  induction Δ as [|[na [b|] ty s] Δ ih] in Γ |- *; cbn; [easy| |];
    unfold pcuic_decl_supported; cbn; intros hΓ h; rtoProp; apply ih; auto.
  - apply subst_context_supported; cbn; [now rw andb_true_r|exact hΓ].
  - rw pcuic_context_supported_app hΓ /=. unfold pcuic_decl_supported. cbn.
    now rw H.
Qed.

Lemma it_mkProd_or_LetIn_supported Γ s t :
  pcuic_supported (it_mkProd_or_LetIn Γ s t) =
  pcuic_context_supported Γ && pcuic_supported t.
Proof.
  induction Γ as [|d Γ ih] in s, t |- *.
  1: reflexivity.
  change (it_mkProd_or_LetIn (d :: Γ) s t) with
    (it_mkProd_or_LetIn Γ (sort_of_prod_or_LetIn d s) (mkProd_or_LetIn d s t)).
  rw ih. change (pcuic_context_supported (d :: Γ)) with
    (pcuic_decl_supported d && pcuic_context_supported Γ).
  generalize (pcuic_context_supported Γ) as c. intros c.
  destruct d as [na [b|] ty ds]; cbn; unfold pcuic_decl_supported; cbn.
  all: destruct c, (pcuic_supported ty), (pcuic_supported t);
    try destruct (pcuic_supported b); reflexivity.
Qed.

Lemma template_context_supported_trans Γ :
  template_context_supported (trans_local Γ) = pcuic_context_supported Γ.
Proof.
  induction Γ as [|[na [b|] ty s] Γ ih]; cbn; [reflexivity| |];
    unfold template_decl_supported, pcuic_decl_supported; cbn;
    rw ?trans_supported; f_equal; exact ih.
Qed.

Lemma template_context_supported_mapi_rec (f : nat -> Ast.term -> Ast.term) Γ n :
  (forall i t, template_supported (f i t) = template_supported t) ->
  template_context_supported (mapi_rec (fun i d => TB.map_decl (f i) d) Γ n) =
  template_context_supported Γ.
Proof.
  intros hf. induction Γ as [|[na [b|] ty] Γ ih] in n |- *; cbn; [reflexivity| |];
    unfold template_decl_supported; cbn; rw ?hf; f_equal; apply ih.
Qed.

Lemma template_context_supported_abstract kn ninds base u Γ :
  template_context_supported (abstract_block_context kn ninds base u Γ) =
  template_context_supported Γ.
Proof.
  unfold abstract_block_context, mapi.
  apply template_context_supported_mapi_rec. intros i t.
  apply abstract_inductive_block_supported.
Qed.

Lemma projs_supported ind npars u params sorts k :
  forallb pcuic_supported (projs ind npars u params sorts k).
Proof. induction k as [|k ih]; cbn; [reflexivity|exact ih]. Qed.

(** ** Well-formed environments

    The global part of [typing_supported]: every judgment a well-formed
    environment's declarations carry is supported.  What a declaration
    stores without a judgment is fixed by an equation of [on_ind_body]: the
    indices by [ind_arity_eq], and the projection types by [on_proj_type]. *)

Section Declarations.
Context {cf : checker_flags}.

Local Abbreviation Pj := (fun (_ : global_env_ext) (_ : context) (j : judgment) =>
  is_true (supported_judgment j)).

Lemma on_context_supported Σ Γ : on_context Pj Σ Γ -> pcuic_context_supported Γ.
Proof.
  induction 1; cbn; unfold pcuic_decl_supported, supported_judgment, lift_wfb_term in *;
    cbn in *; rtoProp; repeat split; auto.
Qed.

Lemma sorts_local_ctx_supported Σ Γ Δ us :
  sorts_local_ctx Pj Σ Γ Δ us -> pcuic_context_supported Δ.
Proof.
  induction Δ as [|[na [b|] ty s] Δ ih] in us |- *; destruct us as [|u us];
    cbn; try easy; intros h.
  1,2: destruct h as [h hd]; unfold pcuic_decl_supported, supported_judgment,
    lift_wfb_term in *; cbn in *; rtoProp; repeat split; auto; eapply ih; exact h.
  destruct h as [h [hd _]]; unfold pcuic_decl_supported, supported_judgment,
    lift_wfb_term in *; cbn in *; rtoProp; repeat split; auto; eapply ih; exact h.
Qed.

Lemma ctx_inst_judgment_supported Σ Γ args Δ :
  ctx_inst (fun Γ t T => Pj Σ Γ (TermTyp t T)) Γ args Δ ->
  forallb pcuic_supported args.
Proof.
  apply ctx_inst_supported. intros Γ' t T h.
  unfold supported_judgment, lift_wfb_term in h; cbn in h. now rtoProp.
Qed.

Lemma constant_supported Σ (d : constant_body) :
  on_constant_decl Pj Σ d -> template_constant_supported (trans_constant_body d).
Proof.
  unfold on_constant_decl, supported_judgment, lift_wfb_term,
    template_constant_supported; cbn.
  rw trans_supported. destruct (cst_body d) as [b|]; cbn;
    rw ?trans_supported; intros h; rtoProp; now repeat split.
Qed.

Lemma constructor_supported Σ kn mdecl i idecl indices cdecl cunivs ninds u :
  on_constructor Pj Σ kn mdecl i idecl indices cdecl cunivs ->
  template_constructor_supported
    (trans_constructor_body kn ninds #|mdecl.(ind_params)| u cdecl).
Proof.
  intros oc. unfold template_constructor_supported, trans_constructor_body;
    cbn -[template_context_supported].
  rw template_context_supported_abstract template_context_supported_trans
    abstract_inductive_block_supported trans_supported forallb_map.
  pose proof (sorts_local_ctx_supported _ _ _ _ oc.(on_cargs)) as hargs.
  pose proof (ctx_inst_judgment_supported _ _ _ _ oc.(on_cindices)) as hind.
  pose proof oc.(on_ctype) as hty.
  unfold on_type_rel, supported_judgment, lift_wfb_term in hty; cbn in hty.
  rw hargs hty andb_true_r. solve_all.
  now rw abstract_inductive_block_supported trans_supported.
Qed.

Lemma projection_supported mdecl idecl mind i cdecl k p :
  pcuic_context_supported mdecl.(ind_params) ->
  pcuic_context_supported cdecl.(cstr_args) ->
  on_projection mdecl idecl mind i cdecl k p ->
  template_projection_supported (trans_projection_body p).
Proof.
  intros hpars hargs op. unfold on_projection in op.
  destruct nth_error as [decl|] eqn:e; [|contradiction].
  unfold template_projection_supported; cbn. rw trans_supported.
  rw (on_proj_type _ _ _ _ _ _ _ op).
  apply subst_supported; [apply projs_supported|].
  rw lift_supported.
  assert (hsmash : pcuic_context_supported
    (smash_context [] (cstr_args cdecl ++ ind_params mdecl))).
  { apply smash_context_supported; [reflexivity|].
    now rw pcuic_context_supported_app hargs hpars. }
  pose proof (nth_error_forallb e hsmash) as hd.
  unfold pcuic_decl_supported in hd. now rtoProp.
Qed.

Lemma one_inductive_supported Σ kn mdecl i idecl ninds u b :
  pcuic_context_supported mdecl.(ind_params) ->
  on_ind_body Pj Σ kn mdecl i idecl ->
  trans_one_ind_body kn ninds #|mdecl.(ind_params)| u idecl = Some b ->
  template_one_inductive_supported b.
Proof.
  intros hpars oib tr. unfold trans_one_ind_body in tr.
  destruct (ind_kelim idecl) as [kelim|]; cbn in tr; [|discriminate].
  injection tr as <-. unfold template_one_inductive_supported;
    cbn -[template_context_supported].
  pose proof oib.(onArity) as harity.
  unfold on_type_rel, supported_judgment, lift_wfb_term in harity; cbn in harity.
  pose proof harity as hindices.
  rw oib.(ind_arity_eq) !it_mkProd_or_LetIn_supported in hindices.
  rtoProp.
  rw template_context_supported_trans trans_supported.
  repeat split; try assumption.
  - rw forallb_map. pose proof oib.(onConstructors) as cs.
    unfold on_constructors in cs. apply All_forallb.
    eapply All2_All_left; [exact cs|]. intros cd cu oc.
    exact (constructor_supported _ _ _ _ _ _ _ _ _ _ oc).
  - rw forallb_map. pose proof oib.(onProjections) as ps.
    destruct (ind_projs idecl) as [|p projs] eqn:eprojs; [reflexivity|].
    destruct (ind_ctors idecl) as [|cdecl [|]] eqn:ectors; try contradiction.
    pose proof oib.(onConstructors) as cs. unfold on_constructors in cs.
    rw ectors in cs. depelim cs.
    pose proof (sorts_local_ctx_supported _ _ _ _ o.(on_cargs)) as hargs.
    pose proof (on_projs _ _ _ _ _ _ ps) as hps. rw eprojs in hps.
    eapply Alli_All in hps; [|intros n x h; exact (projection_supported _ _ _ _ _ _ _ hpars hargs h)].
    now apply All_forallb.
Qed.

Lemma mutual_inductive_supported Σ kn mdecl m :
  on_inductive Pj Σ kn mdecl ->
  trans_minductive_body kn mdecl = Some m ->
  template_mutual_inductive_supported m.
Proof.
  intros oi tr. unfold trans_minductive_body in tr.
  destruct map_option_out as [bodies|] eqn:e; cbn in tr; [|discriminate].
  injection tr as <-. unfold template_mutual_inductive_supported;
    cbn -[template_context_supported].
  pose proof (on_context_supported _ _ oi.(onParams)) as hpars.
  rw template_context_supported_trans hpars /=.
  apply map_option_Some in e. apply All2_map_left_equiv in e.
  pose proof oi.(onInductives) as ois.
  apply (Alli_All (Q := fun x => ∑ n, on_ind_body Pj Σ kn mdecl n x)) in ois;
    [|intros n x h; exact (existT _ n h)].
  apply All_forallb. eapply All2_All_right; [exact (All2_All_mix_left ois e)|].
  intros x y [[n h] tr]. exact (one_inductive_supported _ _ _ _ _ _ _ _ hpars h tr).
Qed.

Lemma global_decl_supported Σ kn d d' :
  on_global_decl Pj Σ kn d ->
  trans_global_decl kn d = Some d' ->
  template_global_decl_supported d'.
Proof.
  destruct d as [c|m]; cbn; intros h tr.
  - injection tr as <-. exact (constant_supported _ _ h).
  - destruct trans_minductive_body as [m'|] eqn:e; cbn in tr; [|discriminate].
    injection tr as <-. exact (mutual_inductive_supported _ _ _ _ h e).
Qed.

Lemma on_global_decls_supported univs retro decls :
  on_global_decls Pj univs retro decls ->
  forall decls', trans_global_decls decls = Some decls' ->
  forallb (fun kd => template_global_decl_supported kd.2) decls'.
Proof.
  intros hdecls decls' tr. unfold trans_global_decls in tr.
  apply map_option_Some, All2_map_left_equiv in tr.
  assert (hall : All (fun kd => ∑ Σ, on_global_decl Pj Σ kd.1 kd.2) decls).
  { clear tr. induction hdecls as [|Σ kn d rest ih data]; constructor; [|exact ih].
    eexists. exact (on_global_decl_d _ _ _ _ _ _ data). }
  apply All_forallb. eapply All2_All_right; [exact (All2_All_mix_left hall tr)|].
  intros [kn d] [kn' d'] [[Σ h] tr']; cbn in *.
  destruct (trans_global_decl kn d) as [d''|] eqn:e; cbn in tr'; [|discriminate].
  injection tr' as <- <-. exact (global_decl_supported _ _ _ _ h e).
Qed.

End Declarations.

(** Every term of the Template translation of a well-formed PCUIC
    environment is supported by the export format. *)
Theorem wf_trans_global_env_supported {cf : checker_flags} (Σ : global_env)
    (Σt : Ast.Env.global_env) :
  wf Σ -> trans_global_env Σ = Some Σt -> template_env_supported Σt.
Proof.
  intros wfΣ tr. pose proof (env_prop_sigma typing_supported Σ wfΣ) as [_ hdecls].
  unfold trans_global_env in tr.
  destruct trans_global_decls as [decls'|] eqn:e; cbn in tr; [|discriminate].
  injection tr as <-. exact (on_global_decls_supported _ _ _ hdecls _ e).
Qed.

(** ** Checked environments translate

    [trans_global_env] is partial only through [ind_kelim], which a PCUIC
    body may leave open.  [block_readback] copies it from the input, so the
    translation of a checked environment exists.  Its universes,
    retroknowledge and names are the input's, and every constant is related
    to the input constant by the elaborator's readback. *)

Definition exported_decl_readback (raw out : kername × Ast.Env.global_decl) : Prop :=
  raw.1 = out.1 /\
  match raw.2, out.2 with
  | Ast.Env.ConstantDecl a, Ast.Env.ConstantDecl b =>
      ∥ constant_adaptation template_adaptation a b ∥
  | Ast.Env.InductiveDecl _, Ast.Env.InductiveDecl _ => True
  | _, _ => False
  end.

Lemma checked_trans_global_decl {cf : checker_flags} kraw kd :
  kn_decl_adaptation template_adaptation block_readback kraw kd ->
  exists d, trans_global_decl kd.1 kd.2 = Some d /\
    exported_decl_readback kraw (kd.1, d).
Proof.
  destruct kraw as [kn raw], kd as [kn' d]; cbn.
  intros [ekn [hread]]. cbn in ekn, hread. subst kn'.
  destruct raw as [a|a], d as [b|b]; cbn in hread; try contradiction.
  - eexists. split; [reflexivity|]. split; [reflexivity|]. exact (sq hread).
  - cbn [trans_global_decl]. unfold trans_minductive_body. rw hread.(br_bodies) /=.
    unfold trans_one_ind_body. rw hread.(br_kelim) /=.
    eexists. split; [reflexivity|]. now split.
Qed.

Theorem checked_trans_global_env {cf : checker_flags} {raw : Ast.Env.global_env}
    (result : checked_global_env template_adaptation block_readback raw) :
  exists Σt, trans_global_env result.π1 = Some Σt /\
    Σt.(Ast.Env.universes) = raw.(Ast.Env.universes) /\
    Σt.(Ast.Env.retroknowledge) = raw.(Ast.Env.retroknowledge) /\
    Forall2 exported_decl_readback raw.(Ast.Env.declarations)
      Σt.(Ast.Env.declarations).
Proof.
  destruct result as [Σ [[[hwf huniv] hretro] hdecls]]; cbn.
  assert (decls : exists decls', trans_global_decls Σ.(declarations) = Some decls' /\
    Forall2 exported_decl_readback raw.(Ast.Env.declarations) decls').
  { unfold trans_global_decls.
    induction hdecls as [|kraw kd raws ds hd rest ih]; cbn.
    - exists []. split; constructor.
    - destruct ih as [decls' [e hrest]].
      destruct (checked_trans_global_decl kraw kd hd) as [d [ed hread]].
      rw ed e /=. eexists. split; [reflexivity|]. now constructor. }
  destruct decls as [decls' [e hread]].
  unfold trans_global_env. rw e /=.
  eexists. split; [reflexivity|]. now repeat split.
Qed.

(** What the exporter is handed: the translation of the environment the
    checker returns exists, and every term in it is supported. *)
Theorem checked_trans_supported {cf : checker_flags} {raw : Ast.Env.global_env}
    (result : checked_global_env template_adaptation block_readback raw) :
  exists Σt, trans_global_env result.π1 = Some Σt /\ template_env_supported Σt.
Proof.
  destruct (checked_trans_global_env result) as [Σt [tr _]].
  exists Σt. split; [exact tr|].
  destruct result as [Σ [[[[wfΣ] huniv] hretro] hdecls]]. exact (wf_trans_global_env_supported Σ Σt wfΣ tr).
Qed.


