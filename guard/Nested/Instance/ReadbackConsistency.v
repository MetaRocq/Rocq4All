(* Distributed under the terms of the MIT license. *)
(** Run 339: readback acceptance composed with set-model consistency.

    [ReadbackEnvironment.run_with_sound] turns an accepted readback run
    (under [RecursorView]) into a PCUIC environment [Σ] that is [wf] for the
    guard [RecursorView.checker] and the production positivity criterion.
    [ReadbackSolves.original_recursor_solves] solves every fixpoint accepted by
    that guard in the plain model ([spines = true]), so
    [GuardPositivityF.production_consistency] applies to [empty_ext Σ].

    [readback_nested_consistency] uses [RecursorDirect] with [spines = false].
    It assumes pair induction in addition to [direct_kernel_assumptions]
    and [em_hyp], and checks empty retroknowledge, axiom freedom and
    [template_direct_okb] on the accepted output. The plain route remains
    available without pair induction. Only the [RecursorView] branch of
    [ReadbackPipeline.run] is covered; [main_branches] makes the split explicit.
    See setmodel/design/R339-readback-consistency.md. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes EnvironmentTyping.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuard PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.Template Require TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateNestedKernel TemplateExportPipeline TemplateKernelView
  TemplateDirectInductiveCorrectness.
From MetaRocq.Export Require ImportUnified LeanTranslate LeanStream.
From MetaRocq.SetModel Require Import SetTheory ModelAxioms ConsistencySpec SupportedSpec SupportedDec
  SetModelGuardSpecification RecursorView ScopedDescent ReadbackEnvironment ReadbackPipeline RecursorDirect.
From Partial Require Import Util Partial.
Import LeanTranslate(import_result(..)).
Import ImportUnified(import_env).
Set Default Goal Selector "!".

(** ** Computable side conditions (model independent) *)

Module TE := Ast.Env.

(** Axiom freeness of a Template environment, mirroring [axiom_freeb]. *)
Definition template_axiom_free_decls (ds : TE.global_declarations) : bool :=
  forallb (fun d => match d.2 with
                    | TE.ConstantDecl cb =>
                      option_default (fun _ => true) cb.(TE.cst_body)
                        (option_default (fun _ => true) cb.(TE.cst_quot) false)
                    | TE.InductiveDecl _ => true end) ds.

Definition template_axiom_freeb (Σ : TE.global_env) : bool :=
  template_axiom_free_decls Σ.(TE.declarations).

Lemma trans_axiom_free_decls ds ds' :
  trans_global_decls ds = Some ds' ->
  template_axiom_free_decls ds' = axiom_freeb (mk_global_env ContextSet.empty ds Retroknowledge.empty).
Proof.
  unfold axiom_freeb; cbn [declarations].
  induction ds as [|[kn d] ds ih] in ds' |- *; cbn.
  - intro h. injection h as <-. reflexivity.
  - unfold trans_global_decls in *. cbn [List.map map_option_out].
    destruct (option_map _ (trans_global_decl _ _)) as [[kn' d']|] eqn:hd; [|discriminate].
    destruct (map_option_out _) as [rest|] eqn:hr; [|discriminate].
    intro h. injection h as <-. rw -(ih rest eq_refl). unfold template_axiom_free_decls. cbn [forallb snd].
    destruct d as [cb|mdecl]; cbn in hd.
    + injection hd as <- <-. cbn. destruct (cst_body cb), (cst_quot cb); reflexivity.
    + destruct (trans_minductive_body kn mdecl); cbn in hd; [|discriminate].
      injection hd as <- <-. reflexivity.
Qed.

Lemma trans_axiom_freeb Σ checked :
  trans_global_env Σ = Some checked ->
  template_axiom_freeb checked = axiom_freeb Σ.
Proof.
  unfold trans_global_env, template_axiom_freeb.
  destruct (trans_global_decls _) as [ds'|] eqn:h; cbn; [|discriminate].
  intro e. injection e as <-. cbn. exact (trans_axiom_free_decls _ _ h).
Qed.

Lemma trans_retroknowledge Σ checked :
  trans_global_env Σ = Some checked -> checked.(TE.retroknowledge) = Σ.(retroknowledge).
Proof.
  unfold trans_global_env. destruct (trans_global_decls _); cbn; [|discriminate].
  intro e. now injection e as <-.
Qed.

(** Plain constructor fields of every inductive declaration. *)
Definition constructor_fieldsb (Σ : global_env) : bool :=
  forallb (fun d => match d.2 with
                    | InductiveDecl mdecl =>
                      forallb (fun idecl => forallb (fun cdecl => plain_telb d.1 cdecl.(cstr_args))
                        idecl.(ind_ctors)) mdecl.(ind_bodies)
                    | ConstantDecl _ => true end)
    Σ.(declarations).

(** Run 340: parameters free of their own block. With [constructor_fieldsb]
    this makes every block [plain_positivityb], hence [direct_okb]
    ([plain_direct_okb]). Unlike [constructor_fieldsb], it only reads syntax
    kept by [trans] (parameters are not abstracted, [no_ind_occ_trans]), so it
    has an exact Template mirror on the accepted environment. *)
Definition params_fresh_decls (ds : global_declarations) : bool :=
  forallb (fun d => match d.2 with
                    | InductiveDecl mdecl =>
                      forallb (fun c => no_ind_occ d.1 c.(decl_type) &&
                        option_default (no_ind_occ d.1) c.(decl_body) true) mdecl.(ind_params)
                    | ConstantDecl _ => true end) ds.

Definition params_freshb (Σ : global_env) : bool := params_fresh_decls Σ.(declarations).

Definition template_params_fresh_decls (ds : TE.global_declarations) : bool :=
  forallb (fun d => match d.2 with
                    | TE.InductiveDecl mdecl =>
                      forallb (fun c => template_no_ind_occ d.1 c.(TemplateBasicAst.decl_type) &&
                        option_default (template_no_ind_occ d.1) c.(TemplateBasicAst.decl_body) true)
                        mdecl.(TE.ind_params)
                    | TE.ConstantDecl _ => true end) ds.

Definition template_params_freshb (Σ : TE.global_env) : bool :=
  template_params_fresh_decls Σ.(TE.declarations).

Lemma trans_params_fresh_local kn Γ :
  forallb (fun c => template_no_ind_occ kn c.(TemplateBasicAst.decl_type) &&
    option_default (template_no_ind_occ kn) c.(TemplateBasicAst.decl_body) true) (trans_local Γ) =
  forallb (fun c => no_ind_occ kn c.(decl_type) && option_default (no_ind_occ kn) c.(decl_body) true) Γ.
Proof.
  induction Γ as [|[na [b|] T] Γ ih]; cbn; [reflexivity| |];
    rw ih !no_ind_occ_trans; reflexivity.
Qed.

Lemma trans_params_fresh_decls ds ds' :
  trans_global_decls ds = Some ds' -> template_params_fresh_decls ds' = params_fresh_decls ds.
Proof.
  induction ds as [|[kn d] ds ih] in ds' |- *; cbn.
  - intro h. injection h as <-. reflexivity.
  - unfold trans_global_decls in *. cbn [List.map map_option_out].
    destruct (option_map _ (trans_global_decl _ _)) as [[kn' d']|] eqn:hd; [|discriminate].
    destruct (map_option_out _) as [rest|] eqn:hr; [|discriminate].
    intro h. injection h as <-. unfold template_params_fresh_decls, params_fresh_decls in *.
    cbn [forallb fst snd]. rw (ih rest eq_refl).
    destruct d as [cb|mdecl]; cbn in hd.
    + injection hd as <- <-. reflexivity.
    + destruct (trans_minductive_body kn mdecl) as [m|] eqn:hm; cbn in hd; [|discriminate].
      injection hd as <- <-. cbn.
      have -> : m.(TE.ind_params) = trans_local mdecl.(ind_params).
      { move: hm. unfold trans_minductive_body. case: (map_option_out _) => [bodies|] //=.
        intro e. apply (f_equal (fun o => match o with Some m => TE.ind_params m | None => [] end)) in e.
        exact (eq_sym e). }
      now rw trans_params_fresh_local.
Qed.

Lemma trans_params_freshb Σ checked :
  trans_global_env Σ = Some checked -> template_params_freshb checked = params_freshb Σ.
Proof.
  unfold trans_global_env, template_params_freshb, params_freshb.
  destruct (trans_global_decls _) as [ds'|] eqn:h; cbn; [|discriminate].
  intro e. injection e as <-. cbn. exact (trans_params_fresh_decls _ _ h).
Qed.

(** ** Run 341: [constructor_fieldsb] on [checked]

    The witness of [ReadbackEnvironment.run_with_sound_canonical] contains
    every declaration of the readback cache verbatim ([fields_canonical]); the
    cache is recomputed from [checked] alone ([readback_cache]). So the check
    below is a boolean on [checked]: every inductive of [checked] was
    reconstructed by the readback cache, with plain constructor fields. It is
    not a purely syntactic Template check: it replays the readback. *)
(** Plain constructor fields of one declaration (the body of [constructor_fieldsb]). *)
Definition plain_fields_declb (kn : kername) (d : global_decl) : bool :=
  match d with
  | InductiveDecl mdecl =>
    forallb (fun idecl => forallb (fun cdecl => plain_telb kn cdecl.(cstr_args))
      idecl.(ind_ctors)) mdecl.(ind_bodies)
  | ConstantDecl _ => true end.

Definition template_constructor_fields_decls (cache : global_declarations)
    (ds : TE.global_declarations) : bool :=
  forallb (fun d => match d.2 with
    | TE.InductiveDecl _ =>
      match lookup_global cache d.1 with
      | Some (InductiveDecl a) => plain_fields_declb d.1 (InductiveDecl a)
      | _ => false end
    | TE.ConstantDecl _ => true end) ds.

Definition template_constructor_fieldsb {cf : checker_flags} (checked : TE.global_env) : bool :=
  template_constructor_fields_decls
    (ReadbackEnvironment.readback_cache (gc:=ReadbackPipeline.policy) RecursorView.decision checked)
    checked.(TE.declarations).

Lemma trans_global_decls_In_inductive ds ds' kn md :
  trans_global_decls ds = Some ds' -> In (kn, InductiveDecl md) ds ->
  exists m, In (kn, TE.InductiveDecl m) ds'.
Proof.
  induction ds as [|[kn0 d] ds ih] in ds' |- *; cbn; [now intros _ []|].
  unfold trans_global_decls in *. cbn [List.map map_option_out].
  destruct (option_map _ (trans_global_decl _ _)) as [[kn' d']|] eqn:hd; [|discriminate].
  destruct (map_option_out _) as [rest|] eqn:hr; [|discriminate].
  intros h [e|i]; injection h as <-.
  - injection e as -> ->. cbn in hd.
    destruct (trans_minductive_body kn md) as [m|]; cbn in hd; [|discriminate].
    injection hd as <- <-. exists m. now left.
  - destruct (ih rest eq_refl i) as [m im]. exists m. now right.
Qed.

Lemma fields_canonical_fieldsb (cache : global_declarations) (Σ : global_env) checked :
  NoDup (map fst Σ.(declarations)) ->
  ReadbackEnvironment.fields_canonical cache Σ ->
  trans_global_env Σ = Some checked ->
  template_constructor_fields_decls cache checked.(TE.declarations) = true ->
  constructor_fieldsb Σ = true.
Proof.
  intros nd canon tr ok.
  have [ds' [htr e]] : exists ds', trans_global_decls Σ.(declarations) = Some ds' /\
      checked.(TE.declarations) = ds'.
  { move: tr. unfold trans_global_env. destruct (trans_global_decls _) as [ds'|]; cbn; [|discriminate].
    intro e. injection e as <-. now exists ds'. }
  rw e in ok.
  unfold constructor_fieldsb. apply forallb_forall. intros [kn d] i. cbn [fst snd].
  destruct d as [cb|md]; [reflexivity|].
  destruct (trans_global_decls_In_inductive _ _ _ _ htr i) as [m im].
  move: ok => /forallb_forall /(_ _ im). cbn [fst snd].
  destruct (lookup_global cache kn) as [[|a]|] eqn:hc; try discriminate.
  have hΣ := canon _ _ hc.
  have hΣ' : lookup_env Σ kn = Some (InductiveDecl md).
  { unfold lookup_env. now apply lookup_global_Some_iff_In_NoDup. }
  rw hΣ in hΣ'. injection hΣ' as ->. exact.
Qed.

Module NestedOutput.

(** Declarations are newest first. A plain block needs only its own
    reconstructed declaration. At the first nested block we need the
    exact older declarations, including constants, for container lookup
    and universe checks. Do not silently drop holes in this suffix. *)
Fixpoint recover (cache : global_declarations) (ds : TE.global_declarations)
    : option global_declarations :=
  match ds with
  | [] => Some []
  | (kn,_) :: rest =>
    match lookup_global cache kn, recover cache rest with
    | Some d, Some tail => Some ((kn,d) :: tail)
    | _, _ => None
    end
  end.

Fixpoint check_decls (nested : global_declarations -> bool)
    (cache : global_declarations) (ds : TE.global_declarations) : bool :=
  match ds with
  | [] => true
  | (_,TE.ConstantDecl _) :: rest => check_decls nested cache rest
  | (kn,TE.InductiveDecl _) :: rest =>
    match lookup_global cache kn with
    | Some (InductiveDecl md) =>
      if plain_positivityb kn md then check_decls nested cache rest
      else match recover cache rest with
           | Some tail => nested ((kn,InductiveDecl md) :: tail)
           | None => false
           end
    | _ => false
    end
  end.

Section Agreement.
Variable cache : global_declarations.
Definition agrees_with (ds : global_declarations) :=
  forall kn d a, In (kn,d) ds -> lookup_global cache kn = Some a -> a = d.

Lemma recover_sound ds checked tail :
  agrees_with ds -> trans_global_decls ds = Some checked ->
  recover cache checked = Some tail -> tail = ds.
Proof.
  induction ds as [|[kn d] rest ih] in checked,tail |- *.
  - intros _ tr. injection tr as <-. now intros [= <-].
  - intros agree. unfold trans_global_decls. cbn [map map_option_out fst snd].
    destruct (trans_global_decl kn d) as [hd|]; [|discriminate].
    fold (trans_global_decls rest).
    destruct (trans_global_decls rest) as [t|] eqn:tr; [|discriminate].
    intros [= <-]. cbn [recover].
    destruct (lookup_global cache kn) as [a|] eqn:ha; [|discriminate].
    destruct (recover cache t) as [l|] eqn:hl; [|discriminate].
    intros [= <-]. rw (agree kn d a (or_introl eq_refl) ha).
    have ar : agrees_with rest.
    { intros k x y h. exact (agree k x y (or_intror h)). }
    now rw (ih t l ar eq_refl hl).
Qed.

Variable test : global_declarations -> bool.
Hypothesis nil_ok : test [] = true.
Hypothesis const_ok : forall kn c rest, test ((kn,ConstantDecl c)::rest) = test rest.
Hypothesis plain_ok : forall kn md rest, plain_positivityb kn md = true ->
  test ((kn,InductiveDecl md)::rest) = test rest.

Lemma check_decls_sound ds checked :
  agrees_with ds -> trans_global_decls ds = Some checked ->
  check_decls test cache checked = true -> test ds = true.
Proof.
  induction ds as [|[kn d] rest ih] in checked |- *; [intros; exact nil_ok|].
  intros agree. unfold trans_global_decls. cbn [map map_option_out fst snd].
  destruct (trans_global_decl kn d) as [hd|] eqn:back; [|discriminate].
  fold (trans_global_decls rest).
  destruct (trans_global_decls rest) as [t|] eqn:tr; [|discriminate].
  intros [= <-]. have ar : agrees_with rest.
  { intros k x y h. exact (agree k x y (or_intror h)). }
  destruct d as [c|md].
  - injection back as <-. rw const_ok. exact (ih t ar eq_refl).
  - cbn [trans_global_decl] in back.
    destruct (trans_minductive_body kn md); [|discriminate].
    injection back as <-. cbn [check_decls].
    destruct (lookup_global cache kn) as [[|a]|] eqn:ha; try discriminate.
    have eq := agree kn _ _ (or_introl eq_refl) ha. injection eq as ->.
    destruct (plain_positivityb kn md) eqn:plain.
    + rw (plain_ok _ _ _ plain). exact (ih t ar eq_refl).
    + destruct (recover cache t) eqn:tail; [|discriminate].
      now rw (recover_sound _ _ _ ar tr tail).
Qed.
End Agreement.
End NestedOutput.

(** ** The two branches of the readback pipeline *)

Section Branches.
Context {cf : checker_flags}.

(** An accepted run went through exactly one of the two policies.
    No assumption is needed for this case split. *)
Theorem main_branches s out :
  ReadbackPipeline.main s ↦ CheckAccepted out ->
  exists raw checked, import_env s ↦ ImportOk raw /\ checked = kernel_env_view raw /\
    (ReadbackPipeline.reconstructed raw ↦ Some checked \/
     (ReadbackPipeline.reconstructed raw ↦ None /\ @ScopedDescent.run cf raw ↦ Some checked)).
Proof.
  unfold ReadbackPipeline.main. rw LeanStream.import_env_stream_spec. intro accepted.
  apply kernel_bind_inv in accepted as [r [imported exec]].
  destruct r as [raw| | |]; cbn [ReadbackPipeline.outcome] in exec;
    try (apply kernel_ret_inv in exec; discriminate).
  apply kernel_bind_inv in exec as [[checked|] [ok printed]];
    apply kernel_ret_inv in printed; [|discriminate].
  exists raw, checked. split; [exact imported|].
  unfold ReadbackPipeline.run in ok. apply kernel_bind_inv in ok as [[first|] [first_run next]].
  - apply kernel_ret_inv in next. injection next as ->.
    split; [exact (proj1 (ReadbackEnvironment.run_with_view (gc:=ReadbackPipeline.policy)
      RecursorView.decision raw checked first_run))|].
    now left.
  - split; [exact (proj1 (@run_template_nested_kernel_environment_with_flags_view ScopedDescent.template
      cf raw checked next))|].
    right. now split.
Qed.
End Branches.

(** ** Consistency (model dependent) *)

Module ReadbackConsistency (Import Z : IZFU) (Import C : ChoiceOp Z).
(** Share one model instance. [S.S] supplies the plain theorem, and
    [S] supplies the nested theorem over the same [S.D]. *)
Module S := RecursorDirect.RecursorDirect Z C.

Lemma constructor_fieldsb_spec Σ :
  constructor_fieldsb Σ = true ->
  Forall (fun d => S.D.declaration_constructor_fields d.1 d.2) Σ.(declarations).
Proof.
  unfold constructor_fieldsb. move/forallb_forall => h. apply Forall_forall.
  intros [kn [cb|mdecl]] hin; cbn; [exact I|].
  have hb := h _ hin. cbn in hb.
  intros i idecl k cdecl hi hk.
  move/forallb_forall: hb => hb. have hc := hb _ (nth_error_In _ _ hi).
  move/forallb_forall: hc => hc. apply plain_telb_spec. exact (hc _ (nth_error_In _ _ hk)).
Qed.

(** Run 340: fresh parameters and plain constructor fields make every block
    [plain_positivityb], which [env_chk] accepts without the nested test. *)
Lemma plain_direct_okb Σ :
  params_freshb Σ = true -> constructor_fieldsb Σ = true -> S.D.direct_okb Σ = true.
Proof.
  rw S.D.direct_okb_spec. unfold params_freshb, params_fresh_decls, constructor_fieldsb.
  generalize (declarations Σ) as ds. intro ds.
  induction ds as [|[kn [cb|md]] ds ih]; cbn [forallb fst snd S.D.nested_env_okcb]; [reflexivity| |].
  - rw !Bool.andb_true_l. exact ih.
  - move/andP => [hp hps] /andP [hf hfs].
    have hpl : plain_positivityb kn md = true by unfold plain_positivityb; apply/andP; split; [exact hp|exact hf].
    rw /S.D.direct_blockb hpl. exact (ih hps hfs).
Qed.

Section Consistency.
Context {cf : checker_flags}.
Local Instance recursor_correct : @PCUICGuardSpecification.GuardCheckerCorrect cf RecursorView.checker :=
  RecursorView.correct cf.

(** PCUIC level: a [wf] environment under the [RecursorView] guard and the
    production criterion, with the computable checks. *)
Theorem recursor_wf_consistency (em : S.D.em_hyp) (Σ : global_env) na s t :
  @wf (@pcuic_positivity_criterion cf RecursorView.checker) cf RecursorView.checker Σ ->
  Σ.(retroknowledge) = Retroknowledge.empty ->
  axiom_freeb Σ = true ->
  S.D.direct_okb Σ = true ->
  constructor_fieldsb Σ = true ->
  Sort.is_propositional s = true ->
  @typing cf RecursorView.checker (empty_ext Σ) [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) ->
  False.
Proof.
  intros wfΣ hr ha hok hf.
  refine (S.S.original_recursor_consistency em (empty_ext Σ) na s t hr _ _ hok _).
  - apply on_global_env_ext_empty_ext; exact wfΣ.
  - apply axiom_freeb_spec. now rw ha.
  - intros _. exact (constructor_fieldsb_spec _ hf).
Qed.

Theorem recursor_wf_empty_inductive (em : S.D.em_hyp) (Σ : global_env) ind u args t md id :
  @wf (@pcuic_positivity_criterion cf RecursorView.checker) cf RecursorView.checker Σ ->
  Σ.(retroknowledge) = Retroknowledge.empty ->
  axiom_freeb Σ = true ->
  S.D.direct_okb Σ = true ->
  constructor_fieldsb Σ = true ->
  declared_inductive Σ ind md id -> id.(ind_ctors) = [] ->
  @typing cf RecursorView.checker (empty_ext Σ) [] t (tInd ind u args) -> False.
Proof.
  intros wfΣ hr ha hok hf.
  refine (@S.D.production_empty_inductive cf RecursorView.checker true (S.S.original_recursor_solves em)
    (empty_ext Σ) ind u args t md id hr _ _ hok _).
  - apply on_global_env_ext_empty_ext; exact wfΣ.
  - apply axiom_freeb_spec. now rw ha.
  - intros _. exact (constructor_fieldsb_spec _ hf).
Qed.

(** Readback level: an accepted [RecursorView] run. The PCUIC environment
    is the one [run_with_sound] produces; it translates back to [checked]. *)
Theorem readback_consistency
    (kernel : direct_kernel_assumptions (gc:=RecursorView.checker)
      (pc:=@pcuic_positivity_criterion cf RecursorView.checker))
    (em : S.D.em_hyp) raw checked :
  ReadbackPipeline.reconstructed raw ↦ Some checked ->
  checked.(TE.retroknowledge) = Retroknowledge.empty ->
  template_axiom_freeb checked = true ->
  ∥ ∑ Σ : global_env,
    Box (trans_global_env Σ = Some checked) *
    @wf (@pcuic_positivity_criterion cf RecursorView.checker) cf RecursorView.checker Σ *
    (S.D.direct_okb Σ = true -> constructor_fieldsb Σ = true ->
     (forall na s t, Sort.is_propositional s = true ->
       @typing cf RecursorView.checker (empty_ext Σ) [] t
         (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False) *
     (forall ind u args t md id, declared_inductive Σ ind md id -> id.(ind_ctors) = [] ->
       @typing cf RecursorView.checker (empty_ext Σ) [] t (tInd ind u args) -> False)) ∥.
Proof.
  intros run hr ha.
  destruct (ReadbackEnvironment.run_with_sound (gc:=ReadbackPipeline.policy)
    (gcc:=ReadbackPipeline.valid_policy) RecursorView.decision (fun _ _ _ h => h) kernel _ _ run)
    as [[Σ [[wfΣ [tr]] _]]].
  have hr' : Σ.(retroknowledge) = Retroknowledge.empty by rw -(trans_retroknowledge _ _ tr).
  have ha' : axiom_freeb Σ = true by rw -(trans_axiom_freeb _ _ tr).
  constructor. exists Σ. split; [split; [exact (box tr)|exact wfΣ]|].
  intros hok hf. split.
  - intros na s t. exact (recursor_wf_consistency em Σ na s t wfΣ hr' ha' hok hf).
  - intros ind u args t md id. exact (recursor_wf_empty_inductive em Σ ind u args t md id wfΣ hr' ha' hok hf).
Qed.

(** Pipeline level: an accepted run either went through [RecursorView]
    (and then [readback_consistency] applies) or through the [ScopedDescent]
    fallback, which this file does not cover. *)
Theorem main_consistency
    (kernel : direct_kernel_assumptions (gc:=RecursorView.checker)
      (pc:=@pcuic_positivity_criterion cf RecursorView.checker))
    (em : S.D.em_hyp) s out :
  ReadbackPipeline.main s ↦ CheckAccepted out ->
  exists raw checked, import_env s ↦ ImportOk raw /\ checked = kernel_env_view raw /\
    ((ReadbackPipeline.reconstructed raw ↦ Some checked /\
      (checked.(TE.retroknowledge) = Retroknowledge.empty -> template_axiom_freeb checked = true ->
       ∥ ∑ Σ : global_env,
         Box (trans_global_env Σ = Some checked) *
         @wf (@pcuic_positivity_criterion cf RecursorView.checker) cf RecursorView.checker Σ *
         (S.D.direct_okb Σ = true -> constructor_fieldsb Σ = true ->
          forall na s t, Sort.is_propositional s = true ->
            @typing cf RecursorView.checker (empty_ext Σ) [] t
              (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False) ∥)) \/
     (ReadbackPipeline.reconstructed raw ↦ None /\ @ScopedDescent.run cf raw ↦ Some checked)).
Proof.
  intro accepted.
  destruct (main_branches s out accepted) as [raw [checked [imported [view [first|second]]]]].
  - exists raw, checked. split; [exact imported|]. split; [exact view|]. left. split; [exact first|].
    intros hr ha.
    destruct (readback_consistency kernel em raw checked first hr ha) as [[Σ [[tr wfΣ] cons]]].
    constructor. exists Σ. split; [split; [exact tr|exact wfΣ]|].
    intros hok hf. exact (fst (cons hok hf)).
  - exists raw, checked. split; [exact imported|]. split; [exact view|]. now right.
Qed.
(** Run 340: [direct_okb] moved to [checked].  [template_params_freshb] is a
    boolean on the accepted Template environment, transported by
    [trans_params_freshb]; together with [constructor_fieldsb] it implies
    [direct_okb] ([plain_direct_okb]).  [constructor_fieldsb] stays on the
    witness: [trans_global_env] erases [tUp]/[tUpA] and the [tApp]
    annotations, on which [prod_ind_shape] depends, so no boolean on
    [checked] determines it (see [ReadbackConsistencyTests.fields_not_erasure_invariant]). *)
Theorem readback_consistency_checked
    (kernel : direct_kernel_assumptions (gc:=RecursorView.checker)
      (pc:=@pcuic_positivity_criterion cf RecursorView.checker))
    (em : S.D.em_hyp) raw checked :
  ReadbackPipeline.reconstructed raw ↦ Some checked ->
  checked.(TE.retroknowledge) = Retroknowledge.empty ->
  template_axiom_freeb checked = true ->
  template_params_freshb checked = true ->
  ∥ ∑ Σ : global_env,
    Box (trans_global_env Σ = Some checked) *
    @wf (@pcuic_positivity_criterion cf RecursorView.checker) cf RecursorView.checker Σ *
    (constructor_fieldsb Σ = true ->
     (forall na s t, Sort.is_propositional s = true ->
       @typing cf RecursorView.checker (empty_ext Σ) [] t
         (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False) *
     (forall ind u args t md id, declared_inductive Σ ind md id -> id.(ind_ctors) = [] ->
       @typing cf RecursorView.checker (empty_ext Σ) [] t (tInd ind u args) -> False)) ∥.
Proof.
  intros run hr ha hp.
  destruct (readback_consistency kernel em raw checked run hr ha) as [[Σ [[tr wfΣ] cons]]].
  have hp' : params_freshb Σ = true by rw -(trans_params_freshb _ _ (unbox tr)).
  constructor. exists Σ. split; [split; [exact tr|exact wfΣ]|].
  intro hf. exact (cons (plain_direct_okb Σ hp' hf) hf).
Qed.

Theorem main_consistency_checked
    (kernel : direct_kernel_assumptions (gc:=RecursorView.checker)
      (pc:=@pcuic_positivity_criterion cf RecursorView.checker))
    (em : S.D.em_hyp) s out :
  ReadbackPipeline.main s ↦ CheckAccepted out ->
  exists raw checked, import_env s ↦ ImportOk raw /\ checked = kernel_env_view raw /\
    ((ReadbackPipeline.reconstructed raw ↦ Some checked /\
      (checked.(TE.retroknowledge) = Retroknowledge.empty -> template_axiom_freeb checked = true ->
       template_params_freshb checked = true ->
       ∥ ∑ Σ : global_env,
         Box (trans_global_env Σ = Some checked) *
         @wf (@pcuic_positivity_criterion cf RecursorView.checker) cf RecursorView.checker Σ *
         (constructor_fieldsb Σ = true ->
          forall na s t, Sort.is_propositional s = true ->
            @typing cf RecursorView.checker (empty_ext Σ) [] t
              (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False) ∥)) \/
     (ReadbackPipeline.reconstructed raw ↦ None /\ @ScopedDescent.run cf raw ↦ Some checked)).
Proof.
  intro accepted.
  destruct (main_branches s out accepted) as [raw [checked [imported [view [first|second]]]]].
  - exists raw, checked. split; [exact imported|]. split; [exact view|]. left. split; [exact first|].
    intros hr ha hp.
    destruct (readback_consistency_checked kernel em raw checked first hr ha hp) as [[Σ [[tr wfΣ] cons]]].
    constructor. exists Σ. split; [split; [exact tr|exact wfΣ]|].
    intro hf. exact (fst (cons hf)).
  - exists raw, checked. split; [exact imported|]. split; [exact view|]. now right.
Qed.
(** Run 341: every side condition is a boolean on [checked]. *)
Theorem readback_consistency_output
    (kernel : direct_kernel_assumptions (gc:=RecursorView.checker)
      (pc:=@pcuic_positivity_criterion cf RecursorView.checker))
    (em : S.D.em_hyp) raw checked :
  ReadbackPipeline.reconstructed raw ↦ Some checked ->
  checked.(TE.retroknowledge) = Retroknowledge.empty ->
  template_axiom_freeb checked = true ->
  template_params_freshb checked = true ->
  template_constructor_fieldsb checked = true ->
  ∥ ∑ Σ : global_env,
    Box (trans_global_env Σ = Some checked) *
    @wf (@pcuic_positivity_criterion cf RecursorView.checker) cf RecursorView.checker Σ *
    (forall na s t, Sort.is_propositional s = true ->
      @typing cf RecursorView.checker (empty_ext Σ) [] t
        (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False) *
    (forall ind u args t md id, declared_inductive Σ ind md id -> id.(ind_ctors) = [] ->
      @typing cf RecursorView.checker (empty_ext Σ) [] t (tInd ind u args) -> False) ∥.
Proof.
  intros run hr ha hp hf.
  destruct (ReadbackEnvironment.run_with_sound_canonical (gc:=ReadbackPipeline.policy)
    (gcc:=ReadbackPipeline.valid_policy) RecursorView.decision (fun _ _ _ h => h) kernel _ _ run)
    as [[Σ [[[wfΣ [tr]] _] [canon]]]].
  have hr' : Σ.(retroknowledge) = Retroknowledge.empty by rw -(trans_retroknowledge _ _ tr).
  have ha' : axiom_freeb Σ = true by rw -(trans_axiom_freeb _ _ tr).
  have hp' : params_freshb Σ = true by rw -(trans_params_freshb _ _ tr).
  have nd : NoDup (map fst Σ.(declarations)).
  { pose proof wfΣ as [_ decls]. exact (@NoDup_on_global_decls _ _ _ _ _ decls). }
  have hf' : constructor_fieldsb Σ = true := fields_canonical_fieldsb _ Σ checked nd canon tr hf.
  have hok := plain_direct_okb Σ hp' hf'.
  constructor. exists Σ. split; [split; [split; [exact (box tr)|exact wfΣ]|]|].
  - intros na s t. exact (recursor_wf_consistency em Σ na s t wfΣ hr' ha' hok hf').
  - intros ind u args t md id.
    exact (recursor_wf_empty_inductive em Σ ind u args t md id wfΣ hr' ha' hok hf').
Qed.

Theorem main_consistency_output
    (kernel : direct_kernel_assumptions (gc:=RecursorView.checker)
      (pc:=@pcuic_positivity_criterion cf RecursorView.checker))
    (em : S.D.em_hyp) s out :
  ReadbackPipeline.main s ↦ CheckAccepted out ->
  exists raw checked, import_env s ↦ ImportOk raw /\ checked = kernel_env_view raw /\
    ((ReadbackPipeline.reconstructed raw ↦ Some checked /\
      (checked.(TE.retroknowledge) = Retroknowledge.empty -> template_axiom_freeb checked = true ->
       template_params_freshb checked = true -> template_constructor_fieldsb checked = true ->
       ∥ ∑ Σ : global_env,
         Box (trans_global_env Σ = Some checked) *
         @wf (@pcuic_positivity_criterion cf RecursorView.checker) cf RecursorView.checker Σ *
         (forall na s t, Sort.is_propositional s = true ->
            @typing cf RecursorView.checker (empty_ext Σ) [] t
              (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False) ∥)) \/
     (ReadbackPipeline.reconstructed raw ↦ None /\ @ScopedDescent.run cf raw ↦ Some checked)).
Proof.
  intro accepted.
  destruct (main_branches s out accepted) as [raw [checked [imported [view [first|second]]]]].
  - exists raw, checked. split; [exact imported|]. split; [exact view|]. left. split; [exact first|].
    intros hr ha hp hf.
    destruct (readback_consistency_output kernel em raw checked first hr ha hp hf)
      as [[Σ [[[tr wfΣ] cons] _]]].
    constructor. exists Σ. split; [split; [exact tr|exact wfΣ]|exact cons].
  - exists raw, checked. split; [exact imported|]. split; [exact view|]. now right.
Qed.

(** The nested alternative uses the same witness and the same executable
    policy. Pair induction replaces the plain-field premise in the model. *)
Definition template_direct_okb (checked : TE.global_env) : bool :=
  NestedOutput.check_decls
    (fun ds => S.D.direct_okb (mk_global_env checked.(TE.universes) ds checked.(TE.retroknowledge)))
    (ReadbackEnvironment.readback_cache (gc:=ReadbackPipeline.policy) RecursorView.decision checked)
    checked.(TE.declarations).

Lemma template_direct_okb_sound Σ checked :
  NoDup (map fst Σ.(declarations)) ->
  ReadbackEnvironment.fields_canonical
    (ReadbackEnvironment.readback_cache (gc:=ReadbackPipeline.policy) RecursorView.decision checked) Σ ->
  trans_global_env Σ = Some checked ->
  template_direct_okb checked = true -> S.D.direct_okb Σ = true.
Proof.
  destruct Σ as [u ds r]. intros nd canon.
  unfold trans_global_env. cbn [declarations].
  destruct (trans_global_decls ds) as [ts|] eqn:tr; [|discriminate].
  intros [= <-]. unfold template_direct_okb. cbn [TE.universes TE.retroknowledge TE.declarations].
  refine (NestedOutput.check_decls_sound _
    (fun l => S.D.direct_okb (mk_global_env u l r)) _ _ _ ds ts _ tr).
  - reflexivity.
  - intros. rw !S.D.direct_okb_spec. reflexivity.
  - intros kn md rest hp. rw !S.D.direct_okb_spec.
    cbn [declarations S.D.nested_env_okcb]. now rw /S.D.direct_blockb hp.
  - intros kn d a hi ha. have h := canon kn a ha.
    have h' : lookup_global ds kn = Some d by now apply lookup_global_Some_iff_In_NoDup.
    change (lookup_global ds kn = Some a) in h. congruence.
Qed.

(** Both consequences hold in the same annotated environment. *)
Definition consistent_output (checked : TE.global_env) : Prop :=
  ∥ ∑ Σ : global_env,
    Box (trans_global_env Σ = Some checked) *
    @wf (@pcuic_positivity_criterion cf RecursorView.checker) cf RecursorView.checker Σ *
    (forall na s t, Sort.is_propositional s = true ->
      @typing cf RecursorView.checker (empty_ext Σ) [] t
        (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False) *
    (forall i u args t md id, declared_inductive Σ i md id -> id.(ind_ctors) = [] ->
      @typing cf RecursorView.checker (empty_ext Σ) [] t (tInd i u args) -> False) ∥.

Theorem readback_nested_consistency
    (kernel : direct_kernel_assumptions (gc:=RecursorView.checker)
      (pc:=@pcuic_positivity_criterion cf RecursorView.checker))
    (em : S.D.em_hyp) (pairs : S.D.Fold.pair_induction) raw checked :
  ReadbackPipeline.reconstructed raw ↦ Some checked ->
  checked.(TE.retroknowledge) = Retroknowledge.empty ->
  template_axiom_freeb checked = true ->
  template_direct_okb checked = true ->
  consistent_output checked.
Proof.
  intros run hr ha ok.
  destruct (ReadbackEnvironment.run_with_sound_canonical (gc:=ReadbackPipeline.policy)
    (gcc:=ReadbackPipeline.valid_policy) RecursorView.decision (fun _ _ _ h => h) kernel _ _ run)
    as [[Σ [[[wfΣ [tr]] _] [canon]]]].
  have hr' : Σ.(retroknowledge) = Retroknowledge.empty by rw -(trans_retroknowledge _ _ tr).
  have ha' : axiom_free Σ.
  { apply axiom_freeb_spec. now rw -(trans_axiom_freeb _ _ tr). }
  have nd : NoDup (map fst Σ.(declarations)).
  { pose proof wfΣ as [_ decls]. exact (@NoDup_on_global_decls _ _ _ _ _ decls). }
  have hok := template_direct_okb_sound _ _ nd canon tr ok.
  have hw : @wf_ext (@pcuic_positivity_criterion cf RecursorView.checker)
    cf RecursorView.checker (empty_ext Σ) by now apply on_global_env_ext_empty_ext.
  constructor. exists Σ. split; [split; [split; [exact (box tr)|exact wfΣ]|]|].
  - intros na s t. exact (@S.original_recursor_generic_consistency cf em pairs
      (empty_ext Σ) na s t hr' hw ha' hok ltac:(discriminate)).
  - intros i u args t md id.
    exact (@S.D.production_empty_inductive cf RecursorView.checker false
      (S.original_recursor_solves em pairs) (empty_ext Σ) i u args t md id
      hr' hw ha' hok ltac:(discriminate)).
Qed.

Theorem main_nested_consistency
    (kernel : direct_kernel_assumptions (gc:=RecursorView.checker)
      (pc:=@pcuic_positivity_criterion cf RecursorView.checker))
    (em : S.D.em_hyp) (pairs : S.D.Fold.pair_induction) s out :
  ReadbackPipeline.main s ↦ CheckAccepted out ->
  exists raw checked, import_env s ↦ ImportOk raw /\ checked = kernel_env_view raw /\
    ((ReadbackPipeline.reconstructed raw ↦ Some checked /\
      (checked.(TE.retroknowledge) = Retroknowledge.empty ->
       template_axiom_freeb checked = true -> template_direct_okb checked = true ->
       consistent_output checked)) \/
     (ReadbackPipeline.reconstructed raw ↦ None /\ @ScopedDescent.run cf raw ↦ Some checked)).
Proof.
  intro accepted.
  destruct (main_branches s out accepted) as [raw [checked [imported [view [first|second]]]]].
  - exists raw, checked. split; [exact imported|]. split; [exact view|].
    left. exact (conj first (readback_nested_consistency kernel em pairs raw checked first)).
  - exists raw, checked. split; [exact imported|]. split; [exact view|]. now right.
Qed.
End Consistency.
End ReadbackConsistency.
