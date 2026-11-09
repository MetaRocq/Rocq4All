(* Distributed under the terms of the MIT license. *)
(** The declaration pipeline stays on Template syntax. A pending entry stores
    signatures only; constructor checks cannot eliminate the pending block. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst UniversesDec Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateStagedEnvironment TemplateDirectConstructorCheck TemplateDirectConversionModel TemplateDirectDeclarationCheck TemplateDirectCheck TemplateDirectArityCheck
  TemplateStagedBlockConstructors TemplateDirectBlockPositivity
  TemplateDirectInductiveSorts TemplateDirectProjectionFields TemplateDirectEnvCheck
  TemplateFenv TemplateStagedFenv TemplateDirectCheckCasts.
From Partial Require Import Util Partial PFix.
Set Default Goal Selector "!".

(** Guard implementations receive the actual staged signatures. *)
Definition direct_staged_guard := ContextSet.t -> universes_decl -> Retroknowledge.t ->
  template_staged_declarations -> bool -> Ast.Env.context ->
  TemplateBasicAst.mfixpoint Ast.term -> bool.

(** The checker hands its guard the indexed staged environment ([sfenv]);
    [se_list se] are the staged declarations it stands for. *)
Definition direct_sfenv_guard := ContextSet.t -> universes_decl -> Retroknowledge.t ->
  sfenv -> bool -> Ast.Env.context ->
  TemplateBasicAst.mfixpoint Ast.term -> bool.

Definition direct_finished_body (signature : template_inductive_signature)
    (raw : Ast.Env.one_inductive_body) (datas : list direct_constructor_data) : Ast.Env.one_inductive_body :=
  {| Ast.Env.ind_name := signature.(signature_name);
     Ast.Env.ind_indices := signature.(signature_indices);
     Ast.Env.ind_sort := signature.(signature_sort);
     Ast.Env.ind_type := signature.(signature_type);
     Ast.Env.ind_kelim := raw.(Ast.Env.ind_kelim);
     Ast.Env.ind_ctors := map direct_constructor_checked datas;
     Ast.Env.ind_projs := raw.(Ast.Env.ind_projs);
     Ast.Env.ind_relevance := signature.(signature_relevance) |}.

(** An input body with other projections. *)
Definition direct_with_projections (raw : Ast.Env.one_inductive_body) projs : Ast.Env.one_inductive_body :=
  {| Ast.Env.ind_name := raw.(Ast.Env.ind_name);
     Ast.Env.ind_indices := raw.(Ast.Env.ind_indices);
     Ast.Env.ind_sort := raw.(Ast.Env.ind_sort);
     Ast.Env.ind_type := raw.(Ast.Env.ind_type);
     Ast.Env.ind_kelim := raw.(Ast.Env.ind_kelim);
     Ast.Env.ind_ctors := raw.(Ast.Env.ind_ctors);
     Ast.Env.ind_projs := projs;
     Ast.Env.ind_relevance := raw.(Ast.Env.ind_relevance) |}.

(** The view of a projection type that is not exact as given: the view
    constructor fields are checked in ([direct_cast_view]: casts removed,
    unsaturated inductive and constructor heads eta expanded). Instances are
    not tested here; the constructors' check has tested them. *)
Definition direct_projection_view (ds : template_staged_declarations) :=
  @direct_cast_view (staged_completed_view ds) (staged_direct_signatures ds) (fun _ _ => true).

Definition direct_finished_block (signature : template_mutual_signature)
    (bodies : list Ast.Env.one_inductive_body) : Ast.Env.mutual_inductive_body :=
  {| Ast.Env.ind_finite := signature.(signature_finite);
     Ast.Env.ind_npars := signature.(signature_npars);
     Ast.Env.ind_params := signature.(signature_params);
     Ast.Env.ind_bodies := bodies;
     Ast.Env.ind_universes := signature.(signature_universes);
     Ast.Env.ind_variance := signature.(signature_variance) |}.

Definition direct_signature_realargs params (signature : template_inductive_signature) :=
  direct_context_assumptions params + direct_context_assumptions signature.(signature_indices).

Section Bodies.
Context (ds : template_staged_declarations) (smodel : staged_conversion_model ds)
  (signatures : direct_signature_backend (staged_completed_view ds)) (levels : LevelSet.t) (constraints : UnivConstraintSet.t)
  (retro : MetaRocq.Common.Environment.Retroknowledge.t) (valid_sort : sort -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (kn : kername) (signature : template_mutual_signature).
Local Definition u := Instance.of_level_instance (abstract_instance signature.(signature_universes)).
Local Definition ninds := #|signature.(signature_bodies)|.
Local Definition params := signature.(signature_params).
Local Definition arities := map (direct_signature_realargs params) signature.(signature_bodies).

(** The input with its projections in the constructors' view
    ([direct_block_projections_view]). *)
Definition direct_projections_raw i (raw : Ast.Env.one_inductive_body) datas :=
  direct_with_projections raw
    (direct_block_projections_view (direct_projection_view ds) kn ninds i u
      signature.(signature_npars) params (map direct_constructor_checked datas) raw.(Ast.Env.ind_projs)).

(** Metadata completion shares the prepared universe state. *)
Definition direct_prepared_finish_constructor_metadata prepared i body raw0 datas (positive:bool) : partial (option Ast.Env.one_inductive_body) :=
  let raw := direct_projections_raw i raw0 datas in
  if positive &&
        direct_prepared_block_sorts kn ninds #|params| u prepared (Some raw.(Ast.Env.ind_kelim))
          datas signature.(signature_finite) body.(signature_sort) &&
        direct_block_projections kn ninds i u signature.(signature_npars) params
          body.(signature_indices) (Some raw.(Ast.Env.ind_kelim)) signature.(signature_finite)
          datas raw.(Ast.Env.ind_projs)
      then p_ret (Some (direct_finished_body body raw datas)) else p_ret None.

Definition direct_prepared_finish_constructor_checks prepared i body raw datas : partial (option Ast.Env.one_inductive_body) :=
  p_bind (direct_block_positivity (staged_completed_view ds) kn ninds #|params| u arities i datas)
    (direct_prepared_finish_constructor_metadata prepared i body raw datas).

Definition direct_prepared_inductive_body prepared i body raw :=
  direct_bind (staged_prepared_block_constructors_with ds smodel signatures levels prepared retro valid_sort guard kn ninds i u
    params body.(signature_indices) raw.(Ast.Env.ind_ctors))
    (direct_prepared_finish_constructor_checks prepared i body raw).

Fixpoint direct_prepared_inductive_bodies prepared i bodies raws : partial (option (list Ast.Env.one_inductive_body)) :=
  match bodies, raws with
  | [], [] => p_ret (Some [])
  | body :: rest, raw :: raws => direct_bind (direct_prepared_inductive_body prepared i body raw) (fun checked =>
      direct_bind (direct_prepared_inductive_bodies prepared (S i) rest raws) (fun tail => p_ret (Some (checked :: tail))))
  | _, _ => p_ret None
  end.

Definition direct_finish_constructor_metadata :=
  direct_prepared_finish_constructor_metadata (prepare_universes constraints).

Definition direct_finish_constructor_checks :=
  direct_prepared_finish_constructor_checks (prepare_universes constraints).

Definition direct_inductive_body :=
  direct_prepared_inductive_body (prepare_universes constraints).

End Bodies.

(** Projections that pass the check as given are kept as given. *)
Lemma direct_projections_raw_id ds kn signature i raw datas indices permission finite :
  direct_block_projections kn #|signature.(signature_bodies)| i
    (Instance.of_level_instance (abstract_instance signature.(signature_universes)))
    signature.(signature_npars) signature.(signature_params) indices permission finite datas
    raw.(Ast.Env.ind_projs) = true ->
  direct_projections_raw ds kn signature i raw datas = raw.
Proof.
  intros h. unfold direct_projections_raw, ninds, u, params.
  rewrite (direct_block_projections_view_id _ _ _ _ _ _ _ _ _ _ _ _ h).
  destruct raw; reflexivity.
Qed.

Definition direct_inductive_bodies ds smodel signatures levels constraints retro valid_sort guard kn signature :=
  direct_prepared_inductive_bodies ds smodel signatures levels retro valid_sort guard kn signature (prepare_universes constraints).

(** The inductive-block checker.  [fe] indexes the completed declarations
    ([fe_list fe] is [env.1.(declarations)]); the block's staged environment
    is [se_push fe kn signature], O(1); its conversions run on
    [se_split_model], the split step reading through the same index. *)
Definition direct_inductive (sprop : bool) (guard : direct_sfenv_guard)
    (fe : fenv) (env : Ast.Env.global_env_ext) kn (raw : Ast.Env.mutual_inductive_body) :
    partial (option Ast.Env.mutual_inductive_body) :=
  let declarations := env.1.(Ast.Env.declarations) in
  let univs := env.1.(Ast.Env.universes) in
  let udecl := raw.(Ast.Env.ind_universes) in
  let levels := direct_ext_levels univs udecl in
  let constraints := direct_ext_constraints univs udecl in
  let valid_sort := direct_sortb sprop levels in
  let prepared := prepare_universes constraints in
  let prefix := se_of fe in
  let guarded := guard univs udecl env.1.(Ast.Env.retroknowledge) in
  direct_bind (direct_prepared_arities_worker declarations univs prepared env.1.(Ast.Env.retroknowledge) valid_sort (guarded prefix) kn raw)
    (fun signature =>
      let pending := se_push fe kn signature in
      direct_bind (direct_prepared_inductive_bodies (se_list pending) (se_split_model pending) (se_direct_signatures pending) levels env.1.(Ast.Env.retroknowledge) valid_sort (guarded pending)
        kn signature prepared 0 signature.(signature_bodies) raw.(Ast.Env.ind_bodies))
        (fun bodies => p_ret (Some (direct_finished_block signature bodies)))).

Definition direct_completed_guard (guard : direct_sfenv_guard) : direct_environment_guard :=
  fun fe env => guard env.1.(Ast.Env.universes) env.2 env.1.(Ast.Env.retroknowledge) (se_of fe).
