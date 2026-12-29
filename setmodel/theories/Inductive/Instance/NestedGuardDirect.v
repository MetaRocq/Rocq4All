(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ConsistencySpec.
From MetaRocq.SetModel Require Import GuardShape PositivityShape ModelAxioms ModelNestedShapeC.
From MetaRocq.SetModel Require Import GuardInst PositivityInst NestedDirectConsistency.

Module NestedGuardDirectCore (Import Z : IZFU) (Import C : ChoiceOp Z).
Include NestedDirectConsistency.NestedDirectConsistencyCore Z C.
Import L.

(** A definition: a constant with a body. *)
Definition is_definition (decl : kername * global_decl) : Prop :=
  match decl.2 with
  | ConstantDecl cb => match cb.(cst_body) with Some _ => True | None => False end
  | InductiveDecl _ => False
  end.

(** The environment of universes [univs] and no declaration is well formed. *)
Lemma wf_univs {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} univs retro :
  on_global_univs univs -> wf (mk_global_env univs [] retro).
Proof. intros hu. split; [exact (MRSquash.box hu)|constructor]. Qed.

(** The block data of the direct route that a second guard may read
    (run 298): the parameters of every inductive block are closed over the
    declarations below it ([GM.bo_params]).  With the freshness of the
    block's name this makes the interpretation of the parameters
    independent of the family the block's least fixed point is taken over
    ([GM.rec_hpar]), which the induction on that fixed point
    ([block_lfp_ind_on]) needs; its positivity is carried by the fixed
    point itself ([block_lfp_wit]). *)
Definition params_below {cf : checker_flags} (Σ : global_env) : Prop :=
  forall pre kn mdecl rest, Σ.(declarations) = pre ++ (kn, InductiveDecl mdecl) :: rest ->
    tclosed (declared_name (mk_global_env Σ.(universes) rest Σ.(retroknowledge))) 0
      (List.rev mdecl.(ind_params)).

Lemma params_below_cons {cf : checker_flags} univs retro d rest :
  params_below (mk_global_env univs rest retro) ->
  (forall kn mdecl, d = (kn, InductiveDecl mdecl) ->
     tclosed (declared_name (mk_global_env univs rest retro)) 0 (List.rev mdecl.(ind_params))) ->
  params_below (mk_global_env univs (d :: rest) retro).
Proof.
  intros h hd [|d' pre] kn mdecl rest' e; cbn in e |- *.
  - injection e as -> ->. exact (hd kn mdecl eq_refl).
  - injection e as _ e. exact (h pre kn mdecl rest' e).
Qed.

Lemma params_below_defs {cf : checker_flags} univs retro top bottom :
  Forall is_definition top -> params_below (mk_global_env univs bottom retro) ->
  params_below (mk_global_env univs (top ++ bottom) retro).
Proof.
  intros hd hb. induction hd as [|d top yes _ IH]; [exact hb|].
  apply (params_below_cons univs retro d (top ++ bottom) IH).
  intros kn mdecl ->. destruct yes.
Qed.

(** * Run 306: the monotonicity data of a nested block

    The direct route registers every block that is not plainly positive
    by [nested_shape], which carries [ctor_mono_on] on the closed guard
    [mono_sat] of the global constraints ([ModelBlocks.shape_decl]). *)
Definition nested_blocks_mono (Σ : global_env) : Prop :=
  forall pre kn mdecl rest, Σ.(declarations) = pre ++ (kn, InductiveDecl mdecl) :: rest ->
    ~ plain_positivity kn mdecl ->
    Box (ctor_mono_on (block_base (genv_of rest) kn mdecl) kn mdecl
      (mono_sat (global_constraints (mk_global_env Σ.(universes) rest Σ.(retroknowledge))))).

(** [nested_blocks_mono] from the shape data of the direct route
    ([shape_env], given by [shape_env_autoc] from the hypotheses of
    [env_model_wf_nestedc]) and the models of the suffixes. *)
Lemma shape_env_block_mono {cf : checker_flags} {gc : GuardChecker} univs retro pre kn mdecl rest :
  shape_env univs retro (pre ++ (kn, InductiveDecl mdecl) :: rest) ->
  (forall k, env_model (mk_global_env univs (skipn k rest) retro)) ->
  ~ plain_positivity kn mdecl ->
  Box (ctor_mono_on (block_base (genv_of rest) kn mdecl) kn mdecl
    (mono_sat (global_constraints (mk_global_env univs rest retro)))).
Proof.
  induction pre as [|[kn' [cb|md]] pre IH]; cbn; intros hs hm hnp.
  - destruct hs as [[_ hsh] _]. destruct (hsh hm) as [hpl|hns]; [contradiction|exact (proj1 (proj2 hns))].
  - exact (IH hs hm hnp).
  - exact (IH (proj2 hs) hm hnp).
Qed.

Lemma nested_blocks_mono_of_shape {cf : checker_flags} {gc : GuardChecker} univs retro decls :
  shape_env univs retro decls ->
  (forall k, env_model (mk_global_env univs (skipn k decls) retro)) ->
  nested_blocks_mono (mk_global_env univs decls retro).
Proof.
  intros hs hm pre kn mdecl rest hd hnp. cbn in hd. subst decls.
  apply (shape_env_block_mono univs retro pre kn mdecl rest hs); [|exact hnp].
  intros k. have e : skipn k rest = skipn (S #|pre| + k) (pre ++ (kn, InductiveDecl mdecl) :: rest).
  { clear. induction pre as [|a pre IH]; [reflexivity|exact IH]. }
  rw e. exact (hm _).
Qed.

(** Definitions in front keep [nested_blocks_mono] (run 307). *)
Lemma nested_blocks_mono_defs univs retro top bottom :
  Forall is_definition top -> nested_blocks_mono (mk_global_env univs bottom retro) ->
  nested_blocks_mono (mk_global_env univs (top ++ bottom) retro).
Proof.
  intros hd hb. induction hd as [|x top yes _ IH]; [exact hb|]. destruct x as [kn' d].
  intros [|[kn'' d''] pre] kn mdecl rest e hnp; cbn in e.
  - injection e as e1 e2 e3. subst d. cbn in yes. destruct yes.
  - injection e as _ _ e. exact (IH pre kn mdecl rest e hnp).
Qed.

(** The models of all suffixes of a direct-route environment (run 307). *)
Lemma env_model_wf_nestedc_suffixes {cf : checker_flags} {base : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gsh : GuardShape} {psh : PositivityShape}
    (P : global_declarations -> term -> Prop) univs retro decls :
  retro = Retroknowledge.empty ->
  (forall Σr φ T s, env_model Σr -> wf Σr -> P Σr.(declarations) T ->
     (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_ok Σr φ T) ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  nested_env_okcb (snd univs) decls ->
  axioms_ok P decls ->
  forall k, env_model (mk_global_env univs (skipn k decls) retro).
Proof.
  intros hretro hval hu hdecls. pose proof hdecls as hd0. revert hd0.
  induction hdecls as [|rest kn d hrest IH hd]; intros hd0 hn hax [|k].
  - exact (@env_model_wf_nestedc cf base pc pst gsh psh P univs retro [] hretro hval hu hd0 hn hax).
  - exact (@env_model_wf_nestedc cf base pc pst gsh psh P univs retro [] hretro hval hu hd0 hn hax).
  - exact (@env_model_wf_nestedc cf base pc pst gsh psh P univs retro _ hretro hval hu hd0 hn hax).
  - cbn [skipn]. exact (IH hrest (nested_env_okcb_tail _ _ _ hn) (axioms_ok_tail _ _ _ _ hax) k).
Qed.

(** The guard facts of [other] at every model of an environment over [univs]
    whose blocks have their parameters closed below them. *)
Definition guard_solutions_at {cf : checker_flags} {base : GuardChecker} (other : GuardChecker) : Type :=
  forall (Σ : global_env) φ, env_model (gc:=base) Σ -> params_below Σ -> nested_blocks_mono Σ -> on_global_univs Σ.(universes) ->
    NoDup (map fst Σ.(declarations)) -> guard_solutions (Σ, φ) (genv_of Σ.(declarations)) other.

(** The base guard has them ([structural_solution] through [GuardShape]). *)
Lemma shape_guard_solutions_at {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gsh : GuardShape} :
  guard_solutions_at (base:=gc) gc.
Proof.
  intros Σ φ hm _ _ hu _ Γ mfix hp.
  exact (structural_solution Σ φ (mk_global_env Σ.(universes) [] Retroknowledge.empty) hm
    (wf_univs (cf:=cf) (gc:=gc) (pc:=pc) _ _ hu) eq_refl gc Γ mfix (gsh_depth (Σ, φ)) (shape_prems _ _ _ _ hp)).
Qed.

(** One definition typed under [other], over a model. *)
Lemma definition_step {cf : checker_flags} {base : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gsh : GuardShape} (other : GuardChecker)
    univs retro rest kn cb body :
  on_global_univs univs ->
  (forall Σ Γ defs, @cofix_guard other Σ Γ defs -> False) ->
  (forall (Σ : global_env_ext) d, PCUICGuardDepth.def_depth d <= @guard_depth other Σ d) ->
  guard_solutions_at (base:=base) other ->
  NoDup (map fst rest) ->
  env_model (gc:=base) (mk_global_env univs rest retro) ->
  params_below (mk_global_env univs rest retro) -> nested_blocks_mono (mk_global_env univs rest retro) ->
  fresh_global kn rest ->
  on_udecl univs cb.(cst_universes) ->
  on_constant_decl (lift_typing (@typing cf other)) (mk_global_env univs rest retro, cb.(cst_universes)) kn cb ->
  cb.(cst_body) = Some body ->
  env_model (gc:=base) (mk_global_env univs ((kn, ConstantDecl cb) :: rest) retro).
Proof.
  intros hu hcof hdo hgs nd hm hpb hbm fresh ud [[typed [s [sorted _]]] [quot]] value.
  assert (noquot : cb.(cst_quot) = None).
  { unfold on_quot_decl in quot. destruct (cst_quot cb); [|reflexivity].
    destruct quot as [none _]. congruence. }
  rw value in typed. cbn in typed.
  have w0 := wf_univs (cf:=cf) (gc:=base) (pc:=pc) univs retro hu.
  have sound := snd (@sound_in_guard cf base pc pst (mk_global_env univs rest retro) cb.(cst_universes) _ hm w0 eq_refl
    other (hcof _) (hgs _ _ hm hpb hbm hu nd)).
  destruct (sound [] _ _ sorted) as [[scope [_ heads]] _].
  destruct (sound [] _ _ typed) as [[bound [member heads_body]] _].
  refine (env_model_cons univs retro kn (ConstantDecl cb) rest _ w0 eq_refl fresh hm _).
  split; [exact ud|]. split; [exact scope|]. split.
  - intros b e. rw value in e. injection e as <-. exact bound.
  - split; [intros k eq; rw noquot in eq; discriminate|].
    split; [constructor|split; constructor].
    + intro eq. rw noquot in eq. discriminate.
    + intros v valid. unfold const_val. rw value.
      exact (member v (fun _ => ∅) valid ttS).
    + intros b e v valid. rw value in e. injection e as <-.
      split; [exact (heads_body v (fun _ => ∅) valid ttS)|].
      intros _. destruct body; try exact ttS.
      refine (@typed_fix_dom_depth cf other _ _ [] mfix (fun d => hdo _ d) _ v (fun _ => ∅) valid ttS).
      eapply All_impl; [exact (@typing_fix_domains cf other _ _ _ _ typed mfix _ eq_refl)|].
      intros ob h. exact (h, (sound _ _ _ h).1).
Qed.

(** The environments the direct route checks have their parameters closed
    below each block: the model of the declarations below the block
    ([env_model_wf_nestedc]) types its parameters ([wfl_tclosed]). *)
Lemma params_below_nestedc {cf : checker_flags} {base : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gsh : GuardShape} {psh : PositivityShape}
    (P : global_declarations -> term -> Prop) univs retro decls :
  retro = Retroknowledge.empty ->
  (forall Σr φ T s, env_model Σr -> wf Σr -> P Σr.(declarations) T ->
     (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_ok Σr φ T) ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  nested_env_okcb (snd univs) decls ->
  axioms_ok P decls ->
  params_below (mk_global_env univs decls retro).
Proof.
  intros hretro hval hu hdecls. induction hdecls as [|rest kn d hrest IH hd]; intros hn hax.
  { intros [|? ?] ? ? ? e; discriminate. }
  have hn' := nested_env_okcb_tail _ _ _ hn.
  have hax' := axioms_ok_tail _ _ _ _ hax.
  apply (params_below_cons univs retro (kn, d) rest (IH hn' hax')).
  intros kn' mdecl e. injection e as <- ->.
  have wfr : wf (mk_global_env univs rest retro) by (split; [exact (MRSquash.box hu)|exact hrest]).
  have hm := @env_model_wf_nestedc cf base pc pst gsh psh P univs retro rest hretro hval hu hrest hn' hax'.
  have hon := on_global_decl_d _ _ _ _ _ _ hd. cbn in hon.
  destruct (sound_in _ mdecl.(ind_universes) _ hm wfr eq_refl) as [snd _].
  exact (wfl_tclosed _ _ snd _ (onParams hon)).
Qed.

(** ** The direct route with a second guard (run 292)

    [env_model_wf_nestedc] with constants checked by a second guard
    [other].  The environment is [top ++ bottom]: [bottom] satisfies the
    hypotheses of [env_model_wf_nestedc] under the base guard (a
    [GuardShape], the structural guard); [top] holds definitions only (no
    inductive block, no axiom), each typed under [other] over the
    declarations below it ([on_global_decls] at [other] of the whole
    environment).  [other] rejects cofixpoints and has the guard facts at
    every model ([guard_solutions_at]).

    Why the inductive blocks are in [bottom]: the interpretation of a
    block ([positivity_sound], [GMB.block_ok_of]) uses the soundness of
    typing at the guard of its [on_inductive] and the well-formedness of
    the declarations below it at that guard, and solves the fixpoints of
    the block's arities extension through [GuardShape]
    ([ModelGlobal.GM], [shape_prems]).  A block declared above a constant
    that only [other] accepts has no well-formed prefix at the base
    guard. *)
Theorem env_model_wf_nestedc_guard (other : GuardChecker) {cf : checker_flags} {base : GuardChecker} {pc : PositivityCriterion}
    {pst : PositivityStable} {gsh : GuardShape} {psh : PositivityShape}
    (P : global_declarations -> term -> Prop) univs retro top bottom :
  retro = Retroknowledge.empty ->
  (forall Σr φ T s, env_model Σr -> wf Σr -> P Σr.(declarations) T ->
     (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_ok Σr φ T) ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro bottom ->
  nested_env_okcb (snd univs) bottom ->
  axioms_ok P bottom ->
  Forall is_definition top ->
  on_global_decls (lift_typing (@typing cf other)) univs retro (top ++ bottom) ->
  (forall Σ Γ defs, @cofix_guard other Σ Γ defs -> False) ->
  (forall (Σ : global_env_ext) d, PCUICGuardDepth.def_depth d <= @guard_depth other Σ d) ->
  guard_solutions_at (base:=base) other ->
  env_model (gc:=base) (mk_global_env univs (top ++ bottom) retro).
Proof.
  intros hretro hval hu hbot hn hax hdef htop hcof hdo hgs.
  have hpb := @params_below_nestedc cf base pc pst gsh psh P univs retro bottom hretro hval hu hbot hn hax.
  have hbm := nested_blocks_mono_of_shape univs retro bottom (shape_env_autoc univs retro bottom
    (SupportedTyped.on_decls_supported _ _ _ hbot) (Fresh.cont_okbA_typed _ _ _ _ _ hu hbot (Fresh.valtC_wfm _)) hn)
    (@env_model_wf_nestedc_suffixes cf base pc pst gsh psh P univs retro bottom hretro hval hu hbot hn hax).
  induction top as [|[kn d] top IH]; cbn [app].
  { exact (@env_model_wf_nestedc cf base pc pst gsh psh P univs retro bottom hretro hval hu hbot hn hax). }
  apply List.Forall_cons_iff in hdef as [yes more].
  inversion htop as [|? ? ? prev data]; subst.
  have hm := IH more prev.
  destruct d as [cb|mdecl]; [|destruct yes].
  unfold is_definition in yes. cbn [snd] in yes.
  destruct (cst_body cb) as [body|] eqn:value; [|destruct yes].
  exact (definition_step other univs _ (top ++ bottom) kn cb body hu hcof hdo hgs (NoDup_on_global_decls _ _ _ _ prev) hm
    (params_below_defs univs _ top bottom more hpb) (nested_blocks_mono_defs univs _ top bottom more hbm)
    (kn_fresh _ _ _ _ _ _ data) (on_udecl_udecl _ _ _ _ _ _ data) (on_global_decl_d _ _ _ _ _ _ data) value).
Qed.
End NestedGuardDirectCore.
