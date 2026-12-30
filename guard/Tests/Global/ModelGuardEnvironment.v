(* Distributed under the terms of the MIT license. *)
(** Build the interpretation of a sequence of mixed-guard definitions.
    Only the starting environment needs structural well-formedness. *)
From Stdlib Require Import ssreflect Bool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardObligations PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelGlobalGuard
  NestedMutualSyntaxTests NestedFiniteTarget ModelRoseGuard.

Module ModelGuardEnvironment (Import Z : IZFU) (Import C : ChoiceOp Z).
Module G := ModelGlobalGuard.ModelGlobalGuard Z C.
Module M := G.W.Ls.
Import M L.
Set Default Goal Selector "!".

Record interpreted {cf : checker_flags} (Σ : global_env) : Type := {
  model : env_model Σ;
  facts : G.registration_facts Σ
}.

Section Fresh.
Context (univs : ContextSet.t) (retro : Retroknowledge.t) (rest : global_declarations)
  (kn : kername) (cb : constant_body) (fresh : fresh_global kn rest).
Let Σ := mk_global_env univs rest retro.
Let added := (kn,ConstantDecl cb) :: rest.
Let Σ' := mk_global_env univs added retro.
Let g := genv_of rest.
Let g' := genv_of added.

Lemma preserves_cons key decl :
  lookup_env Σ key = Some decl -> lookup_env Σ' key = Some decl.
Proof.
  intro found. change (lookup_global rest key = Some decl) in found.
  change ((if key == kn then Some (ConstantDecl cb) else lookup_global rest key) = Some decl).
  destruct (eqb_spec key kn) as [->|]; [|exact found].
  exfalso. have h := fresh. unfold fresh_global in h. rw Forall_forall in h.
  exact (h _ (lookup_global_Some_if_In _ _ _ found) eq_refl).
Qed.

Lemma head_fresh v t k γ :
  wfm (declared_name Σ) k t -> headok g v γ t -> headok g' v γ t.
Proof.
  have agree := interp_genv_fresh univs retro kn (ConstantDecl cb) rest v.
  induction t in γ,k |- *; cbn [wfm headok]; intros scoped ok; try exact ok.
  - exact (IHt _ _ scoped ok).
  - apply andb_true_iff in scoped as [a b]. destruct ok as [ha hb].
    split; [exact (IHt1 _ _ a ha)|]. intros x hx.
    destruct (hb x (transpS (fun X => x ∈ X) (agree _ _ _ fresh a) hx)) as [sort next].
    split; [exact (transpS (fun X => X ∈ _) (sym (agree _ _ _ fresh b)) sort)|].
    exact (IHt2 _ _ b next).
  - apply andb_true_iff in scoped as [[ [hb _]%andb_true_iff body]%andb_true_iff _].
    exact (transpS (fun x => headok g' v (scons x γ) t3)
      (sym (agree γ _ _ fresh hb)) (IHt3 _ _ body ok)).
  - apply andb_true_iff in scoped as [[_ f]%andb_true_iff _].
    exact (IHt3 _ _ f ok).
  - have items := forallb_All _ _ scoped.
    assert (et : fix_tys g' v γ mfix ≡ fix_tys g v γ mfix).
    { apply map_eqS. eapply All_impl; [exact items|]. intros d [a _]%andb_true_iff.
      constructor. exact (agree _ _ _ fresh a). }
    assert (eb : forall i vals, nth i (fix_bods g' v γ mfix) (fun _ => ∅) vals ≡
                                nth i (fix_bods g v γ mfix) (fun _ => ∅) vals).
    { apply nth_map_fun_ext. eapply All_impl; [exact items|]. intros d [_ b]%andb_true_iff.
      constructor. intros vals. exact (agree _ _ _ fresh b). }
    destruct ok as [l [hl hu]]. exists l. split.
    + exact (fix_sol_ext _ _ _ _ _ _ (sym et) (fun i vals => sym (eb i vals)) hl).
    + intros l' hl'. apply hu. exact (fix_sol_ext _ _ _ _ _ _ et eb hl').
  - apply andb_true_iff in scoped as [_ f]. exact (IHt2 _ _ f ok).
Qed.

Lemma facts_cons {cf : checker_flags} (model : env_model Σ)
    (facts : G.registration_facts Σ) :
  wfm (declared_name Σ) 0 cb.(cst_type) ->
  (forall v γ, satisfies v (global_ext_constraints (Σ,cb.(cst_universes))) ->
    headok g v γ cb.(cst_type)) ->
  G.registration_facts Σ'.
Proof.
  intros scoped sorted. constructor.
  - intros declared v valid.
    destruct declared as [bad|old]; [discriminate|].
    exact (G.tree_small Σ facts old v valid).
  - intros c cd registered v γ valid.
    destruct (declared_cons_inv _ _ _ _ _ _ _ fresh registered) as [[_ eq]|[_ old]].
    + injection eq as e. subst cd. exact (head_fresh v _ 0 γ scoped (sorted v γ valid)).
    + exact (head_fresh v _ 0 γ (proj1 (em_wfm Σ model c cd old))
        (G.constant_heads Σ facts c cd old v γ valid)).
Qed.

Lemma definition_cons {cf : checker_flags} (base : global_env)
    (wf_base : @wf _ cf structural_guard_checker base) (same : base.(universes) = univs) :
  interpreted Σ ->
  on_udecl univs cb.(cst_universes) ->
  on_constant_decl (lift_typing (@typing cf G.nested_guard)) (Σ,cb.(cst_universes)) kn cb ->
  forall body, cb.(cst_body) = Some body ->
  interpreted Σ'.
Proof.
  intros [hm hf] ud [[typed [s [sorted _]]] [quot]] body value.
  assert (noquot : cb.(cst_quot) = None).
  { unfold on_quot_decl in quot. destruct (cst_quot cb); [|reflexivity].
    destruct quot as [none _]. congruence. }
  cbn in typed. rw value in typed.
  have sound := snd (G.nested_sound_over Σ cb.(cst_universes) hm base wf_base same hf).
  destruct (sound [] _ _ sorted) as [[scope [_ heads]] _].
  destruct (sound [] _ _ typed) as [[bound [member heads_body]] _].
  constructor.
  - refine (env_model_cons univs retro kn (ConstantDecl cb) rest base wf_base same fresh hm _).
    split; [exact ud|]. split; [exact scope|]. split.
    + intros b e. rw value in e. injection e as <-. exact bound.
    + split; [intros k eq; rw noquot in eq; discriminate|].
      split; [constructor|split; constructor].
      * intro eq. rw noquot in eq. discriminate.
      * intros v valid. unfold const_val. rw value.
        exact (member v (fun _ => ∅) valid ttS).
      * intros b e v valid. rw value in e. injection e as <-.
        split; [exact (heads_body v (fun _ => ∅) valid ttS)|].
        intros _. destruct body; try exact ttS.
        refine (@typed_fix_dom_depth cf G.nested_guard _ _ [] mfix (fun d => le_n _) _ v (fun _ => ∅) valid ttS).
        eapply All_impl; [exact (@typing_fix_domains cf G.nested_guard _ _ _ _ typed mfix _ eq_refl)|].
        intros ob h. exact (h, (sound _ _ _ h).1).
  - exact (facts_cons hm hf scope (fun v γ valid => heads v γ valid ttS)).
Qed.
End Fresh.

Section Extension.
Context {cf : checker_flags} (base : global_env)
  (base_model : env_model base) (base_wf : @wf _ cf structural_guard_checker base).

Definition over (rest : global_declarations) :=
  mk_global_env base.(universes) rest base.(retroknowledge).

(** Each constant is checked against the declarations preceding it.
    No well-formedness proof under the structural guard is required
    for the intermediate environments. *)
Inductive definitions : global_declarations -> Type :=
| initial : definitions base.(declarations)
| define rest kn cb body :
    definitions rest ->
    fresh_global kn rest ->
    on_udecl base.(universes) cb.(cst_universes) ->
    on_constant_decl (lift_typing (@typing cf G.nested_guard))
      (over rest,cb.(cst_universes)) kn cb ->
    cb.(cst_body) = Some body ->
    definitions ((kn,ConstantDecl cb) :: rest).

Lemma preserves_definitions rest :
  definitions rest -> guard_lookup_agree base (over rest).
Proof.
  induction 1 as [|rest kn cb body _ keep fresh ud checked value].
  - split; [intros key md found|intros key d b found _]; exact found.
  - destruct keep as [inds bodies]. split.
    + intros key md found. exact (preserves_cons _ _ rest kn cb fresh key _ (inds _ _ found)).
    + intros key d b found body'. exact (preserves_cons _ _ rest kn cb fresh key _
        (bodies _ _ _ found body')).
Qed.

Theorem extension_obligations rest φ ψ Γ defs :
  definitions rest ->
  All (on_obligation (@typing cf G.nested_guard (base,φ)) Γ)
    (@guard_obligations G.nested_guard (base,φ) defs) ->
  @guard_obligations G.nested_guard (over rest,ψ) defs =
    @guard_obligations G.nested_guard (base,φ) defs.
Proof.
  intro checked. exact (@G.obligations_preserved cf (base,φ) (over rest,ψ) Γ defs
    (preserves_definitions rest checked)).
Qed.

Theorem build rest : definitions rest -> interpreted (over rest).
Proof.
  induction 1 as [|rest kn cb body _ model fresh ud checked value].
  - unfold over. destruct base. exact {| model := base_model; facts := G.initial_facts _ base_model base_wf |}.
  - exact (definition_cons _ _ rest kn cb fresh base base_wf eq_refl model ud checked
      body value).
Qed.

Theorem extension_sound rest φ :
  definitions rest ->
  @sound_par cf G.nested_guard (over rest,φ) (genv_of rest) ×
  (forall Γ t T, @typing cf G.nested_guard (over rest,φ) Γ t T ->
    PtyX (over rest,φ) (genv_of rest) Γ t T).
Proof.
  intro checked. destruct (build rest checked) as [hm known].
  exact (G.nested_sound_over (over rest) φ hm base base_wf eq_refl known).
Qed.

(** Recover the sequence directly from a PCUIC well-formed environment.
    The prefix is in the kernel's newest-first declaration order. *)
Definition is_definition (decl : kername * global_decl) : Prop :=
  match decl.2 with
  | ConstantDecl cb => match cb.(cst_body) with Some _ => True | None => False end
  | InductiveDecl _ => False
  end.

Lemma from_wf prefix :
  Forall is_definition prefix ->
  @wf _ cf G.nested_guard (over (prefix ++ base.(declarations))) ->
  definitions (prefix ++ base.(declarations)).
Proof.
  induction prefix as [|[kn [cb|md]] tail rec]; intros only [univ decls]; [exact initial| |].
  all: apply List.Forall_cons_iff in only as [yes more].
  2: contradiction.
  unfold is_definition in yes. cbn [snd] in yes.
  destruct cb.(cst_body) as [body|] eqn:value; [|contradiction].
  cbn [over declarations universes retroknowledge app] in decls.
  inversion decls as [|? ? ? prev data]; subst.
  destruct data as [fresh udecl ud checked].
  refine (define _ kn cb body (rec more (univ,prev)) fresh ud checked value).
Qed.

Theorem wf_extension_sound prefix φ :
  let Σ := over (prefix ++ base.(declarations)) in
  Forall is_definition prefix -> @wf _ cf G.nested_guard Σ ->
  @sound_par cf G.nested_guard (Σ,φ) (genv_of Σ.(declarations)) ×
  (forall Γ t T, @typing cf G.nested_guard (Σ,φ) Γ t T ->
    PtyX (Σ,φ) (genv_of Σ.(declarations)) Γ t T).
Proof.
  intros Σ only checked. exact (extension_sound _ φ (from_wf prefix only checked)).
Qed.
End Extension.
End ModelGuardEnvironment.
