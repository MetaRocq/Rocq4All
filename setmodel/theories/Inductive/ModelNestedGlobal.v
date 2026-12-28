(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGuard PCUICGuardSpecification PCUICTyping PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape TemplateStructuralGuard TemplateLeanGuard.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelGlobal ModelNestedCalls.

(** * Nested induction at the global environment extension

    Use the family already constructed in [GM.rec_ind_fields]. A field
    of type [List (Tree A)] belongs to the list reading at the restricted
    fibre of [Tree A]. Accessibility of the list operator then puts each
    element of that list in the restricted fibre. This approach needs no
    additional fixed point or global support bound for [Tree] itself. *)
(** Share the same global model instance with the direct interpretation.
    In particular, both sides must use the same [genv_fields] record. *)
Module Type GlobalT (Z : IZFU) (C : ChoiceOp Z).
Include ModelGlobal.ModelGlobal Z C.
End GlobalT.

Module ModelNestedGlobalF (Import Z : IZFU) (Import C : ChoiceOp Z) (Import M : GlobalT Z C).
Include ModelNestedCallsF Z M.
Import L.
Set Default Goal Selector "!".

(** The semantic certificate needed at the [hfix] boundary in ModelSound.
    It is indexed by the environment of the actual fixpoint. Different
    blocks can use different inductives, annotations and arities. *)
Section Boundary.
Context (g : genv) (v : valuation) (γ : nat -> ZFSet) (mfix : mfixpoint).

Inductive branch_certificate kn md u n (nest : nest_ann n)
    (m : nat -> nat) (family : fnode -> nat) (params : fnode -> list ZFSet)
    (major : fnode -> ZFSet) : SProp :=
| data_branches inner :
    (forall t, fnodes g v γ mfix m t ->
       major t ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := family t |} u v (params t)) ->
    (forall k, k < #|mfix| -> FixShape.relprods (m k) (fdty mfix k)) ->
    (forall k, k < #|mfix| -> FixShape.strip_lambdas (m k) (fdbody mfix k) = Some (inner k)) ->
    nested_branch_obligation g kn md u v n nest γ mfix m family params major inner ->
    branch_certificate kn md u n nest m family params major
| proof_branches :
    (forall k e, k < #|mfix| -> proof_domain g v γ mfix m k e ->
       major (k,e) ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := family (k,e) |}
         u v (params (k,e))) ->
    (forall k, k < #|mfix| -> 0 < m k /\ FixShape.proprods (m k) (fdty mfix k)) ->
    nested_proof_obligation g kn md u v n nest γ mfix m family params major ->
    branch_certificate kn md u n nest m family params major.

Inductive nested_block : SProp :=
| nested_at kn md u n (nest : nest_ann n) m family params major :
    (forall P, rec_step_nested g kn md u v nest P ->
      forall j a x, x ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u v a -> P j a x) ->
    branch_certificate kn md u n nest m family params major -> nested_block.
End Boundary.

(** The ordinary [fix_prems] supply head conditions and globally typed
    bodies. This theorem uses no [GuardShape] equality and leaves the
    kernel's [type_Fix] premises unchanged. *)
Theorem nested_fix_ok {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) g Γ mfix
    (hdepth : forall d, PCUICGuardDepth.def_depth d <= guard_depth Σ d)
    (hp : fix_prems Σ g Γ mfix)
    (checked : forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      nested_block g v γ mfix) :
  Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v γ mfix) (fix_bods g v γ mfix)))).
Proof.
  constructor. intros v γ hv hγ.
  destruct hp as (_ & _ & hty & hbod & _ & _ & hdom).
  have body := typed_fix_bodies Σ g Γ mfix hbod v γ hv hγ.
  have dom := typed_fix_dom_ok Σ g Γ mfix hdepth hdom v γ hv hγ.
  destruct (checked v γ hv hγ) as [kn md u n nest m family params major ind cert].
  destruct cert as [inner hm hr hs branches|hm hp' branches].
  - exact (nested_fix_solution g kn md u v n nest γ mfix m family params major inner
      ind hm hr branches hs (typed_fix_headok Σ g Γ mfix hty v γ hv hγ) body dom).
  - exact (nested_proof_solution g kn md u v n nest γ mfix m family params major
      ind hm hp' branches body).
Qed.

(** Mixed environments. Keep the ordinary solver separate so that its
    typing obligations can change independently of the nested ones.
    [route] chooses a solver for each block, never for individual calls. *)
Section Mixed.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable}
  (Sp : global_env -> universes_decl -> valuation -> Prop)
  (hS : forall Σ φ v, satisfies v (global_ext_constraints (Σ, φ)) -> Sp Σ φ v)
  (Σ : global_env) (g : genv) (φ : universes_decl)
  (route : context -> mfixpoint -> bool).

Theorem nested_sound_in_par (Σ0 : global_env)
    (model : genv_model Sp Σ g) (wf0 : wf Σ0) (e : Σ0.(universes) = Σ.(universes))
    (hdepth : forall d, PCUICGuardDepth.def_depth d <= guard_depth (Σ, φ) d)
    (ordinary : forall Γ mf, route Γ mf = false -> fix_prems (Σ, φ) g Γ mf ->
      Box (forall v γ, satisfies v (global_ext_constraints (Σ, φ)) -> sat_ctx g v γ Γ ->
        exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf)))))
    (nested : forall Γ mf, route Γ mf = true -> fix_prems (Σ, φ) g Γ mf ->
      forall v γ, satisfies v (global_ext_constraints (Σ, φ)) -> sat_ctx g v γ Γ ->
        nested_block g v γ mf)
    (reject : forall Γ mf, cofix_guard (Σ, φ) Γ mf -> False) :
  sound_par (Σ, φ) g.
Proof.
  refine (model_sound_rec _ _ (gm_ok _ _ _ model) (gm_const_interp Sp Σ g φ model)
    (gm_decl_facts Sp Σ g φ model) (gm_ind_fix_solutions Sp hS Σ g φ Σ0 model wf0 e gc _ reject)).
  - intros Γ mf hp. destruct (route Γ mf) eqn:which.
    + exact (nested_fix_ok _ _ _ _ hdepth hp (nested Γ mf which hp)).
    + exact (ordinary Γ mf which hp).
Qed.
End Mixed.

Section Fields.
Context (g : genv) (kn : kername) (md : mutual_inductive_body)
  (u : Instance.t) (v : valuation) (n : nat) (nest : nest_ann n).
Let w := subst_instance_valuation u v.
Let g0 := block_base g kn md.
Let env := block_step g kn md.
Let restricted (P : fam) := gV g0 kn md
  (fun w' i a y => block_lfp g0 kn md w' i a y ∧ (vagree w' w -> P i a y)).

(** The bound may depend on the field. In particular it need not hold a
    universe of all indices. Only coded members can receive a hypothesis. *)
Definition cut (A : ZFSet) (P : fam) i := {y ϵ A ∣ onCode P i y}.

Lemma cut_small A P : A ∈ 𝕍 n -> AC.TSp n (cut A P).
Proof.
  intros h i. refine (ZFuniv_trans n _ _ _ (ZFuniv_power _ _ h)).
  apply ZFinpower. intros z hz. apply ZFincomp in hz. exact (fstS hz).
Qed.

(** At the block's own universe instance, restricted membership gives the
    induction predicate at precisely the parameters and indices supplied. *)
Lemma restricted_fibre (P : fam) i a A :
  #|u| = #|abstract_instance md.(ind_universes)| ->
  let Y := (restricted P).(g_ind)
    {| inductive_mind := kn; inductive_ind := i |} (abstract_ind_instance md) w a in
  Y ⊂ A -> Y ⊂ cut A P (AC.fcode i a).
Proof.
  intros hu Y bound y hy. apply ZFincomp. split; [exact (bound y hy)|].
  unfold Y, restricted in hy. cbn [gV g_ind inductive_mind inductive_ind] in hy.
  rw eqb_refl in hy. apply ZFincomp in hy.
  intros j b e. destruct (AC.fcode_inj _ _ _ _ e) as [ei ea].
  exact (transp2S (fun i a => P i a y) ei ea
    (sndS (sndS hy) (vagree_abstract md u v hu))).
Qed.

(** These conditions mention the unrestricted block only. In particular
    they are independent of the property used in an induction. *)
Definition fibre_small j : SProp :=
  forall a, g_ind (gV g0 kn md (block_lfp g0 kn md))
    {| inductive_mind := kn; inductive_ind := j |} (abstract_ind_instance md) w a ∈ 𝕍 n.

(** A sufficient bound from the declared sort, uniform in every
    parameter and index tuple. Proof fibres are always small. *)
Lemma fibre_small_of_sort j id :
  nth_error md.(ind_bodies) j = Some id ->
  (Sort.is_propositional id.(ind_sort) = false ->
    lvl (subst_instance_valuation (abstract_ind_instance md) w) id.(ind_sort) < n) ->
  fibre_small j.
Proof.
  intros hj level a. cbn [gV g_ind inductive_mind inductive_ind]. rw eqb_refl.
  unfold fib. refine (sub_in_univ n _ _ _ _).
  - intros z hz. apply ZFincomp in hz. exact (fstS hz).
  - unfold bbnd. rw hj. destruct (Sort.is_propositional _) eqn:pr.
    + exact (oneS_in_univ n).
    + exact (univ_le_incl (level eq_refl) _ (ZFuniv_hierarchy _)).
Qed.

Lemma restricted_small P j a :
  fibre_small j -> (restricted P).(g_ind)
    {| inductive_mind := kn; inductive_ind := j |} (abstract_ind_instance md) w a ∈ 𝕍 n.
Proof.
  intros small. refine (sub_in_univ n _ _ _ (small a)).
  unfold restricted. cbn [gV g_ind inductive_mind inductive_ind]. rw eqb_refl.
  intros y h. apply ZFincomp in h. apply ZFincomp. exact (mkAndS (fstS h) (fstS (sndS h))).
Qed.

Section External.
Context (ind : inductive) (ui : Instance.t) (ci : container_inv n g0 ind ui w).
Local Abbreviation proj f := (f n g0 ind ui w ci).

Definition external_occ (code : (nat -> ZFSet) -> ZFSet) :=
  container_occ n (proj ci_Θ) (proj ci_AX) (proj ci_AY) (proj ci_hAX) (proj ci_hAY)
    (proj ci_BX) (proj ci_BY) (proj ci_gX) (proj ci_gY) (proj ci_maps) (proj ci_acc) code.

Definition full := restricted (fun _ _ y => y ≡ y).
Definition args_at q args (E : nat -> ZFSet) :=
  map (interp full w (fun z => E (S q + z))) args.

Lemma args_stable q args E P :
  All (fun t => is_true (no_ind_occ kn t)) args ->
  map (interp (restricted P) w (fun z => E (S q + z))) args ≡ args_at q args E.
Proof.
  intros h. unfold args_at.
  refine (map_noocc_eq2 kn (restricted P) full w (fun _ _ _ => eqS_refl _) _ _ _ h).
  apply gV_agree.
Qed.

Definition external_field q rest no small :=
  compose_occ n (external_occ (fun E => proj ci_code (args_at q rest E))) no small.

Lemma external_small q rest no small :
  small_field n (external_field q rest no small).
Proof.
  intros E X hx. exact (AC.Nest_maps n (proj ci_Θ) (proj ci_AX) (proj ci_AY)
    (proj ci_hAY) (proj ci_BX) (proj ci_BY) (proj ci_gX) (proj ci_gY)
    (proj ci_maps) (proj ci_acc) _ (fun _ => small E X hx) _).
Qed.

(** The recursive parameter can itself be another container. *)
Lemma external_read q ty rest no (small : small_field n no) :
  ind.(inductive_mind) <> kn ->
  All (fun t => is_true (no_ind_occ kn t)) rest ->
  forall P E A, A ∈ 𝕍 n ->
    interp (restricted P) w (fun z => E (S q + z)) ty ⊂ na_F no E (cut A P) ->
    interp (restricted P) w (fun z => E (S q + z)) (tInd ind ui (ty :: rest))
      ⊂ na_F (external_field q rest no small) E (cut A P).
Proof.
  intros other hr P E A ha sub y h.
  set (Y := interp (restricted P) w (fun z => E (S q + z)) ty).
  have hy : Y ∈ 𝕍 n := sub_in_univ n _ _ sub (small E _ (cut_small _ _ ha)).
  pose proof (transpS (fun l => y ∈ (restricted P).(g_ind) ind ui w (Y :: l))
    (args_stable q rest E P hr) h) as mem.
  unfold restricted at 1 in mem. cbn [gV g_ind] in mem.
  destruct (eqb_spec (inductive_mind ind) kn) as [eq|_]; [contradiction|].
  pose proof (transpS (fun A => y ∈ A) (proj ci_eq Y (args_at q rest E) hy) mem) as m.
  set (out := external_occ (fun E => proj ci_code (args_at q rest E))).
  exact (AC.AccR_mono n _ _ _ _ (na_acc out E)
    (fun _ => Y) (fun _ => na_F no E (cut A P))
    (fun _ => hy) (fun _ => small E _ (cut_small _ _ ha)) (fun _ => sub) y m).
Qed.
End External.

Definition self j args :=
  tInd {| inductive_mind := kn; inductive_ind := j |} (abstract_ind_instance md) args.

Inductive field_shape (q : nat) : term -> nest_occ n -> SProp :=
| direct_shape j args :
    All (fun t => is_true (no_ind_occ kn t)) args -> fibre_small j ->
    field_shape q (self j args) (hole_occ n (fun E => AC.fcode j (args_at q args E)))
| container_shape ind ui (ci : container_inv n g0 ind ui w) ty rest no (small : small_field n no) :
    ind.(inductive_mind) <> kn ->
    All (fun t => is_true (no_ind_occ kn t)) rest -> field_shape q ty no ->
    field_shape q (tInd ind ui (ty :: rest)) (external_field ind ui ci q rest no small)
| arrow_shape na s t A B D (hd : D ∈ 𝕍 n) no :
    Sort.is_propositional t = false -> is_true (no_ind_occ kn A) ->
    (forall γ, interp full w γ A ≡ D) -> field_shape q B no ->
    field_shape q (tProd na s t A (lift0 1 B))
      (arrow_occ n D hd no).

Lemma shape_read q ty no :
  #|u| = #|abstract_instance md.(ind_universes)| ->
  field_shape q ty no ->
  forall P E, exS ZFSet (fun A => A ∈ 𝕍 n ∧
    interp (restricted P) w (fun z => E (S q + z)) ty ⊂ na_F no E (cut A P)).
Proof.
  intros hu shape. induction shape as [j args ha small|ind ui ci ty rest no small h hr sh ih|
    na s t A B D hd no ht ha hD sh ih]; intros P E.
  - set (a := args_at q args E).
    set (Y := (restricted P).(g_ind)
      {| inductive_mind := kn; inductive_ind := j |} (abstract_ind_instance md) w a).
    exists Y. split.
    + exact (restricted_small P j a small).
    + intros y h. apply (restricted_fibre P j a Y hu (fun _ h => h)).
      exact (transpS (fun l => y ∈ (restricted P).(g_ind)
        {| inductive_mind := kn; inductive_ind := j |} (abstract_ind_instance md) w l)
        (args_stable q args E P ha) h).
  - destruct (ih P E) as [Y [hy sub]]. exists Y. split; [exact hy|].
    exact (external_read ind ui ci q ty rest no small h hr P E Y hy sub).
  - destruct (ih P E) as [Y [hy sub]]. exists Y. split; [exact hy|].
    set (γ := fun z => E (S q + z)).
    assert (e : interp (restricted P) w γ A ≡ D).
    { refine (trans (noocc_eq2 kn (restricted P) full w (fun _ _ _ => eqS_refl _) _ γ A ha) (hD γ)).
      apply gV_agree. }
    intros f hf. cbn [interp] in hf. rw ht in hf.
    refine (transpS (fun X => f ∈ InformativeProducts.setPi X
      (fun _ => na_F no E (cut Y P))) e _).
    apply InformativeProducts.in_setPi_iff in hf. apply InformativeProducts.in_setPi_iff. split; [exact (fstS hf)|].
    intros d hd'. apply sub. exact (transpS (fun X => _ ∈ X)
      (interp_lift0 (restricted P) w 1 B (scons d γ)) (sndS hf d hd')).
Qed.

(** A checked field description only selects assumptions, never constructor lets. *)
Definition fields_read : SProp :=
  forall i id k cd q no,
    nth_error md.(ind_bodies) i = Some id -> nth_error id.(ind_ctors) k = Some cd ->
    nest i k q = Some no ->
    forall Q : SProp,
      (forall dd, nth_error cd.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
        field_shape q dd.(decl_type) no -> Q) -> Q.

Lemma read_ih (hu : #|u| = #|abstract_instance md.(ind_universes)|)
    (read : fields_read) i id k cd P E :
  nth_error md.(ind_bodies) i = Some id -> nth_error id.(ind_ctors) k = Some cd ->
  GM.restricted_fields (g:=g) kn md u v P cd E -> nest_ih nest i k P E.
Proof.
  intros hi hk fields q no hn p hp. apply (read i id k cd q no hi hk hn).
  intros dd hq hb sem. destruct (shape_read q _ no hu sem P E) as [A [ha hsub]].
  pose proof (nest_occ_in no E (cut A P) (E q) p (cut_small _ _ ha)
    (hsub _ (fields q dd hq hb)) hp) as hy.
  apply ZFincomp in hy. exact (sndS hy).
Qed.

Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (hfresh : fresh_global kn rest)
  (bo : GM.block_ok (mk_global_env univs rest retro) g kn md)
  (hno : block_noocc kn md = false) (gok : genv_ok g)
  (hlets : forall i id, nth_error md.(ind_bodies) i = Some id ->
    Forall (fun cd => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true)
      cd.(cstr_args)) id.(ind_ctors))
  (hu : #|u| = #|abstract_instance md.(ind_universes)|).

(** A function can be declared long after its structural inductive.
    Transport just the field membership evidence along agreement on
    declarations mentioned by the inductive. The annotations need no
    extensionality hypothesis on their environment argument. *)
Context (later : genv) (names : kername -> bool)
  (agree : genv_agree names env later) (named : is_true (names kn))
  (closed : forall j id, nth_error md.(ind_bodies) j = Some id -> ind_closed names md id).

Theorem global_nested_ind (read : fields_read) P :
  rec_step_nested later kn md u v nest P ->
  forall j a x, x ∈ later.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u v a -> P j a x.
Proof.
  intros step j a x hx.
  refine (GM.rec_ind_fields univs retro kn md rest hfresh bo hno gok hlets u v P j a x hu _
    (transpS (fun A => x ∈ A) (sym (fstS (sndS agree)
      {| inductive_mind := kn; inductive_ind := j |} u v a named)) hx)).
  refine (rec_step_with_agree names env later kn md u v P
    (GM.restricted_fields (g:=g) kn md u v P) _ agree named closed _).
  - intros cd E E' e fields q dd hq hb.
    exact (transp2S (fun y A => y ∈ A) (e q)
      (interp_ext (restricted P) w dd.(decl_type) (fun z => E (S q + z))
        (fun z => E' (S q + z)) (fun z => e (S q + z))) (fields q dd hq hb)).
  - intros i id k cd pv iv bs hi hk hp hv hf E fields direct.
    exact (step i id k cd pv iv bs hi hk hp hv hf
      (mkAndS direct (read_ih hu read i id k cd P E hi hk fields))).
Qed.

(** Both relevance cases use the same induction over [block_step]. *)
Context (read : fields_read)
  (γ : nat -> ZFSet) (mfix : mfixpoint) (m : nat -> nat)
  (family : fnode -> nat) (params : fnode -> list ZFSet) (major : fnode -> ZFSet).

Theorem global_nested_block :
  branch_certificate later v γ mfix kn md u n nest m family params major ->
  nested_block later v γ mfix.
Proof.
  exact (nested_at later v γ mfix kn md u n nest m family params major (global_nested_ind read)).
Qed.

(** From the Lean checker decision to the semantic data-block certificate.
    [block_alignment] relates the viewed source to the original body. It
    does not assume the semantic branch obligation or a recursive solution. *)
Theorem lean_nested_block check_univs decl check_retro ds Γ defs inner :
  @template_recursive_guard lean_template_guard check_univs decl check_retro ds false Γ defs = true ->
  template_structural_fix_guard ds (LeanGuard.block defs) = false ->
  #|defs| = #|mfix| ->
  (forall t, fnodes later v γ mfix m t ->
    major t ∈ later.(g_ind) {| inductive_mind := kn; inductive_ind := family t |} u v (params t)) ->
  (forall k, k < #|mfix| -> FixShape.relprods (m k) (fdty mfix k)) ->
  (forall k, k < #|mfix| -> FixShape.strip_lambdas (m k) (fdbody mfix k) = Some (inner k)) ->
  block_alignment ds (LeanGuard.block defs) later kn md u v n nest γ mfix m family params major inner ->
  nested_block later v γ mfix.
Proof.
  intros accepted nonstruct len majors relevant strip typed.
  refine (global_nested_block (data_branches _ _ _ _ _ _ _ _ _ _ _ _ _ inner
    majors relevant strip _)).
  refine (guarded_branches #|Γ| ds (LeanGuard.block defs) later kn md u v n nest
    γ mfix m family params major inner _
    (lean_nested_scan check_univs decl check_retro ds Γ defs accepted nonstruct) typed).
  unfold LeanGuard.block. now rw length_map.
Qed.

Theorem lean_nested_proof_block check_univs decl check_retro ds Γ defs :
  @template_recursive_guard lean_template_guard check_univs decl check_retro ds false Γ defs = true ->
  template_structural_fix_guard ds (LeanGuard.block defs) = false ->
  #|defs| = #|mfix| ->
  (forall k e, k < #|mfix| -> proof_domain later v γ mfix m k e ->
    major (k,e) ∈ later.(g_ind) {| inductive_mind := kn; inductive_ind := family (k,e) |}
      u v (params (k,e))) ->
  (forall k, k < #|mfix| -> 0 < m k /\ FixShape.proprods (m k) (fdty mfix k)) ->
  proof_alignment ds (LeanGuard.block defs) later kn md u v n nest γ mfix m family params major ->
  nested_block later v γ mfix.
Proof.
  intros accepted nonstruct len majors prods typed.
  refine (global_nested_block (proof_branches _ _ _ _ _ _ _ _ _ _ _ _ _ majors prods _)).
  refine (guarded_proofs #|Γ| ds (LeanGuard.block defs) later kn md u v n nest
    γ mfix m family params major _
    (lean_nested_scan check_univs decl check_retro ds Γ defs accepted nonstruct) typed).
  unfold LeanGuard.block. now rw length_map.
Qed.
End Fields.
End ModelNestedGlobalF.

Module ModelNestedGlobal (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelGlobal.ModelGlobal Z C.
Include ModelNestedGlobalF Z C.
End ModelNestedGlobal.
