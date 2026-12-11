(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.Common Require Import BasicAst Universes config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICAstUtils
  PCUICAnnotationSkeleton PCUICAnnotationSkeletonLemmas PCUICNamelessDef PCUICCumulativitySpec PCUICEquality
  PCUICLiftSubst PCUICReflect PCUICSigmaCalculus PCUICInstConv PCUICCases PCUICInduction PCUICWeakeningEnv
  PCUICContextSubst PCUICInstDef
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICUnivSubst.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelPCUICLemmas.
From MetaRocq.SetModel Require ModelSyntax ModelInductive ModelInterp ModelTelescope ModelCase ModelAbsSyntax.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity.Eliminators
  Require Import PCUICEliminators PCUICUniformParameters PCUICEliminatorsCorrect.
From MetaRocq.Recursion.GuardCondition.ElimGuard
  Require Import PCUICFixElimGuard PCUICFixElimGuardCorrect PCUICFixElimGuardSemantics.
From MetaRocq.Recursion.GuardCondition.ElimGuard
  Require PCUICFixElimGuardEliminators PCUICFixElimGuardUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Conversion Require Import PCUICOnFreeVarsConv PCUICContextSelfInstantiation.
From MetaRocq.PCUIC Require Import PCUICClosedTyp PCUICOnFreeVars PCUICPrimitiveFree PCUICUnivSubstitutionTyp.
From MetaRocq.Recursion.Specification Require Import ModelGuardSpecification RecursionHelpers.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity Require Import
  PCUICSyntacticPositivitySemantics PCUICSyntacticPositivityLemmas.
Import PCUICEnvironment.

Module PCUICFixElimGuardSemanticsCorrect (Import Z : IZFU).
Include PCUICFixElimGuardSemantics.PCUICFixElimGuardSemantics Z.
Import L PCUICEnvironment.



(** A branch argument reads a recursive result only through an IH at
    an assignment satisfying the field's telescope. *)
Definition eliminator_argument_reads g v E (argument : eliminator_argument)
    (input : eliminator_input) : SProp :=
  match argument with
  | MethodArgument _ => FalseS
  | MethodHypothesis _ telescope component parameters indices scrutinee =>
    exS (list ZFSet) (fun values =>
      tsat g v (List.rev telescope) E values ∧
      input ≡ elim_input_at g v (tenv g v (List.rev telescope) E values)
        component parameters indices scrutinee)
  end.



(** A branch's informative application spine denotes its method applied
    to the argument values in that spine. The caller supplies the semantic
    correspondence for each recursive hypothesis. *)



(** A selected constructor has a tagged value or is the first constructor
    of a proposition that the model erases. *)
Lemma case_sel_guarded scrutinee k vals :
  ctor_guard k scrutinee ->
  k < #|vals| ->
  case_sel scrutinee vals ≡ nth k vals ∅.
Proof.
  intros [[encoded actual]|actual] bound.
  - exact (trans (fequal (fun value => case_sel value vals) actual)
      (case_sel_ctor k encoded vals bound)).
  - destruct k; [|destruct actual].
    destruct vals as [|first vals]; [cbn in bound; lia|].
    exact (trans (fequal (fun value => case_sel value (first :: vals)) actual)
      (case_sel_empty first vals)).
Qed.





(** A child is read by an IH of a branch selected by the scrutinee. *)
Definition eliminator_case_reads g v ind u parameters E scrutinee branches
    (input : eliminator_input) : SProp :=
  exS nat (fun k =>
    ctor_guard k scrutinee ∧
    match nth_error branches k with
    | None => FalseS
    | Some branch =>
      let fields := g.(g_branch) ind k u v parameters scrutinee in
      let branch_env := ctx_env branch.(elim_branch_depth) fields E in
      exS nat (fun position =>
        match nth_error branch.(elim_method_arguments) position with
        | None => FalseS
        | Some argument => eliminator_argument_reads g v branch_env argument input
        end)
    end).


Local Lemma sat_ctx_ass_app g v E Δ Γ :
  Forall (fun d => d.(decl_body) = None) Δ -> sat_ass g v E Δ ->
  sat_ctx g v (fun n => E (#|Δ| + n)) Γ -> sat_ctx g v E (Δ ++ Γ).
Proof.
  induction Δ as [|d Δ IH] in E |- *; cbn; [intros _ _ h; exact h|].
  intros hΔ [h1 h2] h3. inversion hΔ as [|? ? hd hΔ']; subst. rw hd in h2 |- *.
  split; [|split; [exact h2|exact ttS]]. apply IH; [exact hΔ'|exact h1|exact h3].
Qed.

Local Lemma fix_context_ass mfix : Forall (fun d => d.(decl_body) = None) (fix_context mfix).
Proof.
  unfold fix_context, mapi. apply Forall_rev.
  assert (h : forall (f : nat -> def sort term -> context_decl), (forall i d, (f i d).(decl_body) = None) ->
            forall l n, Forall (fun d => d.(decl_body) = None) (mapi_rec f l n)).
  { intros f hf l. induction l as [|d l IH]; intros n; cbn; constructor; [apply hf|apply IH]. }
  apply h. intros. reflexivity.
Qed.

Local Lemma ctx_env_after n l E i : ctx_env n l E (n + i) = E i.
Proof. unfold ctx_env. rw (proj2 (Nat.ltb_ge _ _) (Nat.le_add_r n i)). f_equal. lia. Qed.

(** After the branch declarations and the body's leading binders, the
    reversed fixpoint context supplies the selected component's value. *)

Section Premises.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (g : genv).

Lemma fix_prems_bodies Γ mfix :
  fix_prems Σ g Γ mfix ->
  forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
  forall l, #|l| = #|mfix| ->
    (forall k, k < #|mfix| -> nth k l ∅ ∈ interp g v γ (fdty mfix k)) ->
    forall k, k < #|mfix| ->
      interp g v (ctx_env #|mfix| (List.rev l) γ) (fdbody mfix k) ∈ interp g v γ (fdty mfix k).
Proof.
  intros (_ & _ & _ & hbod & _ & _) v γ hv hγ l hl hin k hk.
  unfold fdty, fdbody. destruct (nth_error mfix k) as [d|] eqn:hd; [|apply nth_error_None in hd; lia].
  destruct (All_nth_error _ _ _ _ _ hbod hd) as [[_ [_ hm]] _].
  destruct (box2_fst hm) as [h].
  assert (hE : sat_ctx g v (ctx_env #|mfix| (List.rev l) γ) (fix_context mfix ++ Γ)).
  { apply sat_ctx_ass_app.
    - exact (fix_context_ass mfix).
    - apply sat_ass_fix_context; [exact hl|]. intros k' hk'.
      have h' := hin k' hk'. unfold fdty in h'.
      destruct (nth_error mfix k') as [d'|] eqn:hd'; [|apply nth_error_None in hd'; lia].
      rw (nth_fix_tys g v γ mfix k' d' hd'). exact h'.
    - refine (sat_ctx_ext _ _ _ _ _ _ hγ). intros i. rw fix_context_length ctx_env_after. reflexivity. }
  have h' := h v _ hv hE. refine (transpS (fun X => _ ∈ X) _ h').
  cbn. rw fix_context_length. refine (trans (interp_lift0 _ _ _ _ _) _). apply interp_ext. intros i. rw ctx_env_after. reflexivity.
Qed.

Lemma fix_prems_headok Γ mfix :
  fix_prems Σ g Γ mfix ->
  forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
  forall k, k < #|mfix| -> headok g v γ (fdty mfix k).
Proof.
  intros (_ & _ & hty & _ & _ & _) v γ hv hγ k hk.
  unfold fdty. destruct (nth_error mfix k) as [d|] eqn:hd; [|apply nth_error_None in hd; lia].
  destruct (All_nth_error _ _ _ _ _ hty hd) as [_ [_ [[_ [_ [_ hk']]] _]]].
  exact (hk' v γ hv hγ).
Qed.

Lemma fix_prems_declared_type_mem Γ mfix i def :
  fix_prems Σ g Γ mfix ->
  nth_error mfix i = Some def ->
  forall v E, satisfies v (global_ext_constraints Σ) -> sat_ctx g v E Γ ->
  interp g v E def.(dtype) ∈ interp_sort v def.(dsort).
Proof.
  intros (_ & _ & types & _ & _ & _) component v E sat assignment.
  destruct (All_nth_error _ _ _ _ _ types component) as [_ [s [[_ [_ [member _]]] [agree]]]].
  cbn in agree. destruct agree as [<- _].
  exact (member v E sat assignment).
Qed.

(** Recover the typing judgments for one component from the premises
    of the fixpoint rule. *)
Lemma fix_prems_component_typing Γ mfix i def :
  fix_prems Σ g Γ mfix ->
  nth_error mfix i = Some def ->
  typing Σ Γ def.(dtype) (tSort def.(dsort)) ×
  typing Σ (Γ ,,, fix_context mfix) def.(dbody)
    (lift0 #|fix_context mfix| def.(dtype)).
Proof.
  intros (_ & _ & types & bodies & _ & _) chosen.
  destruct (All_nth_error _ _ _ _ _ types chosen) as [_ [s [[typed _] [sort]]]].
  cbn in sort. destruct sort as [<- _].
  destruct (All_nth_error _ _ _ _ _ bodies chosen) as [[body _] _].
  exact (typed, body).
Qed.

End Premises.

Lemma pair_in_dsetp_spine g v na sA sB A B γ a e :
  a ∈ interp g v γ A -> e ∈ dsetp_spine g v B (scons a γ) ->
  ⟨ a ; e ⟩ ∈ dsetp_spine g v (tProd na sA sB A B) γ.
Proof.
  intros ha he. cbn. apply ZFinunion.
  exists (repl (dsetp_spine g v B (scons a γ)) (fun e => ⟨ a ; e ⟩)).
  split.
  - apply in_repl. exists a. split; [exact ha|reflexivity].
  - apply in_repl. exists e. split; [exact he|reflexivity].
Qed.

(** Encode arguments that satisfy the product and let telescope of a type. *)
Lemma elim_tuple_arguments_intro g v ty sd Δ head rs E args :
  decompose_prod_decls ty sd = (Δ, head, rs) ->
  #|args| = context_assumptions Δ ->
  tsat g v (List.rev Δ) E args ->
  enc args ∈ dsetp_spine g v ty E.
Proof.
  induction ty in sd, Δ, head, rs, E, args |- *;
    cbn [decompose_prod_decls];
    try solve [
      intros [= <- <- <-] size _;
      destruct args; [exact empty_in_oneS|discriminate size]
    ].
  - destruct (decompose_prod_decls ty2 sB) as [[ctx result] sort] eqn:rest.
    intros [= <- <- <-] size fits.
    rewrite List.rev_app_distr in fits.
    rewrite context_assumptions_app in size.
    destruct args as [|a args]; cbn in size; [lia|].
    cbn [List.rev app tsat] in fits.
    destruct fits as [member fits].
    cbn [enc]. apply pair_in_dsetp_spine; [exact member|].
    eapply IHty2; [exact rest|lia|exact fits].
  - destruct (decompose_prod_decls ty3 sd) as [[ctx result] sort] eqn:rest.
    intros [= <- <- <-] size fits.
    rewrite List.rev_app_distr in fits.
    rewrite context_assumptions_app in size.
    cbn [List.rev app tsat] in fits.
    cbn [dsetp_spine].
    eapply IHty3; [exact rest|cbn in size; lia|exact fits].
Qed.

(** Curry every typed leaf. In a propositional product the witness is erased,
    but every codomain still needs a member at each argument. *)
Lemma cur_in_spine g v t γ F :
  headok g v γ t ->
  (∀ e ∈ dsetp_spine g v t γ,
    F e ∈ interp g v (denv g v t γ e) (dconcl t)) ->
  cur g v t γ F ∈ interp g v γ t.
Proof.
  induction t in γ, F |- *;
    try solve [cbn [dsetp_spine denv dconcl cur]; intros _ h; exact (h ∅ empty_in_oneS)];
    try solve [exact (IHt3 γ _)].
  - cbn [headok interp cur]. intros head typed.
    assert (tail : ∀ a ∈ interp g v γ t1,
        cur g v t2 (scons a γ) (fun e => F ⟨ a ; e ⟩) ∈ interp g v (scons a γ) t2).
    { intros a ha. apply IHt2; [exact (sndS (sndS head a ha))|].
      intros e he. have member := typed ⟨ a ; e ⟩
        (pair_in_dsetp_spine g v na sA sB t1 t2 γ a e ha he).
      cbn [denv dconcl] in member.
      exact (transp2S (fun a' e' =>
        F ⟨ a ; e ⟩ ∈ interp g v (denv g v t2 (scons a' γ) e') (dconcl t2))
        (pfst_pair a e) (psnd_pair a e) member). }
    destruct (Sort.is_propositional sB) eqn:prop.
    + apply empty_in_propPi. intros a ha.
      have sorted := fstS (sndS head a ha).
      rw (interp_sort_prop v _ prop) in sorted.
      have member := tail a ha.
      exact (transpS (fun x => x ∈ interp g v (scons a γ) t2)
        (in_prop_empty _ _ sorted member) member).
    + apply lam_in_pi; [|exact tail].
      intros a ha. apply lvl_product_cod; [exact prop|].
      exact (fstS (sndS head a ha)).
  - cbn [headok dsetp_spine denv dconcl cur interp].
    apply IHt3.
Qed.

Lemma cur_unc_spine g v t γ f :
  f ∈ interp g v γ t -> cur g v t γ (unc t f) ≡ f.
Proof.
  induction t in γ, f |- *;
    try solve [intros _; reflexivity]; try solve [apply IHt3].
  intros member. destruct (Sort.is_propositional sB) eqn:prop.
  - cbn [interp cur] in member |- *.  rw prop in member |- *.
    apply sym, in_oneS. exact (propPi_sub _ _ _ member).
  - rw interp_prod_rel in member; [exact prop|].
    cbn [cur]. rw prop. refine (trans _ (lam_app_eta _ _ _ _ member)).
    apply lam_ext; [reflexivity|]. intros a in_domain.
    refine (trans _ (IHt2 _ _ (app_in_pi _ _ _ _ _ member in_domain))).
    apply cur_ext_all. intros e. cbn [unc].
    exact (fequal2 (fun x y => unc t2 (app f x) y) (pfst_pair a e) (psnd_pair a e)).
Qed.

Local Lemma unc_empty_spine t e : unc t ∅ e ≡ ∅.
Proof.
  induction t in e |- *; cbn [unc]; try reflexivity; try apply IHt3.
  exact (trans (fequal (fun f => unc t2 f (psnd e)) (app_empty _)) (IHt2 _)).
Qed.

(** At an admissible tuple, a proof-valued inhabited type has a proof-valued
    residual type. An informative product with an admissible argument cannot
    contain the erased value. *)
Local Lemma spine_proof_leaf g v t γ e :
  headok g v γ t ->
  ∅ ∈ interp g v γ t ->
  interp g v γ t ⊂ oneS ->
  e ∈ dsetp_spine g v t γ ->
  interp g v (denv g v t γ e) (dconcl t) ⊂ oneS.
Proof.
  induction t in γ, e |- *;
    try solve [intros _ _ subset _; exact subset]; try solve [apply IHt3].
  intros head member _ tuple.
  apply in_dsetp_spine_prod in tuple.
  destruct tuple as [a [in_domain [tail [in_tail pair]]]].
  destruct (sym pair).
  destruct (Sort.is_propositional sB) eqn:prop.
  - cbn [interp headok] in head, member. rw prop in member.
    have sorted := fstS (sndS head a in_domain).
    rw (interp_sort_prop v _ prop) in sorted.
    have empty_tail := propPi_app _ _ _ _ member in_domain.
    have subset := IHt2 _ _ (sndS (sndS head a in_domain))
      empty_tail (fstS (ZFinpower _ _) sorted) in_tail.
    cbn [denv dconcl].
    exact (transp2S (fun x y =>
       interp g v (denv g v t2 (scons x γ) y) (dconcl t2) ⊂ oneS)
      (sym (pfst_pair a tail)) (sym (psnd_pair a tail)) subset).
  - rw interp_prod_rel in member; [exact prop|].
    destruct (empty_not_in_pi _ _ _ _ member in_domain).
Qed.

(** Reading the curried function returns the supplied typed leaf. The typing
    premise matters when a product erases its proof-valued codomain. *)
Lemma unc_cur_spine g v t γ F e :
  headok g v γ t ->
  (∀ tuple ∈ dsetp_spine g v t γ,
    F tuple ∈ interp g v (denv g v t γ tuple) (dconcl t)) ->
  e ∈ dsetp_spine g v t γ ->
  unc t (cur g v t γ F) e ≡ F e.
Proof.
  induction t in γ, F, e |- *;
    try solve [cbn [dsetp_spine cur unc]; intros _ _ tuple;
      apply in_oneS in tuple; exact (fequal F (sym tuple))];
    try solve [apply IHt3].
  intros head typed tuple.
  apply in_dsetp_spine_prod in tuple.
  destruct tuple as [a [in_domain [tail [in_tail pair]]]].
  destruct (sym pair).
  assert (tail_typed : ∀ e ∈ dsetp_spine g v t2 (scons a γ),
    F ⟨ a ; e ⟩ ∈ interp g v (denv g v t2 (scons a γ) e) (dconcl t2)).
  { intros e e_typed. have witness := typed ⟨ a ; e ⟩
      (pair_in_dsetp_spine g v na sA sB t1 t2 γ a e in_domain e_typed).
    cbn [denv dconcl] in witness.
    exact (transp2S (fun x y =>
      F ⟨ a ; e ⟩ ∈ interp g v (denv g v t2 (scons x γ) y) (dconcl t2))
      (pfst_pair a e) (psnd_pair a e) witness). }
  cbn [headok] in head.
  destruct (sndS head a in_domain) as [sorted tail_head].
  destruct (Sort.is_propositional sB) eqn:prop; cbn [unc cur]; rw prop.
  - refine (trans (fequal (fun f => unc t2 f (psnd ⟨ a ; tail ⟩)) (app_empty _)) _).
    refine (trans (unc_empty_spine _ _) _). apply sym, in_oneS.
    rw (interp_sort_prop v _ prop) in sorted.
    have empty_tail := in_prop_empty _ _ sorted (cur_in_spine _ _ _ _ _ tail_head tail_typed).
    have cur_member := cur_in_spine _ _ _ _ _ tail_head tail_typed.
    have empty_member := transpS (fun f => f ∈ interp g v (scons a γ) t2)
      empty_tail cur_member.
    exact (spine_proof_leaf _ _ _ _ _ tail_head empty_member (fstS (ZFinpower _ _) sorted) in_tail
      _ (tail_typed tail in_tail)).
  - refine (trans (fequal2 (fun x y => unc t2 (app (lam (interp g v γ t1) _) x) y)
      (pfst_pair a tail) (psnd_pair a tail)) _).
    refine (trans (fequal (fun f => unc t2 f tail) (app_lam _ _ _ in_domain)) _).
    exact (IHt2 _ _ _ tail_head tail_typed in_tail).
Qed.

Lemma cur_ext_spine g v t γ F F' :
  (∀ e ∈ dsetp_spine g v t γ, F e ≡ F' e) ->
  cur g v t γ F ≡ cur g v t γ F'.
Proof.
  induction t in γ, F, F' |- *;
    try solve [cbn [cur dsetp_spine]; intros eq; exact (eq ∅ empty_in_oneS)];
    try solve [apply IHt3].
  intros eq. cbn [cur].
  destruct (Sort.is_propositional sB); [reflexivity|].
  apply lam_ext; [reflexivity|]. intros a in_domain.
  apply IHt2. intros tuple in_tail.
  exact (eq _ (pair_in_dsetp_spine _ _ _ _ _ _ _ _ _ _ in_domain in_tail)).
Qed.

Lemma unc_funext_spine g v t γ f f' :
  f ∈ interp g v γ t -> f' ∈ interp g v γ t ->
  (∀ e ∈ dsetp_spine g v t γ, unc t f e ≡ unc t f' e) ->
  f ≡ f'.
Proof.
  intros typed typed' at_tuple.
  refine (trans (sym (cur_unc_spine _ _ _ _ _ typed))
    (trans _ (cur_unc_spine _ _ _ _ _ typed'))).
  exact (cur_ext_spine _ _ _ _ _ _ at_tuple).
Qed.




(** Evaluate the leading abstractions using the argument tuple of the type.
    Local definitions use their respective values on the type and body sides. *)
Fixpoint elim_body_at (g : genv) (v : valuation) (ty body : term)
    (E : nat -> ZFSet) (inputs : ZFSet) : ZFSet :=
  match ty, body with
  | tProd _ _ sB _ B, tLambda _ _ _ _ _ b =>
    if Sort.is_propositional sB then ∅
    else elim_body_at g v B b (scons (pfst inputs) E) (psnd inputs)
  | tLetIn _ _ _ _ B _, tLetIn _ _ value _ b _ =>
    elim_body_at g v B b (scons (interp g v E value) E) inputs
  | _, _ => unc ty (interp g v E body) inputs
  end.

(** Body membership alone justifies exposing every lambda in the tuple.
    A graph belonging to the declared product must accept each domain value,
    even when the lambda has a different cached domain. *)
Lemma unc_elim_body_at g v ty body Ety Ebody inputs :
  interp g v Ebody body ∈ interp g v Ety ty ->
  inputs ∈ dsetp_spine g v ty Ety ->
  unc ty (interp g v Ebody body) inputs ≡ elim_body_at g v ty body Ebody inputs.
Proof.
  induction ty in body, Ety, Ebody, inputs |- *;
    try (destruct body; intros; reflexivity).
  - destruct body; try (intros; reflexivity).
    intros typed fit. apply in_dsetp_spine_prod in fit.
    destruct fit as [arg [in_domain [tail [in_tail eq_pair]]]].
    destruct (sym eq_pair).
    cbn [elim_body_at unc].
    destruct (Sort.is_propositional sB) eqn:proof.
    + cbn [interp] in typed. rw proof in typed.
      have erased := fstS (in_oneS _) (propPi_sub _ _ _ typed).
      refine (trans (fequal (fun f => unc ty2 (app f _) _) erased) _).
      refine (trans (fequal (fun f => unc ty2 f _) (app_empty _)) _).
      apply unc_empty_spine.
    + rw interp_prod_rel in typed; [exact proof|].
      refine (trans (fequal2
        (fun a rest => unc ty2 (app (interp g v Ebody
          (tLambda na0 sA0 sB0 body1 body2 body3)) a) rest)
        (pfst_pair arg tail) (psnd_pair arg tail)) _).
      refine (trans _ (fequal2
        (fun a rest => elim_body_at g v ty2 body3 (scons a Ebody) rest)
        (sym (pfst_pair arg tail)) (sym (psnd_pair arg tail)))).
      have applied := app_in_pi _ _ _ _ _ typed in_domain.
      cbn [interp] in typed, applied |- *.
      destruct (Sort.is_propositional sB0) eqn:proof_lambda.
      * destruct (empty_not_in_pi _ _ _ _ typed in_domain).
      * have arg_body := lam_dom _ _ _ _ _ _ typed in_domain.
        pose proof (app_lam _ (fun a => interp g v (scons a Ebody) body3) _ arg_body) as beta.
        refine (trans (fequal (fun f => unc ty2 f tail) beta) _).
        exact (IHty2 body3 (scons arg Ety) (scons arg Ebody) tail
          (transpS (fun f => f ∈ _) beta applied) in_tail).
  - destruct body; try (intros; reflexivity).
    exact (IHty3 _ (scons (interp g v Ety ty1) Ety)
      (scons (interp g v Ebody body1) Ebody) inputs).
Qed.

Section FixSolution.
Context (g : genv) (v : valuation) (E : nat -> ZFSet) (mfix : mfixpoint).

Definition eliminator_values (recur : nat -> ZFSet -> ZFSet) : list ZFSet :=
  map (fun k => cur g v (fdty mfix k) E (recur k)) (seq 0 #|mfix|).

Lemma nth_eliminator_values recur k :
  k < #|mfix| ->
  nth k (eliminator_values recur) ∅ = cur g v (fdty mfix k) E (recur k).
Proof.
  intros bound. unfold eliminator_values.
  rw (nth_indep _ _ (cur g v (fdty mfix 0) E (recur 0)));
    [now rw length_map length_seq|].
  rw (map_nth (fun j => cur g v (fdty mfix j) E (recur j))) seq_nth;
    [exact bound|reflexivity].
Qed.

Lemma length_eliminator_values recur : #|eliminator_values recur| = #|mfix|.
Proof. now rw /eliminator_values length_map length_seq. Qed.

Definition read_eliminator_values (values : list ZFSet) (k : nat) : ZFSet -> ZFSet :=
  unc (fdty mfix k) (nth k values ∅).

Definition eliminator_values_typed (values : list ZFSet) : SProp :=
  forall k, k < #|mfix| -> nth k values ∅ ∈ interp g v E (fdty mfix k).

Context (type_headok : forall k, k < #|mfix| -> headok g v E (fdty mfix k)).

Local Lemma eliminator_values_typed_from_results recur :
  (forall k, k < #|mfix| ->
    let ty := fdty mfix k in
    forall inputs, inputs ∈ dsetp_spine g v ty E ->
    recur k inputs ∈ interp g v (denv g v ty E inputs) (dconcl ty)) ->
  eliminator_values_typed (eliminator_values recur).
Proof.
  intros results k bound. rw nth_eliminator_values; [exact bound|].
  exact (cur_in_spine _ _ _ _ _ (type_headok k bound) (results k bound)).
Qed.

Local Lemma curry_read_eliminator_values values :
  #|values| = #|mfix| -> eliminator_values_typed values ->
  eliminator_values (read_eliminator_values values) ≡ values.
Proof.
  intros count typed. apply list_eqS_nth; [rw length_eliminator_values; lia|].
  intros k bound. rw length_eliminator_values in bound.
  rw nth_eliminator_values; [exact bound|].
  exact (cur_unc_spine _ _ _ _ _ (typed k bound)).
Qed.

(** Evaluate the accepted body with the curried candidate values in its
    fixpoint context. This keeps every annotation of the actual body. *)
Definition actual_eliminator_step (k : nat) (inputs : ZFSet)
    (recur : nat -> ZFSet -> ZFSet) : ZFSet :=
  let values := eliminator_values recur in
  let body_env := ctx_env #|mfix| (List.rev values) E in
  elim_body_at g v (fdty mfix k) (fdbody mfix k) body_env inputs.

Lemma actual_eliminator_step_body values
    (count : #|values| = #|mfix|)
    (typed : eliminator_values_typed values) k inputs :
  k < #|mfix| ->
  inputs ∈ dsetp_spine g v (fdty mfix k) E ->
  nth k (fix_bods g v E mfix) (fun _ => ∅) (List.rev values) ∈ interp g v E (fdty mfix k) ->
  actual_eliminator_step k inputs (read_eliminator_values values) ≡
  unc (fdty mfix k) (nth k (fix_bods g v E mfix) (fun _ => ∅) (List.rev values)) inputs.
Proof.
  intros bound fit membership.
  unfold actual_eliminator_step.
  refine (trans (fequal (fun l =>
    elim_body_at g v (fdty mfix k) (fdbody mfix k) (ctx_env #|mfix| (List.rev l) E) inputs)
    (curry_read_eliminator_values _ count typed)) _).
  rw nth_bods in membership |- *; try exact bound.
  apply sym. exact (unc_elim_body_at _ _ _ _ _ _ _ membership fit).
Qed.

Let step := actual_eliminator_step.
Context (body_typed : forall values, #|values| = #|mfix| -> eliminator_values_typed values ->
  forall k, k < #|mfix| ->
  nth k (fix_bods g v E mfix) (fun _ => ∅) (List.rev values) ∈
  interp g v E (fdty mfix k)).
Local Lemma body_step values :
  #|values| = #|mfix| -> eliminator_values_typed values ->
  forall k inputs, k < #|mfix| -> inputs ∈ dsetp_spine g v (fdty mfix k) E ->
  unc (fdty mfix k) (nth k (fix_bods g v E mfix) (fun _ => ∅) (List.rev values)) inputs ≡
  step k inputs (read_eliminator_values values).
Proof.
  intros count typed k inputs bound fit. apply sym.
  exact (actual_eliminator_step_body values count typed k inputs bound fit
    (body_typed values count typed k bound)).
Qed.

(** If all results are proof values, full functions can still be compared
    extensionally even when the declared type is not an erased product. *)
Lemma fix_solution_from_singleton_results
    (result_subset : forall k, k < #|mfix| ->
      let ty := fdty mfix k in
      forall inputs, inputs ∈ dsetp_spine g v ty E ->
      interp g v (denv g v ty E inputs) (dconcl ty) ⊂ oneS)
    (erased_result : forall k, k < #|mfix| ->
      let ty := fdty mfix k in
      forall inputs, inputs ∈ dsetp_spine g v ty E ->
      ∅ ∈ interp g v (denv g v ty E inputs) (dconcl ty)) :
  exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v E mfix) (fix_bods g v E mfix))).
Proof.
  pose (values := eliminator_values (fun _ _ => ∅)).
  have count : #|values| = #|mfix| := length_eliminator_values _.
  assert (typed : eliminator_values_typed values).
  { intros k bound. unfold values. rw nth_eliminator_values; [exact bound|].
    exact (cur_in_spine _ _ _ _ _ (type_headok k bound) (erased_result k bound)). }
  assert (typed_unique : forall k, k < #|mfix| ->
    forall F H, F ∈ interp g v E (fdty mfix k) -> H ∈ interp g v E (fdty mfix k) -> F ≡ H).
  { intros k bound F H F_mem H_mem.
    apply (unc_funext_spine _ _ _ _ _ _ F_mem H_mem).
    intros tuple fit.
    have subset := result_subset k bound tuple fit.
    have F_empty := fstS (in_oneS _) (subset _ (unc_in_spine _ _ _ _ _ _ F_mem fit)).
    have H_empty := fstS (in_oneS _) (subset _ (unc_in_spine _ _ _ _ _ _ H_mem fit)).
    exact (trans F_empty (sym H_empty)). }
  exists values; split.
  - split; [now rw count|].
    intros k bound. rw nth_tys; [exact bound|]. split; [exact (typed k bound)|].
    exact (typed_unique k bound _ _ (typed k bound) (body_typed values count typed k bound)).
  - intros other [other_count other_solves].
    apply (eqS_nat_elim _ _ _ other_count). intros other_length.
    apply list_eqS_nth; [now rw count other_length|].
    intros k bound. rw count in bound.
    have other_mem := fstS (other_solves k bound).
    rw nth_tys in other_mem; [exact bound|].
    exact (typed_unique k bound _ _ (typed k bound) other_mem).
Qed.

(** Curry the constructor equations and compare them to the interpreted bodies. *)
Lemma fix_solution_from_eliminator_graph recur :
  (forall k, k < #|mfix| ->
    let ty := fdty mfix k in
    forall inputs, inputs ∈ dsetp_spine g v ty E ->
    recur k inputs ∈ interp g v (denv g v ty E inputs) (dconcl ty)) ->
  (forall k inputs, k < #|mfix| -> inputs ∈ dsetp_spine g v (fdty mfix k) E ->
    recur k inputs ≡ step k inputs (read_eliminator_values (eliminator_values recur))) ->
  (forall other,
    (forall k inputs, k < #|mfix| -> inputs ∈ dsetp_spine g v (fdty mfix k) E ->
      other k inputs ≡ step k inputs other) ->
    forall k inputs, k < #|mfix| -> inputs ∈ dsetp_spine g v (fdty mfix k) E ->
    other k inputs ≡ recur k inputs) ->
  exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v E mfix) (fix_bods g v E mfix))).
Proof.
  intros result equations unique.
  pose (values := eliminator_values recur).
  have count : #|values| = #|mfix| := length_eliminator_values recur.
  have typed : eliminator_values_typed values := eliminator_values_typed_from_results _ result.
  exists values. split.
  - split; [now rw count|].
    intros k bound. rw nth_tys; [exact bound|]. split; [exact (typed k bound)|].
    unfold values at 1. rw nth_eliminator_values; [exact bound|].
    pose (body := nth k (fix_bods g v E mfix) (fun _ => ∅) (List.rev values)).
    refine (trans _ (cur_unc_spine g v _ E body (body_typed _ count typed k bound))).
    apply cur_ext_spine.
    intros inputs fits. exact (trans (equations k inputs bound fits)
      (sym (body_step values count typed k inputs bound fits))).
  - intros other [other_count other_solves].
    apply (eqS_nat_elim _ _ _ other_count). intros other_length.
    assert (other_typed : eliminator_values_typed other).
    { intros k bound. rw -nth_tys; [exact bound|].
      exact (fstS (other_solves k bound)). }
    refine (trans _ (curry_read_eliminator_values other other_length other_typed)).
    apply list_eqS_nth; [now rw !length_eliminator_values|].
    intros k bound. rw count in bound.
    unfold values. rw !nth_eliminator_values; try exact bound.
    apply cur_ext_spine.
    intros inputs fits. apply sym. refine (unique _ _ k inputs bound fits).
    intros j args member args_fit. unfold read_eliminator_values at 1.
    refine (trans (fequal (fun f => unc (fdty mfix j) f args)
      (sndS (other_solves j member))) _).
    exact (body_step other other_length other_typed j args member args_fit).
Qed.

Let valid_tuple (node : nat * ZFSet) : SProp :=
  if node.1 <? #|mfix| then node.2 ∈ dsetp_spine g v (fdty mfix node.1) E else FalseS.
Let return_type (node : nat * ZFSet) : ZFSet :=
  let ty := fdty mfix node.1 in
  interp g v (denv g v ty E node.2) (dconcl ty).

Local Lemma valid_tuple_intro k inputs :
  k < #|mfix| -> inputs ∈ dsetp_spine g v (fdty mfix k) E -> valid_tuple (k, inputs).
Proof.
  intros bound fit. unfold valid_tuple. cbn. now rw (proj2 (Nat.ltb_lt _ _) bound).
Qed.

(** Induction over the interpreted constructor fields produces a solution
    of the simultaneous fixpoint equations. *)
Lemma fix_solution_from_constructor_step (child : nat * ZFSet -> nat * ZFSet -> SProp)
    (induction_on_tuples : forall P : nat * ZFSet -> SProp,
      (forall node, valid_tuple node -> (forall c, child c node -> P c) -> P node) ->
      forall node, valid_tuple node -> P node)
    (child_valid : forall node c, valid_tuple node -> child c node -> valid_tuple c)
    (step_typed : forall node recur, valid_tuple node ->
      (forall c, child c node -> recur c ∈ return_type c) ->
      step node.1 node.2 (fun k inputs => recur (k, inputs)) ∈ return_type node)
    (step_local : forall node recur recur', valid_tuple node ->
      (forall c, child c node -> recur c ∈ return_type c) ->
      (forall c, child c node -> recur c ≡ recur' c) ->
      step node.1 node.2 (fun k inputs => recur (k, inputs)) ≡
      step node.1 node.2 (fun k inputs => recur' (k, inputs))) :
  exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v E mfix) (fix_bods g v E mfix))).
Proof.
  pose (H := fun node recur => step (fst node) (snd node) (fun k e => recur (k, e))).
  pose (inv := fun node x => x ∈ return_type node).
  pose (V := rval valid_tuple child H).
  assert (V_mem : forall node, valid_tuple node -> inv node (V node)).
  { intros node fit. exact (rval_in valid_tuple child induction_on_tuples H inv step_typed step_local
      inv step_typed node fit). }
  assert (reads_V : forall k inputs, k < #|mfix| ->
    inputs ∈ dsetp_spine g v (fdty mfix k) E -> V (k, inputs) ∈ return_type (k, inputs)).
  { intros k inputs bound fit. exact (V_mem _ (valid_tuple_intro _ _ bound fit)). }
  apply (fix_solution_from_eliminator_graph (fun k inputs => V (k, inputs))).
  - cbn zeta. intros k bound inputs fit. exact (reads_V k inputs bound fit).
  - intros k inputs bound fit.
    have node := valid_tuple_intro _ _ bound fit.
    refine (trans (rval_eq valid_tuple child induction_on_tuples H inv step_typed step_local _ node) _).
    apply (step_local (k, inputs) V (fun c =>
      read_eliminator_values (eliminator_values (fun j args => V (j, args))) c.1 c.2));
      [exact node| |].
    + intros c smaller. exact (V_mem _ (child_valid _ _ node smaller)).
    + intros [j args] smaller.
      have arg_fit := child_valid _ _ node smaller.
      unfold valid_tuple in arg_fit. cbn [fst snd] in arg_fit |- *.
      destruct (Nat.ltb_spec j #|mfix|) as [in_fix|outside]; [|destruct arg_fit].
      unfold read_eliminator_values.
      rw nth_eliminator_values; [exact in_fix|].
      apply sym. exact (unc_cur_spine _ _ _ _ _ _ (type_headok j in_fix)
        (fun e e_fit => reads_V j e in_fix e_fit) arg_fit).
  - intros other solves k inputs bound fit.
    refine (rval_unique valid_tuple child induction_on_tuples H inv step_typed step_local
      (fun node => other node.1 node.2) _ (k, inputs) (valid_tuple_intro _ _ bound fit)).
    intros [j args]. unfold valid_tuple. cbn [fst snd].
    destruct (Nat.ltb_spec j #|mfix|) as [in_fix|outside]; [|contradiction].
    exact (solves j args in_fix).
Qed.

End FixSolution.




End PCUICFixElimGuardSemanticsCorrect.

Section ActualEliminatorTyping.
Context {cf : checker_flags} {gc : GuardChecker}.

(** Skip outer conversions while retaining the annotations of the typed
    lambda. In particular its codomain is the codomain of the actual node. *)
Lemma elim_lambda_typing_inv Σ Γ t T :
  typing Σ Γ t T ->
  forall na sA sB A B b,
    t = tLambda na sA sB A B b ->
    lift_typing typing Σ Γ (j_vass_s na A sA) ×
    typing Σ (Γ ,, vass na sA A) B (tSort sB) ×
    typing Σ (Γ ,, vass na sA A) b B.
Proof.
  induction 1; intros * shape; try discriminate.
  - inversion shape; subst; eauto 8.
  - eauto.
Qed.

(** The actual let value and declaration occur in the local context of its
    body. This statement does not substitute the let away. *)
Lemma elim_let_typing_inv Σ Γ t T :
  typing Σ Γ t T ->
  forall na s value A b B,
    t = tLetIn na s value A b B ->
    ∑ sB, lift_typing typing Σ Γ
      (Judge (Some value) A (Some s) (Some na.(binder_relevance))) ×
    typing Σ (Γ ,, vdef na s value A) B (tSort sB) ×
    typing Σ (Γ ,, vdef na s value A) b B.
Proof.
  induction 1; intros * shape; try discriminate.
  - inversion shape; subst; eauto 8.
  - eauto.
Qed.


(** A prefix of the actual body's binders. Lists of branch or predicate
    declarations belong to the case node and are not peeled. *)
Inductive elim_body_prefix : term -> context -> term -> Type :=
| ebp_case ci p scrutinee branches :
    elim_body_prefix (tCase ci p scrutinee branches) []
      (tCase ci p scrutinee branches)
| ebp_lambda na sA sB A B b Δ core :
    elim_body_prefix b Δ core ->
    elim_body_prefix (tLambda na sA sB A B b) (Δ ++ [vass na sA A]) core
| ebp_let na s value A b B Δ core :
    elim_body_prefix b Δ core ->
    elim_body_prefix (tLetIn na s value A b B) (Δ ++ [vdef na s value A]) core.

Lemma elim_body_prefix_typing Σ Γ body T Δ core :
  elim_body_prefix body Δ core ->
  typing Σ Γ body T ->
  ∑ core_type, typing Σ (Γ ,,, Δ) core core_type.
Proof.
  intros prefix. induction prefix in Γ, T |- *; intros typed.
  - exists T. exact typed.
  - destruct (elim_lambda_typing_inv _ _ _ _ typed _ _ _ _ _ _ eq_refl)
      as [_ [_ typed_body]].
    specialize (IHprefix _ _ typed_body). unfold app_context, snoc in *. now rw -app_assoc.
  - destruct (elim_let_typing_inv _ _ _ _ typed _ _ _ _ _ _ eq_refl)
      as [_ [_ [_ typed_body]]].
    specialize (IHprefix _ _ typed_body). unfold app_context, snoc in *. now rw -app_assoc.
Qed.

(** Extract the exact case rule premises from the annotated node even
    when the case is subsequently assigned a convertible type. *)
Record elim_case_evidence (Σ : global_env_ext) (Γ : context) ci p scrutinee branches := {
  elim_case_block : mutual_inductive_body;
  elim_case_component : one_inductive_body;
  elim_case_indices : list term;
  elim_case_sort : sort;
  elim_case_declared : declared_inductive Σ ci.(ci_ind)
    elim_case_block elim_case_component;
  elim_case_predicate :
    typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) elim_case_block elim_case_component p)
      p.(preturn) (tSort elim_case_sort);
  elim_case_scrutinee :
    typing Σ Γ scrutinee (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ elim_case_indices));
  elim_case_side_conditions :
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing
      Σ Γ ci p elim_case_sort elim_case_block elim_case_component
      elim_case_indices (case_predicate_context ci.(ci_ind) elim_case_block elim_case_component p);
  elim_case_branch_typing :
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing
      Σ Γ ci p elim_case_sort elim_case_block elim_case_component
      (case_motive (case_predicate_context ci.(ci_ind) elim_case_block elim_case_component p) p)
      branches;
  elim_case_result_sort :
    typing Σ Γ
      (case_type (case_predicate_context ci.(ci_ind) elim_case_block elim_case_component p)
        p elim_case_indices scrutinee) (tSort elim_case_sort)
}.

Lemma elim_case_typing_inv Σ Γ t T :
  typing Σ Γ t T ->
  forall ci p scrutinee branches,
    t = tCase ci p scrutinee branches ->
    elim_case_evidence Σ Γ ci p scrutinee branches.
Proof.
  induction 1; intros * shape; try discriminate.
  - inversion shape; subst. unshelve econstructor; eassumption.
  - eauto.
Qed.


End ActualEliminatorTyping.

(** The declaration and universe of the leading case are retained by the
    guard view, even though its actual result sort is erased there. *)
Fixpoint elim_case_focus (body : term) : option (case_info * Instance.t) :=
  match body with
  | tLambda _ _ _ _ _ b | tLetIn _ _ _ _ b _ => elim_case_focus b
  | tCase ci p _ _ => Some (ci, p.(puinst))
  | _ => None
  end.

Lemma elim_case_focus_skeleton body :
  elim_case_focus (PCUICNamelessDef.nl (annotation_skeleton body)) = elim_case_focus body.
Proof. induction body; cbn; auto. Qed.

Lemma elim_case_focus_close Δ T s body :
  elim_case_focus (it_mkLambda_or_LetIn Δ T s body) = elim_case_focus body.
Proof.
  induction Δ as [|[na [value|] A sA] Δ ih] in T, s, body |- *; cbn; [reflexivity|..].
  all: now rw ih.
Qed.

Lemma elim_case_focus_make_case kn mib i idecl u s uniform nonuniform nctors shared Γ data :
  make_case kn u mib s i idecl uniform nonuniform nctors shared Γ = Some data ->
  elim_case_focus data.(generated_value) =
    Some ({| ci_ind := mkInd kn i; ci_npar := mib.(ind_npars);
              ci_relevance := relevance_of_sort s |}, u).
Proof.
  unfold make_case. intro generated.
  match type of generated with
  | context [make_pred ?ctx ?pos ?pars ?inds ?value] =>
    destruct (make_pred ctx pos pars inds value) as [pred_return|]; [|discriminate]
  end.
  match type of generated with
  | context [map_option_out ?choices] =>
    destruct (map_option_out choices) as [branches|]; [|discriminate]
  end.
  match type of generated with
  | context [make_pred ?ctx ?pos ?pars ?inds ?value] =>
    destruct (make_pred ctx pos pars inds value) as [result|]; [|discriminate]
  end.
  now injection generated as <-.
Qed.

Lemma elim_case_focus_generated kn mib u s defs i def :
  gen_elim_block mib kn u s = Some defs ->
  nth_error defs i = Some def ->
  elim_case_focus def.(dbody) =
    Some ({| ci_ind := mkInd kn i; ci_npar := mib.(ind_npars);
              ci_relevance := relevance_of_sort s |}, u).
Proof.
  unfold gen_elim_block.
  destruct (get_params_sep _ _ _) as [uniform nonuniform].
  destruct (make_ctor_context _ _ _ _ _ _ _ _ _ _) as [methods|]; [|discriminate].
  destruct (map_option_out _) as [types|]; [|discriminate].
  intros generated at_def.
  destruct (nth_map_option_out _ _ _ _ _ generated at_def)
    as [component [_ built]].
  cbn beta zeta in built.
  match type of built with context [nth_error ?signatures i] =>
    destruct (nth_error signatures i)
  end; [|discriminate built].
  match type of built with
  | context [make_case ?kn ?u ?mib ?s ?i ?component ?uniform ?nonuniform ?nmethods ?shared ?ctx] =>
    destruct (make_case kn u mib s i component uniform nonuniform nmethods shared ctx)
      as [data|] eqn:made
  end; [|discriminate built].
  injection built as <-. cbn [dbody close_lambdas].
  rw !elim_case_focus_close.
  eapply elim_case_focus_make_case; eassumption.
Qed.

Lemma elim_case_focus_view body ci u :
  elim_case_focus body = Some (ci, u) ->
  ∑ Δ p scrutinee branches,
    elim_body_prefix body Δ (tCase ci p scrutinee branches) × p.(puinst) = u.
Proof.
  induction body; cbn; try discriminate.
  - intros found. destruct (IHbody3 found) as [Δ [p [c [branches [prefix instance_eq]]]]].
    repeat eexists; [now constructor|exact instance_eq].
  - intros found. destruct (IHbody3 found) as [Δ [p [c [branches [prefix instance_eq]]]]].
    repeat eexists; [now constructor|exact instance_eq].
  - intros [= <- <-]. repeat eexists. constructor.
Qed.

Section TypedLeadingCase.
Context {cf : checker_flags} {gc : GuardChecker}.

Lemma elim_case_focus_typing Σ Γ body T ci u :
  typing Σ Γ body T ->
  elim_case_focus body = Some (ci, u) ->
  ∑ Δ p scrutinee branches,
    elim_body_prefix body Δ (tCase ci p scrutinee branches) ×
    p.(puinst) = u × elim_case_evidence Σ (Γ ,,, Δ) ci p scrutinee branches.
Proof.
  intros typed found.
  destruct (elim_case_focus_view _ _ _ found) as [Δ [p [c [branches [prefix instance_eq]]]]].
  destruct (elim_body_prefix_typing _ _ _ _ _ _ prefix typed) as [core_type core_typed].
  exists Δ, p, c, branches. split; [exact prefix|]. split; [exact instance_eq|].
  exact (elim_case_typing_inv _ _ _ _ core_typed _ _ _ _ eq_refl).
Qed.

End TypedLeadingCase.

(** A selected actual definition has the same retained type and body as
    the corresponding generated definition. Keep the actual annotations
    for later use by typing and the model. *)
Lemma retained_eliminator_definition_at defs canonical i def :
  PCUICNamelessDef.nl (annotation_skeleton (tFix defs 0)) =
    PCUICNamelessDef.nl (annotation_skeleton (tFix canonical 0)) ->
  nth_error defs i = Some def ->
  ∑ canonical_def,
    nth_error canonical i = Some canonical_def ×
    def.(rarg) = canonical_def.(rarg) ×
    PCUICNamelessDef.nl (annotation_skeleton def.(dtype)) =
      PCUICNamelessDef.nl (annotation_skeleton canonical_def.(dtype)) ×
    PCUICNamelessDef.nl (annotation_skeleton def.(dbody)) =
      PCUICNamelessDef.nl (annotation_skeleton canonical_def.(dbody)).
Proof.
  intros accepted_eq at_def.
  change (tFix (map (map_def_anon PCUICNamelessDef.nl PCUICNamelessDef.nl) (map skeleton_def defs)) 0 =
          tFix (map (map_def_anon PCUICNamelessDef.nl PCUICNamelessDef.nl) (map skeleton_def canonical)) 0) in accepted_eq.
  injection accepted_eq as accepted_eq.
  pose proof (f_equal (fun l => nth_error l i) accepted_eq) as selected.
  rw !nth_error_map at_def in selected.
  destruct (nth_error canonical i) as [canonical_def|] eqn:canonical_at;
    [|discriminate].
  injection selected as name_eq type_eq body_eq rarg_eq.
  exists canonical_def.
  exact (eq_refl, (rarg_eq, (type_eq, body_eq))).
Qed.

Lemma accepted_eliminator_block_layout (Σ : global_env_ext) Γ defs :
  check_fix Σ Γ defs ->
  ∑ kn mib u, ∑ s : sort, ∑ canonical,
    lookup_env Σ.1 kn = Some (InductiveDecl mib) ×
    gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ×
    #|defs| = #|canonical| ×
    (forall i def, nth_error defs i = Some def ->
      ∑ canonical_def,
        nth_error canonical i = Some canonical_def ×
        def.(rarg) = canonical_def.(rarg) ×
        PCUICNamelessDef.nl (annotation_skeleton def.(dtype)) =
          PCUICNamelessDef.nl (annotation_skeleton canonical_def.(dtype)) ×
        PCUICNamelessDef.nl (annotation_skeleton def.(dbody)) =
          PCUICNamelessDef.nl (annotation_skeleton canonical_def.(dbody))).
Proof.
  intros guarded.
  destruct (check_fix_generated_layout _ _ _ guarded)
    as [kn [mib [u [s [canonical [declared [generated accepted_eq]]]]]]].
  exists kn, mib, u, s, canonical.
  split; [exact declared|]. split; [exact generated|]. split.
  { change (tFix (map (map_def_anon nl nl) (map skeleton_def defs)) 0 =
            tFix (map (map_def_anon nl nl) (map skeleton_def canonical)) 0) in accepted_eq.
    injection accepted_eq as blocks.
    apply (f_equal (@length _)) in blocks. now rw !length_map in blocks. }
  intros i def chosen.
  exact (retained_eliminator_definition_at defs canonical i def accepted_eq chosen).
Qed.

Lemma accepted_eliminator_definition_view (Σ : global_env_ext) Γ defs i def :
  check_fix Σ Γ defs ->
  nth_error defs i = Some def ->
  ∑ kn mib u, ∑ s : sort, ∑ canonical canonical_def,
    lookup_env Σ.1 kn = Some (InductiveDecl mib) ×
    gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ×
    nth_error canonical i = Some canonical_def ×
    def.(rarg) = canonical_def.(rarg) ×
    PCUICNamelessDef.nl (annotation_skeleton def.(dtype)) = PCUICNamelessDef.nl (annotation_skeleton canonical_def.(dtype)) ×
    PCUICNamelessDef.nl (annotation_skeleton def.(dbody)) = PCUICNamelessDef.nl (annotation_skeleton canonical_def.(dbody)).
Proof.
  intros guarded at_def.
  destruct (accepted_eliminator_block_layout _ _ _ guarded)
    as [kn [mib [u [s [canonical [declared [generated [_ view]]]]]]]].
  destruct (view i def at_def) as [canonical_def selected].
  exists kn, mib, u, s, canonical, canonical_def.
  exact (declared, (generated, selected)).
Qed.

(** The actual body of each accepted definition has the case metadata
    of the corresponding generated component, in declaration order. *)
Lemma eliminator_case_focus_from_layout kn mib u (s : sort) canonical i canonical_def (def : BasicAst.def sort term) :
  gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  PCUICNamelessDef.nl (annotation_skeleton def.(dbody)) =
    PCUICNamelessDef.nl (annotation_skeleton canonical_def.(dbody)) ->
  elim_case_focus def.(dbody) =
    Some ({| ci_ind := mkInd kn i; ci_npar := mib.(ind_npars);
              ci_relevance := relevance_of_sort s |}, u).
Proof.
  intros generated canonical_at body_eq.
  apply (f_equal elim_case_focus) in body_eq.
  rw !elim_case_focus_skeleton in body_eq.
  rw body_eq.
  exact (elim_case_focus_generated _ _ _ _ _ _ _ generated canonical_at).
Qed.


Section AcceptedTypedBody.
Context {cf : checker_flags}.


End AcceptedTypedBody.



Module ConstructorSemantics (Import Z : IZFU) (C : ChoiceOp Z).
Module Graph := PCUICFixElimGuardSemanticsCorrect Z.
Include PCUICFixElimGuardSemantics.PCUICFixElimGuardSemantics Z.
Module Contract := ModelGuardSpecification.GuardModelSpecification Z C.
Module Pos := Contract.Positivity.
Module Pure := PCUICSyntacticPositivitySemantics.PCUICSyntacticPositivitySemantics Z.
Module Gen := PCUICEliminators.
Import L PCUICEnvironment.


(** Read the assumptions in a semantic tuple from outermost to innermost. *)
Fixpoint elim_tuple_arguments (ty : term) (tuple : ZFSet) : list ZFSet :=
  match ty with
  | tProd _ _ _ _ B => pfst tuple :: elim_tuple_arguments B (psnd tuple)
  | tLetIn _ _ _ _ B _ => elim_tuple_arguments B tuple
  | _ => []
  end.

Lemma elim_tuple_arguments_length ty s Δ head result_sort tuple :
  decompose_prod_decls ty s = (Δ, head, result_sort) ->
  #|elim_tuple_arguments ty tuple| = context_assumptions Δ.
Proof.
  induction ty in s, Δ, head, result_sort, tuple |- *;
    cbn [elim_tuple_arguments decompose_prod_decls]; try solve [intros [= <- <- <-]; reflexivity].
  - destruct (decompose_prod_decls ty2 sB) as [[ctx result] sort] eqn:rest.
    intros [= <- <- <-]. cbn [length]. rw context_assumptions_app.
    cbn. rw (IHty2 _ _ _ _ _ rest). lia.
  - destruct (decompose_prod_decls ty3 s) as [[ctx result] sort] eqn:rest.
    intros [= <- <- <-]. rw context_assumptions_app.
    cbn. rw Nat.add_0_r.
    exact (IHty3 _ _ _ _ _ rest).
Qed.

(** The decoded arguments fit the telescope. Re-encoding them recovers the
    tuple, and they assign the same values to the telescope's declarations. *)
Lemma elim_tuple_arguments_fit g v ty s Δ head result_sort E tuple :
  decompose_prod_decls ty s = (Δ, head, result_sort) ->
  tuple ∈ dsetp_spine g v ty E ->
  let args := elim_tuple_arguments ty tuple in
  tsat g v (List.rev Δ) E args ∧
  enc args ≡ tuple ∧
  (forall i, tenv g v (List.rev Δ) E args i ≡ denv g v ty E tuple i).
Proof.
  induction ty in s, Δ, head, result_sort, E, tuple |- *;
    cbn [decompose_prod_decls elim_tuple_arguments denv];
    try solve [
      intros [= <- <- <-] fit; cbn [dsetp_spine] in fit; split; [exact ttS|split];
      [exact (sym (fstS (in_oneS tuple) fit))|intros; reflexivity]
    ].
  - destruct (decompose_prod_decls ty2 sB) as [[ctx result] sort] eqn:rest.
    intros [= <- <- <-] fit.
    apply in_dsetp_spine_prod in fit.
    destruct fit as [a [in_domain [tail [in_tail pair]]]].
    destruct (sym pair).
    destruct (IHty2 _ _ _ _ (scons a E) tail rest in_tail)
      as [args_fit [tuple_eq env_eq]].
    rw List.rev_app_distr. cbn [List.rev app].
    refine (transp2S (fun a' e =>
      tsat g v (vass na sA ty1 :: List.rev ctx) E (a' :: elim_tuple_arguments ty2 e) ∧
      enc (a' :: elim_tuple_arguments ty2 e) ≡ ⟨ a ; tail ⟩ ∧
      (forall i, tenv g v (vass na sA ty1 :: List.rev ctx) E (a' :: elim_tuple_arguments ty2 e) i ≡
        denv g v ty2 (scons a' E) e i))
      (sym (pfst_pair a tail)) (sym (psnd_pair a tail)) _).
    split; [exact (mkAndS in_domain args_fit)|split; [|exact env_eq]].
    cbn [enc]. exact (fequal (fun e => ⟨ a ; e ⟩) tuple_eq).
  - destruct (decompose_prod_decls ty3 s) as [[ctx result] sort] eqn:rest.
    intros [= <- <- <-] fit.
    rw List.rev_app_distr. cbn [List.rev app tsat tenv].
    exact (IHty3 _ _ _ _ (scons (interp g v E ty1) E) tuple rest fit).
Qed.

(** The last assumption gives the scrutinee and its carrier. The carrier
    arguments are read in the assignment before introducing the scrutinee. *)
Lemma elim_tuple_scrutinee_carrier g v ty sd prefix na sA ind u args
    result result_sort E tuple :
  decompose_prod_decls ty sd =
    (vass na sA (tInd ind u args) :: prefix, result, result_sort) ->
  tuple ∈ dsetp_spine g v ty E ->
  let e := denv g v ty E tuple in
  e 0 ∈ g.(g_ind) ind u v (map (interp g v (fun i => e (S i))) args).
Proof.
  intros view fits. cbn zeta.
  destruct (elim_tuple_arguments_fit _ _ _ _ _ _ _ _ _ view fits) as [typed [tuple_eq env_eq]].
  set (d := vass na sA (tInd ind u args)) in *.
  set (T := List.rev (d :: prefix)) in *.
  assert (field : nth_error T #|prefix| = Some d).
  { have bound : #|List.rev prefix| <= #|prefix| by (rw List.length_rev; apply Nat.le_refl).
    change (nth_error (List.rev prefix ++ [d]) #|prefix| = Some d).
    now rw (nth_error_app_ge _ _ _ bound) List.length_rev Nat.sub_diag. }
  have member := tsat_nth _ _ _ _ _ _ _ typed field eq_refl.
  have size : #|T| = S #|prefix| by (unfold T; now rw List.length_rev).
  rw size in member.
  replace (S #|prefix| - S #|prefix|) with 0 in member by lia.
  replace (S #|prefix| - #|prefix|) with 1 in member by lia.
  refine (transpS (fun x => x ∈ _) (env_eq 0) _).
  refine (transpS (fun A => _ ∈ A) _ member).
  unfold d. cbn [vass decl_type interp]. apply fequal.
  apply map_eqS, Forall_All, Forall_forall.
  intros arg _. constructor. apply interp_ext. intros i. exact (env_eq (S i)).
Qed.





(** The declared constructor-field value has its declared type in the
    environment of the earlier fields. *)
Lemma elim_ctor_field_member g v mib ctor params fields q field :
  nth_error ctor.(cstr_args) q = Some field ->
  field.(decl_body) = None ->
  tsat g v (ctel ctor) (penv g v mib params) fields ->
  let E := tenv g v (ctel ctor) (penv g v mib params) fields in
  E q ∈ interp g v (fun i => E (S q + i)) field.(decl_type).
Proof.
  intros found assumption fields_typed. cbn zeta.
  have q_bound := nth_error_Some_length found.
  have at_rev : nth_error (ctel ctor) (#|ctor.(cstr_args)| - S q) = Some field.
  { unfold ctel. now rw -nth_error_rev. }
  have typed := tsat_nth g v _ _ _ _ _ fields_typed at_rev assumption.
  unfold ctel in typed. rw List.length_rev in typed.
  now replace (#|ctor.(cstr_args)| - S (#|ctor.(cstr_args)| - S q)) with q in typed by lia;
  replace (#|ctor.(cstr_args)| - (#|ctor.(cstr_args)| - S q)) with (S q) in typed by lia.
Qed.

Lemma elim_recursive_head_instance kn abs field ind u args :
  recursive_head_instance kn abs field ->
  dconcl field = tInd ind u args ->
  ind.(inductive_mind) = kn ->
  u = abs.
Proof.
  induction field; cbn [recursive_head_instance dconcl]; try discriminate.
  - exact IHfield2.
  - exact IHfield3.
  - intros valid [= <- <- <-] same. apply valid. now rw same eqb_refl.
Qed.

(** Evaluate a recursive field at a well-typed argument tuple. Its value has
    membership in the original carrier at the eliminator's universe instance. *)
Lemma elim_recursive_field_ih g kn mib u v P ctor E q field ind head_args tuple :
  genv_ok g ->
  #|u| = #|abstract_instance mib.(ind_universes)| ->
  Pure.rec_ih_spine g kn u v (subst_instance_valuation u v) P ctor E ->
  nth_error ctor.(cstr_args) q = Some field ->
  field.(decl_body) = None ->
  dconcl field.(decl_type) = tInd ind (abstract_ind_instance mib) head_args ->
  ind.(inductive_mind) = kn ->
  let w := subst_instance_valuation u v in
  let field_env := fun i => E (S q + i) in
  E q ∈ interp g w field_env field.(decl_type) ->
  tuple ∈ dsetp_spine g w field.(decl_type) field_env ->
  let args := map (interp g w (denv g w field.(decl_type) field_env tuple)) head_args in
  let child_value := unc field.(decl_type) (E q) tuple in
  child_value ∈ g.(g_ind) ind u v args ∧ P ind.(inductive_ind) args child_value.
Proof.
  intros [_ [carrier _]] instance_length ihs found assumption head same.
  cbn zeta. intros field_typed tuple_typed.
  have value_typed := unc_in_spine _ _ _ _ _ _ field_typed tuple_typed.
  rw head in value_typed. cbn [interp] in value_typed.
  assert (same_instance :
    inst_agree (abstract_ind_instance mib) u (subst_instance_valuation u v) v).
  { pose proof (Contract.inst_agree_abstract u mib.(ind_universes) v instance_length) as [mono levels].
    split; [exact mono|]. intros i.
    specialize (levels i). change
      (val v (nth i (subst_instance u (abstract_ind_instance mib)) Universe.zero) =
       val v (nth i u Universe.zero)) in levels.
    now rw nth_subst_instance_val in levels. }
  have member := transpS (fun X => _ ∈ X)
    (carrier ind _ _ _ _ _ same_instance) value_typed.
  split; [exact member|].
  exact (ihs q field ind (abstract_ind_instance mib) head_args found assumption head same
    tuple tuple_typed member).
Qed.

(** To interpret the selected branch, recover the constructor arguments and
    their fitted indices from membership in an eliminable inductive. *)
Lemma elim_node_constructor {cf : checker_flags} operations Σ g
    (environment : Pos.inductive_environment operations Σ g)
    ind mib idecl u v params indices x :
  declared_inductive Σ ind mib idecl ->
  ind_informative idecl ->
  #|params| = mib.(ind_npars) ->
  x ∈ g.(g_ind) ind u v (params ++ indices) ->
  ModelSets.Box (tsat g (subst_instance_valuation u v) (ptel mib) junk params ∧
    is_ctor_val g (subst_instance_valuation u v) mib idecl params indices x).
Proof.
  intros declared informative param_count member.
  destruct (Pos.ind_env_sub operations _ _ environment ind mib idecl u v _ x
    declared informative member) as [fit].
  constructor. destruct fit as [[enough params_fit] [in_carrier projections]]. split.
  - now rw (firstn_app_left _ _ _ (sym_eq param_count)) in params_fit.
  - exact (ind_sem_elim _ _ _ _ _ _ _ _ param_count in_carrier).
Qed.

(** The constructor decoder gives exactly the values of the branch's local
    declarations. For singleton elimination from a proposition the fields
    are erased, as supplied by the existing inductive model contract. *)
Lemma elim_branch_fields {cf : checker_flags} operations Σ g
    (environment : Pos.inductive_environment operations Σ g)
    ind mib idecl k ctor u v params fields :
  declared_inductive Σ ind mib idecl ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  #|fields| = context_assumptions ctor.(cstr_args) ->
  (Sort.is_propositional idecl.(ind_sort) -> all_in (fun x => x ≡ ∅) fields) ->
  let w := subst_instance_valuation u v in
  g.(g_branch) ind k u v params (ctor_val idecl k fields) ≡
  map (tenv g w (ctel ctor) (penv g w mib params) fields)
    (seq 0 #|ctor.(cstr_args)|).
Proof.
  intros declared ctor_at field_count erased. cbn zeta.
  destruct (Pos.ind_env_branch operations _ _ environment ind k mib idecl u v
    params (ctor_val idecl k fields) declared) as [decoded].
  refine (trans decoded _).
  change (branch_sem g mib idecl k u v params (ctor_val idecl k fields) ≡
    map (tenv g (subst_instance_valuation u v) (ctel ctor)
      (penv g (subst_instance_valuation u v) mib params) fields)
      (seq 0 #|ctor.(cstr_args)|)).
  unfold branch_sem. rw ctor_at.
  assert (field_values :
    branch_bs idecl (context_assumptions ctor.(cstr_args)) (ctor_val idecl k fields) ≡ fields).
  { rewrite <- field_count. destruct (Sort.is_propositional idecl.(ind_sort)) eqn:prop.
    - unfold branch_bs. rw prop.
      exact (Contract.all_empty_repeat fields _ eq_refl (erased eq_refl)).
    - exact (dec_ctor_val _ _ _ prop). }
  exact (fequal (fun bs => map (tenv g (subst_instance_valuation u v) (ctel ctor)
     (penv g (subst_instance_valuation u v) mib params) bs) (seq 0 #|ctor.(cstr_args)|)) field_values).
Qed.


(** The selected branch decoder reads the semantic constructor telescope
    at each declaration, including let-bound declarations. *)



(** A recursive structural field is read in the branch context before the
    surrounding fixpoint environment. *)



Section ConstructorUniqueness.
Context {cf : checker_flags} (operations : Pos.InductiveModelOperations)
  (Σ : global_env) (g : genv) (environment : Pos.inductive_environment operations Σ g)
  (target : sort) (informative_target : Sort.is_propositional target = false).

(** Two fitting constructor witnesses for an informative elimination have
    equal constructor numbers and equal argument values. For a Type-valued
    scrutinee this follows from its encoding. For a proof scrutinee it follows
    from singleton elimination and erasure of the fields. *)
Lemma elim_fitting_constructor_unique ind mib idecl u v params indices
    k k' ctor ctor' fields fields' :
  declared_inductive Σ ind mib idecl ->
  satisfies (subst_instance_valuation u v) (global_ext_constraints (Σ, mib.(ind_universes))) ->
  is_allowed_ind_elimination idecl.(ind_kelim) target ->
  #|params| = mib.(ind_npars) ->
  tsat g (subst_instance_valuation u v) (ptel mib) junk params ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  nth_error idecl.(ind_ctors) k' = Some ctor' ->
  ctor_fits g (subst_instance_valuation u v) mib idecl params indices k fields ->
  ctor_fits g (subst_instance_valuation u v) mib idecl params indices k' fields' ->
  ctor_val idecl k fields ≡ ctor_val idecl k' fields' ->
  k ≡ k' ∧ fields ≡ fields'.
Proof.
  intros declared constraints allowed params_count params_typed
    chosen chosen' fit fit' same_value.
  unfold ctor_fits in fit, fit'. rw chosen in fit. rw chosen' in fit'.
  destruct fit as [fields_count [fields_typed _]].
  destruct fit' as [fields_count' [fields_typed' _]].
  destruct (Sort.is_propositional idecl.(ind_sort)) eqn:propositional.
  - have component_closed := Pos.ind_env_closed operations _ _ environment _ _ _ declared.
    have param_length := eq_trans params_count (ic_npars _ _ _ component_closed).
    have k_zero := Pos.ind_env_single_ctors operations _ _ environment ind mib idecl
      target k ctor declared propositional informative_target allowed chosen.
    have k'_zero := Pos.ind_env_single_ctors operations _ _ environment ind mib idecl
      target k' ctor' declared propositional informative_target allowed chosen'.
    subst k k'. rw chosen in chosen'. injection chosen' as <-.
    split; [reflexivity|].
    apply (Contract.eqS_nat_elim _ _ _ fields_count). intro fields_len.
    apply (Contract.eqS_nat_elim _ _ _ fields_count'). intro fields_len'.
    destruct (Pos.ind_env_single_args operations _ _ environment
      ind mib idecl target ctor (subst_instance_valuation u v) params fields
      declared propositional informative_target allowed chosen constraints param_length
      params_typed fields_len fields_typed) as [erased].
    destruct (Pos.ind_env_single_args operations _ _ environment
      ind mib idecl target ctor (subst_instance_valuation u v) params fields'
      declared propositional informative_target allowed chosen constraints param_length
      params_typed fields_len' fields_typed') as [erased'].
    exact (trans (sym (Contract.all_empty_repeat _ _ fields_len erased))
      (Contract.all_empty_repeat _ _ fields_len' erased')).
  - unfold ctor_val in same_value. rw propositional in same_value.
    destruct (pair_inj _ _ _ _ same_value) as [same_tag same_fields].
    have same_ctor := tag_inj _ _ same_tag.
    split; [exact same_ctor|].
    apply (Contract.eqS_nat_elim _ _ _ same_ctor). intros <-.
    rw chosen in chosen'. injection chosen' as <-.
    apply (Contract.eqS_nat_elim _ _ _ (trans fields_count (sym fields_count'))). intro same_count.
    refine (trans (sym (dec_enc fields)) (trans (fequal (dec #|fields|) same_fields) _)).
    rw same_count. exact (dec_enc fields').
Qed.

End ConstructorUniqueness.

Section EliminatorInduction.
Context {cf : checker_flags} (Σ : global_env) (g : genv)
  (environment : Pos.inductive_environment Pure.current_inductive_operations Σ g)
  (kn : kername) (mib : mutual_inductive_body)
  (u : Instance.t) (v : valuation) (target : sort) (uniform : list ZFSet)
  (valid_input : eliminator_input -> SProp).

Definition elim_carrier_arguments (input : eliminator_input) : list ZFSet :=
  (uniform ++ input.(elim_parameters)) ++ input.(elim_indices).

Definition elim_input_matches (component : nat) (args : list ZFSet) (x : ZFSet)
    (input : eliminator_input) : SProp :=
  component ≡ input.(elim_component) ∧ args ≡ elim_carrier_arguments input ∧ x ≡ input.(elim_scrutinee).

Local Abbreviation w := (subst_instance_valuation u v).

(** Decode the indices and varying parameters from the actual structural
    domain. The leading uniform parameters are supplied by the fixed prefix. *)
Definition elim_decode_input g' v' ty E tuple (component nparams nuniform : nat)
    (arguments : list term) : eliminator_input :=
  let e := denv g' v' ty E tuple in
  let args := map (interp g' v' (fun i => e (S i))) arguments in
  let varying := skipn nuniform args in
  {| elim_component := component;
     elim_parameters := firstn (nparams - nuniform) varying;
     elim_indices := skipn (nparams - nuniform) varying;
     elim_scrutinee := e 0 |}.

Lemma elim_decoded_input_carrier g' v' ty sd E tuple prefix na sA component nparams nuniform
    args result result_sort fixed_uniform :
  decompose_prod_decls ty sd =
    (vass na sA (tInd (mkInd kn component) u args) :: prefix, result, result_sort) ->
  tuple ∈ dsetp_spine g' v' ty E ->
  fixed_uniform ≡ firstn nuniform (map (interp g' v' (fun i => denv g' v' ty E tuple (S i))) args) ->
  let input := elim_decode_input g' v' ty E tuple component nparams nuniform args in
  input.(elim_scrutinee) ∈ g'.(g_ind) (mkInd kn component) u v'
    (fixed_uniform ++ input.(elim_parameters) ++ input.(elim_indices)).
Proof.
  intros view fit fixed_eq. cbn [elim_decode_input].
  rw firstn_skipn.
  refine (transpS (fun fixed => _ ∈ g'.(g_ind) (mkInd kn component) u v' (fixed ++ _))
    (sym fixed_eq) _).
  rw firstn_skipn.
  exact (elim_tuple_scrutinee_carrier _ _ _ _ _ _ _ _ _ _ _ _ _ _ view fit).
Qed.

(** A raw recursive field determines a child at each tuple of its local
    products and let definitions. The child's coordinates are the actual
    carrier arguments and value of that field application. *)
Definition elim_raw_field_reads (ctor : constructor_body) (params fields : list ZFSet)
    (recursive_input : eliminator_input) : SProp :=
  let E := tenv g w (ctel ctor) (penv g w mib params) fields in
  exS nat (fun q =>
    match nth_error ctor.(cstr_args) q with
    | Some field =>
      match field.(decl_body), dconcl field.(decl_type) with
      | None, tInd rec_ind _ head_args =>
        if rec_ind.(inductive_mind) == kn then
          let F := fun i => E (S q + i) in
          exS ZFSet (fun tuple =>
            tuple ∈ dsetp_spine g w field.(decl_type) F ∧
            elim_input_matches rec_ind.(inductive_ind)
              (map (interp g w (denv g w field.(decl_type) F tuple)) head_args)
              (unc field.(decl_type) (E q) tuple) recursive_input)
        else FalseS
      | _, _ => FalseS
      end
    | None => FalseS
    end).

(** For an informative elimination, a child is read from the fitting
    constructor of the scrutinee. Both the Type representation and the
    singleton proof representation determine unique constructor data. *)
Definition elim_raw_child (recursive_input input : eliminator_input) : SProp :=
  valid_input recursive_input ∧
  match nth_error mib.(ind_bodies) input.(elim_component) with
  | Some idecl =>
    let params := firstn mib.(ind_npars) (elim_carrier_arguments input) in
    let indices := skipn mib.(ind_npars) (elim_carrier_arguments input) in
    exS nat (fun k => exS (list ZFSet) (fun fields =>
      ctor_val idecl k fields ≡ input.(elim_scrutinee) ∧
      ctor_fits g w mib idecl params indices k fields ∧
      match nth_error idecl.(ind_ctors) k with
      | Some ctor => elim_raw_field_reads ctor params fields recursive_input
      | None => FalseS
      end))
  | None => FalseS
  end.

Lemma elim_raw_child_of_field input recursive_input idecl k ctor fields :
  valid_input recursive_input ->
  nth_error mib.(ind_bodies) input.(elim_component) = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  ctor_val idecl k fields ≡ input.(elim_scrutinee) ->
  ctor_fits g w mib idecl
    (firstn mib.(ind_npars) (elim_carrier_arguments input))
    (skipn mib.(ind_npars) (elim_carrier_arguments input)) k fields ->
  elim_raw_field_reads ctor
    (firstn mib.(ind_npars) (elim_carrier_arguments input)) fields recursive_input ->
  elim_raw_child recursive_input input.
Proof.
  intros valid component chosen value fits reads. unfold elim_raw_child.
  split; [exact valid|]. rw component. exists k. exists fields.
  split; [exact value|]. split; [exact fits|]. now rw chosen.
Qed.

(** A read from a recursive constructor field inherits the induction
    hypothesis at the read's own component, arguments and value. *)
Lemma elim_raw_field_read_ih P j idecl k ctor params fields child :
  genv_ok g ->
  #|u| = #|abstract_instance mib.(ind_universes)| ->
  recursive_instances_are_abstract kn mib ->
  nth_error mib.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  let w := subst_instance_valuation u v in
  let E := tenv g w (ctel ctor) (penv g w mib params) fields in
  tsat g w (ctel ctor) (penv g w mib params) fields ->
  Pure.rec_ih_spine g kn u v w P ctor E ->
  elim_raw_field_reads ctor params fields child ->
  P child.(elim_component) (elim_carrier_arguments child) child.(elim_scrutinee).
Proof.
  intros coherent inst_length recursive_instances component chosen w E fields_typed ihs reads.
  unfold elim_raw_field_reads in reads.
  destruct reads as [q read].
  destruct (nth_error ctor.(cstr_args) q) as [field|] eqn:field_at; [|destruct read].
  destruct field.(decl_body) as [value|] eqn:field_assumption; [destruct read|].
  destruct (dconcl field.(decl_type)) as
    [ |  |  |  |  |  |  |  |  | rec_ind rec_instance rec_args |  |  |  |  |  | ] eqn:field_head; try destruct read.
  destruct (rec_ind.(inductive_mind) == kn) eqn:block; [|destruct read].
  destruct read as [tuple [in_tuple [child_component [child_args child_value]]]].
  have field_decl := nth_error_all field_at
    (nth_error_all chosen (nth_error_all component recursive_instances)).
  have same_block : rec_ind.(inductive_mind) = kn by now apply eqb_eq.
  have instance_eq := elim_recursive_head_instance _ _ _ _ _ _
    (field_decl field_assumption) field_head same_block.
  subst rec_instance.
  have field_typed := elim_ctor_field_member _ _ _ _ _ _ _ _ field_at field_assumption fields_typed.
  destruct (elim_recursive_field_ih _ _ mib _ _ _ _ _ _ _ _ _ _ coherent inst_length
    ihs field_at field_assumption field_head same_block field_typed in_tuple) as [_ child_ih].
  now destruct child_component; destruct child_args; destruct child_value.
Qed.

Context (target_informative : Sort.is_propositional target = false)
  (declared : declared_minductive Σ kn mib)
  (allowed : forall j idecl, nth_error mib.(ind_bodies) j = Some idecl ->
    is_allowed_ind_elimination idecl.(ind_kelim) target)
  (coherent : genv_ok g)
  (inst_length : #|u| = #|abstract_instance mib.(ind_universes)|)
  (constraints : satisfies w (global_ext_constraints (Σ, mib.(ind_universes))))
  (recursive_instances : recursive_instances_are_abstract kn mib)
  (valid_carrier : forall input, valid_input input ->
    input.(elim_scrutinee) ∈ g.(g_ind) (mkInd kn input.(elim_component)) u v
      (elim_carrier_arguments input)).

Lemma elim_raw_child_induction (P : eliminator_input -> SProp) :
  (forall input, valid_input input ->
    (forall child, elim_raw_child child input -> P child) -> P input) ->
  forall input, valid_input input -> P input.
Proof.
  intros advance input in_domain.
  pose (Q j args x := forall candidate, elim_input_matches j args x candidate ->
    valid_input candidate -> P candidate).
  assert (ctor_step : Pure.rec_step_spine g kn mib u v Q).
  { intros j idecl k ctor params indices fields component chosen params_count params_typed fits ihs
      actual [actual_component [actual_args actual_value]] actual_valid.
    apply (advance actual actual_valid). intros child [child_valid child_read].
    apply (Contract.eqS_nat_elim _ _ _ actual_component). intro same_component.
    rw -same_component component in child_read.
    destruct child_read as [k' [fields' [other_value [other_fits other_read]]]].
    have params_eq := fequal (firstn mib.(ind_npars)) actual_args.
    have indices_eq := fequal (skipn mib.(ind_npars)) actual_args.
    rw (firstn_app_left _ _ _ (sym_eq params_count)) in params_eq.
    rw (skipn_all_app_eq _ _ _ (sym_eq params_count)) in indices_eq.
    have other_fits' := transp2S (fun pv iv => ctor_fits g w mib idecl pv iv k' fields')
      (sym params_eq) (sym indices_eq) other_fits.
    destruct (nth_error idecl.(ind_ctors) k') as [ctor'|] eqn:other_chosen;
      [|destruct other_read].
    have same_value := trans actual_value (sym other_value).
    destruct (elim_fitting_constructor_unique Pure.current_inductive_operations Σ g environment
      target target_informative (mkInd kn j) mib idecl u v params indices
      k k' ctor ctor' fields fields'
      (conj declared component) constraints (allowed _ _ component) params_count params_typed
      chosen other_chosen fits other_fits' same_value) as [same_ctor same_fields].
    apply (Contract.eqS_nat_elim _ _ _ same_ctor). intros <-.
    rw chosen in other_chosen. injection other_chosen as <-.
    have reads := transp2S (fun pv bs => elim_raw_field_reads ctor pv bs child)
      (sym params_eq) (sym same_fields) other_read.
    change (ctor_fits g w mib idecl params indices k fields) in fits.
    unfold ctor_fits in fits. rw chosen in fits.
    destruct fits as [_ [fields_typed _]].
    pose proof (elim_raw_field_read_ih Q j idecl k ctor params fields child
      coherent inst_length recursive_instances component chosen fields_typed ihs reads) as child_ih.
    exact (child_ih child (mkAndS (eqS_refl _) (mkAndS (eqS_refl _) (eqS_refl _))) child_valid). }
  destruct (Pos.ind_env_rec Pure.current_inductive_operations _ _ environment kn mib u v Q
    declared inst_length ctor_step input.(elim_component) (elim_carrier_arguments input)
    input.(elim_scrutinee) (valid_carrier input in_domain)) as [result].
  apply (result input); [repeat split; reflexivity|exact in_domain].
Qed.

End EliminatorInduction.

Section ConstructorTupleInduction.
Context (g : genv) (v : valuation) (E : nat -> ZFSet) (mfix : mfixpoint).
Context (valid_input : list ZFSet -> eliminator_input -> SProp)
  (prefix : (nat * ZFSet) -> list ZFSet)
  (uniform_parameters : list ZFSet -> list ZFSet)
  (decode : (nat * ZFSet) -> eliminator_input).
Context (kn : kername) (mib : mutual_inductive_body) (u : Instance.t).

Local Definition valid_tuple (node : nat * ZFSet) : SProp :=
  if node.1 <? #|mfix| then node.2 ∈ dsetp_spine g v (fdty mfix node.1) E else FalseS.

(** Constructor recursion keeps the initial arguments fixed. The raw child
    relation sees only the inductive input, while the assembly works over
    whole application tuples. *)
Definition eliminator_tuple_child (child node : nat * ZFSet) : SProp :=
  valid_tuple child ∧
  prefix child ≡ prefix node ∧
  elim_raw_child g kn mib u v (uniform_parameters (prefix node)) (valid_input (prefix node))
    (decode child) (decode node).

Lemma eliminator_tuple_child_valid node child :
  eliminator_tuple_child child node -> valid_tuple child.
Proof. intros smaller. exact (fstS smaller). Qed.

(** A field read yields a smaller application tuple once the rebuilt
    application has the child's decoded coordinates and the same prefix. *)
Lemma eliminator_tuple_child_of_field node child input idecl k ctor fields :
  let fixed := prefix node in
  let uniform := uniform_parameters fixed in
  let parent := decode node in
  let args := elim_carrier_arguments uniform parent in
  valid_tuple child ->
  prefix child ≡ fixed ->
  decode child ≡ input ->
  valid_input fixed input ->
  nth_error mib.(ind_bodies) parent.(elim_component) = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  ctor_val idecl k fields ≡ parent.(elim_scrutinee) ->
  ctor_fits g (subst_instance_valuation u v) mib idecl
    (firstn mib.(ind_npars) args) (skipn mib.(ind_npars) args) k fields ->
  elim_raw_field_reads g kn mib u v uniform ctor (firstn mib.(ind_npars) args) fields input ->
  eliminator_tuple_child child node.
Proof.
  cbn zeta. intros fits same_prefix same_input carrier component selected scrutinee constructor_fits read.
  split; [exact fits|]. split; [exact same_prefix|].
  refine (transpS (fun i => elim_raw_child g kn mib u v (uniform_parameters (prefix node))
    (valid_input (prefix node)) i (decode node)) (sym same_input) _).
  exact (elim_raw_child_of_field g kn mib u v (uniform_parameters (prefix node))
    (valid_input (prefix node)) (decode node) input idecl k ctor fields
    carrier component selected scrutinee constructor_fits read).
Qed.

Lemma eliminator_tuple_induction
    (decode_valid : forall node, valid_tuple node -> valid_input (prefix node) (decode node))
    (input_induction : forall fixed (P : eliminator_input -> SProp),
      (forall input, valid_input fixed input ->
        (forall child, elim_raw_child g kn mib u v (uniform_parameters fixed) (valid_input fixed)
          child input -> P child) ->
        P input) ->
      forall input, valid_input fixed input -> P input)
    (P : nat * ZFSet -> SProp) :
  (forall node, valid_tuple node -> (forall child, eliminator_tuple_child child node -> P child) -> P node) ->
  forall node, valid_tuple node -> P node.
Proof.
  intros advance node valid.
  set (fixed := prefix node).
  pose (Q := fun input : eliminator_input =>
    forall other, valid_tuple other -> prefix other ≡ fixed -> decode other ≡ input -> P other).
  assert (lift_step : forall input, valid_input fixed input ->
    (forall child, elim_raw_child g kn mib u v (uniform_parameters fixed) (valid_input fixed)
      child input -> Q child) ->
    Q input).
  { intros input _ ih other fit same_prefix same_input.
    apply (advance other fit). intros child [child_fit [child_prefix raw_child]].
    apply (ih (decode child)); [|exact child_fit|exact (trans child_prefix same_prefix)|reflexivity].
    refine (transpS
      (fun input' => elim_raw_child g kn mib u v (uniform_parameters fixed)
        (valid_input fixed) (decode child) input')
      same_input _).
    exact (transpS
      (fun fixed' => elim_raw_child g kn mib u v (uniform_parameters fixed')
        (valid_input fixed') (decode child) (decode other))
      same_prefix raw_child). }
  exact (input_induction fixed Q lift_step (decode node) (decode_valid node valid)
    node valid (eqS_refl _) (eqS_refl _)).
Qed.

End ConstructorTupleInduction.

Section ConstructorGraphAssembly.
Context (g : genv) (v : valuation) (s : sort)
  (E : nat -> ZFSet) (mfix : mfixpoint) (kn : kername)
  (mib : mutual_inductive_body) (u : Instance.t).
Context (prefix : (nat * ZFSet) -> list ZFSet)
  (decode : (nat * ZFSet) -> eliminator_input).
Context {cf : checker_flags} (Σ : global_env)
  (environment : Pos.inductive_environment Pure.current_inductive_operations Σ g).

Let valid_node := valid_tuple g v E mfix.
Let uniform_parameters (fixed : list ZFSet) := firstn (count_uniform_parameters kn mib) fixed.
Let valid_input (fixed : list ZFSet) (input : eliminator_input) : SProp :=
  input.(elim_scrutinee) ∈ g.(g_ind) (mkInd kn input.(elim_component)) u v
    (elim_carrier_arguments (uniform_parameters fixed) input).
Let child := eliminator_tuple_child g v E mfix valid_input prefix uniform_parameters decode kn mib u.

(** Constructor induction produces the unique solution once each step is
    local to smaller inputs and realizes the corresponding original body. *)
Lemma fix_solution_from_constructor_tuples
    (type_headok : forall k, k < #|mfix| -> headok g v E (fdty mfix k))
    (body_typed : forall values, #|values| = #|mfix| ->
      Graph.eliminator_values_typed g v E mfix values ->
      forall k, k < #|mfix| ->
        nth k (fix_bods g v E mfix) (fun _ => ∅) (List.rev values) ∈
        interp g v E (fdty mfix k))
    (informative : Sort.is_propositional s = false)
    (declared : declared_minductive Σ kn mib)
    (allowed : forall j idecl, nth_error mib.(ind_bodies) j = Some idecl ->
      is_allowed_ind_elimination idecl.(ind_kelim) s)
    (coherent : genv_ok g)
    (instance_length : #|u| = #|abstract_instance mib.(ind_universes)|)
    (constraints : satisfies (subst_instance_valuation u v) (global_ext_constraints (Σ, mib.(ind_universes))))
    (recursive_instances : recursive_instances_are_abstract kn mib)
    (decode_valid : forall node, valid_node node -> valid_input (prefix node) (decode node))
    (step_typed : forall node recur, valid_node node ->
      (forall c, child c node -> recur c ∈
        interp g v (denv g v (fdty mfix c.1) E c.2) (dconcl (fdty mfix c.1))) ->
    Graph.actual_eliminator_step g v E mfix node.1 node.2
      (fun k inputs => recur (k, inputs)) ∈ (interp g v (denv g v (fdty mfix node.1) E node.2) (dconcl (fdty mfix node.1))))
    (step_local : forall node left right, valid_node node ->
      (forall c, child c node -> left c ∈
        interp g v (denv g v (fdty mfix c.1) E c.2) (dconcl (fdty mfix c.1))) ->
    (forall c, child c node -> left c ≡ right c) ->
    Graph.actual_eliminator_step g v E mfix node.1 node.2
      (fun k inputs => left (k, inputs)) ≡ Graph.actual_eliminator_step g v E mfix node.1 node.2
      (fun k inputs => right (k, inputs))) :
  exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v E mfix) (fix_bods g v E mfix))).
Proof.
  apply (Graph.fix_solution_from_constructor_step g v E mfix type_headok body_typed child).
  - apply (eliminator_tuple_induction g v E mfix valid_input prefix uniform_parameters decode kn mib u
      decode_valid).
    intros fixed P advance.
    exact (elim_raw_child_induction Σ g environment kn mib u v s (uniform_parameters fixed)
      (valid_input fixed) informative declared allowed coherent instance_length constraints
      recursive_instances (fun _ fits => fits) P advance).
  - intros node c _ smaller.
    exact (eliminator_tuple_child_valid g v E mfix valid_input prefix uniform_parameters decode kn mib u
      node c smaller).
  - exact step_typed.
  - exact step_local.
Qed.

End ConstructorGraphAssembly.

Section ProofValuedTupleSolution.
Context {cf : checker_flags} (Σ : global_env) (g : genv)
  (environment : Pos.inductive_environment Pure.current_inductive_operations Σ g)
  (kn : kername) (mib : mutual_inductive_body)
  (u : Instance.t) (v : valuation) (E : nat -> ZFSet) (mfix : mfixpoint).
Context (prefix : (nat * ZFSet) -> list ZFSet)
  (decode : (nat * ZFSet) -> eliminator_input).

Let uniform_parameters (fixed : list ZFSet) := firstn (count_uniform_parameters kn mib) fixed.

Definition proof_valued_tuple_motive fixed j args x : SProp :=
  forall k tuple, k < #|mfix| ->
    tuple ∈ dsetp_spine g v (fdty mfix k) E ->
    prefix (k, tuple) ≡ fixed ->
    elim_input_matches (uniform_parameters fixed) j args x (decode (k, tuple)) ->
    let result := interp g v (denv g v (fdty mfix k) E tuple) (dconcl (fdty mfix k)) in
    ∅ ∈ result ∧ result ⊂ oneS.

(** Each input can choose its own prefix. The induction for that input
    uses the same prefix at all its recursive calls. *)
Lemma fix_solution_from_proof_valued_tuples :
  declared_minductive Σ kn mib ->
  #|u| = #|abstract_instance mib.(ind_universes)| ->
  (forall fixed, Pure.rec_step_spine g kn mib u v (proof_valued_tuple_motive fixed)) ->
  (forall k tuple, k < #|mfix| -> tuple ∈ dsetp_spine g v (fdty mfix k) E ->
    let node := (k, tuple) in let input := decode node in
    input.(elim_scrutinee) ∈ g.(g_ind) (mkInd kn input.(elim_component)) u v
      (elim_carrier_arguments (uniform_parameters (prefix node)) input)) ->
  (forall k, k < #|mfix| -> headok g v E (fdty mfix k)) ->
  (forall values, #|values| = #|mfix| ->
    Graph.eliminator_values_typed g v E mfix values ->
    forall k, k < #|mfix| ->
      nth k (fix_bods g v E mfix) (fun _ => ∅) (List.rev values) ∈
      interp g v E (fdty mfix k)) ->
  exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v E mfix) (fix_bods g v E mfix))).
Proof.
  intros declared instance_count ctor_step carrier type_headok body_typed.
  assert (results : forall k, k < #|mfix| -> forall tuple,
    tuple ∈ dsetp_spine g v (fdty mfix k) E ->
    let result := interp g v (denv g v (fdty mfix k) E tuple) (dconcl (fdty mfix k)) in
    ∅ ∈ result ∧ result ⊂ oneS).
  { intros k bound tuple typed.
    pose (fixed := prefix (k, tuple)).
    pose (input := decode (k, tuple)).
    destruct (Pos.ind_env_rec Pure.current_inductive_operations _ _ environment kn mib u v
      (proof_valued_tuple_motive fixed) declared instance_count (ctor_step fixed)
      input.(elim_component) (elim_carrier_arguments (uniform_parameters fixed) input)
      input.(elim_scrutinee) (carrier k tuple bound typed)) as [result].
    apply (result k tuple bound typed); [reflexivity|repeat split; reflexivity]. }
  apply (Graph.fix_solution_from_singleton_results g v E mfix type_headok body_typed).
  - cbn zeta. intros k bound tuple typed. exact (sndS (results k bound tuple typed)).
  - cbn zeta. intros k bound tuple typed. exact (fstS (results k bound tuple typed)).
Qed.

End ProofValuedTupleSolution.






(** A semantically valid scrutinee has a constructor witness. The witness
    is in [SProp], so clients can use it in the branch equations without
    making a computational choice of constructor from set membership. *)
Lemma constructor_step_input_of_carrier {cf : checker_flags} operations Σ g
    (environment : Pos.inductive_environment operations Σ g)
    ind mib idecl u v params indices input s :
  declared_inductive Σ ind mib idecl ->
  satisfies (subst_instance_valuation u v) (global_ext_constraints (Σ, mib.(ind_universes))) ->
  is_allowed_ind_elimination idecl.(ind_kelim) s ->
  #|params| = mib.(ind_npars) ->
  input ∈ g.(g_ind) ind u v (params ++ indices) ->
  let w := subst_instance_valuation u v in
  ModelSets.Box (tsat g w (ptel mib) junk params ∧
    tsat g w (List.rev idecl.(ind_indices)) (penv g w mib params) indices ∧
    exS nat (fun k => exS (list ZFSet) (fun fields =>
      input ≡ ctor_val idecl k fields ∧
      ctor_fits g w mib idecl params indices k fields ∧
      match nth_error idecl.(ind_ctors) k with
      | None => FalseS
      | Some ctor =>
        #|fields| ≡ context_assumptions ctor.(cstr_args) ∧
        (Sort.is_propositional s = false ->
          ctor_guard k input ∧ g.(g_branch) ind k u v params input ≡
            map (tenv g w (ctel ctor) (penv g w mib params) fields)
              (seq 0 #|ctor.(cstr_args)|))
      end))).
Proof.
  intros declared constraints allowed params_count carrier. cbn zeta.
  have informative := allowed_informative _ _ allowed.
  destruct (elim_node_constructor operations Σ g environment ind mib idecl u v params indices input
    declared informative params_count carrier) as [decoded].
  have component_closed := Pos.ind_env_closed operations _ _ environment _ _ _ declared.
  have param_length := eq_trans params_count (ic_npars _ _ _ component_closed).
  constructor.
  destruct decoded as [params_fit [k [fields [encoded fits]]]].
  destruct (nth_error idecl.(ind_ctors) k) as [ctor|] eqn:chosen.
  2: { unfold ctor_fits in fits. now rw chosen in fits. }
  have typed := fits. unfold ctor_fits in typed. rw chosen in typed.
  destruct typed as [fields_count [fields_fit same_indices]].
  destruct (Pos.ind_env_cidx operations _ _ environment ind mib idecl k ctor
    (subst_instance_valuation u v) params fields declared chosen constraints param_length
    params_fit fields_fit) as [indices_fit].
  split; [exact params_fit|]. split.
  { exact (transpS (tsat g (subst_instance_valuation u v) (List.rev idecl.(ind_indices))
      (penv g (subst_instance_valuation u v) mib params)) same_indices indices_fit). }
  apply (Contract.eqS_nat_elim _ _ _ fields_count). intro field_length.
  exists k, fields. split; [exact encoded|]. split; [exact fits|].
  rw chosen. split; [exact fields_count|].
  intro result_informative.
  assert (erased : Sort.is_propositional idecl.(ind_sort) -> all_in (fun x => x ≡ ∅) fields).
  { intros prop.
    have zero := Pos.ind_env_single_ctors operations _ _ environment ind mib idecl
      s k ctor declared prop result_informative allowed chosen.
    subst k. destruct (Pos.ind_env_single_args operations _ _ environment ind mib idecl
      s ctor (subst_instance_valuation u v) params fields declared prop result_informative allowed
      chosen constraints param_length params_fit field_length fields_fit) as [erased].
    exact erased. }
  split.
  - unfold ctor_val in encoded.
    destruct (Sort.is_propositional idecl.(ind_sort)) eqn:prop.
    + have zero := Pos.ind_env_single_ctors operations _ _ environment ind mib idecl
        s k ctor declared prop result_informative allowed chosen.
      subst k. apply orS_intror. exact encoded.
    + apply orS_introl. exists (enc fields). exact encoded.
  - refine (trans (fequal (g.(g_branch) ind k u v params) encoded) _).
    exact (elim_branch_fields operations Σ g environment ind mib idecl k ctor u v params fields
      declared chosen field_length erased).
Qed.

Local Lemma parent_lookup_udecl {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    (Σ : global_env) kn decl :
  wf Σ -> lookup_env Σ kn = Some decl ->
  on_udecl Σ.(universes) (universes_decl_of_decl decl).
Proof.
  unfold on_global_env. destruct Σ as [univs declarations retro]; cbn. intros [_ formed]. cbn in formed.
  induction formed as [|decls key d formed IH checked]; cbn in * => //.
  destruct checked as [fresh universes udecl_valid typed]. case: eqb_specT => [_ [= <-]| _ lookup].
  - exact udecl_valid.
  - exact (IH lookup).
Qed.

(** The ordinary typing of the actual case supplies the universe and
    elimination facts needed by the set-model constructor decoder. *)
(** A raw recursive input fits the inductive declaration's parameter and
    index telescopes. Carrier membership also certifies the exact arities. *)
Lemma constructor_input_telescope_fit {cf : checker_flags} operations Σ g
    (environment : Pos.inductive_environment operations Σ g)
    ind mib idecl u v uniform varying indices input s :
  declared_inductive Σ ind mib idecl ->
  satisfies (subst_instance_valuation u v) (global_ext_constraints (Σ, mib.(ind_universes))) ->
  is_allowed_ind_elimination idecl.(ind_kelim) s ->
  #|uniform| <= mib.(ind_npars) ->
  #|varying| ≡ Nat.min (mib.(ind_npars) - #|uniform|) (#|varying| + #|indices|) ->
  input ∈ g.(g_ind) ind u v ((uniform ++ varying) ++ indices) ->
  let w := subst_instance_valuation u v in
  ModelSets.Box (
    #|varying| ≡ mib.(ind_npars) - #|uniform| ∧
    #|indices| ≡ context_assumptions idecl.(ind_indices) ∧
    tsat g w (ptel mib) junk (uniform ++ varying) ∧
    tsat g w (List.rev idecl.(ind_indices)) (penv g w mib (uniform ++ varying)) indices).
Proof.
  intros declared constraints allowed uniform_count split carrier. cbn zeta.
  destruct (Pos.ind_env_sub operations _ _ environment ind mib idecl u v _ input
    declared (allowed_informative _ _ allowed) carrier) as [data].
  constructor.
  destruct data as [[enough _] _].
  destruct (Nat.leb_spec mib.(ind_npars) #|(uniform ++ varying) ++ indices|)
    as [bound|]; [|destruct enough].
  have suffix_bound : mib.(ind_npars) - #|uniform| <= #|varying| + #|indices|.
  { rewrite !length_app in bound. lia. }
  rewrite (Nat.min_l _ _ suffix_bound) in split.
  apply (Contract.eqS_nat_elim _ _ _ split). intros varying_count.
  have params_count : #|uniform ++ varying| = mib.(ind_npars).
  { rewrite length_app. lia. }
  destruct (constructor_step_input_of_carrier operations Σ g environment ind mib idecl u v
    (uniform ++ varying) indices input s declared constraints allowed params_count carrier)
    as [[params_fit [indices_fit [k [fields [_ [fits _]]]]]]].
  unfold ctor_fits in fits.
  destruct (nth_error idecl.(ind_ctors) k) as [ctor|] eqn:at_ctor; [|destruct fits].
  destruct fits as [_ [_ same_indices]].
  have component_closed := Pos.ind_env_closed operations _ _ environment _ _ _ declared.
  have ctor_closed := proj1 (Forall_forall _ _) (ic_ctors _ _ _ component_closed)
    ctor (nth_error_In _ _ at_ctor).
  destruct ctor_closed as [_ [_ index_count]].
  split; [exact split|]. split; [|split; assumption].
  refine (trans (sym (fequal (@List.length ZFSet) same_indices)) _).
  unfold cindices. now rewrite length_map index_count.
Qed.

Lemma typed_case_constructor_restrictions {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable}
    (Σ : global_env_ext) Γ ci p scrutinee branches
    (evidence : elim_case_evidence Σ Γ ci p scrutinee branches) v :
  wf Σ.1 ->
  satisfies v (global_ext_constraints Σ) ->
  let block := elim_case_block _ _ _ _ _ _ evidence in
  let component := elim_case_component _ _ _ _ _ _ evidence in
  is_allowed_ind_elimination component.(ind_kelim) p.(psort) ×
  (#|p.(puinst)| = #|abstract_instance block.(ind_universes)|) ×
  satisfies (subst_instance_valuation p.(puinst) v)
    (global_ext_constraints (Σ.1, block.(ind_universes))).
Proof.
  intros wf_env sat. destruct evidence as [block component indices ps declared predicate
    scrutinee_typed side branches_typed result]. cbn [elim_case_block elim_case_component].
  destruct side as [_ _ consistent _ _ allowed _ _ _ _ _ sort_eq].
  split; [now rw sort_eq|]. split; [exact (consistent_instance_length consistent)|].
  destruct Σ as [ambient φ]. cbn in *.
  eapply (instance_valuation_satisfies (pst := pst) ambient ambient φ); try eassumption; [reflexivity|].
  change (on_udecl ambient.(universes) (universes_decl_of_decl (InductiveDecl block))).
  eapply parent_lookup_udecl; [exact wf_env|].
  apply (declared_minductive_to_gen (wfΣ := wf_env)). exact (proj1 declared).
Qed.

(** A declaration's semantic sorting evidence follows its actual product
    annotations all the way to a valid tuple's result. *)
Lemma elim_tuple_result_sorted g v ty sd Δ result s E tuple :
  PCUICEliminators.decompose_prod_decls ty sd = (Δ, result, s) ->
  interp g v E ty ∈ interp_sort v sd ->
  headok g v E ty ->
  tuple ∈ dsetp_spine g v ty E ->
  interp g v (denv g v ty E tuple) (dconcl ty) ∈ interp_sort v s.
Proof.
  induction ty in sd, Δ, result, s, E, tuple |- *; cbn [PCUICEliminators.decompose_prod_decls];
    try solve [intros [= <- <- <-] sorted _ _; exact sorted].
  - destruct (PCUICEliminators.decompose_prod_decls ty2 sB) as [[ctx head] sort] eqn:rest.
    intros [= <- <- <-] _ ok fit.
    cbn [headok] in ok.
    apply in_dsetp_spine_prod in fit.
    destruct fit as [arg [in_domain [tail [in_tail pair]]]].
    destruct (sym pair). cbn [denv dconcl].
    destruct (sndS ok arg in_domain) as [sorted head_ok].
    refine (transp2S (fun a e => interp g v (denv g v ty2 (scons a E) e) (dconcl ty2)
      ∈ interp_sort v sort) (sym (pfst_pair arg tail)) (sym (psnd_pair arg tail)) _).
    exact (IHty2 _ _ _ _ _ _ rest sorted head_ok in_tail).
  - destruct (PCUICEliminators.decompose_prod_decls ty3 sd) as [[ctx head] sort] eqn:rest.
    intros [= <- <- <-] sorted ok fit.
    exact (IHty3 _ _ _ _ _ _ rest sorted ok fit).
Qed.
Lemma elim_tuple_result_subset_oneS g v ty sd Δ result s E tuple :
  PCUICEliminators.decompose_prod_decls ty sd = (Δ, result, s) ->
  interp g v E ty ∈ interp_sort v sd ->
  headok g v E ty ->
  tuple ∈ dsetp_spine g v ty E ->
  Sort.is_propositional s = true ->
  interp g v (denv g v ty E tuple) (dconcl ty) ⊂ oneS.
Proof.
  intros decomp sorted head_ok fit proof_sort.
  apply (fstS (ZFinpower _ _)).
  rw -(interp_sort_prop v s proof_sort).
  exact (elim_tuple_result_sorted g v ty sd Δ result s E tuple decomp sorted head_ok fit).
Qed.

End ConstructorSemantics.

Module BranchLayout.
Import BodyTyping.
Module CompLayout := Computation.Layout.

Local Lemma elim_it_sort_propositional (Δ : context) (s : sort) :
  Sort.is_propositional (it_sort_of_prod Δ s) = Sort.is_propositional s.
Proof.
  induction Δ as [|decl tail ih] in s |- *; cbn; [reflexivity|].
  rw ih. unfold sort_of_prod_or_LetIn.
  destruct decl.(decl_body); [reflexivity|].
  destruct decl.(decl_sort), s; reflexivity.
Qed.

(** Applying a generated telescope consumes exactly the supplied arguments
    and builds each annotation at the result's propositionality. *)
Lemma elim_apply_telescope_spine declarations result s head values args out :
  apply_telescope declarations result s head values args = Some out ->
  ∑ spine, out.(generated_value) = mkApps head spine ×
    map aa_arg spine = args ×
    Forall (fun a => Sort.is_propositional a.(aa_scod) = Sort.is_propositional s) spine.
Proof.
  induction declarations as [|decl tail ih] in head, values, args |- *.
  - destruct args; [|discriminate].
    intros [= <-]. exists []. repeat split. constructor.
  - cbn [apply_telescope].
    destruct decl.(decl_body) as [value|] eqn:body; [apply ih|].
    destruct args as [|arg args]; [discriminate|].
    intros generated.
    destruct (ih _ _ _ generated) as [spine [same [arguments sorts]]].
    exists (mk_app_annot decl.(decl_name) decl.(decl_sort)
      (close_prods (List.rev tail) s result).2
      (subst values 0 decl.(decl_type))
      (subst values 1 (close_prods (List.rev tail) s result).1) arg :: spine).
    split; [exact same|]. split.
    + cbn [map aa_arg]. now rw arguments.
    + constructor; [|exact sorts]. cbn [aa_scod close_prods].
      apply elim_it_sort_propositional.
Qed.

(** Applying a telescope leaves its terminal sort unchanged. *)
Lemma elim_apply_telescope_sort declarations result s head values args out :
  apply_telescope declarations result s head values args = Some out ->
  out.(generated_sort) = s.
Proof.
  induction declarations as [|decl tail ih] in head, values, args |- *.
  - destruct args; [now injection 1 as <-|discriminate].
  - cbn [apply_telescope].
    destruct decl.(decl_body) as [value|] eqn:body; [apply ih|].
    destruct args as [|arg args]; [discriminate|apply ih].
Qed.

Lemma elim_apply_rel_spine Γ position args out :
  apply_rel Γ position args = Some out ->
  ∑ spine, out.(generated_value) = mkApps (tRel position) spine ×
    map aa_arg spine = args ×
    Forall (fun a => Sort.is_propositional a.(aa_scod) =
      Sort.is_propositional out.(generated_sort)) spine.
Proof.
  unfold apply_rel.
  destruct (nth_error Γ position) as [decl|]; [|discriminate].
  destruct (decompose_prod_decls (lift0 (S position) decl.(decl_type)) decl.(decl_sort))
    as [[declarations result] s].
  intros generated.
  destruct (elim_apply_telescope_spine _ _ _ _ _ _ _ generated)
    as [spine [same [arguments sorts]]].
  rw (elim_apply_telescope_sort _ _ _ _ _ _ _ generated).
  exact (spine; (same, (arguments, sorts))).
Qed.

(** A source-field application copies the stored product annotations and
    consumes precisely the supplied arguments. *)
Lemma elim_apply_source_type_spine ty s head values args out :
  apply_source_type ty s head values args = Some out ->
  ∑ spine, out.(generated_value) = mkApps head spine × map aa_arg spine = args.
Proof.
  induction ty in s, head, values, args |- *; cbn [apply_source_type];
    try solve [destruct args; [intros [= <-]; now exists []|discriminate]].
  - destruct args as [|arg args]; [discriminate|].
    intros generated. destruct (IHty2 _ _ _ _ generated) as [spine [same arguments]].
    exists (mk_app_annot na sA sB (subst values 0 ty1) (subst values 1 ty2) arg :: spine).
    split; [exact same|].
    cbn [map aa_arg]. now rw arguments.
  - apply IHty3.
Qed.

Lemma elim_apply_source_rel_spine Γ position args out :
  apply_source_rel Γ position args = Some out ->
  ∑ spine, out.(generated_value) = mkApps (tRel position) spine × map aa_arg spine = args.
Proof.
  unfold apply_source_rel.
  destruct (nth_error Γ position) as [decl|]; [|discriminate].
  apply elim_apply_source_type_spine.
Qed.

(** A generated recursive hypothesis retains the field's telescope and
    applies the selected mutual function to the non-uniform arguments,
    indices and instantiated field, in that order. *)
Record generated_hypothesis_layout kn mib nuniform Γ shared_args offset position ty sd proof := {
  gen_hyp_telescope : context;
  gen_hyp_inductive : inductive;
  gen_hyp_instance : Instance.t;
  gen_hyp_args : list term;
  gen_hyp_type_sort : sort;
  gen_hyp_component : one_inductive_body;
  gen_hyp_field : term_data;
  gen_hyp_call : term_data;
  gen_hyp_spine : list app_annot;
  gen_hyp_exposed :
    decompose_prod_decls ty sd =
      (gen_hyp_telescope, tInd gen_hyp_inductive gen_hyp_instance gen_hyp_args,
        gen_hyp_type_sort);
  gen_hyp_mind : gen_hyp_inductive.(inductive_mind) = kn;
  gen_hyp_selected :
    nth_error mib.(ind_bodies) gen_hyp_inductive.(inductive_ind) = Some gen_hyp_component;
  gen_hyp_field_applied :
    apply_source_rel (gen_hyp_telescope ++ Γ) (position + #|gen_hyp_telescope|)
      (context_arguments gen_hyp_telescope 0) = Some gen_hyp_field;
  gen_hyp_call_applied :
    apply_rel (gen_hyp_telescope ++ Γ)
      (offset + (#|mib.(ind_bodies)| - S gen_hyp_inductive.(inductive_ind)) + #|gen_hyp_telescope|)
      (map (lift0 #|gen_hyp_telescope|) shared_args ++
      skipn nuniform gen_hyp_args ++ [gen_hyp_field.(generated_value)]) = Some gen_hyp_call;
  gen_hyp_call_body :
    gen_hyp_call.(generated_value) =
      mkApps (tRel (offset + (#|mib.(ind_bodies)| - S gen_hyp_inductive.(inductive_ind)) +
        #|gen_hyp_telescope|)) gen_hyp_spine;
  gen_hyp_arguments :
    map aa_arg gen_hyp_spine = map (lift0 #|gen_hyp_telescope|) shared_args ++
      skipn nuniform gen_hyp_args ++ [gen_hyp_field.(generated_value)];
  gen_hyp_closed :
    proof = it_mkLambda_or_LetIn gen_hyp_telescope gen_hyp_call.(generated_type)
      gen_hyp_call.(generated_sort) gen_hyp_call.(generated_value)
}.

Lemma generated_hypothesis_layout_of kn mib nuniform Γ shared_args offset position ty sd proof :
  make_rec_call_proof kn mib nuniform Γ shared_args offset position ty sd = Some (Some proof) ->
  generated_hypothesis_layout kn mib nuniform Γ shared_args offset position ty sd proof.
Proof.
  unfold make_rec_call_proof.
  destruct (decompose_prod_decls ty sd) as [[locals head] s] eqn:exposed.
  destruct head; try discriminate.
  match goal with
  | |- context [eqb kn (inductive_mind ?ind)] =>
    destruct (eqb kn ind.(inductive_mind)) eqn:own; [|discriminate]
  end.
  match goal with
  | |- context [nth_error mib.(ind_bodies) (inductive_ind ?ind)] =>
    destruct (nth_error mib.(ind_bodies) ind.(inductive_ind)) as [component|] eqn:chosen;
      [|discriminate]
  end.
  match goal with
  | |- context [apply_source_rel ?E ?pos ?args] =>
    destruct (apply_source_rel E pos args) as [field|] eqn:field_app; [|discriminate]
  end.
  match goal with
  | |- context [apply_rel ?E ?pos ?args] =>
    destruct (apply_rel E pos args) as [call|] eqn:call_app; [|discriminate]
  end.
  intros [= <-].
  destruct (elim_apply_rel_spine _ _ _ _ call_app) as [spine [body [arguments sorts]]].
  refine {| gen_hyp_exposed := exposed; gen_hyp_selected := chosen;
    gen_hyp_field_applied := field_app; gen_hyp_call_applied := call_app;
    gen_hyp_call_body := body; gen_hyp_arguments := arguments;
    gen_hyp_closed := eq_refl |}.
  symmetry. exact (eqb_eq _ _ own).
Qed.

(** These annotations select function application and abstraction in the
    model when a recursive call supplies an informative induction hypothesis. *)
Fixpoint informative_recursive_hypothesis (argument : term) : bool :=
  match argument with
  | tLambda _ _ sB _ _ body =>
      negb (Sort.is_propositional sB) && informative_recursive_hypothesis body
  | tLetIn _ _ _ _ body _ => informative_recursive_hypothesis body
  | _ => forallb (fun node => negb (Sort.is_propositional node.(aa_scod)))
      (snd (decompose_app argument))
  end.

Local Lemma informative_recursive_hypothesis_close ctx ty s body :
  Sort.is_propositional s = false ->
  informative_recursive_hypothesis body = true ->
  informative_recursive_hypothesis (it_mkLambda_or_LetIn ctx ty s body) = true.
Proof.
  induction ctx as [|[na [value|] A sd] ctx IH] in ty, s, body |- *;
    intros informative hypothesis; [exact hypothesis| |].
  all: rw it_mkLambda_or_LetIn_cons; apply IH;
    cbn [type_of_lambda_or_LetIn mkLambda_or_LetIn decl_body decl_sort decl_type decl_name
      fst snd informative_recursive_hypothesis].
  - exact informative.
  - exact hypothesis.
  - destruct s, sd; try discriminate informative; reflexivity.
  - now rw informative.
Qed.

Lemma informative_generated_recursive_call kn mib nuniform prefix functions shared position ty sd body s :
  #|functions| = #|mib.(ind_bodies)| ->
  All (fun d => (decompose_prod_decls d.(decl_type) d.(decl_sort)).2 = s) functions ->
  make_rec_call_proof kn mib nuniform (prefix ++ functions) shared #|prefix| position ty sd =
    Some (Some body) ->
  Sort.is_propositional s = false ->
  informative_recursive_hypothesis body = true.
Proof.
  intros functions_count functions_sorts generated informative.
  destruct (generated_hypothesis_layout_of _ _ _ _ _ _ _ _ _ _ generated)
    as [locals ind instance args field_sort component field call spine
        exposed recursive_block component_at field_applied call_applied call_eq arguments body_eq].
  have child_bound : (#|mib.(ind_bodies)| - S ind.(inductive_ind))%nat < #|functions|
    by (have bound := nth_error_Some_length component_at; lia).
  destruct (nth_error functions (#|mib.(ind_bodies)| - S ind.(inductive_ind)))
    as [callee|] eqn:callee_at.
  2: { apply nth_error_None in callee_at. lia. }
  set (call_index := (#|prefix| + (#|mib.(ind_bodies)| - S ind.(inductive_ind)) + #|locals|)%nat) in *.
  have callee_lookup : nth_error (locals ++ (prefix ++ functions)) call_index = Some callee.
  { rw app_assoc.
    assert (index : call_index = (#|locals ++ prefix| + (#|mib.(ind_bodies)| - S ind.(inductive_ind)))%nat).
    { unfold call_index. rw length_app. lia. }
    rw index (nth_error_app2 (locals ++ prefix) functions (Nat.le_add_r _ _)).
    replace (#|locals ++ prefix| + (#|mib.(ind_bodies)| - S ind.(inductive_ind)) -
      #|locals ++ prefix|)%nat with (#|mib.(ind_bodies)| - S ind.(inductive_ind))%nat by lia.
    exact callee_at. }
  have callee_sort := All_nth_error _ _ _ _ _ functions_sorts callee_at.
  assert (call_sort : call.(generated_sort) = s).
  { unfold apply_rel in call_applied. fold call_index in call_applied.
    rw callee_lookup in call_applied. cbn beta iota zeta in call_applied.
    pose proof (decompose_prod_decls_lift callee.(decl_type) callee.(decl_sort) (S call_index) 0)
      as lifted.
    destruct (decompose_prod_decls callee.(decl_type) callee.(decl_sort)) as [[telescope result] rs].
    cbn [snd] in callee_sort. subst rs.
    rw lifted in call_applied.
    now eapply elim_apply_telescope_sort. }
  destruct (elim_apply_rel_spine _ _ _ _ call_applied) as [annotations [applied [_ flags]]].
  rw body_eq. apply informative_recursive_hypothesis_close; [now rw call_sort|].
  rw applied. unfold informative_recursive_hypothesis.
  destruct annotations using rev_ind; [reflexivity|].
  rw mkApps_app. cbn [mkApps].
  change (forallb (fun a => negb (Sort.is_propositional a.(aa_scod)))
    (snd (decompose_app (mkApps (mkApps (tRel call_index) annotations) [x]))) = true).
  rw -mkApps_app decompose_app_mkApps //=.
  apply forallb_forall. intros a inside.
  now rw (proj1 (Forall_forall _ _) flags a inside) call_sort informative.
Qed.

Lemma informative_generated_method_arguments kn mib nuniform prefix functions shared entries calls s :
  #|functions| = #|mib.(ind_bodies)| ->
  All (fun d => (decompose_prod_decls d.(decl_type) d.(decl_sort)).2 = s) functions ->
  All2 (field_call_equation kn mib nuniform (prefix ++ functions) shared #|prefix|) entries calls ->
  Sort.is_propositional s = false ->
  forallb informative_recursive_hypothesis (field_call_arguments entries calls) = true.
Proof.
  intros count sorts trace informative.
  induction trace as [|[position decl] call entries calls made rest IH]; [reflexivity|].
  unfold field_call_equation in made.
  cbn [field_call_arguments fst snd] in made |- *.
  destruct decl.(decl_body) as [value|] eqn:body; [exact IH|].
  destruct call as [proof|]; [|exact IH].
  cbn [informative_recursive_hypothesis decompose_app decompose_app_rec snd forallb].
  rw IH andb_true_r. now eapply informative_generated_recursive_call.
Qed.

Lemma informative_context_arguments ctx offset :
  forallb informative_recursive_hypothesis (context_arguments ctx offset) = true.
Proof.
  induction ctx as [|decl ctx IH] in offset |- *; [reflexivity|].
  rw BodyTyping.BranchResults.context_arguments_cons_offset forallb_app IH.
  now destruct decl.(decl_body).
Qed.

(** The branch generated in the final fixpoint scope. Its value spine
    consists of non-uniform parameters followed by the field trace. *)
Record generated_branch_layout kn mib u Γ shared nonuniform local_depth nindices
    nctors previous i k ctor br := {
  generated_branch_fields : context;
  generated_branch_values : list term;
  generated_branch_calls : list (option term);
  generated_branch_result : term_data;
  generated_branch_spine : list app_annot;
  generated_branch_fields_eq :
    generated_branch_fields = lift_context (S nindices) 0
      (lift_context (#|mib.(ind_bodies)| + nctors)
        #|nonuniform| (get_args u ctor).1);
  generated_branch_trace :
    let fields := List.rev (mapi (fun pos decl => (pos, decl)) generated_branch_fields) in
    All2 (field_call_equation kn mib i (generated_branch_fields ++ Γ)
      (context_arguments shared (#|generated_branch_fields| + local_depth))
      (#|generated_branch_fields| + local_depth + #|shared|)) fields generated_branch_calls ×
    generated_branch_values = field_call_arguments fields generated_branch_calls;
  generated_branch_method_applied :
    apply_rel (generated_branch_fields ++ Γ)
      (#|generated_branch_fields| + local_depth + (nctors - S (previous + k)))
      (context_arguments nonuniform (#|generated_branch_fields| + S nindices) ++
       generated_branch_values) = Some generated_branch_result;
  generated_branch_body :
    br.(bbody) =
      mkApps (tRel (#|generated_branch_fields| + local_depth +
        (nctors - S (previous + k)))) generated_branch_spine;
  generated_branch_arguments :
    map aa_arg generated_branch_spine =
      context_arguments nonuniform (#|generated_branch_fields| + S nindices) ++
      generated_branch_values;
  generated_branch_sorts :
    Forall (fun a => Sort.is_propositional a.(aa_scod) =
      Sort.is_propositional generated_branch_result.(generated_sort)) generated_branch_spine
}.

(** Expose any selected branch of [make_case] with retained constructor
    and method positions in the final fixpoint scope. *)
Lemma make_case_branches_layout kn mib u s component idecl uniform nonuniform nctors shared Γ data :
  make_case kn u mib s component idecl uniform nonuniform nctors shared Γ = Some data ->
  let nindices := #|get_indices u idecl| in
  let local_depth := #|nonuniform| + nindices + 1 in
  let previous := fold_left (fun n body => n + #|body.(ind_ctors)|)
    (firstn component mib.(ind_bodies)) 0 in
  ∑ prev branches,
    data.(generated_value) = tCase
      {| ci_ind := mkInd kn component; ci_npar := mib.(ind_npars);
         ci_relevance := relevance_of_sort s |} prev (tRel 0) branches ×
    #|branches| = #|idecl.(ind_ctors)| ×
    (forall k br, nth_error branches k = Some br ->
      ∑ ctor, nth_error idecl.(ind_ctors) k = Some ctor ×
      br.(bcontext) = cstr_branch_context (mkInd kn component) mib ctor ×
      generated_branch_layout kn mib u Γ shared nonuniform local_depth nindices nctors previous
        #|context_arguments uniform 0| k ctor br).
Proof.
  unfold make_case. intro generated. cbn zeta.
  match type of generated with
  | context [make_pred ?ctx ?pos ?pars ?inds ?value] =>
    destruct (make_pred ctx pos pars inds value) as [pred_return|]; [|discriminate]
  end.
  match type of generated with
  | context [map_option_out ?choices] =>
    destruct (map_option_out choices) as [branches|] eqn:branches_generated; [|discriminate]
  end.
  match type of generated with
  | context [make_pred ?ctx ?pos ?pars ?inds ?value] =>
    destruct (make_pred ctx pos pars inds value) as [result|]; [|discriminate]
  end.
  injection generated as <-.
  eexists _, branches. split; [reflexivity|]. split.
  { have count := map_option_out_length _ _ branches_generated.
    now rw mapi_length in count. }
  intros k br selected.
  destruct (nth_map_option_out _ _ _ _ _ branches_generated selected)
    as [ctor [chosen generated]].
  cbn beta zeta in generated.
  match type of generated with
  | context [compute_args_fix ?kn ?mib ?n ?ctx ?shared_args ?offset ?entries] =>
    destruct (compute_args_fix kn mib n ctx shared_args offset entries) as [values|] eqn:values_generated;
      [|discriminate]
  end.
  match type of generated with
  | context [apply_rel ?E ?pos ?args] =>
    destruct (apply_rel E pos args) as [method|] eqn:method_applied; [|discriminate]
  end.
  injection generated as <-.
  destruct (compute_args_fix_trace _ _ _ _ _ _ _ _ values_generated) as [calls [trace value_eq]].
  destruct (elim_apply_rel_spine _ _ _ _ method_applied)
    as [spine [spine_eq [arguments sorts]]].
  exists ctor. split; [exact chosen|]. split; [reflexivity|].
  refine {| generated_branch_fields_eq := eq_refl;
    generated_branch_trace := (trace, value_eq);
    generated_branch_method_applied := method_applied;
    generated_branch_body := _; generated_branch_arguments := arguments;
    generated_branch_sorts := sorts |}.
  exact spine_eq.
Qed.

(** Select a constructor branch after the leading telescope and record its
    length, counting lets as binders. *)
Fixpoint elim_branch_at (body : term) (constructor : nat) : option (nat * branch term) :=
  match body with
  | tLambda _ _ _ _ _ b | tLetIn _ _ _ _ b _ =>
      option_map (fun '(depth, br) => (S depth, br)) (elim_branch_at b constructor)
  | tCase _ _ _ branches => option_map (fun br => (0, br)) (nth_error branches constructor)
  | _ => None
  end.

Lemma elim_branch_at_close Δ T s body k depth br :
  elim_branch_at body k = Some (depth, br) ->
  elim_branch_at (it_mkLambda_or_LetIn Δ T s body) k = Some (#|Δ| + depth, br).
Proof.
  induction Δ as [|decl Δ ih] in T, s, body, depth, br |- *;
    [exact (fun h => h)|].
  intro selected.
  change (decl :: Δ) with ([decl] ++ Δ).
  rw it_mkLambda_or_LetIn_app.
  assert (wrapped : elim_branch_at (it_mkLambda_or_LetIn [decl] T s body) k =
      Some (S depth, br)).
  { destruct decl as [na [value|] A sA];
      cbn [it_mkLambda_or_LetIn List.fold_left fst snd mkLambda_or_LetIn decl_body elim_branch_at];
      now rw selected. }
  rw (ih _ _ _ _ _ wrapped).
  cbn [length List.app]. f_equal. f_equal. lia.
Qed.

(** Closing the block moves shared binders across the mutual block.
    A method is a reference in the shared part and loses precisely the
    width of the recursive context. *)
(** In the recursive window, closing replaces the old variable by the
    recursive call already specialized to the shared parameters. *)
(** Closing a block preserves the selected branch, transforming its
    body under all component and constructor binders. *)
(** Closing the branch changes the method index by the recursive width and
    transforms the annotations and argument terms uniformly. *)
(** Binder names and caches can be forgotten when comparing the selected
    branch. The actual branch retains its application annotations. *)
Definition elim_retained_branch (br : branch term) : branch term :=
  nl_branch PCUICNamelessDef.nl (map_branch annotation_skeleton erased_context br).

Lemma elim_branch_at_skeleton body k :
  elim_branch_at (PCUICNamelessDef.nl (annotation_skeleton body)) k =
  option_map (fun '(depth, br) => (depth, elim_retained_branch br))
    (elim_branch_at body k).
Proof.
  induction body; cbn [annotation_skeleton PCUICNamelessDef.nl elim_branch_at]; try reflexivity.
  - rw IHbody3. now destruct (elim_branch_at body3 k) as [[depth br]|].
  - rw IHbody3. now destruct (elim_branch_at body3 k) as [[depth br]|].
  - rw !nth_error_map. match goal with
    | |- context [nth_error ?branches k] => now destruct (nth_error branches k)
    end.
Qed.

Lemma elim_branch_at_retained_equal actual canonical k depth canonical_branch :
  PCUICNamelessDef.nl (annotation_skeleton actual) = PCUICNamelessDef.nl (annotation_skeleton canonical) ->
  elim_branch_at canonical k = Some (depth, canonical_branch) ->
  ∑ actual_branch, elim_branch_at actual k = Some (depth, actual_branch) ×
    elim_retained_branch actual_branch = elim_retained_branch canonical_branch.
Proof.
  intros same found.
  pose proof (f_equal (fun body => elim_branch_at body k) same) as looked_up.
  rw !elim_branch_at_skeleton found in looked_up.
  destruct (elim_branch_at actual k) as [[actual_depth actual_branch]|] eqn:actual_at;
    [|discriminate].
  change (Some (actual_depth, elim_retained_branch actual_branch) =
          Some (depth, elim_retained_branch canonical_branch)) in looked_up.
  exists actual_branch.
  have depths := f_equal (option_map fst) looked_up.
  have branches := f_equal (option_map snd) looked_up.
  cbn in depths, branches.
  injection depths as ->. injection branches as branch_eq.
  now split.
Qed.

(** The application view preserves the head and the ordered argument
    terms, while allowing annotation caches at the application nodes
    to differ. *)
Lemma elim_decompose_app_rec_retained body original erased :
  map aa_arg erased =
    map (fun arg => PCUICNamelessDef.nl (annotation_skeleton arg.(aa_arg))) original ->
  let '(h, args) := decompose_app_rec body original in
  let '(h', args') := decompose_app_rec (PCUICNamelessDef.nl (annotation_skeleton body)) erased in
  h' = PCUICNamelessDef.nl (annotation_skeleton h) ×
  map aa_arg args' = map (fun arg => PCUICNamelessDef.nl (annotation_skeleton arg.(aa_arg))) args.
Proof.
  induction body in original, erased |- *; intros aligned;
    cbn [decompose_app_rec annotation_skeleton PCUICNamelessDef.nl];
    try solve [now split].
  apply IHbody3. cbn [map aa_arg]. now rw aligned.
Qed.

Lemma elim_method_application_retained_equal actual canonical position canonical_spine :
  PCUICNamelessDef.nl (annotation_skeleton actual) = PCUICNamelessDef.nl (annotation_skeleton canonical) ->
  canonical = mkApps (tRel position) canonical_spine ->
  ∑ actual_spine, actual = mkApps (tRel position) actual_spine ×
    map (fun arg => PCUICNamelessDef.nl (annotation_skeleton arg.(aa_arg))) actual_spine =
    map (fun arg => PCUICNamelessDef.nl (annotation_skeleton arg.(aa_arg))) canonical_spine.
Proof.
  intros same ->.
  have actual_view := elim_decompose_app_rec_retained actual [] [] eq_refl.
  have canonical_view := elim_decompose_app_rec_retained
    (mkApps (tRel position) canonical_spine) [] [] eq_refl.
  change (let '(h, args) := decompose_app (mkApps (tRel position) canonical_spine) in
          let '(h', args') := decompose_app (PCUICNamelessDef.nl (annotation_skeleton (mkApps (tRel position) canonical_spine))) in
          h' = PCUICNamelessDef.nl (annotation_skeleton h) ×
          map aa_arg args' = map (fun arg => PCUICNamelessDef.nl (annotation_skeleton arg.(aa_arg))) args)
    in canonical_view.
  rw (decompose_app_mkApps (tRel position) canonical_spine eq_refl) in canonical_view.
  change (let '(h, args) := decompose_app actual in
          let '(h', args') := decompose_app (PCUICNamelessDef.nl (annotation_skeleton actual)) in
          h' = PCUICNamelessDef.nl (annotation_skeleton h) ×
          map aa_arg args' = map (fun arg => PCUICNamelessDef.nl (annotation_skeleton arg.(aa_arg))) args)
      in actual_view.
  rw same in actual_view.
  pose proof (mkApps_decompose_app actual) as decomposed.
  destruct (decompose_app actual) as [head actual_spine]; cbn [fst snd] in decomposed.
  destruct (decompose_app (PCUICNamelessDef.nl (annotation_skeleton (mkApps (tRel position) canonical_spine))))
    as [erased_head erased_spine].
  destruct actual_view as [head_eq args_eq].
  destruct canonical_view as [erased_head_eq erased_args_eq].
  assert (head_is_rel : head = tRel position).
  { rw erased_head_eq in head_eq.
    destruct head; cbn [annotation_skeleton PCUICNamelessDef.nl] in head_eq;
      try discriminate; now injection head_eq as ->. }
  exists actual_spine. split.
  - now rw head_is_rel in decomposed.
  - now rewrite <- args_eq, erased_args_eq.
Qed.

(** A selected generated definition consists of the shared telescope,
    the component's argument telescope and its case. *)
Local Lemma generated_fix_context_return_sorts kn mib u s uniform nonuniform methods types :
  GenerationLayout.body_return_types kn u mib s uniform nonuniform methods = Some types ->
  let outer := GenerationLayout.body_outer kn u mib s uniform nonuniform methods in
  let functions := generated_fix_context s (map (fun ty => close_prods outer ty.2 ty.1) types) in
  #|functions| = #|mib.(ind_bodies)| ×
  All (fun d => (decompose_prod_decls d.(decl_type) d.(decl_sort)).2 = s) functions.
Proof.
  unfold GenerationLayout.body_return_types. intro generated.
  cbn beta zeta.
  set (outer := GenerationLayout.body_outer kn u mib s uniform nonuniform methods).
  set (functions := generated_fix_context s (map (fun ty => close_prods outer ty.2 ty.1) types)).
  destruct (sequence_options_spec _ _ generated) as [size entries].
  rw mapi_length in size. split.
  { unfold functions, generated_fix_context. now rw List.length_rev mapi_length length_map. }
  unfold functions, generated_fix_context. apply All_rev. apply All_mapi.
  apply forall_nth_error_Alli. intros j full at_full.
  rw nth_error_map in at_full.
  destruct (nth_error types j) as [ret|] eqn:ret_at; [|discriminate].
  injection at_full as <-.
  specialize (entries j). rw nth_error_mapi ret_at in entries.
  destruct (nth_error mib.(ind_bodies) j) as [component|] eqn:component_at; [|discriminate].
  cbn [option_map] in entries. injection entries as returned.
  destruct (BodyTyping.Instantiation.make_return_type_lift_decompose _ _ _ _ _ _ _ _ _ _ _ 0 returned)
    as [result [made [inner_shape _]]].
  cbn [decl_type decl_sort]. rw inner_shape. cbn [close_prods fst snd].
  rw -it_mkProd_or_LetIn_app -it_sort_of_prod_app.
  cbn [vass decl_type decl_sort].
  match goal with
  | |- (decompose_prod_decls (lift ?n ?k ?ty) ?sd).2 = _ =>
      pose proof (decompose_prod_decls_lift ty sd n k) as lifted
  end.
  have is_app := make_pred_isApp _ _ _ _ _ _ made.
  rw (BodyTyping.Instantiation.decompose_closed_spine _ _ _ is_app) in lifted.
  now rw lifted.
Qed.

Lemma elim_generated_component_case kn mib u s defs i def :
  gen_elim_block mib kn u s = Some defs ->
  nth_error defs i = Some def ->
  ∑ (uniform nonuniform methods inner Γ : context), ∑ component data,
    let outer := GenerationLayout.body_outer kn u mib s uniform nonuniform methods in
    let shared := lift_context #|mib.(ind_bodies)| 0 outer in
    nth_error mib.(ind_bodies) i = Some component ×
    #|defs| = #|mib.(ind_bodies)| ×
    get_params_sep (count_uniform_parameters kn mib) mib u = (uniform, nonuniform) ×
    #|methods| = #|constructors mib| ×
    inner = GenerationLayout.body_component_context kn u mib s uniform nonuniform methods i component ×
    make_ctor_context kn u mib s uniform nonuniform
      (make_pred_context kn u mib s uniform nonuniform) (constructors mib) 0 [] = Some methods ×
    (∑ functions, Γ = inner ++ shared ++ functions ×
      #|functions| = #|mib.(ind_bodies)| ×
      All (fun d => (decompose_prod_decls d.(decl_type) d.(decl_sort)).2 = s) functions) ×
    make_case kn u mib s i component uniform nonuniform #|methods| shared Γ = Some data ×
    def.(dbody) = (close_lambdas shared (close_lambdas inner data)).(generated_value).
Proof.
  unfold gen_elim_block.
  destruct (get_params_sep _ _ _) as [uniform nonuniform] eqn:params.
  destruct (make_ctor_context _ _ _ _ _ _ _ _ _ _) as [methods|] eqn:methods_made;
    [|discriminate].
  fold (GenerationLayout.body_outer kn u mib s uniform nonuniform methods).
  fold (GenerationLayout.body_return_types kn u mib s uniform nonuniform methods).
  destruct (GenerationLayout.body_return_types kn u mib s uniform nonuniform methods) as [types|] eqn:returns;
    [|discriminate].
  match goal with |- _ -> ?conclusion =>
    change (GenerationLayout.body_definitions kn u mib s uniform nonuniform methods types = Some defs -> conclusion)
  end.
  unfold GenerationLayout.body_definitions.
  intros generated at_def.
  destruct (nth_map_option_out _ _ _ _ _ generated at_def)
    as [component [component_at built]].
  cbn beta zeta in built.
  match type of built with context [nth_error ?signatures i] =>
    destruct (nth_error signatures i)
  end; [|discriminate built].
  match type of built with
  | context [make_case kn u mib s i component uniform nonuniform #|methods| ?shared ?Γ] =>
    destruct (make_case kn u mib s i component uniform nonuniform #|methods| shared Γ)
      as [data|] eqn:made;
    [exists uniform, nonuniform, methods, (GenerationLayout.body_component_context kn u mib s uniform nonuniform methods i component), Γ, component, data|discriminate built]
  end.
  cbn zeta. injection built as <-.
  have defs_count := map_option_out_length _ _ generated.
  rw mapi_length in defs_count.
  have methods_assumptions := make_ctor_context_assumptions _ _ _ _ _ _ _ _ _ _ _ methods_made eq_refl.
  have methods_count := CompLayout.make_ctor_context_assumption_count _ _ _ _ _ _ _ _ _ _ _ methods_made.
  cbn in methods_count.
  rw (assumption_context_length _ methods_assumptions) Nat.add_0_r in methods_count.
  repeat split; try assumption; try reflexivity; try now symmetry.
  eexists. split; [reflexivity|].
  exact (generated_fix_context_return_sorts _ _ _ _ _ _ _ _ returns).
Qed.

(** A method's de Bruijn position after closing is below all fields and
    local arguments, at the index of its method within the shared prefix. *)
Definition elim_method_index kn (mib : mutual_inductive_body) u i
    (idecl : one_inductive_body) k (ctor : constructor_body) : nat :=
  let '(_, nonuniform) :=
    get_params_sep (PCUICUniformParameters.count_uniform_parameters kn mib) mib u in
  let previous := fold_left (fun n body => n + #|body.(ind_ctors)|)
    (firstn i mib.(ind_bodies)) 0 in
  #|ctor.(cstr_args)| + (#|nonuniform| + #|get_indices u idecl| + 1) +
    (#|constructors mib| - S (previous + k)).


(** Apply the generated layout theorem to a selected definition accepted
    by ElimGuard, while preserving the original annotated application. *)

(** A witnessed body prefix contributes exactly its number of binders to
    the executable leading-branch view. *)
Lemma elim_branch_at_body_prefix body Δ core :
  elim_body_prefix body Δ core ->
  forall k,
  elim_branch_at body k =
    option_map (fun '(depth, br) => ((#|Δ| + depth)%nat, br))
      (elim_branch_at core k).
Proof.
  intros prefix. induction prefix as [ci p c branches|na sa sb A B b Δ core prefix ih|na s value A b B Δ core prefix ih];
    intro k; cbn [elim_branch_at length Nat.add].
  - now destruct (nth_error branches k).
  - rw ih length_app.
    destruct (elim_branch_at core k) as [[depth br]|]; [|reflexivity].
    cbn [length option_map]. f_equal. f_equal. lia.
  - rw ih length_app.
    destruct (elim_branch_at core k) as [[depth br]|]; [|reflexivity].
    cbn [length option_map]. f_equal. f_equal. lia.
Qed.

Lemma elim_branch_at_prefix body Δ ci p scrutinee branches k br :
  elim_body_prefix body Δ (tCase ci p scrutinee branches) ->
  nth_error branches k = Some br ->
  elim_branch_at body k = Some (#|Δ|, br).
Proof.
  intros prefix selected.
  rw (elim_branch_at_body_prefix _ _ _ prefix).
  cbn [elim_branch_at]. rw selected. cbn. now rw Nat.add_0_r.
Qed.

End BranchLayout.

Module HypothesisTransport.
Import BranchLayout.

(** Closing commutes with the branch-local telescope of a hypothesis.
    Its recursive head receives the shared arguments before the
    non-uniform parameters and indices computed by the field. *)
(** Keep the actual declarations of the hypothesis while finding its
    recursive application. This does not rebuild lambda annotations. *)
Fixpoint peel_eliminator_hypothesis (body : term) : context * term :=
  match body with
  | tLambda na sA _ A _ b =>
    let '(Δ, call) := peel_eliminator_hypothesis b in
    (Δ ++ [vass na sA A], call)
  | tLetIn na s value A b _ =>
    let '(Δ, call) := peel_eliminator_hypothesis b in
    (Δ ++ [vdef na s value A], call)
  | _ => ([], body)
  end.

Definition retained_hypothesis_decl (decl : context_decl) : context_decl :=
  let keep := fun t => PCUICNamelessDef.nl (annotation_skeleton t) in
  match decl.(decl_body) with
  | None => vass (anonymize decl.(decl_name)) Sort.type0 (keep decl.(decl_type))
  | Some value => vdef (anonymize decl.(decl_name)) Sort.type0
      (keep value) (keep decl.(decl_type))
  end.

Lemma peel_eliminator_hypothesis_skeleton body :
  let '(Δ, call) := peel_eliminator_hypothesis body in
  peel_eliminator_hypothesis (PCUICNamelessDef.nl (annotation_skeleton body)) =
    (map retained_hypothesis_decl Δ, PCUICNamelessDef.nl (annotation_skeleton call)).
Proof.
  induction body; cbn [peel_eliminator_hypothesis annotation_skeleton PCUICNamelessDef.nl];
    try reflexivity.
  - destruct (peel_eliminator_hypothesis body3) as [Δ call].
    now rw IHbody3 map_app.
  - destruct (peel_eliminator_hypothesis body3) as [Δ call].
    now rw IHbody3 map_app.
Qed.

Lemma peel_eliminator_hypothesis_close Δ T s body ctx call :
  peel_eliminator_hypothesis body = (ctx, call) ->
  peel_eliminator_hypothesis (it_mkLambda_or_LetIn Δ T s body) = (ctx ++ Δ, call).
Proof.
  induction Δ as [|decl Δ ih] in T, s, body, ctx, call |- *; intro peeled.
  - cbn [it_mkLambda_or_LetIn List.fold_left fst]. now rw app_nil_r.
  - change (decl :: Δ) with ([decl] ++ Δ). rw it_mkLambda_or_LetIn_app.
    have wrapped : peel_eliminator_hypothesis (it_mkLambda_or_LetIn [decl] T s body) =
      (ctx ++ [decl], call).
    { destruct decl as [na [value|] A sA];
        cbn [it_mkLambda_or_LetIn List.fold_left fst snd mkLambda_or_LetIn
          decl_body peel_eliminator_hypothesis];
        now rw peeled. }
    rw (ih _ _ _ _ _ wrapped). now rw app_assoc.
Qed.

Lemma peel_eliminator_hypothesis_apps position spine :
  peel_eliminator_hypothesis (mkApps (tRel position) spine) =
    ([], mkApps (tRel position) spine).
Proof.
  induction spine as [|annot spine ih] using rev_ind; [reflexivity|].
  rw mkApps_app. reflexivity.
Qed.

(** The actual hypothesis has the same local telescope and recursive
    head up to the guard erasure. In the actual application spine, the
    annotation caches needed by the model are still available. *)
Lemma elim_hypothesis_application_retained_equal actual canonical Δ T s position canonical_spine :
  PCUICNamelessDef.nl (annotation_skeleton actual) = PCUICNamelessDef.nl (annotation_skeleton canonical) ->
  canonical = it_mkLambda_or_LetIn Δ T s (mkApps (tRel position) canonical_spine) ->
  ∑ Δ' core actual_spine,
    peel_eliminator_hypothesis actual = (Δ', core) ×
    map retained_hypothesis_decl Δ' = map retained_hypothesis_decl Δ ×
    core = mkApps (tRel position) actual_spine ×
    map (fun arg => PCUICNamelessDef.nl (annotation_skeleton arg.(aa_arg))) actual_spine =
    map (fun arg => PCUICNamelessDef.nl (annotation_skeleton arg.(aa_arg))) canonical_spine.
Proof.
  intros same ->.
  have retain_actual := peel_eliminator_hypothesis_skeleton actual.
  have retain_canonical := peel_eliminator_hypothesis_skeleton
    (it_mkLambda_or_LetIn Δ T s (mkApps (tRel position) canonical_spine)).
  rw (peel_eliminator_hypothesis_close _ _ _ _ _ _
    (peel_eliminator_hypothesis_apps position canonical_spine)) in retain_canonical.
  destruct (peel_eliminator_hypothesis actual) as [Δ' core] eqn:peeled.
  rw same retain_canonical in retain_actual.
  injection retain_actual as context_eq term_eq.
  destruct (elim_method_application_retained_equal _ _ _ _ (eq_sym term_eq) eq_refl)
    as [spine [call_eq args_eq]].
  exists Δ', core, spine. exact (eq_refl, (eq_sym context_eq, (call_eq, args_eq))).
Qed.

Lemma context_arguments_rel_below ctx offset :
  Forall (fun t => exists i, t = tRel i /\ i < offset + #|ctx|)
    (context_arguments ctx offset).
Proof.
  induction ctx as [|decl tail ih] in offset |- *; [constructor|].
  rw BodyTyping.BranchResults.context_arguments_cons_offset.
  apply List.Forall_app. split.
  - eapply Forall_impl; [exact (ih (S offset))|].
    intros term [i [-> bound]]. exists i. split; [reflexivity|]. cbn in *. lia.
  - destruct decl.(decl_body); [constructor|].
    constructor; [|constructor]. exists offset. split; [reflexivity|]. cbn. lia.
Qed.

Lemma context_arguments_retained_inversion ctx offset args :
  map (fun t => PCUICNamelessDef.nl (annotation_skeleton t)) args =
  map (fun t => PCUICNamelessDef.nl (annotation_skeleton t)) (context_arguments ctx offset) ->
  args = context_arguments ctx offset.
Proof.
  have shape := context_arguments_rel_below ctx offset.
  induction shape as [|head tail [i [-> bound]] shape ih] in args |- *.
  - now destruct args.
  - destruct args as [|actual args]; [discriminate|].
    cbn [map]. intros [= same tail_eq].
    destruct actual; try discriminate. cbn in same. injection same as ->.
    now rw (ih _ tail_eq).
Qed.

Local Lemma mapped_snoc_inv {A B} (f : A -> B) args prefix final :
  map f args = prefix ++ [final] ->
  ∑ front last, args = front ++ [last] × f last = final.
Proof.
  destruct args as [|last front] using rev_ind.
  - destruct prefix; discriminate.
  - rw map_app. cbn [map]. intro same.
    destruct (last_inv _ _ _ _ _ same) as [_ final_eq].
    exists front, last. exact (eq_refl, final_eq).
Qed.

(** The recursive call keeps the source field at the end of its argument
    list, applied to the explicit local variables in telescope order. *)
(** Read the callee and the structural argument from the generated
    application. A recursive hypothesis already carries the shared arguments. *)
Lemma direct_ih_structural_argument_field kn mib nuniform Γ shared_args offset position
    ty sd proof actual
    (layout : generated_hypothesis_layout kn mib nuniform Γ shared_args offset position ty sd proof) :
  nl (annotation_skeleton actual) = nl (annotation_skeleton proof) ->
  let source_locals := (gen_hyp_telescope _ _ _ _ _ _ _ _ _ _ layout) in
  let source_args := (gen_hyp_args _ _ _ _ _ _ _ _ _ _ layout) in
  let component := (gen_hyp_inductive _ _ _ _ _ _ _ _ _ _ layout).(inductive_ind) in
  ∑ (locals : context) (core : term) (fixed varying : list app_annot) (structural : app_annot)
    (field_spine : list app_annot),
    peel_eliminator_hypothesis actual = (locals, core) ×
    #|locals| = #|source_locals| ×
    core = mkApps (tRel (offset + (#|mib.(ind_bodies)| - S component) + #|source_locals|))
      (fixed ++ varying ++ [structural]) ×
    map (fun annot => nl (annotation_skeleton annot.(aa_arg))) fixed =
      map (fun t => nl (annotation_skeleton t)) (map (lift0 #|source_locals|) shared_args) ×
    structural.(aa_arg) = mkApps (tRel (position + #|source_locals|)) field_spine ×
    map aa_arg field_spine = context_arguments source_locals 0 ×
    map retained_hypothesis_decl locals = map retained_hypothesis_decl source_locals ×
    map (fun annot => nl (annotation_skeleton annot.(aa_arg))) varying =
      map (fun t => nl (annotation_skeleton t)) (skipn nuniform source_args).
Proof.
  cbn zeta. intros retained.
  have canonical := gen_hyp_closed _ _ _ _ _ _ _ _ _ _ layout.
  rewrite (gen_hyp_call_body _ _ _ _ _ _ _ _ _ _ layout) in canonical.
  destruct (elim_hypothesis_application_retained_equal _ _ _ _ _ _ _ retained canonical)
    as (locals & core & spine & peeled & same_locals & core_shape & arguments).
  have locals_width := f_equal (@length _) same_locals.
  rw !length_map in locals_width.
  have canonical_args := f_equal (map (fun t => nl (annotation_skeleton t)))
    (gen_hyp_arguments _ _ _ _ _ _ _ _ _ _ layout).
  rewrite map_map app_assoc map_app in canonical_args.
  rewrite canonical_args in arguments.
  destruct (mapped_snoc_inv _ _ _ _ arguments) as (prefix & structural & -> & structural_eq).
  set (width := #|shared_args|).
  set (fixed := firstn width prefix).
  set (varying := skipn width prefix).
  have split := firstn_skipn width prefix.
  destruct (elim_apply_source_rel_spine _ _ _ _
    (gen_hyp_field_applied _ _ _ _ _ _ _ _ _ _ layout))
    as (field_spine & field_shape & field_arguments).
  destruct (elim_method_application_retained_equal _ _ _ _ structural_eq field_shape)
    as (actual_field_spine & actual_field_shape & actual_field_arguments).
  exists locals, core, fixed, varying, structural, actual_field_spine.
  split; [exact peeled|]. split; [exact locals_width|].
  split; [now unfold fixed, varying; rw app_assoc split|].
  have prefix_shape : map (fun annot => nl (annotation_skeleton annot.(aa_arg))) prefix =
      map (fun t => nl (annotation_skeleton t)) (map (lift0 #|gen_hyp_telescope _ _ _ _ _ _ _ _ _ _ layout|) shared_args) ++
      map (fun t => nl (annotation_skeleton t)) (skipn nuniform (gen_hyp_args _ _ _ _ _ _ _ _ _ _ layout)).
  { rewrite !map_app in arguments. now apply app_inj_tail in arguments as [same _]. }
  have field_exact : map aa_arg actual_field_spine = map aa_arg field_spine.
  { rewrite field_arguments. apply context_arguments_retained_inversion.
    now rewrite -field_arguments !map_map. }
  split.
  - unfold fixed. rw -firstn_map prefix_shape firstn_app_left; try reflexivity.
    unfold width. now rw !length_map.
  - split; [exact actual_field_shape|]. split; [now rw field_exact|].
    split; [exact same_locals|].
    unfold varying. rw -skipn_map prefix_shape skipn_all_app_eq; try reflexivity.
    unfold width. now rw !length_map.
Qed.

(** Coordinates used by the generator when moving a constructor argument
    from its declaration to the open eliminator branch. *)
Record recursive_field_lifting := {
  field_universes : Instance.t;
  field_varying_parameters : nat;
  field_indices : nat;
  field_inserted_binders : nat;
  field_uniform_arguments : nat;
}.

Definition lift_raw_recursive_locals (layout : recursive_field_lifting)
    raw_width position (locals : context) : context :=
  lift_context (S position) 0
    (lift_context (S layout.(field_indices)) (raw_width - S position)
      (lift_context layout.(field_inserted_binders)
        (layout.(field_varying_parameters) + raw_width - S position)
        (subst_instance layout.(field_universes) locals))).

Definition lift_raw_recursive_args (layout : recursive_field_lifting)
    raw_width position local_count (args : list term) : list term :=
  map (fun arg => lift (S position) local_count
      (lift (S layout.(field_indices)) (local_count + (raw_width - S position))
        (lift layout.(field_inserted_binders)
          (local_count + (layout.(field_varying_parameters) + raw_width - S position))
          (subst_instance layout.(field_universes) arg)))) args.

Lemma context_arguments_lift_raw_recursive_locals layout raw_width position locals offset :
  context_arguments (lift_raw_recursive_locals layout raw_width position locals) offset =
  context_arguments locals offset.
Proof.
  unfold lift_raw_recursive_locals.
  now rw !context_arguments_lift PCUICFixElimGuardUniverses.context_arguments_subst_instance.
Qed.

Definition lifted_recursive_field (lifting : recursive_field_lifting)
    (raw_fields : context) position ind open_locals open_args : Type :=
  ∑ raw raw_locals raw_instance raw_args raw_sort,
    nth_error raw_fields position = Some raw ×
    raw.(decl_body) = None ×
    PCUICEliminators.decompose_prod_decls raw.(decl_type) raw.(decl_sort) =
      (raw_locals, tInd ind raw_instance raw_args, raw_sort) ×
    open_locals = lift_raw_recursive_locals lifting #|raw_fields| position raw_locals ×
    open_args = lift_raw_recursive_args lifting #|raw_fields| position #|raw_locals| raw_args.

Inductive generated_method_argument kn mib Γ (outer : context) depth (raw_fields : context) lifting : term -> Type :=
| generated_argument_variable i : i < depth ->
    generated_method_argument kn mib Γ outer depth raw_fields lifting (tRel i)
| generated_argument_hypothesis i ty s proof : i < depth ->
    forall layout : generated_hypothesis_layout kn mib lifting.(field_uniform_arguments) Γ
      (context_arguments outer depth) (depth + #|outer|) i ty s proof,
    lifted_recursive_field lifting raw_fields i (gen_hyp_inductive _ _ _ _ _ _ _ _ _ _ layout)
      (gen_hyp_telescope _ _ _ _ _ _ _ _ _ _ layout) (gen_hyp_args _ _ _ _ _ _ _ _ _ _ layout) ->
    generated_method_argument kn mib Γ outer depth raw_fields lifting proof.

Lemma context_arguments_generated_method kn mib Γ outer depth raw_fields lifting Δ offset :
  offset + #|Δ| <= depth ->
  All (generated_method_argument kn mib Γ outer depth raw_fields lifting) (context_arguments Δ offset).
Proof.
  induction Δ as [|decl tail ih] in offset |- *; intro bound; [constructor|].
  rw PCUICEliminatorsCorrect.BodyTyping.BranchResults.context_arguments_cons_offset.
  apply All_app_inv; [apply ih; cbn [length] in bound; lia|].
  destruct decl.(decl_body); [constructor|].
  constructor; [apply generated_argument_variable; cbn [length] in bound; lia|constructor].
Qed.

Lemma raw_generator_field_lookup u (ctor : constructor_body) varying indices extra q (d : context_decl) :
  let fields := lift_context (S indices) 0
    (lift_context extra varying (PCUICEliminators.get_args u ctor).1) in
  nth_error fields q = Some d ->
  ∑ raw,
    nth_error ctor.(cstr_args) q = Some raw ×
    d = map_decl (lift (S indices) (#|ctor.(cstr_args)| - S q))
      (map_decl (lift extra (varying + #|ctor.(cstr_args)| - S q)) (subst_instance u raw)).
Proof.
  cbn zeta.
  unfold PCUICEliminators.get_args. cbn [fst].
  rw !nth_error_lift_context lift_context_length subst_instance_length.
  change (nth_error (subst_instance u ctor.(cstr_args)) q) with
    (nth_error (map (subst_instance u) ctor.(cstr_args)) q).
  rw nth_error_map.
  destruct (nth_error ctor.(cstr_args) q) as [raw|] eqn:source; cbn [option_map]; [|discriminate].
  by intros [= <-]; exists raw.
Qed.

Lemma raw_generator_trace_lookup u (ctor : constructor_body) varying indices extra p q d :
  let fields := lift_context (S indices) 0
    (lift_context extra varying (PCUICEliminators.get_args u ctor).1) in
  nth_error (List.rev (mapi (fun pos decl => (pos, decl)) fields)) p = Some (q, d) ->
  ∑ raw,
    nth_error ctor.(cstr_args) q = Some raw ×
    d = map_decl (lift (S indices) (#|ctor.(cstr_args)| - S q))
      (map_decl (lift extra (varying + #|ctor.(cstr_args)| - S q)) (subst_instance u raw)).
Proof.
  intros fields selected.
  have bound := nth_error_Some_length selected.
  rw List.length_rev mapi_length in bound.
  have trace_bound : p < #|mapi (fun pos decl => (pos, decl)) fields| by now rw mapi_length.
  rw (nth_error_rev_inv _ _ trace_bound) mapi_length nth_error_mapi in selected.
  destruct (nth_error fields (#|fields| - S p)) as [decl|] eqn:at_field;
    cbn [option_map] in selected; [|discriminate].
  injection selected as <- <-.
  exact (raw_generator_field_lookup _ _ _ _ _ _ _ at_field).
Qed.

Lemma raw_decompose_prod_decls_instance t s u :
  let '(ctx, head, r) := PCUICEliminators.decompose_prod_decls t s in
  PCUICEliminators.decompose_prod_decls (subst_instance u t) (subst_instance_sort u s) =
    (subst_instance u ctx, subst_instance u head, subst_instance_sort u r).
Proof.
  induction t in s |- *; cbn [PCUICEliminators.decompose_prod_decls subst_instance subst_instance_constr];
    try reflexivity.
  - specialize (IHt2 sB).
    destruct (PCUICEliminators.decompose_prod_decls t2 sB) as [[ctx head] r].
    change ((let '(ctx', head', s') := PCUICEliminators.decompose_prod_decls (subst_instance u t2) (subst_instance_sort u sB) in
      (ctx' ++ [vass na (subst_instance_sort u sA) (subst_instance u t1)], head', s')) =
      (subst_instance u (ctx ++ [vass na sA t1]), subst_instance u head, subst_instance_sort u r)).
    rw IHt2.
    f_equal. f_equal. symmetry.
    exact (List.map_app (fun d : context_decl => subst_instance u d) ctx [vass na sA t1]).
  - specialize (IHt3 s).
    destruct (PCUICEliminators.decompose_prod_decls t3 s) as [[ctx head] r].
    change ((let '(ctx', head', s') := PCUICEliminators.decompose_prod_decls (subst_instance u t3) (subst_instance_sort u s) in
      (ctx' ++ [vdef na (subst_instance_sort u sB) (subst_instance u t1) (subst_instance u t2)], head', s')) =
      (subst_instance u (ctx ++ [vdef na sB t1 t2]), subst_instance u head, subst_instance_sort u r)).
    rw IHt3.
    f_equal. f_equal. symmetry.
    exact (List.map_app (fun d : context_decl => subst_instance u d) ctx [vdef na sB t1 t2]).
Qed.

Lemma raw_generator_recursive_trace_head u (ctor : constructor_body) varying indices extra p q d
    locals ind instance args r :
  let fields := lift_context (S indices) 0 (lift_context extra varying (PCUICEliminators.get_args u ctor).1) in
  nth_error (List.rev (mapi (fun pos decl => (pos, decl)) fields)) p = Some (q, d) ->
  d.(decl_body) = None ->
  PCUICEliminators.decompose_prod_decls (lift0 (S q) d.(decl_type)) d.(decl_sort) =
    (locals, tInd ind instance args, r) ->
  ∑ raw raw_locals raw_instance raw_args raw_sort,
    nth_error ctor.(cstr_args) q = Some raw ×
    raw.(decl_body) = None ×
    PCUICEliminators.decompose_prod_decls raw.(decl_type) raw.(decl_sort) =
      (raw_locals, tInd ind raw_instance raw_args, raw_sort) ×
    let before_field := (#|ctor.(cstr_args)| - S q)%nat in
    let parameter_cut := (varying + #|ctor.(cstr_args)| - S q)%nat in
    let local_count := #|raw_locals| in
    (locals = lift_context (S q) 0 (lift_context (S indices) before_field
      (lift_context extra parameter_cut (subst_instance u raw_locals)))) ×
    (args = map (fun arg => lift (S q) (local_count + 0) (lift (S indices) (local_count + before_field)
      (lift extra (local_count + parameter_cut) (subst_instance u arg)))) raw_args).
Proof.
  cbn zeta. intros trace assumption decomp.
  destruct (raw_generator_trace_lookup _ _ _ _ _ _ _ _ trace) as [raw [at_raw ->]].
  cbn [map_decl decl_body decl_type decl_sort subst_instance subst_instance_context
    subst_instance_decl map_decl_su] in assumption, decomp.
  assert (raw_assumption : raw.(decl_body) = None).
  { destruct raw.(decl_body); cbn in assumption; [discriminate|reflexivity]. }
  set (n := (#|cstr_args ctor| - S q)%nat) in *.
  set (k := (varying + #|cstr_args ctor| - S q)%nat) in *.
  change (PCUICEliminators.decompose_prod_decls (lift0 (S q) (lift (S indices) n (lift extra k
    (PCUICAst.subst_instance_constr u raw.(decl_type))))) (subst_instance_sort u raw.(decl_sort)) =
    (locals, tInd ind instance args, r)) in decomp.
  destruct (PCUICEliminators.decompose_prod_decls raw.(decl_type) raw.(decl_sort))
    as [[raw_locals head] raw_sort] eqn:raw_view.
  have instance_view := raw_decompose_prod_decls_instance raw.(decl_type) raw.(decl_sort) u.
  rw raw_view in instance_view.
  have first := decompose_prod_decls_lift (PCUICAst.subst_instance_constr u raw.(decl_type))
    (subst_instance_sort u raw.(decl_sort)) extra k.
  rewrite instance_view in first.
  have second := decompose_prod_decls_lift (lift extra k (PCUICAst.subst_instance_constr u raw.(decl_type)))
    (subst_instance_sort u raw.(decl_sort)) (S indices) n.
  rewrite first in second.
  have third := decompose_prod_decls_lift (lift (S indices) n (lift extra k (PCUICAst.subst_instance_constr u raw.(decl_type))))
    (subst_instance_sort u raw.(decl_sort)) (S q) 0.
  rewrite second in third.
  rewrite third in decomp.
  destruct head; cbn [lift subst_instance subst_instance_constr] in decomp; try discriminate.
  have same_locals := f_equal (fun triple : context * term * sort => triple.1.1) decomp.
  have same_head := f_equal (fun triple : context * term * sort => triple.1.2) decomp.
  cbn [fst snd] in same_locals, same_head.
  injection same_head as same_ind same_instance same_args.
  subst ind.
  eexists raw, raw_locals, _, _, raw_sort.
  split; [exact at_raw|]. split; [exact raw_assumption|]. split; [exact raw_view|].
  cbn zeta. split; [exact (eq_sym same_locals)|].
  symmetry. rewrite !lift_context_length subst_instance_length !map_map in same_args.
  exact same_args.
Qed.

Lemma field_call_arguments_generated_method kn mib Γ outer depth raw_fields lifting entries calls :
  All (fun entry => entry.1 < depth ×
    (forall locals ind instance args rs,
      entry.2.(decl_body) = None ->
      decompose_prod_decls (lift0 (S entry.1) entry.2.(decl_type)) entry.2.(decl_sort) =
        (locals, tInd ind instance args, rs) ->
      lifted_recursive_field lifting raw_fields entry.1 ind locals args)) entries ->
  All2 (PCUICEliminatorsCorrect.BodyTyping.FieldSubstitutions.field_call_equation kn mib lifting.(field_uniform_arguments) Γ
      (context_arguments outer depth) (depth + #|outer|)) entries calls ->
  All (generated_method_argument kn mib Γ outer depth raw_fields lifting) (PCUICEliminatorsCorrect.BodyTyping.FieldSubstitutions.field_call_arguments entries calls).
Proof.
  intros bounded trace.
  induction trace as [|[position decl] call entries calls made trace ih];
    [constructor|].
  inversion bounded as [|entry rest entry_bound tail_bound]; subst.
  specialize (ih tail_bound).
  destruct entry_bound as [in_scope raw_view].
  unfold PCUICEliminatorsCorrect.BodyTyping.FieldSubstitutions.field_call_equation in made.
  cbn [PCUICEliminatorsCorrect.BodyTyping.FieldSubstitutions.field_call_arguments fst snd] in made |- *.
  destruct decl.(decl_body) eqn:assumption; [exact ih|].
  constructor; [now apply generated_argument_variable|].
  destruct call as [proof|]; [|exact ih].
  constructor; [|exact ih].
  have layout := generated_hypothesis_layout_of _ _ _ _ _ _ _ _ _ _ made.
  refine (generated_argument_hypothesis _ _ _ _ _ _ _ position _ _ proof in_scope layout _).
  exact (raw_view _ _ _ _ _ assumption (gen_hyp_exposed _ _ _ _ _ _ _ _ _ _ layout)).
Qed.

(** Each recursive application identifies its mutual component and its
    constructor field. The structural argument is that field applied to
    the variables of the hypothesis telescope. Keep the actual application
    annotations for semantic interpretation. *)
Inductive actual_eliminator_argument (outer : context) nfix depth (raw_fields : context) (kn : kername) lifting : term -> Type :=
| actual_argument_variable i : i < depth ->
    actual_eliminator_argument outer nfix depth raw_fields kn lifting (tRel i)
| actual_argument_hypothesis term locals core component fixed varying structural
    position source_locals source_args field_spine :
    component < nfix -> position < depth ->
    lifted_recursive_field lifting raw_fields position (mkInd kn component) source_locals source_args ->
    peel_eliminator_hypothesis term = (locals, core) ->
    #|locals| = #|source_locals| ->
    core = mkApps (tRel (#|locals| + depth + #|outer| + (nfix - S component)))
      (fixed ++ varying ++ [structural]) ->
    map aa_arg fixed = map (lift0 (#|locals| + depth)) (context_arguments outer 0) ->
    structural.(aa_arg) = mkApps (tRel (position + #|locals|)) field_spine ->
    map aa_arg field_spine = context_arguments source_locals 0 ->
    map retained_hypothesis_decl locals = map retained_hypothesis_decl source_locals ->
    map (fun annot => nl (annotation_skeleton annot.(aa_arg))) varying =
      map (fun arg => nl (annotation_skeleton arg))
        (skipn lifting.(field_uniform_arguments) source_args) ->
    actual_eliminator_argument outer nfix depth raw_fields kn lifting term.

Lemma actual_method_argument_from_generated kn mib Γ outer depth raw_fields lifting original actual :
  generated_method_argument kn mib Γ outer depth raw_fields lifting original ->
  nl (annotation_skeleton actual) = nl (annotation_skeleton original) ->
  actual_eliminator_argument outer #|mib.(ind_bodies)| depth raw_fields kn lifting actual ×
  (forall j, actual = tRel j -> original = tRel j).
Proof.
  intros generated retained.
  destruct generated as [i below|pos ty sd proof below layout field_at].
  - destruct actual; try discriminate. injection retained as ->.
    split; [now constructor|now intros j [= ->]].
  - destruct (direct_ih_structural_argument_field _ _ _ _ _ _ _ _ _ _ _ layout retained)
      as (locals & core & fixed & varying & structural & field_spine &
          peeled & locals_width & core_eq & fixed_args & field_eq & field_args &
          locals_exact & varying_exact).
    set j := (gen_hyp_inductive _ _ _ _ _ _ _ _ _ _ layout).(inductive_ind).
    have in_decl := nth_error_Some_length (gen_hyp_selected _ _ _ _ _ _ _ _ _ _ layout).
    have field_ind : gen_hyp_inductive _ _ _ _ _ _ _ _ _ _ layout = mkInd kn j.
    { unfold j. destruct (gen_hyp_inductive _ _ _ _ _ _ _ _ _ _ layout) as [mind component] eqn:ind.
      have same := gen_hyp_mind _ _ _ _ _ _ _ _ _ _ layout. now rw ind /= in same; subst mind. }
    rw field_ind in field_at.
    have fixed_exact : map aa_arg fixed = map (lift0 (#|locals| + depth)) (context_arguments outer 0).
    { rw (lift_context_arguments_above outer 0 _ 0 ltac:(lia)) Nat.add_0_r.
      apply context_arguments_retained_inversion.
      rw map_map fixed_args locals_width. now rw lift_context_arguments_above. }
    rw -locals_width in core_eq field_eq.
    fold j in core_eq.
    replace (depth + #|outer| + (#|mib.(ind_bodies)| - S j) + #|locals|)
      with (#|locals| + depth + #|outer| + (#|mib.(ind_bodies)| - S j)) in core_eq by lia.
    split.
    + exact (actual_argument_hypothesis _ _ _ _ _ _ _ _ _ j fixed varying structural
        pos _ _ field_spine in_decl below field_at peeled locals_width core_eq
        fixed_exact field_eq field_args locals_exact varying_exact).
    + intros q ->. cbn [peel_eliminator_hypothesis] in peeled.
      injection peeled as _ <-.
      destruct (mkApps_nisApp (eq_sym core_eq) eq_refl) as [_ empty].
      apply (f_equal (@length app_annot)) in empty.
      rewrite !length_app in empty. cbn in empty. lia.
Qed.

Lemma actual_method_arguments_from_generated kn mib Γ outer depth raw_fields lifting source actual :
  All (generated_method_argument kn mib Γ outer depth raw_fields lifting) source ->
  map (fun t => nl (annotation_skeleton t)) actual = map (fun t => nl (annotation_skeleton t)) source ->
  All (actual_eliminator_argument outer #|mib.(ind_bodies)| depth raw_fields kn lifting) actual ×
  All2 (fun original term => forall j, term = tRel j -> original = tRel j) source actual.
Proof.
  intros shapes.
  induction shapes as [|original source p shapes IHshapes] in actual |- *;
    destruct actual as [|arg actual]; try discriminate.
  - intros _. split; constructor.
  - cbn [map]. intros [= same tail].
    destruct (IHshapes _ tail) as [classified origins].
    destruct (actual_method_argument_from_generated _ _ _ _ _ _ _ _ _ p same)
      as [argument origin].
    split; now constructor.
Qed.

Lemma generated_hypothesis_not_variable kn mib nuniform Γ shared_args offset position ty sd proof q :
  generated_hypothesis_layout kn mib nuniform Γ shared_args offset position ty sd proof ->
  proof <> tRel q.
Proof.
  intros layout same.
  have peeled := f_equal peel_eliminator_hypothesis same.
  rewrite (gen_hyp_closed _ _ _ _ _ _ _ _ _ _ layout)
    (gen_hyp_call_body _ _ _ _ _ _ _ _ _ _ layout) in peeled.
  rewrite (peel_eliminator_hypothesis_close _ _ _ _ _ _
    (peel_eliminator_hypothesis_apps _ _)) in peeled.
  cbn [peel_eliminator_hypothesis] in peeled.
  injection peeled as _ call.
  destruct (mkApps_nisApp call eq_refl) as [_ empty].
  have arguments := gen_hyp_arguments _ _ _ _ _ _ _ _ _ _ layout.
  rewrite empty in arguments.
  apply (f_equal (@length term)) in arguments.
  rewrite !length_app in arguments. cbn in arguments. lia.
Qed.

Lemma field_call_arguments_variable_bound kn mib nuniform Γ shared_args offset entries calls width :
  All (fun entry => entry.1 < width) entries ->
  All2 (PCUICEliminatorsCorrect.BodyTyping.FieldSubstitutions.field_call_equation
    kn mib nuniform Γ shared_args offset) entries calls ->
  forall q, In (tRel q)
    (PCUICEliminatorsCorrect.BodyTyping.FieldSubstitutions.field_call_arguments entries calls) ->
    q < width.
Proof.
  intros bounds trace.
  induction trace as [|[position decl] call entries calls made trace IH]; [contradiction|].
  inversion bounds as [|entry rest below tail]; subst.
  specialize (IH tail).
  unfold PCUICEliminatorsCorrect.BodyTyping.FieldSubstitutions.field_call_equation in made.
  cbn [PCUICEliminatorsCorrect.BodyTyping.FieldSubstitutions.field_call_arguments fst snd] in made |- *.
  destruct decl.(decl_body); [exact IH|].
  intros q [ordinary|rest].
  - injection ordinary as <-. exact below.
  - destruct call as [proof|]; [|now apply IH].
    destruct rest as [same|rest]; [|now apply IH].
    exfalso. eapply generated_hypothesis_not_variable.
    + now apply generated_hypothesis_layout_of.
    + exact same.
Qed.

Local Open Scope sigma_scope.

(** The shared relative variables cancel a weakening above their slots,
    including under binders. *)
(** Closing the open entry removes the original fixpoint slots. References
    beyond the shared prefix remain lifted past the new fixpoint slots. *)
Import BodyTyping.FieldSubstitutions.

(** Recover the source field position and whether a method argument is an
    induction hypothesis. The term's cached annotations do not enter the
    comparison. *)
Definition method_field_term_slot (argument : term) : option (nat * bool) :=
  let '(locals, core) := peel_eliminator_hypothesis argument in
  let '(head, args) := decompose_app core in
  match List.rev args with
  | [] => match locals, head with
          | [], tRel q => Some (q, false)
          | _, _ => None
          end
  | structural :: _ =>
      match (decompose_app structural.(aa_arg)).1 with
      | tRel q => Some (q - #|locals|, true)
      | _ => None
      end
  end.

Lemma method_field_term_slot_hypothesis argument locals core rel fixed varying structural q field_spine :
  peel_eliminator_hypothesis argument = (locals, core) ->
  core = mkApps (tRel rel) (fixed ++ varying ++ [structural]) ->
  structural.(aa_arg) = mkApps (tRel (q + #|locals|)) field_spine ->
  method_field_term_slot argument = Some (q, true).
Proof.
  intros peeled body field.
  unfold method_field_term_slot.
  rw peeled body decompose_app_mkApps //= !List.rev_app_distr /=.
  now rw field decompose_app_mkApps //= Nat.add_sub.
Qed.

Definition generated_branch_field_slots (entries : list (nat * context_decl))
    (calls : list (option term)) : list (option (nat * bool)) :=
  flat_map (fun '((q, decl), call) =>
    match decl.(decl_body) with
    | Some _ => []
    | None => Some (q, false) :: match call with Some _ => [Some (q, true)] | None => [] end
    end) (combine entries calls).

(** The field trace determines the order of constructor arguments and IHs. *)
Lemma direct_generated_branch_field_slots kn mib Γ shared_args offset
    nuniform entries field_calls actual :
  All2 (field_call_equation kn mib nuniform Γ shared_args offset) entries field_calls ->
  map (fun t => nl (annotation_skeleton t)) actual =
  map (fun t => nl (annotation_skeleton t)) (field_call_arguments entries field_calls) ->
  map method_field_term_slot actual = generated_branch_field_slots entries field_calls.
Proof.
  intros trace.
  induction trace as [|[q decl] call entries field_calls made trace ih] in actual |- *.
  - destruct actual; [reflexivity|discriminate].
  - unfold field_call_equation in made.
    cbn [field_call_arguments fst snd] in made |- *.
    unfold generated_branch_field_slots.
    cbn [combine flat_map]. fold (generated_branch_field_slots entries field_calls).
    destruct decl.(decl_body) as [value|] eqn:body; cbn [app].
    + exact (ih actual).
    + destruct actual as [|value actual]; [discriminate|].
      cbn [map].
      intros [= ordinary remaining].
      assert (value_eq : value = tRel q).
      { destruct value; try discriminate. now injection ordinary as ->. }
      subst value. cbn [method_field_term_slot peel_eliminator_hypothesis decompose_app decompose_app_rec].
      f_equal.
      destruct call as [proof|]; [|exact (ih actual remaining)].
      destruct actual as [|hyp actual]; [discriminate|].
      cbn [map] in remaining |- *.
      injection remaining as hyp_match rest_match.
      have layout := generated_hypothesis_layout_of _ _ _ _ _ _ _ _ _ _ made.
      destruct (direct_ih_structural_argument_field _ _ _ _ _ _ _ _ _ _ _ layout hyp_match)
        as (locals & core & fixed & varying & structural & field_spine &
            peeled & locals_width & call_eq & _ & field_eq & _).
      rw -locals_width in field_eq.
      rewrite (method_field_term_slot_hypothesis _ _ _ _ _ _ _ _ _ peeled call_eq field_eq).
      now rewrite (ih actual rest_match).
Qed.


(** Closing a branch keeps the order of the constructor arguments and
    retains the field selected by each generated induction hypothesis. *)
End HypothesisTransport.


Module BranchDescriptors.
Import BranchLayout HypothesisTransport BodyTyping.FieldSubstitutions.


Definition elim_retained_spine (spine : list app_annot) : list term :=
  map (fun annot => PCUICNamelessDef.nl (annotation_skeleton annot.(aa_arg))) spine.

Definition elim_field_lifting kn mib u idecl : recursive_field_lifting :=
  let '(uniform, nonuniform) := get_params_sep (count_uniform_parameters kn mib) mib u in
  {| field_universes := u;
     field_varying_parameters := #|nonuniform|;
     field_indices := #|get_indices u idecl|;
     field_inserted_binders := (#|mib.(ind_bodies)| + #|constructors mib|)%nat;
     field_uniform_arguments := #|context_arguments uniform 0| |}.

Definition elim_binder_kinds (ctx : context) : list bool :=
  map (fun decl => isSome decl.(decl_body)) ctx.

Definition elim_outer_kinds kn mib u : list bool :=
  repeat false (#|constructors mib| + #|mib.(ind_bodies)|) ++
  elim_binder_kinds (fst (get_params_sep (count_uniform_parameters kn mib) mib u)).

Lemma elim_assumption_kinds ctx :
  is_assumption_context ctx = true -> elim_binder_kinds ctx = repeat false #|ctx|.
Proof.
  induction ctx as [|[na [body|] A s] ctx IH]; cbn [elim_binder_kinds map length decl_body];
    [reflexivity|discriminate|].
  intros flags. cbn. f_equal. now apply IH.
Qed.

Lemma elim_body_outer_kinds kn mib u s uniform nonuniform methods :
  get_params_sep (count_uniform_parameters kn mib) mib u = (uniform, nonuniform) ->
  is_assumption_context methods = true ->
  #|methods| = #|constructors mib| ->
  elim_binder_kinds (methods ++ make_pred_context kn u mib s uniform nonuniform ++ uniform) =
  elim_outer_kinds kn mib u.
Proof.
  intros params method_assumptions methods_count.
  unfold elim_outer_kinds, elim_binder_kinds.
  rw !map_app.
  fold (elim_binder_kinds methods).
  fold (elim_binder_kinds (make_pred_context kn u mib s uniform nonuniform)).
  rw (elim_assumption_kinds _ method_assumptions)
    (elim_assumption_kinds _ (make_pred_context_assumptions _ _ _ _ _ _))
    methods_count make_pred_context_length params /= app_assoc -repeat_app.
  reflexivity.
Qed.

Lemma elim_context_arguments_from_kinds left right offset :
  elim_binder_kinds left = elim_binder_kinds right ->
  context_arguments left offset = context_arguments right offset.
Proof.
  induction left as [|[na [body|] A s] left IH] in right, offset |- *;
    destruct right as [|[nb [body'|] B t] right]; cbn [elim_binder_kinds map] in *;
    try discriminate; try reflexivity;
    intros [= kinds];
    rw !BodyTyping.BranchResults.context_arguments_cons_offset;
    cbn [decl_body option_map]; now rw (IH _ _ kinds).
Qed.

(** A generated application consumes each assumption of its method once. *)
Local Lemma generated_method_argument_count Γ position decl args generated :
  nth_error Γ position = Some decl ->
  apply_rel Γ position args = Some generated ->
  #|args| = context_assumptions
    (decompose_prod_decls decl.(decl_type) decl.(decl_sort)).1.1.
Proof.
  intros found made. unfold apply_rel in made. rw found in made. cbn in made.
  have lifted := decompose_prod_decls_lift decl.(decl_type) decl.(decl_sort) (S position) 0.
  destruct (decompose_prod_decls decl.(decl_type) decl.(decl_sort)) as [[ctx result] sd].
  rw lifted in made. cbn [fst].
  destruct (apply_telescope_spine _ _ _ _ _ _ _ made) as [sub [walk _]].
  have count := make_context_subst_assumption_count _ _ _ _ walk.
  now rw context_assumptions_rev context_assumptions_lift_context in count.
Qed.

(** The generated open branch finds the same declaration as the method
    block in the closed fixpoint type. *)
Local Lemma method_slot_under_prefix (prefix methods tail : context) slot decl :
  nth_error methods slot = Some decl ->
  nth_error (prefix ++ methods ++ tail) (#|prefix| + slot) = Some decl.
Proof.
  intros found.
  rw (nth_error_app_ge prefix (methods ++ tail) (#|prefix| + slot) (Nat.le_add_r _ _)).
  replace (#|prefix| + slot - #|prefix|) with slot by lia.
  exact (eq_trans (nth_error_app_lt methods tail slot (nth_error_Some_length found)) found).
Qed.

(** A branch reads its method from the lifted shared context. The lift
    preserves the number of assumptions supplied by the method application. *)
Local Lemma direct_generated_method_argument_count prefix methods tail functions
    nfix slot decl args generated :
  nth_error methods slot = Some decl ->
  apply_rel (prefix ++ lift_context nfix 0 (methods ++ tail) ++ functions)
    (#|prefix| + slot) args = Some generated ->
  #|args| = context_assumptions (decompose_prod_decls decl.(decl_type) decl.(decl_sort)).1.1.
Proof.
  intros found made.
  have method_bound := nth_error_Some_length found.
  have lifted_at : nth_error (lift_context nfix 0 (methods ++ tail)) slot =
      Some (map_decl (lift nfix (#|methods ++ tail| - S slot)) decl).
  { now rw nth_error_lift_context (nth_error_app_lt methods tail slot method_bound) found. }
  have context_at : nth_error (prefix ++ lift_context nfix 0 (methods ++ tail) ++ functions)
      (#|prefix| + slot) = Some (map_decl (lift nfix (#|methods ++ tail| - S slot)) decl).
  { apply method_slot_under_prefix. exact lifted_at. }
  have count := generated_method_argument_count _ _ _ _ _ context_at made.
  cbn [map_decl decl_type decl_sort] in count.
  have lifted := decompose_prod_decls_lift decl.(decl_type) decl.(decl_sort)
    nfix (#|methods ++ tail| - S slot).
  destruct (decompose_prod_decls decl.(decl_type) decl.(decl_sort)) as [[ctx result] rs].
  now rewrite lifted context_assumptions_lift_context in count.
Qed.

Local Lemma generated_method_result_sort kn u mib s i k ctor uniform nonuniform previous outer ty :
  make_type_ctor kn u mib s i k ctor uniform nonuniform previous outer = Some ty ->
  (decompose_prod_decls ty.1 ty.2).2 = s.
Proof.
  unfold make_type_ctor.
  destruct (get_args u ctor) as [args indices].
  destruct (make_args_and_rec_calls kn mib s #|context_arguments uniform 0|
    (#|nonuniform| + previous)
    (lift_context (#|mib.(ind_bodies)| + previous) 0 nonuniform ++ outer)
    (List.rev (lift_context (#|mib.(ind_bodies)| + previous) #|nonuniform| args)) [] [])
    as [[fields positions]|]; [|discriminate].
  cbn beta iota zeta.
  match goal with |- context [make_pred ?ctx ?position ?params ?indices ?value] =>
    destruct (make_pred ctx position params indices value) as [motive|] eqn:applied
  end; [|discriminate].
  intros [= <-]. unfold close_prods. cbn [fst snd].
  have motive_app := make_pred_isApp _ _ _ _ _ _ applied.
  now rw (BodyTyping.Instantiation.decompose_closed_spine _ _ _ motive_app).
Qed.

Local Lemma generated_methods_result_sorts kn u mib s uniform nonuniform preds ctors previous ctx methods :
  All (fun d => (decompose_prod_decls d.(decl_type) d.(decl_sort)).2 = s) ctx ->
  make_ctor_context kn u mib s uniform nonuniform preds ctors previous ctx = Some methods ->
  All (fun d => (decompose_prod_decls d.(decl_type) d.(decl_sort)).2 = s) methods.
Proof.
  induction ctors as [|[[component constructor] ctor] ctors IH] in previous, ctx |- *;
    cbn [make_ctor_context]; intros sorted generated.
  - now injection generated as <-.
  - destruct (make_type_ctor kn u mib s component constructor ctor uniform nonuniform previous
      (ctx ++ preds ++ uniform)) as [ty|] eqn:method; [|discriminate].
    eapply IH; [constructor; [|exact sorted]|exact generated].
    cbn [decl_type decl_sort]. now eapply generated_method_result_sort.
Qed.

Local Lemma direct_generated_method_result_sort prefix methods tail functions nfix slot decl args generated s :
  nth_error methods slot = Some decl ->
  (decompose_prod_decls decl.(decl_type) decl.(decl_sort)).2 = s ->
  apply_rel (prefix ++ lift_context nfix 0 (methods ++ tail) ++ functions)
    (#|prefix| + slot) args = Some generated ->
  generated.(generated_sort) = s.
Proof.
  intros found sorted made.
  have lifted_at : nth_error (lift_context nfix 0 (methods ++ tail)) slot =
      Some (map_decl (lift nfix (#|methods ++ tail| - S slot)) decl).
  { now rw nth_error_lift_context (nth_error_app_lt methods tail slot (nth_error_Some_length found)) found. }
  have context_at : nth_error (prefix ++ lift_context nfix 0 (methods ++ tail) ++ functions)
      (#|prefix| + slot) = Some (map_decl (lift nfix (#|methods ++ tail| - S slot)) decl).
  { apply method_slot_under_prefix. exact lifted_at. }
  unfold apply_rel in made. rw context_at in made. cbn in made.
  have lifted := decompose_prod_decls_lift decl.(decl_type) decl.(decl_sort)
    nfix (#|methods ++ tail| - S slot).
  have opened := decompose_prod_decls_lift
    (lift nfix (#|methods ++ tail| - S slot) decl.(decl_type)) decl.(decl_sort)
    (S (#|prefix| + slot)) 0.
  destruct (decompose_prod_decls decl.(decl_type) decl.(decl_sort)) as [[ctx result] rs].
  rw lifted in opened.
  rw opened in made.
  cbn [snd] in sorted. subst rs.
  now eapply BodyTyping.Instantiation.apply_telescope_sort.
Qed.

(** The canonical method spine can classify the corresponding actual
    arguments by following the generated field/hypothesis trace. *)
Lemma elim_generated_closed_method_arguments_with_origins kn mib u s defs i final idecl k ctor :
  gen_elim_block mib kn u s = Some defs ->
  nth_error defs i = Some final ->
  nth_error mib.(ind_bodies) i = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  ∑ depth br spine,
    elim_branch_at final.(dbody) k = Some (depth, br) ×
    br.(bbody) = mkApps (tRel (elim_method_index kn mib u i idecl k ctor)) spine ×
    #|br.(bcontext)| = #|ctor.(cstr_args)| ×
    Forall (fun a => Sort.is_propositional a.(aa_scod) = Sort.is_propositional s) spine ×
    (Sort.is_propositional s = false ->
      forallb informative_recursive_hypothesis (map aa_arg spine) = true) ×
    (let previous : nat := fold_left (fun n body => (n + #|body.(ind_ctors)|)%nat)
        (firstn i mib.(ind_bodies)) 0 in
     let slot := (#|constructors mib| - S (previous + k))%nat in
     ∑ uniform nonuniform methods decl,
       get_params_sep (count_uniform_parameters kn mib) mib u = (uniform, nonuniform) ×
       make_ctor_context kn u mib s uniform nonuniform (make_pred_context kn u mib s uniform nonuniform)
         (constructors mib) 0 [] = Some methods ×
       nth_error methods slot = Some decl ×
       #|spine| = context_assumptions (decompose_prod_decls decl.(decl_type) decl.(decl_sort)).1.1) ×
    (forall actual_spine, elim_retained_spine actual_spine = elim_retained_spine spine ->
      ∑ outer local_depth,
        (#|outer| + local_depth)%nat = (#|br.(bcontext)| + depth)%nat ×
        All (actual_eliminator_argument outer #|mib.(ind_bodies)| local_depth ctor.(cstr_args) kn
          (elim_field_lifting kn mib u idecl))
          (map aa_arg actual_spine) ×
        (let nonuniform := (get_params_sep (count_uniform_parameters kn mib) mib u).2 in
         ∑ Γ, All (generated_method_argument kn mib
           (lift_context (S #|get_indices u idecl|) 0
             (lift_context (#|mib.(ind_bodies)| + #|constructors mib|)
               #|nonuniform| (get_args u ctor).1) ++ Γ)
           outer local_depth ctor.(cstr_args) (elim_field_lifting kn mib u idecl))
           (map aa_arg spine)) ×
        (forall q, In (tRel q) (map aa_arg actual_spine) ->
          q < #|ctor.(cstr_args)| \/
          In (tRel q) (context_arguments
            (snd (get_params_sep (count_uniform_parameters kn mib) mib u))
            (#|ctor.(cstr_args)| + S #|get_indices u idecl|))) ×
        elim_binder_kinds outer = elim_outer_kinds kn mib u ×
        (let nonuniform := snd (get_params_sep (count_uniform_parameters kn mib) mib u) in
         firstn (context_assumptions nonuniform) (map aa_arg actual_spine) =
          context_arguments nonuniform (#|ctor.(cstr_args)| + S #|get_indices u idecl|)) ×
        (let '(uniform, nonuniform) := get_params_sep (count_uniform_parameters kn mib) mib u in
         let entries := List.rev (mapi (fun pos decl => (pos, decl))
           (lift_context (S #|get_indices u idecl|) 0
             (lift_context (#|mib.(ind_bodies)| + #|constructors mib|)
               #|nonuniform| (get_args u ctor).1))) in
         ∑ field_ctx field_calls,
           All2 (field_call_equation kn mib #|context_arguments uniform 0| field_ctx
             (context_arguments outer local_depth) (local_depth + #|outer|))
             entries field_calls ×
           map method_field_term_slot
             (skipn (context_assumptions nonuniform) (map aa_arg actual_spine)) =
           generated_branch_field_slots entries field_calls)).
Proof.
  intros generated selected idecl_at ctor_at.
  destruct (elim_generated_component_case _ _ _ _ _ _ _ generated selected)
    as (uniform & nonuniform & methods & ctx & Γ & component & data & component_at &
      count & split_params & methods_count & ctx_eq & methods_made & (functions & ctx_shape & functions_count & functions_sorts) &
      case_built & body_eq).
  rw idecl_at in component_at. injection component_at as <-.
  set (outer := GenerationLayout.body_outer kn u mib s uniform nonuniform methods) in *.
  set (shared := lift_context #|mib.(ind_bodies)| 0 outer) in *.
  have shared_length : #|shared| = #|outer| by apply lift_context_length.
  have shared_args : forall offset, context_arguments shared offset = context_arguments outer offset.
  { intros offset. unfold shared. now rw context_arguments_lift. }
  destruct (make_case_branches_layout _ _ _ _ _ _ _ _ _ _ _ _ case_built)
    as (predicate & branches & value_eq & branches_size & branch_layout).
  destruct (nth_error branches k) as [branch|] eqn:branch_at.
  2: { apply nth_error_None in branch_at.
       have enough := nth_error_Some_length ctor_at. lia. }
  destruct (branch_layout k branch branch_at) as (ctor' & ctor'_at & cache_eq & view).
  rw ctor_at in ctor'_at. injection ctor'_at as <-.
  have selected_branch : elim_branch_at final.(dbody) k = Some (#|shared| + #|ctx|, branch).
  { rw body_eq. cbn [close_lambdas generated_value].
    have picked : elim_branch_at data.(generated_value) k = Some (0, branch).
    { rw value_eq. cbn [elim_branch_at]. now rw branch_at. }
    have inner := elim_branch_at_close ctx data.(generated_type) data.(generated_sort)
      _ _ _ _ picked.
    rw Nat.add_0_r in inner.
    eapply elim_branch_at_close. exact inner. }
  destruct view as [fields values rec_calls method spine field_eq trace applied spine_eq arguments sorts].
  subst fields.
  (* The branch cache has one declaration for each constructor field. *)
  assert (cache_size : #|branch.(bcontext)| = #|ctor.(cstr_args)|).
  { rw cache_eq. apply cstr_branch_context_length. }
  assert (ctx_length : #|ctx| = #|nonuniform| + #|get_indices u idecl| + 1).
  { rw ctx_eq /GenerationLayout.body_component_context lift_context_length /make_return_context. cbn [length].
    rw length_app !lift_context_length. lia. }
  assert (fields_length :
    #|lift_context (S #|get_indices u idecl|) 0
       (lift_context (#|mib.(ind_bodies)| + #|methods|)
          #|nonuniform| (get_args u ctor).1)| = #|branch.(bcontext)|).
  { rw !lift_context_length cache_size. unfold get_args.
    apply subst_instance_length. }
  set rank := (#|methods| -
    S (fold_left (fun n body => n + #|body.(ind_ctors)|)
      (firstn i mib.(ind_bodies)) 0 + k))%nat.
  exists (#|shared| + #|ctx|), branch, spine. split; [exact selected_branch|].
  split.
  { rw spine_eq fields_length -ctx_length.
    unfold elim_method_index. now rw split_params -methods_count -ctx_length -cache_size. }
  split; [exact cache_size|].
  split.
  { have constructor_at := PCUICEliminatorsCorrect.constructors_nth _ _ _ _ _ idecl_at ctor_at.
    have constructor_bound := nth_error_Some_length constructor_at.
    have method_bound : rank < #|methods| by (unfold rank; lia).
    destruct (nth_error methods rank) as [decl|] eqn:decl_at.
    2: { apply nth_error_None in decl_at. lia. }
    have sorted_methods := generated_methods_result_sorts _ _ _ _ _ _ _ _ _ _ _
      All_nil methods_made.
    have sorted_decl := All_nth_error _ _ _ _ _ sorted_methods decl_at.
    rewrite ctx_shape app_assoc in applied.
    rewrite -ctx_length -length_app in applied.
    unfold shared, outer, GenerationLayout.body_outer in applied.
    have sort_eq := direct_generated_method_result_sort _ _ _ _ _ _ _ _ _ _
      decl_at sorted_decl applied.
    now rw -sort_eq. }
  split.
  { intros informative. rw arguments forallb_app informative_context_arguments. cbn [andb].
    destruct trace as [calls_made values_eq]. rw values_eq.
    rewrite ctx_shape in calls_made.
    set (fields := lift_context (S #|get_indices u idecl|) 0
      (lift_context (#|mib.(ind_bodies)| + #|methods|) #|nonuniform| (get_args u ctor).1)) in *.
    set (prefix := (fields ++ ctx) ++ shared).
    assert (scope : fields ++ (ctx ++ shared ++ functions) = prefix ++ functions).
    { unfold prefix. now rewrite !app_assoc. }
    assert (width : (#|fields| + (#|nonuniform| + #|get_indices u idecl| + 1) + #|shared|)%nat = #|prefix|).
    { unfold prefix. rewrite !length_app. now rw ctx_length. }
    rw scope width in calls_made.
    eapply informative_generated_method_arguments; eassumption. }
  split.
  { cbn zeta.
    have constructor_at := PCUICEliminatorsCorrect.constructors_nth _ _ _ _ _ idecl_at ctor_at.
    have constructor_bound := nth_error_Some_length constructor_at.
    have method_bound : rank < #|methods| by (unfold rank; lia).
    destruct (nth_error methods rank) as [decl|] eqn:decl_at.
    2: { apply nth_error_None in decl_at. lia. }
    exists uniform, nonuniform, methods, decl.
    split; [exact split_params|]. split; [exact methods_made|].
    rw -methods_count. fold rank. split; [exact decl_at|].
    rewrite -(length_map aa_arg spine) arguments.
    rewrite ctx_shape app_assoc in applied.
    rewrite -ctx_length -length_app in applied.
    unfold shared, outer, GenerationLayout.body_outer in applied.
    now eapply direct_generated_method_argument_count. }
  intros actual_spine retained.
  set depth := (#|branch.(bcontext)| + #|ctx|)%nat.
  exists outer, depth. split.
  { unfold depth. lia. }
  destruct trace as [field_trace values_eq].
  set (lifting := elim_field_lifting kn mib u idecl).
  have lifting_eq : lifting =
    {| field_universes := u;
       field_varying_parameters := #|nonuniform|;
       field_indices := #|get_indices u idecl|;
       field_inserted_binders := (#|mib.(ind_bodies)| + #|methods|)%nat;
       field_uniform_arguments := #|context_arguments uniform 0| |}.
  { unfold lifting, elim_field_lifting. now rw split_params methods_count. }
  rw fields_length -ctx_length shared_args shared_length in field_trace.
  rw fields_length in arguments.
  assert (field_positions :
    All (fun entry => entry.1 < depth ×
      (forall locals ind instance args rs,
        entry.2.(decl_body) = None ->
        decompose_prod_decls (lift0 (S entry.1) entry.2.(decl_type)) entry.2.(decl_sort) =
          (locals, tInd ind instance args, rs) ->
        lifted_recursive_field lifting ctor.(cstr_args) entry.1 ind locals args))
      (List.rev (mapi (fun pos decl => (pos, decl))
        (lift_context (S #|get_indices u idecl|) 0
          (lift_context (#|mib.(ind_bodies)| + #|methods|)
            #|nonuniform| (get_args u ctor).1))))).
  { apply forall_nth_error_All. intros index [position decl] at_entry.
    destruct (raw_generator_trace_lookup _ _ _ _ _ _ _ _ at_entry) as [raw [raw_at _]].
    have in_fields := nth_error_Some_length raw_at.
    split.
    - change (position < #|branch.(bcontext)| + #|ctx|)%nat.
      rw cache_size. exact (Nat.lt_le_trans _ _ _ in_fields (Nat.le_add_r _ _)).
    - intros locals ind instance args rs assumption exposed.
      rewrite lifting_eq.
      unfold lifted_recursive_field, lift_raw_recursive_locals, lift_raw_recursive_args.
      destruct (raw_generator_recursive_trace_head _ _ _ _ _ _ _ _ _ _ _ _ _
        at_entry assumption exposed)
        as (source & source_locals & source_instance & source_args & source_sort &
            source_at & source_assumption & source_type & source_locals_eq & source_args_eq).
      cbn zeta in source_locals_eq, source_args_eq.
      rw Nat.add_0_r in source_args_eq.
      exists source, source_locals, source_instance, source_args, source_sort.
      exact (source_at, (source_assumption, (source_type, (source_locals_eq, source_args_eq)))). }
  have uniform_arguments : lifting.(field_uniform_arguments) = #|context_arguments uniform 0|.
  { now rewrite lifting_eq. }
  have field_actual := field_call_arguments_generated_method _ _ _ _ _ _ _
    _ _ field_positions ltac:(now rewrite uniform_arguments).
  assert (field_bounds :
    All (fun entry => entry.1 < #|ctor.(cstr_args)|)
      (List.rev (mapi (fun pos decl => (pos, decl))
        (lift_context (S #|get_indices u idecl|) 0
          (lift_context (#|mib.(ind_bodies)| + #|methods|)
            #|nonuniform| (get_args u ctor).1))))).
  { apply forall_nth_error_All. intros index [position decl] at_entry.
    destruct (raw_generator_trace_lookup _ _ _ _ _ _ _ _ at_entry) as [raw [raw_at _]].
    exact (nth_error_Some_length raw_at). }
  pose proof (field_call_arguments_variable_bound _ _ _ _ _ _ _ _ _ field_bounds field_trace)
    as field_variables.
  assert (source_args :
    All (generated_method_argument kn mib
      (lift_context (S #|get_indices u idecl|) 0
        (lift_context (#|mib.(ind_bodies)| + #|methods|)
          #|nonuniform| (get_args u ctor).1) ++ Γ)
      outer depth ctor.(cstr_args) lifting) (map aa_arg spine)).
  { rw arguments. apply All_app_inv.
    - apply context_arguments_generated_method. unfold depth. rw ctx_length. lia.
    - now rw values_eq. }
  unfold elim_retained_spine in retained.
  rewrite -(map_map aa_arg (fun t => nl (annotation_skeleton t)))
    -(map_map aa_arg (fun t => nl (annotation_skeleton t))) in retained.
  destruct (actual_method_arguments_from_generated _ _ _ _ _ _ _ _ _ source_args retained)
    as [classified origins].
  split; [exact classified|].
  split.
  { rewrite split_params /= -methods_count. now exists Γ. }
  split.
  2: { split.
       - unfold outer, GenerationLayout.body_outer.
         apply (elim_body_outer_kinds _ _ _ _ _ _ _ split_params); [|exact methods_count].
         now eapply make_ctor_context_assumptions; [exact methods_made|reflexivity].
       - split.
         + rewrite split_params /= -cache_size.
           apply context_arguments_retained_inversion.
           rewrite -firstn_map retained firstn_map arguments firstn_app_left;
             try reflexivity; now rewrite context_arguments_length.
         + rewrite split_params /= -methods_count.
           exists (lift_context (S #|get_indices u idecl|) 0
              (lift_context (#|mib.(ind_bodies)| + #|methods|)
                 #|nonuniform| (get_args u ctor).1) ++ Γ), rec_calls.
           split; [exact field_trace|].
           eapply direct_generated_branch_field_slots; [exact field_trace|].
           rewrite -skipn_map retained skipn_map arguments
             (skipn_all_app_eq _ _ _ (eq_sym (context_arguments_length _ _))) values_eq.
           reflexivity. }
  intros q member. apply In_nth_error in member as [index occurs].
  destruct (All2_nth_error_Some_r _ _ origins occurs) as [source [found same]].
  have source_at : In source (map aa_arg spine) by (eapply nth_error_In; exact found).
  specialize (same q eq_refl). rewrite same arguments in source_at.
  apply in_app_iff in source_at as [nonuniform_at|field_at].
  - right. rw split_params. cbn [snd].
    now rw cache_size in nonuniform_at.
  - left. rw values_eq in field_at. now apply field_variables.
Qed.

(** Apply the generated layout theorem to a selected definition accepted
    by ElimGuard, while preserving the original annotated application. *)
Lemma eliminator_method_arguments_from_layout_with_origins kn mib u (s : sort) canonical i canonical_def (def : BasicAst.def sort term) :
  gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  PCUICNamelessDef.nl (annotation_skeleton def.(dbody)) =
    PCUICNamelessDef.nl (annotation_skeleton canonical_def.(dbody)) ->
  forall idecl k ctor,
      nth_error mib.(ind_bodies) i = Some idecl ->
      nth_error idecl.(ind_ctors) k = Some ctor ->
      let skel := guard_block_skeleton mib in
      let idecl_skel := guard_inductive_skeleton idecl in
      let ctor_skel := guard_constructor_skeleton ctor in
      let position := elim_method_index kn skel u i idecl_skel k ctor_skel in
      ∑ depth actual_br actual_spine (outer : context) local_depth,
        elim_branch_at def.(dbody) k = Some (depth, actual_br) ×
        #|actual_br.(bcontext)| = #|ctor.(cstr_args)| ×
        actual_br.(bbody) = mkApps (tRel position) actual_spine ×
        (#|outer| + local_depth)%nat = (#|actual_br.(bcontext)| + depth)%nat ×
        All (actual_eliminator_argument outer #|mib.(ind_bodies)| local_depth (guard_constructor_skeleton ctor).(cstr_args) kn
          (elim_field_lifting kn skel u idecl_skel))
          (map aa_arg actual_spine) ×
        (forall q, In (tRel q) (map aa_arg actual_spine) ->
          q < #|actual_br.(bcontext)| \/
          In (tRel q) (context_arguments
            (snd (get_params_sep (count_uniform_parameters kn skel) skel u))
            (#|actual_br.(bcontext)| + S #|get_indices u idecl_skel|))) ×
        elim_binder_kinds outer = elim_outer_kinds kn skel u ×
        (let nonuniform := snd (get_params_sep (count_uniform_parameters kn skel) skel u) in
         firstn (context_assumptions nonuniform) (map aa_arg actual_spine) =
           context_arguments nonuniform (#|actual_br.(bcontext)| + S #|get_indices u idecl_skel|)) ×
        (let '(uniform, nonuniform) := get_params_sep (count_uniform_parameters kn skel) skel u in
         let entries := List.rev (mapi (fun pos decl => (pos, decl))
           (lift_context (S #|get_indices u idecl_skel|) 0
             (lift_context (#|skel.(ind_bodies)| + #|constructors skel|)
               #|nonuniform| (get_args u ctor_skel).1))) in
         ∑ field_ctx field_calls,
           All2 (field_call_equation kn skel #|context_arguments uniform 0| field_ctx
             (context_arguments outer local_depth) (local_depth + #|outer|))
             entries field_calls ×
           map method_field_term_slot
             (skipn (context_assumptions nonuniform) (map aa_arg actual_spine)) =
           generated_branch_field_slots entries field_calls).
Proof.
  intros generated canonical_at body_eq idecl k ctor idecl_at ctor_at. cbn zeta.
  have idecl_skel : nth_error (guard_block_skeleton mib).(ind_bodies) i =
      Some (guard_inductive_skeleton idecl).
  { cbn [guard_block_skeleton ind_bodies]. now rw nth_error_map idecl_at. }
  have ctor_skel : nth_error (guard_inductive_skeleton idecl).(ind_ctors) k =
      Some (guard_constructor_skeleton ctor).
  { cbn [guard_inductive_skeleton ind_ctors]. now rw nth_error_map ctor_at. }
  destruct (elim_generated_closed_method_arguments_with_origins _ _ _ _ _ _ _ _ _ _
    generated canonical_at idecl_skel ctor_skel)
    as (depth & canonical_branch & canonical_spine & branch_at & call & cache_length & _ & _ & _ & classify).
  destruct (elim_branch_at_retained_equal _ _ _ _ _ body_eq branch_at)
    as [actual_branch [actual_at same]].
  have same_body := f_equal bbody same.
  cbn [elim_retained_branch nl_branch map_branch bbody] in same_body.
  destruct (elim_method_application_retained_equal _ _ _ _ same_body call)
    as [actual_spine [actual_call same_args]].
  have same_length := f_equal (fun br => #|br.(bcontext)|) same.
  unfold elim_retained_branch, nl_branch, map_branch, erased_context in same_length.
  cbn [bcontext] in same_length. rw !length_map cache_length in same_length.
  pose proof same_length as skeleton_width.
  cbn [guard_constructor_skeleton recursive_skeleton_context cstr_args map_context_su] in same_length.
  rw length_map in same_length.
  destruct (classify actual_spine same_args)
    as (outer & local_depth & scope_count & arguments & _ & origins & outer_kinds & parameter_prefix & field_slots).
  cbn [guard_block_skeleton ind_bodies] in arguments. rw length_map in arguments.
  exists depth, actual_branch, actual_spine, outer, local_depth.
  split; [exact actual_at|]. split; [exact same_length|]. split; [exact actual_call|].
  split.
  - rw same_length. rw cache_length in scope_count.
    cbn [guard_constructor_skeleton recursive_skeleton_context cstr_args map_context_su] in scope_count.
    now rw length_map in scope_count.
  - split; [exact arguments|]. split; [now rw skeleton_width|].
    split; [exact outer_kinds|]. split; [now rewrite skeleton_width|exact field_slots].
Qed.


Lemma eliminator_method_arguments_from_layout kn mib u (s : sort) canonical i canonical_def (def : BasicAst.def sort term) :
  gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  PCUICNamelessDef.nl (annotation_skeleton def.(dbody)) =
    PCUICNamelessDef.nl (annotation_skeleton canonical_def.(dbody)) ->
  forall idecl k ctor,
      nth_error mib.(ind_bodies) i = Some idecl ->
      nth_error idecl.(ind_ctors) k = Some ctor ->
      let skel := guard_block_skeleton mib in
      let idecl_skel := guard_inductive_skeleton idecl in
      let ctor_skel := guard_constructor_skeleton ctor in
      let position := elim_method_index kn skel u i idecl_skel k ctor_skel in
      ∑ depth actual_br actual_spine (outer : context) local_depth,
        elim_branch_at def.(dbody) k = Some (depth, actual_br) ×
        #|actual_br.(bcontext)| = #|ctor.(cstr_args)| ×
        actual_br.(bbody) = mkApps (tRel position) actual_spine ×
        (#|outer| + local_depth)%nat = (#|actual_br.(bcontext)| + depth)%nat ×
        All (actual_eliminator_argument outer #|mib.(ind_bodies)| local_depth (guard_constructor_skeleton ctor).(cstr_args) kn
          (elim_field_lifting kn skel u idecl_skel))
          (map aa_arg actual_spine) ×
        elim_binder_kinds outer = elim_outer_kinds kn skel u.
Proof.
  intros generated chosen retained idecl k ctor component_at ctor_at.
  destruct (eliminator_method_arguments_from_layout_with_origins _ _ _ _ _ _ _ _
    generated chosen retained _ _ _ component_at ctor_at)
    as (depth & actual & spine & outer & local_depth & at_branch & width & body & scope & arguments & _ & outer_kinds & _).
  now exists depth, actual, spine, outer, local_depth.
Qed.

End BranchDescriptors.

Module ElimGuardBranchDescriptors (Z : IZFU) (C : ChoiceOp Z).
Module Constructor := ConstructorSemantics Z C.
Import Constructor.Graph BranchLayout BranchDescriptors HypothesisTransport BodyTyping.FieldSubstitutions.

(** The checked syntax tells us whether an argument reads a constructor
    variable or calls a recursive component. The branch evaluator keeps
    the actual argument and telescope, but supplies the call's result
    through its recursion parameter. *)
Definition describe_argument (nnonuniform : nat) outer nfix depth raw_fields kn lifting argument
    (view : actual_eliminator_argument outer nfix depth raw_fields kn lifting argument) : eliminator_argument.
Proof.
  destruct view as [position bound|
    argument locals core component fixed varying structural position source_locals source_args field_spine
    component_bound position_bound raw_field_at peeled call_scope call_head fixed_arguments
    field_head field_arguments locals_exact varying_exact].
  - exact (MethodArgument (tRel position)).
  - exact (MethodHypothesis position locals component (map aa_arg (firstn nnonuniform varying))
      (map aa_arg (skipn nnonuniform varying)) structural.(aa_arg)).
Defined.

Definition describe_arguments (nnonuniform : nat) outer nfix depth raw_fields kn lifting arguments
    (views : All (actual_eliminator_argument outer nfix depth raw_fields kn lifting) arguments) : list eliminator_argument.
Proof.
  induction views as [|argument arguments view views rest].
  - exact [].
  - exact (describe_argument nnonuniform _ _ _ _ _ _ _ view :: rest).
Defined.

Definition describes_argument nnonuniform outer nfix depth raw_fields kn lifting argument descriptor : Type :=
  ∑ view : actual_eliminator_argument outer nfix depth raw_fields kn lifting argument,
    descriptor = describe_argument nnonuniform outer nfix depth raw_fields kn lifting argument view.

Lemma describe_arguments_spec nnonuniform outer nfix depth raw_fields kn lifting arguments views :
  All2 (describes_argument nnonuniform outer nfix depth raw_fields kn lifting) arguments
    (describe_arguments nnonuniform outer nfix depth raw_fields kn lifting arguments views).
Proof.
  induction views as [|argument arguments view views rest].
  - constructor.
  - constructor; [now exists view|exact rest].
Qed.

Lemma describe_arguments_relative_prefix nnonuniform outer nfix depth raw_fields kn lifting
    arguments slots ctx offset :
  All2 (describes_argument nnonuniform outer nfix depth raw_fields kn lifting) arguments slots ->
  firstn (context_assumptions ctx) arguments = context_arguments ctx offset ->
  firstn (context_assumptions ctx) slots = map MethodArgument (context_arguments ctx offset).
Proof.
  intros relation prefix.
  assert (relative_descriptor : forall term slot,
    describes_argument nnonuniform outer nfix depth raw_fields kn lifting term slot ->
    forall q, term = tRel q -> slot = MethodArgument (tRel q)).
  { intros term slot [view described] q is_rel.
    destruct view as [position bound|
      term locals core component fixed varying structural
      position source_locals source_args field_spine component_bound position_bound
      raw_field_at peeled locals_count core_eq fixed_arguments
      field_head field_arguments locals_exact varying_exact].
    - injection is_rel as ->. exact described.
    - subst term. cbn [peel_eliminator_hypothesis] in peeled.
      injection peeled as _ <-.
      destruct (mkApps_nisApp (eq_sym core_eq) eq_refl) as [_ empty].
      apply (f_equal (@length app_annot)) in empty.
      rewrite !length_app in empty. cbn in empty. lia. }
  have restricted := All2_firstn _ _ _ _ _ (context_assumptions ctx) relation.
  rewrite prefix in restricted.
  pose proof (context_arguments_rel_below ctx offset) as shapes.
  revert restricted.
  clear prefix relation.
  generalize (firstn (context_assumptions ctx) slots).
  induction shapes as [|argument args [q [-> q_bound]] shapes ih];
    intros selected seen.
  - inversion seen. reflexivity.
  - inversion seen as [|? slot ? tail label rest]; subst.
    cbn [map]. now rewrite (relative_descriptor _ _ label q eq_refl) (ih _ rest).
Qed.

(** Project the originating constructor field without changing the
    argument carried by the descriptor. *)
Definition method_descriptor_field_slot (argument : eliminator_argument) : option (nat * bool) :=
  match argument with
  | MethodArgument (tRel q) => Some (q, false)
  | MethodArgument _ => None
  | MethodHypothesis source_position _ _ _ _ _ => Some (source_position, true)
  end.

Local Lemma descriptor_field_slots_agree nnonuniform outer nfix depth raw_fields kn lifting
    arguments descriptors :
  All2 (describes_argument nnonuniform outer nfix depth raw_fields kn lifting)
    arguments descriptors ->
  map method_descriptor_field_slot descriptors = map method_field_term_slot arguments.
Proof.
  induction 1 as [|argument descriptor arguments descriptors [view ->] rest ih];
    [reflexivity|].
  cbn [map]. rewrite ih. f_equal.
  destruct view as [position bound|
    argument locals core component fixed varying structural
    position source_locals source_args field_spine component_bound position_bound
    raw_field_at peeled locals_count core_eq fixed_arguments
    field_head field_arguments locals_exact varying_exact].
  - reflexivity.
  - rw (method_field_term_slot_hypothesis _ _ _ _ _ _ _ _ _ peeled core_eq field_head).
    reflexivity.
Qed.

Definition describes_constructor_branch kn mib u i (def : BasicAst.def sort term)
    idecl k ctor descriptor : Type :=
  ∑ depth actual spine outer local_depth,
    elim_branch_at def.(dbody) k = Some (depth, actual) ×
    descriptor.(elim_branch_depth) = #|actual.(bcontext)| ×
    descriptor.(elim_method_position) =
      elim_method_index kn (guard_block_skeleton mib) u i
        (guard_inductive_skeleton idecl) k (guard_constructor_skeleton ctor) ×
    actual.(bbody) = mkApps (tRel descriptor.(elim_method_position)) spine ×
    (#|outer| + local_depth)%nat = (#|actual.(bcontext)| + depth)%nat ×
    All2 (describes_argument
      (mib.(ind_npars) - count_uniform_parameters kn (guard_block_skeleton mib))
      outer #|mib.(ind_bodies)| local_depth (guard_constructor_skeleton ctor).(cstr_args) kn
          (elim_field_lifting kn (guard_block_skeleton mib) u (guard_inductive_skeleton idecl)))
      (map aa_arg spine) descriptor.(elim_method_arguments) ×
    elim_binder_kinds outer = elim_outer_kinds kn (guard_block_skeleton mib) u.

Lemma constructor_branch_descriptor_from_layout kn mib u (s : sort) canonical i canonical_def (def : BasicAst.def sort term) :
  gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  PCUICNamelessDef.nl (annotation_skeleton def.(dbody)) =
    PCUICNamelessDef.nl (annotation_skeleton canonical_def.(dbody)) ->
  forall idecl k ctor,
      nth_error mib.(ind_bodies) i = Some idecl ->
      nth_error idecl.(ind_ctors) k = Some ctor ->
      ∑ descriptor, describes_constructor_branch kn mib u i def idecl k ctor descriptor.
Proof.
  intros generated canonical_at body_eq idecl k ctor component constructor.
  pose proof (eliminator_method_arguments_from_layout _ _ _ _ _ _ _ _
    generated canonical_at body_eq) as branches.
  destruct (branches idecl k ctor component constructor)
    as [depth [actual [spine [outer [local_depth [selected [_ [shape [scope [views outer_kinds]]]]]]]]]].
  pose (nnonuniform := mib.(ind_npars) - count_uniform_parameters kn (guard_block_skeleton mib)).
  exists {| elim_branch_depth := #|actual.(bcontext)|;
       elim_method_position :=
         elim_method_index kn (guard_block_skeleton mib) u i
           (guard_inductive_skeleton idecl) k (guard_constructor_skeleton ctor);
       elim_method_arguments := describe_arguments nnonuniform outer _ local_depth _ kn _ _ views |}.
  exists depth, actual, spine, outer, local_depth.
  exact (selected, (eq_refl, (eq_refl, (shape, (scope, (describe_arguments_spec _ _ _ _ _ _ _ _ views, outer_kinds)))))).
Qed.


(** Follow the method generator's fields in binder order. Each field's
    index in the branch is the number of declarations following it. *)
Fixpoint ordered_method_field_slots kn (fields : context) : list (option (nat * bool)) :=
  match fields with
  | [] => []
  | field :: remaining =>
    match field.(decl_body) with
    | Some _ => ordered_method_field_slots kn remaining
    | None =>
      Some (#|remaining|, false) ::
        if recursive_field kn field =? 1
        then Some (#|remaining|, true) :: ordered_method_field_slots kn remaining
        else ordered_method_field_slots kn remaining
    end
  end.

(** The branch call trace and the method generator see the same fields
    in the same order, even though their field types are lifted differently. *)
Lemma generated_branch_field_slots_in_method_order kn mib nuniform Γ shared_args offset
    raw nparams source_extra branch_extra nindices calls :
  let fields := lift_context (S nindices) 0 (lift_context branch_extra nparams raw) in
  let entries := List.rev (mapi (fun pos decl => (pos, decl)) fields) in
  All2 (field_call_equation kn mib nuniform Γ shared_args offset) entries calls ->
  generated_branch_field_slots entries calls =
    ordered_method_field_slots kn (List.rev (lift_context source_extra nparams raw)).
Proof.
  cbn zeta. intros trace.
  pose (fields := lift_context (S nindices) 0 (lift_context branch_extra nparams raw)).
  pose (entries := List.rev (mapi (fun pos decl => (pos, decl)) fields)).
  pose (source := List.rev (lift_context source_extra nparams raw)).
  fold entries in trace |- *.
  fold source.
  pose proof (constructor_source_trace_matching kn mib nuniform Γ shared_args offset
    raw nparams source_extra branch_extra nindices calls trace) as related.
  fold entries source in related.
  have field_count : #|fields| = #|source|.
  { unfold fields, source. now rewrite List.length_rev !lift_context_length. }
  assert (indices : forall n entry,
    nth_error (combine entries calls) n = Some entry ->
    entry.1.1 = (#|source| - S n)%nat).
  { intros n [entry call] at_entry.
    destruct (nth_error_combine_Some _ _ _ _ _ at_entry) as [entry_at _].
    have within := nth_error_Some_length entry_at.
    unfold entries in within. rewrite List.length_rev mapi_length field_count in within.
    destruct (nth_error source n) as [decl|] eqn:source_at.
    2: { apply nth_error_None in source_at. lia. }
    destruct (constructor_source_field_trace_data raw nparams source_extra branch_extra nindices
      n decl entry source_at entry_at) as [position _].
    now rewrite field_count in position. }
  pose (entry_slots := fun pair : (nat * context_decl) * option term =>
    let '((position, field), call) := pair in
    match field.(decl_body) with
    | Some _ => []
    | None => Some (position, false) ::
        match call with Some _ => [Some (position, true)] | None => [] end
    end : list (option (nat * bool))).
  assert (ordered : forall field_values hypothesis_values start source_fields paired_fields,
    All2i (field_trace_matches kn field_values hypothesis_values) start source_fields paired_fields ->
    (forall n entry, nth_error paired_fields n = Some entry ->
      entry.1.1 = (#|source_fields| - S n)%nat) ->
    flat_map entry_slots paired_fields = ordered_method_field_slots kn source_fields).
  { intros field_values hypothesis_values start source_fields paired_fields matching.
    induction matching as [start|start decl [[q branch_decl] call] source' pairs kind matching ih];
      intro positions.
    - reflexivity.
    - assert (position : q = #|source'|).
      { have position := positions 0 ((q, branch_decl), call) eq_refl.
        cbn [fst length] in position. lia. }
      assert (tail_positions : forall n entry, nth_error pairs n = Some entry ->
        entry.1.1 = (#|source'| - S n)%nat).
      { intros n entry at_entry.
        pose proof (positions (S n) entry at_entry) as position_in_prefix.
        cbn [length] in position_in_prefix. lia. }
      cbn [entry_slots flat_map fst snd ordered_method_field_slots].
      destruct kind as (body_kind & presence & _ & _).
      cbn [fst snd] in body_kind, presence.
      destruct decl.(decl_body) as [value|] eqn:body;
        destruct branch_decl.(decl_body) as [branch_value|] eqn:branch_body;
        cbn in body_kind; try contradiction.
      + exact (ih tail_positions).
      + cbn [List.app]. rw position -presence.
        destruct call; cbn [Nat.eqb List.app]; now rewrite (ih tail_positions). }
  exact (ordered _ _ _ _ _ related indices).
Qed.

(** The selected branch identifies the parameter prefix, its constructor
    depth, and the remaining slots in the order of the generated method. *)
Lemma described_method_slot_layout kn mib u s i
    (def : BasicAst.def sort term) idecl k ctor descriptor canonical canonical_def
    raw_uniform raw_nonuniform source_extra :
  nth_error mib.(ind_bodies) i = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dbody)) = nl (annotation_skeleton canonical_def.(dbody)) ->
  get_params_sep (count_uniform_parameters kn mib) mib u =
    (subst_instance u raw_uniform, subst_instance u raw_nonuniform) ->
  describes_constructor_branch kn mib u i def idecl k ctor descriptor ->
  let skel := guard_block_skeleton mib in
  let nonuniform := snd (get_params_sep (count_uniform_parameters kn skel) skel u) in
  firstn (context_assumptions raw_nonuniform) descriptor.(elim_method_arguments) =
    map MethodArgument (context_arguments raw_nonuniform
      (descriptor.(elim_branch_depth) + S #|idecl.(ind_indices)|)) ×
  descriptor.(elim_branch_depth) = #|ctor.(cstr_args)| ×
  map method_descriptor_field_slot
    (skipn (context_assumptions raw_nonuniform) descriptor.(elim_method_arguments)) =
    ordered_method_field_slots kn
      (List.rev (lift_context source_extra #|nonuniform| (get_args u (guard_constructor_skeleton ctor)).1)).
Proof.
  intros component_at ctor_at generated canonical_at retained params described.
  destruct (eliminator_method_arguments_from_layout_with_origins
    kn mib u s canonical i canonical_def def generated canonical_at retained
    idecl k ctor component_at ctor_at)
    as (depth & source & source_spine & source_outer & source_local & selected & width &
      source_body & _ & _ & _ & _ & prefix & slots).
  destruct described as (actual_depth & actual & spine & outer & local_depth & at_branch &
    branch_depth & position & body & _ & arguments & _).
  rewrite selected in at_branch. injection at_branch as <- <-.
  rewrite position in body.
  destruct (mkApps_notApp_inj (tRel _) (tRel _) source_spine spine eq_refl eq_refl
    (eq_trans (eq_sym source_body) body)) as [_ <-].
  cbn zeta in prefix, slots |- *.
  pose (skel := guard_block_skeleton mib).
  fold skel in prefix, slots |- *.
  destruct (get_params_sep (count_uniform_parameters kn skel) skel u)
    as [uniform nonuniform] eqn:split_params.
  have nonuniform_eq : nonuniform = recursive_skeleton_context (subst_instance u raw_nonuniform).
  { pose proof (f_equal snd split_params) as projected.
    unfold skel in projected.
    rw count_uniform_parameters_skeleton PCUICFixElimGuardEliminators.Regeneration.get_params_sep_skeleton
      params /= in projected. exact (eq_sym projected). }
  cbn [snd] in prefix |- *.
  have nonuniform_count : context_assumptions nonuniform = context_assumptions raw_nonuniform.
  { now rw nonuniform_eq PCUICFixElimGuardEliminators.Regeneration.context_assumptions_skeleton
      context_assumptions_subst_instance. }
  split.
  - apply (describe_arguments_relative_prefix _ _ _ _ _ _ _ _ _ _ _ arguments).
    rewrite branch_depth.
    rw nonuniform_count nonuniform_eq PCUICFixElimGuardEliminators.Regeneration.get_indices_skeleton
      PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_length in prefix.
    unfold get_indices in prefix. rw subst_instance_length in prefix.
    rw PCUICFixElimGuardEliminators.Regeneration.context_arguments_skeleton
      PCUICFixElimGuardUniverses.context_arguments_subst_instance in prefix.
    exact prefix.
  - split; [exact (eq_trans branch_depth width)|].
    destruct slots as (field_ctx & field_calls & trace & field_slots).
    rewrite -nonuniform_count -skipn_map
      (descriptor_field_slots_agree _ _ _ _ _ _ _ _ _ arguments) skipn_map field_slots.
    eapply generated_branch_field_slots_in_method_order. exact trace.
Qed.

Local Lemma collect_constructor_descriptors kn mib u i def idecl start ctors :
  Alli (fun k ctor => ∑ descriptor, describes_constructor_branch kn mib u i def idecl k ctor descriptor)
    start ctors ->
  ∑ descriptors, All2i (describes_constructor_branch kn mib u i def idecl) start ctors descriptors.
Proof.
  induction 1 as [start|start ctor ctors [descriptor described] rest [descriptors aligned]].
  - exists []. constructor.
  - exists (descriptor :: descriptors). now constructor.
Qed.

(** The graph receives a descriptor for each constructor, in declaration
    order, with a witness relating each descriptor to the selected body. *)
Lemma constructor_branch_descriptors_from_layout kn mib u (s : sort) canonical i canonical_def (def : BasicAst.def sort term) idecl :
  gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  PCUICNamelessDef.nl (annotation_skeleton def.(dbody)) =
    PCUICNamelessDef.nl (annotation_skeleton canonical_def.(dbody)) ->
  nth_error mib.(ind_bodies) i = Some idecl ->
  ∑ descriptors, All2i (describes_constructor_branch kn mib u i def idecl) 0
    idecl.(ind_ctors) descriptors.
Proof.
  intros generated canonical_at body_eq component.
  apply collect_constructor_descriptors, forall_nth_error_Alli.
  intros k ctor selected.
  exact (constructor_branch_descriptor_from_layout _ _ _ _ _ _ _ _
    generated canonical_at body_eq idecl k ctor component selected).
Qed.


End ElimGuardBranchDescriptors.

(** The type's products and lets supply exactly the binders opened in the
    leading abstractions of the body. The result type remains arbitrary. *)
Fixpoint eliminator_entry_aligned (ty body : term) : bool :=
  match ty, body with
  | tProd _ _ _ _ B, tLambda _ _ _ _ _ b
  | tLetIn _ _ _ _ B _, tLetIn _ _ _ _ b _ =>
      eliminator_entry_aligned B b
  | _, tCase _ _ _ _ => true
  | _, _ => false
  end.

Lemma eliminator_entry_aligned_retained ty body :
  eliminator_entry_aligned (PCUICNamelessDef.nl (annotation_skeleton ty)) (PCUICNamelessDef.nl (annotation_skeleton body)) =
  eliminator_entry_aligned ty body.
Proof.
  induction ty in body |- *; destruct body;
    cbn [annotation_skeleton PCUICNamelessDef.nl eliminator_entry_aligned]; try reflexivity;
    auto.
Qed.

Module EntryLocality (Import Z : IZFU).
Include PCUICFixElimGuardSemanticsCorrect Z.
Import L.

(** Opening the leading abstractions consumes one tuple entry per lambda,
    while each let extends the environment without consuming an argument. *)
Fixpoint elim_entry_environment g v (body : term) (E : nat -> ZFSet) (inputs : ZFSet) : nat -> ZFSet :=
  match body with
  | tLambda _ _ _ _ _ b => elim_entry_environment g v b (scons (pfst inputs) E) (psnd inputs)
  | tLetIn _ _ value _ b _ => elim_entry_environment g v b (scons (interp g v E value) E) inputs
  | _ => E
  end.


(** The opening of the prefix preserves agreement of the final case
    evaluation. A proof-valued product can erase the result before the case. *)

(** The informative case is reached after consuming all the products
    and lets of the declared type. No prefix product may erase it. *)
Fixpoint exposes_informative_case (ty body : term) : bool :=
  match ty, body with
  | tProd _ _ sB _ B, tLambda _ _ _ _ _ b =>
      negb (Sort.is_propositional sB) && exposes_informative_case B b
  | tLetIn _ _ _ _ B _, tLetIn _ _ _ _ b _ =>
      exposes_informative_case B b
  | tProd _ _ _ _ _, _ | tLetIn _ _ _ _ _ _, _ => false
  | _, tCase _ _ _ _ => true
  | _, _ => false
  end.

Lemma elim_body_at_open_case g v ty body Δ ci p c branches E inputs :
  elim_body_prefix body Δ (tCase ci p c branches) ->
  exposes_informative_case ty body ->
  elim_body_at g v ty body E inputs ≡
  interp g v (elim_entry_environment g v body E inputs) (tCase ci p c branches).
Proof.
  intros prefix.
  remember (tCase ci p c branches) as core eqn:found in prefix |- *.
  induction prefix in ty, E, inputs, found |- *; try subst core; try (inversion found; subst);
    destruct ty; cbn [elim_entry_environment elim_body_at exposes_informative_case unc];
    intros informative; try discriminate; try reflexivity.
  - apply andb_prop in informative as [sort_informative tail].
    apply negb_true_iff in sort_informative. rw sort_informative.
    eapply IHprefix; [reflexivity|exact tail].
  - eapply IHprefix; [reflexivity|exact informative].
Qed.

(** Constructor selection for the original annotated term. *)
Lemma interp_actual_case_selected g v E ci p scrutinee branches k value branch :
  Sort.is_propositional p.(psort) = false ->
  interp g v E scrutinee ≡ value ->
  ctor_guard k value ->
  nth_error branches k = Some branch ->
  interp g v E (tCase ci p scrutinee branches) ≡
  interp g v (ctx_env #|branch.(bcontext)|
    (g.(g_branch) ci.(ci_ind) k p.(puinst) v (map (interp g v E) p.(pparams)) value) E)
    branch.(bbody).
Proof.
  intros informative same_value guarded selected.
  rw interp_tCase informative. unfold case_val.
  refine (trans (fequal (fun x => case_sel x _) same_value) _).
  eapply trans; [eapply case_sel_guarded; [exact guarded|rw mapi_length;
    exact (nth_error_Some_length selected)]|].
  match goal with
  | |- nth _ (mapi ?evaluate _) _ ≡ _ =>
    pose proof (nth_error_mapi evaluate k branches) as evaluated;
    rw selected in evaluated;
    rw (nth_error_nth _ _ ∅ evaluated)
  end.
  exact (fequal (fun x => interp g v (ctx_env #|branch.(bcontext)|
    (g.(g_branch) ci.(ci_ind) k p.(puinst) v (map (interp g v E) p.(pparams)) x) E)
    branch.(bbody)) same_value).
Qed.






Lemma entry_after_opening g v body Δ core E inputs j :
  elim_body_prefix body Δ core ->
  elim_entry_environment g v body E inputs (#|Δ| + j) = E j.
Proof.
  intro path. induction path in E, inputs, j |- *; cbn [elim_entry_environment].
  - reflexivity.
  - rw length_app /=. replace (#|Δ| + 1 + j) with (#|Δ| + S j) by lia.
    exact (IHpath _ _ _).
  - rw length_app /=. replace (#|Δ| + 1 + j) with (#|Δ| + S j) by lia.
    exact (IHpath _ _ _).
Qed.

Lemma denv_after_opening g v ty sd Δ head r E inputs j :
  decompose_prod_decls ty sd = (Δ, head, r) ->
  denv g v ty E inputs (#|Δ| + j) = E j.
Proof.
  induction ty in sd, Δ, head, r, E, inputs, j |- *;
    cbn [decompose_prod_decls denv]; try solve [intros [= <- <- <-]; reflexivity].
  - destruct (decompose_prod_decls ty2 sB) as [[ctx t] sr] eqn:view.
    intros [= <- <- <-]. rw length_app /=.
    replace (#|ctx| + 1 + j) with (#|ctx| + S j) by lia.
    exact (IHty2 _ _ _ _ _ _ _ view).
  - destruct (decompose_prod_decls ty3 sd) as [[ctx t] sr] eqn:view.
    intros [= <- <- <-]. rw length_app /=.
    replace (#|ctx| + 1 + j) with (#|ctx| + S j) by lia.
    exact (IHty3 _ _ _ _ _ _ _ view).
Qed.

(** The two openings consume identical tuple entries for assumptions.
    Evaluated lets and the base assignments can differ. *)
Lemma opened_declared_assumption_agrees g v body Δ core ty sd T head r Eb Et inputs i d :
  elim_body_prefix body Δ core ->
  eliminator_entry_aligned ty body ->
  decompose_prod_decls ty sd = (T, head, r) ->
  #|T| = #|Δ| ->
  nth_error T i = Some d ->
  d.(decl_body) = None ->
  elim_entry_environment g v body Eb inputs i ≡ denv g v ty Et inputs i.
Proof.
  intro path.
  induction path in ty, sd, T, head, r, Eb, Et, inputs, i, d |- *.
  - intros _ _ sized found _. destruct T; [now destruct i|cbn in sized; lia].
  - destruct ty; cbn [eliminator_entry_aligned] ; try discriminate.
    cbn [decompose_prod_decls elim_entry_environment denv].
    match goal with
    | |- context[decompose_prod_decls ?ty ?sort] =>
      destruct (decompose_prod_decls ty sort) as [[ctx out] outsort] eqn:view
    end.
    intros aligned [= <- <- <-] count found assm.
    assert (same_size : #|ctx| = #|Δ|) by (rw !length_app in count; cbn in count; lia).
    destruct (Nat.ltb_spec i #|ctx|) as [inside|outside].
    + rw nth_error_app1 in found; [exact inside|].
      exact (IHpath _ _ _ _ _ _ _ _ _ _ aligned view same_size found assm).
    + have in_whole := nth_error_Some_length found. rw length_app /= in in_whole.
      assert (last : i = #|ctx|) by lia. subst i.
      pose proof (entry_after_opening g v _ _ _ (scons (pfst inputs) Eb) (psnd inputs) 0 path)
        as entry.
      pose proof (denv_after_opening g v _ _ _ _ _ (scons (pfst inputs) Et) (psnd inputs) 0 view)
        as declared.
      rw Nat.add_0_r -same_size in entry. rw Nat.add_0_r in declared. now rw entry declared.
  - destruct ty; cbn [eliminator_entry_aligned]; try discriminate.
    cbn [decompose_prod_decls elim_entry_environment denv].
    match goal with
    | |- context[decompose_prod_decls ?ty ?sort] =>
      destruct (decompose_prod_decls ty sort) as [[ctx out] outsort] eqn:view
    end.
    intros aligned [= <- <- <-] count found assm.
    assert (same_size : #|ctx| = #|Δ|) by (rw !length_app in count; cbn in count; lia).
    destruct (Nat.ltb_spec i #|ctx|) as [inside|outside].
    + rw nth_error_app1 in found; [exact inside|].
      exact (IHpath _ _ _ _ _ _ _ _ _ _ aligned view same_size found assm).
    + have in_whole := nth_error_Some_length found. rw length_app /= in in_whole.
      assert (last : i = #|ctx|) by lia. subst i.
      rw nth_error_app_ge in found; [lia|].
      rw Nat.sub_diag /= in found.
      injection found as <-. discriminate assm.
Qed.

Lemma context_arguments_assumption ctx offset term :
  In term (context_arguments ctx offset) ->
  exists i d, term = tRel (offset + i) /\
    nth_error ctx i = Some d /\ d.(decl_body) = None.
Proof.
  induction ctx as [|[na [value|] A s] ctx IH] in offset |- *.
  - contradiction.
  - rw BodyTyping.BranchResults.context_arguments_cons_offset in_app_iff.
    intros [member|member]; [|contradiction].
    destruct (IH (S offset) member) as (i & d & at_term & found & assm).
    exists (S i), d. cbn [nth_error]. split; [|now split].
    rw at_term. replace (offset + S i) with (S offset + i) by lia. reflexivity.
  - rw BodyTyping.BranchResults.context_arguments_cons_offset in_app_iff.
    intros [member|[<-|[]]].
    + destruct (IH (S offset) member) as (i & d & at_term & found & assm).
      exists (S i), d. cbn [nth_error]. split; [|now split].
      rw at_term. replace (offset + S i) with (S offset + i) by lia. reflexivity.
    + exists 0, (vass na s A). rewrite Nat.add_0_r. repeat split.
Qed.

Lemma opened_arguments_agree g v body Δ core ty sd T head r Eb Et inputs args :
  elim_body_prefix body Δ core ->
  eliminator_entry_aligned ty body ->
  decompose_prod_decls ty sd = (T, head, r) ->
  #|T| = #|Δ| ->
  (forall arg, In arg args -> In arg (context_arguments T 0)) ->
  map (interp g v (elim_entry_environment g v body Eb inputs)) args ≡
  map (interp g v (denv g v ty Et inputs)) args.
Proof.
  intros path aligned view len incl.
  apply map_eqS, Forall_All, Forall_forall. intros arg member. constructor.
  destruct (context_arguments_assumption _ _ _ (incl _ member))
    as (i & d & -> & found & assm).
  cbn [Nat.add interp].
  eapply opened_declared_assumption_agrees; eauto.
Qed.

Lemma opened_case_coordinates_agree g v body Δ ci p brs ty sd na sA domain prefix head r
    Eb Et inputs args nparams :
  elim_body_prefix body Δ (tCase ci p (tRel 0) brs) ->
  eliminator_entry_aligned ty body ->
  decompose_prod_decls ty sd = (vass na sA domain :: prefix, head, r) ->
  #|Δ| = S #|prefix| ->
  (forall arg, In arg p.(pparams) -> In arg (context_arguments (vass na sA domain :: prefix) 0)) ->
  p.(pparams) = map (lift0 1) (firstn nparams args) ->
  map (interp g v (elim_entry_environment g v body Eb inputs)) p.(pparams) ≡
    firstn nparams (map (interp g v (fun j => denv g v ty Et inputs (S j))) args) ∧
  interp g v (elim_entry_environment g v body Eb inputs) (tRel 0) ≡
    denv g v ty Et inputs 0.
Proof.
  intros path aligned view len incl params. split.
  - refine (trans (opened_arguments_agree _ _ _ _ _ _ _ _ _ _ _ _ _ _
      path aligned view _ incl) _).
    + cbn [length]. now rw len.
    + rw params map_map firstn_map. apply map_eqS, Forall_All, Forall_forall.
      intros a member. constructor. apply interp_lift0.
  - cbn [interp].
    eapply opened_declared_assumption_agrees; [exact path|exact aligned|exact view| | |].
    + cbn [length]. now rw len.
    + reflexivity.
    + reflexivity.
Qed.

End EntryLocality.

Section EntryAlignment.
Import BranchLayout.

Local Definition prefix_let_flags (ctx : context) : list bool :=
  map (fun decl => option_default (fun _ => true) decl.(decl_body) false) ctx.

Local Lemma prefix_let_flags_lift n depth ctx :
  prefix_let_flags (lift_context n depth ctx) = prefix_let_flags ctx.
Proof.
  induction ctx as [|[na [value|] A s] ctx IH]; [reflexivity|..].
  all: rw lift_context_snoc0; unfold snoc; unfold prefix_let_flags in *;
    cbn [map lift_decl map_decl decl_body option_map option_default]; now rw IH.
Qed.

Local Lemma eliminator_entry_aligned_close ty body ty_s body_type body_s ty_prefix body_prefix :
  prefix_let_flags ty_prefix = prefix_let_flags body_prefix ->
  eliminator_entry_aligned ty body ->
  eliminator_entry_aligned (it_mkProd_or_LetIn ty_prefix ty_s ty)
    (it_mkLambda_or_LetIn body_prefix body_type body_s body).
Proof.
  induction ty_prefix as [|[na_ty [value_ty|] A_ty s_ty] tail_ty IH] in ty, body, ty_s, body_type, body_s, body_prefix |- *;
    destruct body_prefix as [|[na_body [value_body|] A_body s_body] tail_body];
    cbn [prefix_let_flags map decl_body option_default]; try discriminate.
  all: try solve [intros _ aligned; exact aligned].
  all: intros [= same_tail] aligned;
    rw it_mkProd_or_LetIn_cons it_mkLambda_or_LetIn_cons;
    apply IH; [exact same_tail|exact aligned].
Qed.

Lemma generated_eliminator_entry_aligned kn mib u s defs i def :
  gen_elim_block mib kn u s = Some defs ->
  nth_error defs i = Some def ->
  eliminator_entry_aligned def.(dtype) def.(dbody).
Proof.
  unfold gen_elim_block.
  destruct (get_params_sep _ _ _) as [uniform nonuniform].
  destruct (make_ctor_context _ _ _ _ _ _ _ _ _ _) as [methods|]; [|discriminate].
  destruct (map_option_out _) as [types|] eqn:types_built; [|discriminate].
  match goal with
  | |- context [map_option_out (mapi ?build ?bodies)] =>
    destruct (map_option_out (mapi build bodies)) as [generated_defs|] eqn:definitions; [|discriminate]
  end.
  intros [= <-] def_at.
  destruct (nth_map_option_out _ _ _ _ _ definitions def_at)
    as [idecl [chosen generated]].
  cbn beta zeta in generated.
  rw nth_error_map in generated.
  destruct (nth_error types i) as [[ty sr]|] eqn:ty_at; [|discriminate].
  match type of generated with
  | context [make_case kn u mib s i idecl uniform nonuniform #|methods| ?shared ?Γ] =>
    destruct (make_case kn u mib s i idecl uniform nonuniform #|methods| shared Γ)
      as [data|] eqn:made; [|discriminate]
  end.
  injection generated as <-.
  destruct (nth_map_option_out _ _ _ _ _ types_built ty_at)
    as [idecl' [chosen' made_type]].
  rw chosen in chosen'. injection chosen' as <-.
  cbn beta in made_type. unfold make_return_type in made_type. cbn zeta in made_type.
  match type of made_type with
  | context [make_pred ?ctx ?pos ?pars ?indices ?value] =>
    destruct (make_pred ctx pos pars indices value) as [result|]; [|discriminate]
  end.
  injection made_type as <- <-.
  cbn [dtype dbody close_prods close_lambdas].
  apply eliminator_entry_aligned_close; [now rw prefix_let_flags_lift|].
  apply eliminator_entry_aligned_close; [now rw prefix_let_flags_lift|].
  destruct (make_case_branches_layout _ _ _ _ _ _ _ _ _ _ _ _ made)
    as [p [branches [body_eq _]]].
  rw body_eq. now destruct (generated_value result).
Qed.

Lemma accepted_eliminator_entry_aligned Σ Γ defs i def :
  check_fix Σ Γ defs ->
  nth_error defs i = Some def ->
  eliminator_entry_aligned def.(dtype) def.(dbody).
Proof.
  intros guarded at_def.
  destruct (accepted_eliminator_definition_view _ _ _ _ _ guarded at_def)
    as [kn [mib [u [s [canonical [canonical_def view]]]]]].
  destruct view as [_ [generated [canonical_at [_ [type_eq body_eq]]]]].
  rw -eliminator_entry_aligned_retained type_eq body_eq eliminator_entry_aligned_retained.
  exact (generated_eliminator_entry_aligned _ _ _ _ _ _ _ generated canonical_at).
Qed.

End EntryAlignment.

Module StructuralTelescope.
Import PCUICEnvironment GenerationLayout OptionMonadNotation.
Module Gen := PCUICEliminators.

(** The skeleton keeps all constructor positions, changing only their annotations. *)
Lemma constructors_skeleton_count mib :
  #|Gen.constructors (guard_block_skeleton mib)| = #|Gen.constructors mib|.
Proof.
  have retained : Gen.constructors (guard_block_skeleton mib) =
    map (fun '(i, j, ctor) => (i, j, guard_constructor_skeleton ctor)) (Gen.constructors mib).
  { unfold Gen.constructors. cbn [guard_block_skeleton ind_bodies].
    have map_concat (f : nat * nat * constructor_body -> nat * nat * constructor_body) xs :
      map f (concat xs) = concat (map (map f) xs).
    { induction xs; cbn; [reflexivity|]. now rw map_app IHxs. }
    rw map_concat mapi_map map_mapi. f_equal.
    apply mapi_ext. intros i component. cbn [guard_inductive_skeleton ind_ctors].
    now rw mapi_map map_mapi. }
  now rw retained length_map.
Qed.

Lemma generated_eliminator_structural_entry kn mib u s defs i def :
  Gen.gen_elim_block mib kn u s = Some defs ->
  nth_error defs i = Some def ->
  ∑ (component : one_inductive_body) (uniform nonuniform methods : context) result,
    nth_error mib.(ind_bodies) i = Some component ×
    Gen.get_params_sep (count_uniform_parameters kn mib) mib u = (uniform, nonuniform) ×
    context_assumptions methods = #|Gen.constructors mib| ×
    #|methods| = #|Gen.constructors mib| ×
    Gen.decompose_prod_decls def.(dtype) def.(dsort) =
      (Gen.make_return_context kn u i component uniform nonuniform (#|mib.(ind_bodies)| + #|methods|) ++
        body_outer kn u mib s uniform nonuniform methods, result, s) ×
    (HypothesisTransport.peel_eliminator_hypothesis def.(dbody)).1 =
      lift_context #|defs| 0
        (Gen.make_return_context kn u i component uniform nonuniform (#|mib.(ind_bodies)| + #|methods|) ++
          body_outer kn u mib s uniform nonuniform methods) ×
    Gen.make_ctor_context kn u mib s uniform nonuniform
      (Gen.make_pred_context kn u mib s uniform nonuniform) (Gen.constructors mib) 0 [] = Some methods ×
    (let return_context := Gen.make_return_context kn u i component uniform nonuniform
        (#|mib.(ind_bodies)| + #|methods|) in
     ∑ motive_result,
       Gen.make_pred (return_context ++ body_outer kn u mib s uniform nonuniform methods)
         (#|nonuniform| + #|Gen.get_indices u component| + 1 + #|methods| +
           (#|mib.(ind_bodies)| - S i))
         (Gen.context_arguments nonuniform (S #|Gen.get_indices u component|))
         (Gen.context_arguments (Gen.get_indices u component) 1) (tRel 0) = Some motive_result ×
       result = motive_result.(Gen.generated_value) ×
       def.(dtype) = it_mkProd_or_LetIn
         (return_context ++ body_outer kn u mib s uniform nonuniform methods) s result).
Proof.
  unfold Gen.gen_elim_block.
  destruct (Gen.get_params_sep _ mib u) as [uniform nonuniform] eqn:split.
  destruct (Gen.make_ctor_context _ _ _ _ _ _ _ _ _ _) as [methods|] eqn:made_methods;
    [|discriminate].
  fold (body_outer kn u mib s uniform nonuniform methods).
  fold (body_return_types kn u mib s uniform nonuniform methods).
  destruct (body_return_types kn u mib s uniform nonuniform methods) as [types|] eqn:returns;
    [|discriminate].
  match goal with |- _ -> ?conclusion =>
    change (body_definitions kn u mib s uniform nonuniform methods types = Some defs -> conclusion)
  end.
  intros definitions at_def.
  destruct (sequence_options_spec _ _ definitions) as [_ def_entries].
  specialize (def_entries i). rw nth_error_mapi at_def in def_entries.
  destruct (nth_error mib.(ind_bodies) i) as [component|] eqn:at_component; [|discriminate].
  destruct (nth_error types i) as [inner_type|] eqn:at_type.
  2: { unfold body_definitions in def_entries. cbn beta zeta in def_entries.
       rw nth_error_map at_type in def_entries. discriminate. }
  destruct (sequence_options_spec _ _ returns) as [_ type_entries].
  specialize (type_entries i). rw nth_error_mapi at_component at_type in type_entries.
  cbn [option_map] in type_entries. injection type_entries as returned.
  destruct (BodyTyping.Definitions.body_definition_entry _ _ _ _ _ _ _ _ _ _ _ _
    definitions at_component at_type) as [out [made_case shape]].
  cbn zeta in made_case, shape.
  rw at_def in shape. injection shape as ->.
  destruct (BodyTyping.Instantiation.make_return_type_lift_decompose _ _ _ _ _ _ _ _ _ _ _ 0 returned)
    as [result [made [inner_shape _]]].
  pose proof (make_pred_isApp _ _ _ _ _ _ made) as is_app.
  exists component, uniform, nonuniform, methods, result.(Gen.generated_value).
  split; [reflexivity|]. split; [reflexivity|].
  split.
  { have count := Computation.Layout.make_ctor_context_assumption_count
      _ _ _ _ _ _ _ _ _ _ _ made_methods.
    cbn [context_assumptions] in count. lia. }
  split.
  { have assumptions := make_ctor_context_assumptions _ _ _ _ _ _ _ _ _ _ _ made_methods eq_refl.
    have count := Computation.Layout.make_ctor_context_assumption_count
      _ _ _ _ _ _ _ _ _ _ _ made_methods.
    cbn [context_assumptions] in count.
    rw (assumption_context_length _ assumptions) in count. lia. }
  split.
  - cbn [dtype dsort]. rw inner_shape. cbn [Gen.close_prods fst snd].
    rw -it_mkProd_or_LetIn_app -it_sort_of_prod_app.
    exact (BodyTyping.Instantiation.decompose_closed_spine _ _ _ is_app).
  - split; [|split; [exact made_methods|]].
    2: { exists result. split; [exact made|]. split; [reflexivity|].
         cbn [dtype]. rw inner_shape. cbn [Gen.close_prods fst snd].
         now rw -it_mkProd_or_LetIn_app. }
    destruct (BranchLayout.make_case_branches_layout _ _ _ _ _ _ _ _ _ _ _ _ made_case)
      as [pred [branches [case_shape _]]].
    cbn [dbody Gen.close_lambdas Gen.generated_value].
    rw case_shape.
    erewrite HypothesisTransport.peel_eliminator_hypothesis_close.
    2: { eapply HypothesisTransport.peel_eliminator_hypothesis_close. reflexivity. }
    cbn [fst]. unfold body_component_context.
    rw (GenerationLayout.definitions_length _ _ _ _ _ _ _ _ _ definitions).
    rewrite app_nil_l.
    set (return_ctx := Gen.make_return_context kn u i component uniform nonuniform
      (#|mib.(ind_bodies)| + #|methods|)).
    set (outer := body_outer kn u mib s uniform nonuniform methods).
    change (lift_context #|mib.(ind_bodies)| #|outer| return_ctx ++
      lift_context #|mib.(ind_bodies)| 0 outer =
      lift_context #|mib.(ind_bodies)| 0 (outer ,,, return_ctx)).
    now rw (lift_context_app _ _ outer return_ctx) Nat.add_0_r.
Qed.

Lemma generated_eliminator_structural_telescope kn mib u s defs i def :
  Gen.gen_elim_block mib kn u s = Some defs ->
  nth_error defs i = Some def ->
  ∑ (component : one_inductive_body) (uniform nonuniform methods : context) result,
    nth_error mib.(ind_bodies) i = Some component ×
    Gen.get_params_sep (count_uniform_parameters kn mib) mib u = (uniform, nonuniform) ×
    context_assumptions methods = #|Gen.constructors mib| ×
    #|methods| = #|Gen.constructors mib| ×
    Gen.decompose_prod_decls def.(dtype) def.(dsort) =
      (Gen.make_return_context kn u i component uniform nonuniform (#|mib.(ind_bodies)| + #|methods|) ++
        body_outer kn u mib s uniform nonuniform methods, result, s).
Proof.
  intros generated chosen.
  destruct (generated_eliminator_structural_entry _ _ _ _ _ _ _ generated chosen)
    as (component & uniform & nonuniform & methods & result & found & split &
      assumptions & count & telescope & _ & _ & _).
  exists component, uniform, nonuniform, methods, result.
  exact (found, (split, (assumptions, (count, telescope)))).
Qed.

(** All components share the first motive, which records the target sort. *)
Lemma generated_eliminator_motive_sort kn mib u s defs i def :
  Gen.gen_elim_block mib kn u s = Some defs ->
  nth_error defs i = Some def ->
  eliminator_sort #|(Gen.get_params_sep (count_uniform_parameters kn mib) mib u).1| def = Some s.
Proof.
  intros generated chosen.
  destruct (generated_eliminator_structural_telescope _ _ _ _ _ _ _ generated chosen)
    as (component & uniform & nonuniform & methods & result & found & split & _ & _ & telescope).
  assert (first_component : exists first, nth_error mib.(ind_bodies) 0 = Some first).
  { destruct mib.(ind_bodies) as [|first rest]; [destruct i; discriminate found|].
    exists first. reflexivity. }
  destruct first_component as [first first_at].
  unfold eliminator_sort. rw split telescope. cbn [fst].
  rw (PCUICFixElimGuardEliminators.Regeneration.first_motive_in_layout _ _ _ _ _ _ _ _ _ first_at).
  cbn [decl_type decl_sort]. unfold Gen.make_type_pred, Gen.close_prods. cbn [fst snd].
  now rw MotiveTyping.decompose_closed_sort.
Qed.

Lemma generated_eliminator_closed_entry kn mib u s defs i def :
  Gen.gen_elim_block mib kn u s = Some defs ->
  nth_error defs i = Some def ->
  ∑ (T : context) result rs,
    Gen.decompose_prod_decls def.(dtype) def.(dsort) = (T, result, rs) ×
    (HypothesisTransport.peel_eliminator_hypothesis def.(dbody)).1 = lift_context #|defs| 0 T.
Proof.
  intros generated chosen.
  destruct (generated_eliminator_structural_entry _ _ _ _ _ _ _ generated chosen)
    as (component & uniform & nonuniform & methods & result & _ & _ & _ & _ & telescope & body & _ & _).
  eexists _, _, _. exact (telescope, body).
Qed.

Local Lemma carrier_context_arguments_rel ctx offset :
  Forall (fun t => exists i, t = tRel i) (Gen.context_arguments ctx offset).
Proof.
  induction ctx as [|[na [b|] A s] ctx IH] in offset |- *; [constructor| |].
  all: rw BodyTyping.BranchResults.context_arguments_cons_offset List.Forall_app; split;
    [apply IH|repeat constructor; eauto].
Qed.

Local Lemma carrier_rel_arguments_retained actual canonical :
  Forall (fun t => exists i, t = tRel i) canonical ->
  map (fun t => nl (annotation_skeleton t)) actual = canonical ->
  actual = canonical.
Proof.
  intros rel. induction rel as [|t ts [j ->] rel IH] in actual |- *;
    destruct actual as [|t actual]; try discriminate; [reflexivity|].
  cbn [map]. intros [= same tail].
  destruct t; try discriminate same. cbn in same. injection same as ->.
  f_equal. exact (IH _ tail).
Qed.

Import PCUICEliminators.

Local Lemma decompose_prod_decls_skeleton ty sd sd' :
  (decompose_prod_decls (annotation_skeleton ty) sd').1 =
    let '(ctx, head, _) := decompose_prod_decls ty sd in
      (recursive_skeleton_context ctx, annotation_skeleton head).
Proof.
  induction ty in sd, sd' |- *; cbn [annotation_skeleton decompose_prod_decls]; try reflexivity.
  - specialize (IHty2 sB Sort.type0).
    destruct (decompose_prod_decls ty2 sB) as [[ctx head] r].
    destruct (decompose_prod_decls (annotation_skeleton ty2) Sort.type0) as [[ctx' head'] r'].
    cbn [fst] in IHty2. injection IHty2 as -> ->.
    unfold recursive_skeleton_context, map_context_su. now rw map_app.
  - specialize (IHty3 sd sd').
    destruct (decompose_prod_decls ty3 sd) as [[ctx head] r].
    destruct (decompose_prod_decls (annotation_skeleton ty3) sd') as [[ctx' head'] r'].
    cbn [fst] in IHty3. injection IHty3 as -> ->.
    unfold recursive_skeleton_context, map_context_su. now rw map_app.
Qed.

(** Decomposing nameless skeletons recovers the declaration order, kind,
    and retained domains. It deliberately exposes no cached sort equality. *)
Lemma retained_method_telescope ty canonical sd sd' Δ Δ' head head' r r' :
  PCUICNamelessDef.nl (annotation_skeleton ty) = PCUICNamelessDef.nl (annotation_skeleton canonical) ->
  decompose_prod_decls ty sd = (Δ, head, r) ->
  decompose_prod_decls canonical sd' = (Δ', head', r') ->
  nlctx (recursive_skeleton_context Δ) = nlctx (recursive_skeleton_context Δ') ×
  PCUICNamelessDef.nl (annotation_skeleton head) = PCUICNamelessDef.nl (annotation_skeleton head').
Proof.
  intros retained left right.
  have skel_left := decompose_prod_decls_skeleton ty sd Sort.type0.
  have skel_right := decompose_prod_decls_skeleton canonical sd' Sort.type0.
  rw left in skel_left. rw right in skel_right.
  destruct (decompose_prod_decls (annotation_skeleton ty) Sort.type0)
    as [[sl hl] sr] eqn:sl_eq.
  destruct (decompose_prod_decls (annotation_skeleton canonical) Sort.type0)
    as [[sl' hl'] sr'] eqn:sr_eq.
  cbn [fst] in skel_left, skel_right.
  injection skel_left as <- <-. injection skel_right as <- <-.
  have eq := f_equal (fun t => decompose_prod_decls t Sort.type0) retained.
  rw !decompose_prod_decls_nl sl_eq sr_eq in eq.
  now injection eq.
Qed.

Lemma retained_method_binder_at Δ Δ' q canonical :
  nlctx (recursive_skeleton_context Δ) = nlctx (recursive_skeleton_context Δ') ->
  nth_error Δ' q = Some canonical ->
  ∑ actual, nth_error Δ q = Some actual ×
    isSome actual.(decl_body) = isSome canonical.(decl_body) ×
    PCUICNamelessDef.nl (annotation_skeleton actual.(decl_type)) =
    PCUICNamelessDef.nl (annotation_skeleton canonical.(decl_type)).
Proof.
  unfold nlctx, recursive_skeleton_context, map_context_su.
  intros retained lookup.
  have at_slot := f_equal (fun Γ => nth_error Γ q) retained.
  rw !nth_error_map lookup in at_slot.
  destruct (nth_error Δ q) as [actual|] eqn:found; [|discriminate at_slot].
  exists actual. split; [reflexivity|].
  have same := f_equal (option_map decl_type) at_slot.
  cbn in same.
  split.
  - destruct actual as [na [value|] A s], canonical as [nb [value'|] B t];
      cbn in same |- *; try discriminate; reflexivity.
  - now injection same.
Qed.

Local Lemma carrier_context_arguments_retained ctx offset :
  Gen.context_arguments (nlctx (recursive_skeleton_context ctx)) offset =
  Gen.context_arguments ctx offset.
Proof.
  induction ctx as [|[na [value|] A s] ctx IH] in offset |- *; [reflexivity| |].
  all: cbn [nlctx recursive_skeleton_context map_context_su map];
    rw !BodyTyping.BranchResults.context_arguments_cons_offset;
    cbn [map_decl_su map_decl_anon decl_body option_map]; now rw IH.
Qed.

Lemma eliminator_structural_telescope_from_layout kn mib u (s : sort) canonical i canonical_def (def : BasicAst.def sort term) :
  Gen.gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  PCUICNamelessDef.nl (annotation_skeleton def.(dtype)) =
    PCUICNamelessDef.nl (annotation_skeleton canonical_def.(dtype)) ->
  ∑ (component : one_inductive_body)
    (uniform nonuniform methods prefix : context) na sA result result_sort args,
    nth_error mib.(ind_bodies) i = Some component ×
    Gen.get_params_sep (count_uniform_parameters kn (guard_block_skeleton mib))
      (guard_block_skeleton mib) u = (uniform, nonuniform) ×
    context_assumptions methods = #|Gen.constructors mib| ×
    #|methods| = #|Gen.constructors mib| ×
    #|prefix| = (#|Gen.get_indices u (guard_inductive_skeleton component)| + #|nonuniform| +
      #|body_outer kn u (guard_block_skeleton mib) s uniform nonuniform methods|)%nat ×
    (forall offset, Gen.context_arguments prefix offset =
      Gen.context_arguments
        ((lift_context (#|mib.(ind_bodies)| + #|methods|) #|nonuniform|
            (Gen.get_indices u (guard_inductive_skeleton component)) ++
          lift_context (#|mib.(ind_bodies)| + #|methods|) 0 nonuniform) ++
          body_outer kn u (guard_block_skeleton mib) s uniform nonuniform methods) offset) ×
    args =
      Gen.context_arguments uniform
        (#|mib.(ind_bodies)| + #|methods| + #|nonuniform| + #|Gen.get_indices u (guard_inductive_skeleton component)|) ++
      Gen.context_arguments nonuniform #|Gen.get_indices u (guard_inductive_skeleton component)| ++
      Gen.context_arguments (Gen.get_indices u (guard_inductive_skeleton component)) 0 ×
    Gen.decompose_prod_decls def.(dtype) def.(dsort) =
      (vass na sA (tInd (mkInd kn i) u args) :: prefix, result, result_sort).
Proof.
  intros generated canonical_at same.
  destruct (generated_eliminator_structural_telescope _ _ _ _ _ _ _ generated canonical_at)
    as [skel_component [uniform [nonuniform [methods [canon_result [skel_component_at [split [method_count [methods_length canon_tel]]]]]]]]].
  destruct (Gen.decompose_prod_decls def.(dtype) def.(dsort)) as [[ctx result] result_sort] eqn:actual.
  destruct (retained_method_telescope _ _ _ _ _ _ _ _ _ _ same actual canon_tel)
    as [ctx_agrees _].
  unfold Gen.make_return_context in ctx_agrees. cbn [app] in ctx_agrees.
  destruct (retained_method_binder_at _ _ 0 _ ctx_agrees eq_refl)
    as [entry [at_entry [shape domain]]].
  destruct ctx as [|[na [value|] A sA] prefix]; cbn in at_entry; try discriminate.
  all: injection at_entry as <-; cbn [vass decl_type decl_body isSome] in shape, domain; try discriminate.
  unfold Gen.make_ind in domain.
  destruct A; cbn [nl annotation_skeleton] in domain; try discriminate.
  injection domain as ind_eq instance_eq args_eq. subst.
  set (indices := Gen.get_indices u skel_component) in *.
  set (canonical_args :=
    Gen.context_arguments uniform (#|ind_bodies (guard_block_skeleton mib)| + #|methods| +
      #|nonuniform| + #|indices|) ++
    Gen.context_arguments nonuniform #|indices| ++ Gen.context_arguments indices 0) in *.
  have canonical_rel : Forall (fun t => exists j, t = tRel j) canonical_args.
  { unfold canonical_args. rw !List.Forall_app; repeat split; apply carrier_context_arguments_rel. }
  have canonical_retained : map (fun t => nl (annotation_skeleton t)) canonical_args = canonical_args.
  { induction canonical_rel as [|t ts [j ->] rel IH]; cbn [map nl annotation_skeleton]; [reflexivity|].
    now rw IH. }
  rw !map_map canonical_retained in args_eq.
  have exact_args := carrier_rel_arguments_retained _ _ canonical_rel args_eq.
  destruct (nth_error mib.(ind_bodies) i) as [component|] eqn:component_at.
  2: { cbn [guard_block_skeleton ind_bodies] in skel_component_at.
       now rw nth_error_map component_at in skel_component_at. }
  cbn [guard_block_skeleton ind_bodies] in skel_component_at.
  rw nth_error_map component_at in skel_component_at.
  injection skel_component_at as comp_shape. subst skel_component.
  have prefix_length := f_equal (@length context_decl) ctx_agrees.
  unfold nlctx, recursive_skeleton_context, map_context_su in prefix_length.
  rw !length_map in prefix_length.
  cbn [length] in prefix_length.
  rw !length_app !lift_context_length in prefix_length.
  have body_count : #|ind_bodies (guard_block_skeleton mib)| = #|ind_bodies mib|.
  { cbn [guard_block_skeleton ind_bodies]. apply length_map. }
  exists component, uniform, nonuniform, methods, prefix, na, sA, result, result_sort, args.
  repeat split; try assumption; try reflexivity.
  - now rw constructors_skeleton_count in method_count.
  - now rw constructors_skeleton_count in methods_length.
  - fold indices. unfold body_outer. rw !length_app. now injection prefix_length.
  - intro offset. cbn [nlctx recursive_skeleton_context map_context_su map] in ctx_agrees.
    have contexts := f_equal (@tl context_decl) ctx_agrees.
    cbn [tl] in contexts.
    have arguments := f_equal (fun ctx => Gen.context_arguments ctx offset) contexts.
    rw !carrier_context_arguments_retained length_map in arguments.
    exact arguments.
  - exact (eq_trans exact_args (ltac:(unfold canonical_args; now rw body_count))).
Qed.



(** Project the arguments of the scrutinee type from the fixpoint prefix.
    Its ambient uniform arguments are followed by its varying arguments. *)
Lemma structural_arguments_drop_motives_and_methods kn u mib (s : sort)
    (uniform nonuniform methods prefix indices : context) args nuniform nmethods :
  let extra := (#|mib.(ind_bodies)| + #|methods|)%nat in
  context_assumptions uniform = nuniform ->
  context_assumptions methods = nmethods ->
  (forall offset, Gen.context_arguments prefix offset =
    Gen.context_arguments
      ((lift_context extra #|nonuniform| indices ++ lift_context extra 0 nonuniform) ++
        body_outer kn u mib s uniform nonuniform methods) offset) ->
  args = Gen.context_arguments uniform (extra + #|nonuniform| + #|indices|) ++
    Gen.context_arguments nonuniform #|indices| ++ Gen.context_arguments indices 0 ->
  args = firstn nuniform (Gen.context_arguments prefix 0) ++
    skipn (nuniform + #|mib.(ind_bodies)| + nmethods) (Gen.context_arguments prefix 0).
Proof.
  cbn zeta. intros uniform_count method_count layout args_layout.
  set (preds := Gen.make_pred_context kn u mib s uniform nonuniform) in *.
  set (extra := (#|mib.(ind_bodies)| + #|methods|)%nat) in *.
  set (inner := lift_context extra #|nonuniform| indices ++ lift_context extra 0 nonuniform) in *.
  set (fixed := methods ++ preds).
  have inner_arguments : Gen.context_arguments inner 0 =
    Gen.context_arguments nonuniform #|indices| ++ Gen.context_arguments indices 0.
  { unfold inner. rw ConstructorMethodTyping.context_arguments_app !context_arguments_lift.
    now rw lift_context_length. }
  have split : Gen.context_arguments prefix 0 =
    Gen.context_arguments uniform (extra + #|nonuniform| + #|indices|) ++
    Gen.context_arguments fixed #|inner| ++
    (Gen.context_arguments nonuniform #|indices| ++ Gen.context_arguments indices 0).
  { rw (layout 0). unfold body_outer. fold preds.
    rw (app_assoc methods preds uniform). fold fixed.
    rw (app_assoc inner fixed uniform)
      (ConstructorMethodTyping.context_arguments_app (inner ++ fixed) uniform 0)
      (ConstructorMethodTyping.context_arguments_app inner fixed 0).
    cbn [Nat.add]. rw inner_arguments.
    have offset : #|inner ++ fixed| = (extra + #|nonuniform| + #|indices|)%nat.
    { unfold inner, fixed, preds, extra. rw !length_app !lift_context_length make_pred_context_length. lia. }
    now rw offset. }
  have prefix_count : length (Gen.context_arguments fixed #|inner|) = (#|mib.(ind_bodies)| + nmethods)%nat.
  { unfold fixed. rw context_arguments_length context_assumptions_app method_count.
    have preds_assumptions : is_assumption_context preds = true
      := make_pred_context_assumptions kn u mib s uniform nonuniform.
    rw (assumption_context_length _ preds_assumptions).
    unfold preds. rw make_pred_context_length. lia. }
  rw args_layout split firstn_app context_arguments_length uniform_count Nat.sub_diag.
  cbn [firstn]. rw app_nil_r.
  set (uniform_args := Gen.context_arguments uniform (extra + #|nonuniform| + #|indices|)).
  have uniform_args_count : #|uniform_args| = nuniform
    by unfold uniform_args; now rw context_arguments_length uniform_count.
  have uniform_enough : #|uniform_args| <= nuniform by lia.
  rw (firstn_all2 _ uniform_enough)
    (app_assoc uniform_args (Gen.context_arguments fixed #|inner|)
      (Gen.context_arguments nonuniform #|indices| ++ Gen.context_arguments indices 0)).
  have cut : (nuniform + #|mib.(ind_bodies)| + nmethods)%nat =
    length (uniform_args ++ Gen.context_arguments fixed #|inner|).
  { rw length_app uniform_args_count prefix_count. lia. }
  now rw (skipn_all_app_eq _ _ _ cut).
Qed.

Lemma uniform_arguments_from_telescope uniform closer na sA domain prefix offset nuniform :
  #|closer| = offset ->
  context_assumptions uniform = nuniform ->
  (forall shift, Gen.context_arguments prefix shift = Gen.context_arguments (closer ++ uniform) shift) ->
  firstn nuniform (Gen.context_arguments (vass na sA domain :: prefix) 0) =
  Gen.context_arguments uniform (S offset).
Proof.
  intros width count same.
  rw BodyTyping.BranchResults.context_arguments_cons_offset same
    ConstructorMethodTyping.context_arguments_app.
  cbn [decl_body vass Nat.add]. rw width -app_assoc firstn_app context_arguments_length count.
  rw Nat.sub_diag. cbn [firstn].
  have enough : #|Gen.context_arguments uniform (S offset)| <= nuniform
    by now rw context_arguments_length count.
  now rw (firstn_all2 _ enough) app_nil_r.
Qed.

Lemma raw_skeleton_recursive_field (ctor : constructor_body) q (erased_field : context_decl)
    erased_locals ind instance args erased_sort :
  nth_error (guard_constructor_skeleton ctor).(cstr_args) q = Some erased_field ->
  erased_field.(decl_body) = None ->
  Gen.decompose_prod_decls erased_field.(decl_type) erased_field.(decl_sort) =
    (erased_locals, tInd ind instance args, erased_sort) ->
  ∑ raw locals original_args original_sort,
    nth_error ctor.(cstr_args) q = Some raw ×
    raw.(decl_body) = None ×
    Gen.decompose_prod_decls raw.(decl_type) raw.(decl_sort) =
      (locals, tInd ind instance original_args, original_sort) ×
    erased_locals = recursive_skeleton_context locals ×
    args = map annotation_skeleton original_args.
Proof.
  cbn [guard_constructor_skeleton cstr_args].
  unfold recursive_skeleton_context, map_context_su.
  rw nth_error_map.
  destruct (nth_error ctor.(cstr_args) q) as [raw|] eqn:lookup; cbn [option_map]; [|discriminate].
  intros [= <-] assumption erased_view.
  change ((option_map annotation_skeleton raw.(decl_body)) = None) in assumption.
  assert (raw_assumption : raw.(decl_body) = None).
  { now destruct raw.(decl_body). }
  change (Gen.decompose_prod_decls (annotation_skeleton raw.(decl_type)) Sort.type0 =
    (erased_locals, tInd ind instance args, erased_sort)) in erased_view.
  destruct (Gen.decompose_prod_decls raw.(decl_type) raw.(decl_sort))
    as [[locals head] original_sort] eqn:raw_view.
  pose proof (decompose_prod_decls_skeleton raw.(decl_type) raw.(decl_sort) Sort.type0)
    as same.
  rw erased_view raw_view in same. cbn [fst] in same.
  injection same as same_locals same_head.
  destruct head; cbn [annotation_skeleton] in same_head; try discriminate.
  injection same_head as <- <- ->.
  eexists raw, locals, _, original_sort.
  exact (eq_refl, (raw_assumption, (raw_view, (same_locals, eq_refl)))).
Qed.

End StructuralTelescope.

Module CanonicalEntryOpening.
Import HypothesisTransport StructuralTelescope.

(** Opening the constructor case and peeling the telescope record the
    same declarations in the same order. *)
Lemma peel_body_entry body Δ core :
  elim_body_prefix body Δ core ->
  peel_eliminator_hypothesis body = (Δ, core).
Proof.
  intros opened. induction opened as [|na sA sB A B b Δ core opened IH|na s v A b B Δ core opened IH].
  - reflexivity.
  - cbn [peel_eliminator_hypothesis]. now rw IH.
  - cbn [peel_eliminator_hypothesis]. now rw IH.
Qed.

Local Lemma nameless_entry_lift n k t : nl (lift n k t) = lift n k (nl t).
Proof.
  induction t in n, k |- * using term_forall_list_ind; cbn; try congruence.
  all: try solve [f_equal; solve_all].
  - f_equal; auto.
    + destruct X as (Xpar & Xind & Xret).
      rw /nl_predicate /map_predicate_k /=; f_equal; solve_all; try rw length_map; solve_all.
    + rw !map_map. solve_all. rw /nl_branch /map_branch_k /= ?length_map. f_equal. solve_all.
  - f_equal. rw !map_map length_map. solve_all.
    rw /map_def_anon /map_def /=. f_equal; solve_all.
  - f_equal. rw !map_map length_map. solve_all.
    rw /map_def_anon /map_def /=. f_equal; solve_all.
Qed.

Local Lemma retained_entry_context ctx :
  map retained_hypothesis_decl ctx = nlctx (recursive_skeleton_context ctx).
Proof.
  unfold nlctx, recursive_skeleton_context, map_context_su.
  rw map_map. apply map_ext. intros [na [b|] A s]; reflexivity.
Qed.

Local Lemma retained_entry_lift n k ctx :
  map retained_hypothesis_decl (lift_context n k ctx) =
  lift_context n k (map retained_hypothesis_decl ctx).
Proof.
  induction ctx as [|decl ctx IH]; [reflexivity|].
  rw lift_context_snoc0.
  change
    (retained_hypothesis_decl (lift_decl n (#|ctx| + k) decl) ::
      map retained_hypothesis_decl (lift_context n k ctx) =
      lift_context n k (retained_hypothesis_decl decl :: map retained_hypothesis_decl ctx)).
  rw lift_context_snoc0 IH length_map.
  f_equal. destruct decl as [na [b|] A s];
    cbn [retained_hypothesis_decl lift_decl map_decl decl_body decl_type decl_name decl_sort
      vass vdef option_map];
    now rw !PCUICFixElimGuardEliminators.Regeneration.skeleton_lift !nameless_entry_lift.
Qed.

(** The retained let values in the body are exactly the lifted retained
    let values of the declared type. Sort annotations are irrelevant to
    this structural comparison. *)
Lemma accepted_entry_retained_let_values kn mib u s defs i canonical def Δ core T result rs :
  gen_elim_block mib kn u s = Some defs ->
  nth_error defs i = Some canonical ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton canonical.(dtype)) ->
  nl (annotation_skeleton def.(dbody)) = nl (annotation_skeleton canonical.(dbody)) ->
  elim_body_prefix def.(dbody) Δ core ->
  decompose_prod_decls def.(dtype) def.(dsort) = (T, result, rs) ->
  map (fun d => option_map (fun t => nl (annotation_skeleton t)) d.(decl_body)) (List.rev Δ) =
  map (fun d => option_map (fun t => nl (annotation_skeleton t)) d.(decl_body))
    (List.rev (lift_context #|defs| 0 T)).
Proof.
  intros generated chosen retained_type retained_body prefix type_view.
  destruct (generated_eliminator_closed_entry _ _ _ _ _ _ _ generated chosen)
    as (canonical_ctx & canonical_result & canonical_sort & canonical_type & canonical_body).
  have actual_prefix := peel_body_entry _ _ _ prefix.
  have actual_retained := peel_eliminator_hypothesis_skeleton def.(dbody).
  rw actual_prefix in actual_retained.
  destruct (peel_eliminator_hypothesis canonical.(dbody)) as [canonical_prefix canonical_core] eqn:peeled.
  cbn [fst] in canonical_body. subst canonical_prefix.
  have canonical_retained := peel_eliminator_hypothesis_skeleton canonical.(dbody).
  rw peeled in canonical_retained.
  rewrite retained_body canonical_retained in actual_retained.
  injection actual_retained as body_ctx _.
  have [type_ctx _] := StructuralTelescope.retained_method_telescope
    _ _ _ _ _ _ _ _ _ _ retained_type type_view canonical_type.
  rw -!retained_entry_context in type_ctx.
  have ctx : map retained_hypothesis_decl Δ =
      map retained_hypothesis_decl (lift_context #|defs| 0 T).
  { rw -body_ctx !retained_entry_lift type_ctx. reflexivity. }
  pose (keep := fun d : context_decl => option_map (fun t => nl (annotation_skeleton t)) d.(decl_body)).
  have kept_eq : map keep Δ = map keep (lift_context #|defs| 0 T).
  { have values := f_equal (map decl_body) ctx.
    rewrite !map_map in values.
    transitivity (map (fun d => decl_body (retained_hypothesis_decl d)) Δ).
    { apply map_ext. now intros [na [b|] A sd]. }
    rewrite values. apply map_ext. now intros [na [b|] A sd]. }
  exact (eq_trans (map_rev keep Δ)
    (eq_trans (f_equal (@List.rev (option term)) kept_eq)
      (eq_sym (map_rev keep (lift_context #|defs| 0 T))))).
Qed.

End CanonicalEntryOpening.

Import StructuralTelescope.

Module CarrierTupleArguments (Import Z : IZFU).
Include ModelTelescope.ModelTelescope Z.
Import L.

(** Reading the assumption variables in application order recovers the
    arguments used to instantiate the telescope. A let consumes no entry. *)
Lemma interp_telescope_arguments g v T E values :
  #|values| = context_assumptions T ->
  eqS (map (interp g v (tenv g v T E values)) (Gen.context_arguments (List.rev T) 0)) values.
Proof.
  induction T as [|[na [value|] A s] T IH] in E, values |- *.
  - destruct values; [reflexivity|discriminate].
  - intros count. cbn [List.rev tenv decl_body].
    rw ConstructorMethodTyping.context_arguments_app.
    cbn [Gen.context_arguments mapi mapi_rec List.rev flat_map fst snd app length decl_body map].
    apply IH. cbn [context_assumptions decl_body] in count. lia.
  - destruct values as [|a values]; intro count.
    + cbn [length context_assumptions decl_body] in count. lia.
    + cbn [List.rev tenv decl_body].
      rw ConstructorMethodTyping.context_arguments_app.
      cbn [Gen.context_arguments mapi mapi_rec List.rev flat_map fst snd app length decl_body map interp].
      rw List.length_rev Nat.add_0_r.
      change (eqS (tenv g v T (scons a E) values #|T| ::
        map (interp g v (tenv g v T (scons a E) values)) (Gen.context_arguments (List.rev T) 0))
        (a :: values)).
      apply fequal2.
      * pose proof (tenv_shift g v T (scons a E) values 0) as shifted.
        now rw Nat.add_0_r in shifted.
      * apply IH. cbn [length context_assumptions decl_body] in count. lia.
Qed.
End CarrierTupleArguments.

Module CarrierTupleAlignment (Import Z : IZFU) (C : ChoiceOp Z).
Import GenerationLayout.
Module ArgumentValues := CarrierTupleArguments Z.
Module Import Sem := ConstructorSemantics Z C.
Import L.

(** A prefix of the tuple's argument list is the interpretation of the
    corresponding prefix of the telescope's assumption variables. *)
Lemma elim_tuple_argument_prefix g v ty sd Δ result s E tuple count :
  decompose_prod_decls ty sd = (Δ, result, s) ->
  tuple ∈ dsetp_spine g v ty E ->
  firstn count (elim_tuple_arguments ty tuple) ≡
  map (interp g v (denv g v ty E tuple)) (firstn count (Gen.context_arguments Δ 0)).
Proof.
  intros view fit.
  destruct (elim_tuple_arguments_fit _ _ _ _ _ _ _ _ _ view fit) as [typed [_ agreement]].
  pose (values := elim_tuple_arguments ty tuple).
  have length_eq := elim_tuple_arguments_length _ _ _ _ _ tuple view.
  assert (argument_eq : map (interp g v (denv g v ty E tuple)) (Gen.context_arguments Δ 0) ≡ values).
  { refine (trans _ (ArgumentValues.interp_telescope_arguments g v (List.rev Δ) E values _)).
    - rw List.rev_involutive. apply map_eqS, Forall_All, Forall_forall.
      intros term _. constructor. apply interp_ext. intros i. exact (sym (agreement i)).
    - now rw context_assumptions_rev. }
  rw -firstn_map. exact (sym (fequal (firstn count) argument_eq)).
Qed.
Lemma elim_tuple_uniform_prefix g v ty sd E tuple na sA ind u prefix result s
    (uniform closer : context) varying nuniform :
  let carrier_args := Gen.context_arguments uniform #|closer| ++ varying in
  decompose_prod_decls ty sd =
    (vass na sA (tInd ind u carrier_args) :: prefix, result, s) ->
  (forall shift, Gen.context_arguments prefix shift = Gen.context_arguments (closer ++ uniform) shift) ->
  context_assumptions uniform = nuniform ->
  tuple ∈ dsetp_spine g v ty E ->
  firstn nuniform (elim_tuple_arguments ty tuple) ≡
  firstn nuniform (map (interp g v (fun i => denv g v ty E tuple (S i))) carrier_args).
Proof.
  cbn zeta. intros view same count fit.
  refine (trans (elim_tuple_argument_prefix _ _ _ _ _ _ _ _ _ nuniform view fit) _).
  rw (uniform_arguments_from_telescope _ _ _ _ _ _ _ _ eq_refl count same).
  rw firstn_map firstn_app context_arguments_length count Nat.sub_diag. cbn [firstn].
  have enough : length (Gen.context_arguments uniform (length closer)) <= nuniform.
  { now rw context_arguments_length count. }
  rw (firstn_all2 _ enough) app_nil_r.
  rw -(lift_context_arguments_above uniform #|closer| 1 0 (Nat.le_0_l _)) map_map.
  apply map_eqS, Forall_All, Forall_forall.
  intros a _. constructor. apply interp_lift0.
Qed.

(** The variables preceding the scrutinee denote the corresponding
    initial arguments of the semantic tuple. *)
Lemma elim_tuple_preceding_values g v ty sd E tuple na sA domain prefix result s :
  decompose_prod_decls ty sd = (vass na sA domain :: prefix, result, s) ->
  tuple ∈ dsetp_spine g v ty E ->
  map (interp g v (fun j => denv g v ty E tuple (S j)))
    (Gen.context_arguments prefix 0) ≡
  firstn (context_assumptions prefix) (elim_tuple_arguments ty tuple).
Proof.
  intros view fit. apply sym.
  refine (trans (elim_tuple_argument_prefix _ _ _ _ _ _ _ _ _
    (context_assumptions prefix) view fit) _).
  rw BodyTyping.BranchResults.context_arguments_cons_offset.
  cbn [decl_body vass Nat.add].
  rw firstn_app context_arguments_length Nat.sub_diag /=.
  have enough : #|Gen.context_arguments prefix 1| <= context_assumptions prefix.
  { now rw context_arguments_length. }
  rw (firstn_all2 _ enough) app_nil_r.
  rw -(lift_context_arguments_above prefix 0 1 0 (Nat.le_0_l _)) map_map.
  apply map_eqS, Forall_All, Forall_forall.
  intros term _. constructor. apply interp_lift0.
Qed.

Local Lemma carrier_context_assumptions_skeleton ctx :
  context_assumptions (recursive_skeleton_context ctx) = context_assumptions ctx.
Proof.
  induction ctx as [|[na [value|] A s] ctx IH]; [reflexivity| |].
  all: cbn [recursive_skeleton_context map_context_su map map_decl_su
    context_assumptions decl_body option_map]; now rw IH.
Qed.

Lemma uniform_context_counts kn mib u uniform nonuniform :
  context_assumptions mib.(ind_params) = mib.(ind_npars) ->
  Gen.get_params_sep (count_uniform_parameters kn (guard_block_skeleton mib))
    (guard_block_skeleton mib) u = (uniform, nonuniform) ->
  (context_assumptions uniform = count_uniform_parameters kn mib) ×
  ((context_assumptions uniform + context_assumptions nonuniform)%nat = mib.(ind_npars)).
Proof.
  intros count split.
  have skeleton_count : context_assumptions (guard_block_skeleton mib).(ind_params) =
    (guard_block_skeleton mib).(ind_npars).
  { cbn [guard_block_skeleton ind_params ind_npars].
    now rw carrier_context_assumptions_skeleton. }
  destruct (get_params_sep_counts _ _ _ _ _ skeleton_count
    (count_uniform_parameters_bound kn (guard_block_skeleton mib)) split) as [uniform_count total].
  split; [now rw count_uniform_parameters_skeleton in uniform_count|exact total].
Qed.

Lemma elim_decode_input_counts g v ty E tuple j nparams nuniform nindices args :
  #|args| = (nparams + nindices)%nat ->
  nuniform <= nparams ->
  let input := elim_decode_input g v ty E tuple j nparams nuniform args in
  #|input.(elim_parameters)| = (nparams - nuniform)%nat /\
  #|input.(elim_indices)| = nindices.
Proof.
  intros count bound. cbn [elim_decode_input elim_parameters elim_indices].
  rw length_firstn !length_skipn length_map count. lia.
Qed.

(** Recover the carrier of the scrutinee and the parameter and index
    counts from a component's actual telescope. The block has already
    been chosen once by the guard. *)
Lemma eliminator_input_from_telescope {cf : checker_flags} {pc : PositivityCriterion}
    g v E (Σ : global_env_ext) kn mib u (s : sort) i idecl
    (def : BasicAst.def sort term) uniform nonuniform methods prefix na sA result result_sort args :
  wf (gc := elim_guard_checker) Σ.1 ->
  lookup_env Σ.1 kn = Some (InductiveDecl mib) ->
  Gen.get_params_sep (count_uniform_parameters kn (guard_block_skeleton mib))
    (guard_block_skeleton mib) u = (uniform, nonuniform) ->
  context_assumptions methods = #|Gen.constructors mib| ->
  (forall offset, Gen.context_arguments prefix offset =
    Gen.context_arguments
      ((lift_context (#|mib.(ind_bodies)| + #|methods|) #|nonuniform|
          (Gen.get_indices u (guard_inductive_skeleton idecl)) ++
        lift_context (#|mib.(ind_bodies)| + #|methods|) 0 nonuniform) ++
        body_outer kn u (guard_block_skeleton mib) s uniform nonuniform methods) offset) ->
  args =
    Gen.context_arguments uniform
      (#|mib.(ind_bodies)| + #|methods| + #|nonuniform| +
        #|Gen.get_indices u (guard_inductive_skeleton idecl)|) ++
    Gen.context_arguments nonuniform #|Gen.get_indices u (guard_inductive_skeleton idecl)| ++
    Gen.context_arguments (Gen.get_indices u (guard_inductive_skeleton idecl)) 0 ->
  Gen.decompose_prod_decls def.(dtype) def.(dsort) =
    (vass na sA (tInd (mkInd kn i) u args) :: prefix, result, result_sort) ->
  let fixed_count := (count_uniform_parameters kn mib + #|mib.(ind_bodies)| +
    #|Gen.constructors mib|)%nat in
  (context_assumptions prefix = fixed_count +
    (mib.(ind_npars) - count_uniform_parameters kn mib) + context_assumptions idecl.(ind_indices))%nat ×
  Box (forall tuple, tuple ∈ dsetp_spine g v def.(dtype) E ->
    let n := count_uniform_parameters kn mib in
    let uniform := firstn n (elim_tuple_arguments def.(dtype) tuple) in
    let input := elim_decode_input g v def.(dtype) E tuple i mib.(ind_npars) n args in
    #|uniform ++ input.(elim_parameters)| ≡ mib.(ind_npars) ∧
    #|input.(elim_indices)| ≡ context_assumptions idecl.(ind_indices) ∧
    firstn mib.(ind_npars) (map (interp g v (fun j => denv g v def.(dtype) E tuple (S j))) args) ≡
      uniform ++ input.(elim_parameters) ∧
    input.(elim_scrutinee) ∈ g.(g_ind) (mkInd kn i) u v (elim_carrier_arguments uniform input)).
Proof.
  intros wf_env found params method_count prefix_layout args_layout telescope.
  destruct (lookup_on_global_env wf_env found) as [earlier [_ [_ formed]]].
  set (skeleton := guard_block_skeleton mib) in *.
  set (indices := Gen.get_indices u (guard_inductive_skeleton idecl)) in *.
  set (extra := (#|mib.(ind_bodies)| + #|methods|)%nat).
  set (closer := (lift_context extra #|nonuniform| indices ++ lift_context extra 0 nonuniform) ++
    methods ++ Gen.make_pred_context kn u skeleton s uniform nonuniform).
  have params_count : context_assumptions skeleton.(ind_params) = skeleton.(ind_npars).
  { unfold skeleton. cbn [guard_block_skeleton ind_params ind_npars].
    rw carrier_context_assumptions_skeleton. exact (onNpars formed). }
  have [uniform_count all_params_count] := get_params_sep_counts _ _ _ _ _ params_count
    (count_uniform_parameters_bound kn skeleton) params.
  unfold skeleton in uniform_count. rw count_uniform_parameters_skeleton in uniform_count.
  have width : #|closer| = (extra + #|nonuniform| + #|indices|)%nat.
  { unfold closer. rw !length_app !lift_context_length make_pred_context_length.
    unfold skeleton, extra. cbn [guard_block_skeleton ind_bodies]. rw length_map. lia. }
  assert (same_prefix : forall shift,
    Gen.context_arguments prefix shift = Gen.context_arguments (closer ++ uniform) shift).
  { intro shift. rw prefix_layout. unfold closer, body_outer, extra. now rw -!app_assoc. }
  assert (uniform_first :
    args = Gen.context_arguments uniform #|closer| ++
      Gen.context_arguments nonuniform #|indices| ++ Gen.context_arguments indices 0).
  { rw width args_layout. reflexivity. }
  have args_count : #|args| = (mib.(ind_npars) + context_assumptions idecl.(ind_indices))%nat.
  { rw args_layout !length_app !context_arguments_length.
    unfold indices, Gen.get_indices. rw context_assumptions_subst_instance.
    cbn [guard_inductive_skeleton ind_indices].
    rw carrier_context_assumptions_skeleton.
    unfold skeleton in all_params_count. cbn [guard_block_skeleton ind_npars] in all_params_count. lia. }
  split.
  { have count := f_equal (@length term) (prefix_layout 0).
    unfold body_outer in count.
    rw !context_arguments_length !context_assumptions_app !context_assumptions_lift_context
      uniform_count method_count in count.
    have assumptions := make_pred_context_assumptions kn u skeleton s uniform nonuniform.
    rw (assumption_context_length _ assumptions) make_pred_context_length in count.
    unfold indices, Gen.get_indices in count.
    rw context_assumptions_subst_instance in count.
    unfold skeleton in count, all_params_count.
    cbn [guard_block_skeleton ind_bodies ind_indices ind_npars] in count, all_params_count.
    rw length_map carrier_context_assumptions_skeleton in count. lia. }
  constructor. intros tuple fit. cbn zeta.
  have n_bound := count_uniform_parameters_bound kn mib.
  destruct (elim_decode_input_counts g v def.(dtype) E tuple i mib.(ind_npars)
    (count_uniform_parameters kn mib) (context_assumptions idecl.(ind_indices)) args args_count n_bound)
    as [varying_count index_count].
  assert (fixed_eq : firstn (count_uniform_parameters kn mib)
    (elim_tuple_arguments def.(dtype) tuple) ≡
    firstn (count_uniform_parameters kn mib)
      (map (interp g v (fun j => denv g v def.(dtype) E tuple (S j))) args)).
  { rw uniform_first.
    eapply elim_tuple_uniform_prefix; [|exact same_prefix|exact uniform_count|exact fit].
    now rw -uniform_first. }
  split.
  { rw length_app varying_count.
    refine (trans (fequal (fun values => (#|values| + (mib.(ind_npars) - count_uniform_parameters kn mib))%nat)
      fixed_eq) _).
    rw length_firstn length_map args_count.
    have enough : count_uniform_parameters kn mib <=
      mib.(ind_npars) + context_assumptions idecl.(ind_indices) by lia.
    rw (Nat.min_l _ _ enough).
    replace (count_uniform_parameters kn mib + (mib.(ind_npars) - count_uniform_parameters kn mib))
      with mib.(ind_npars) by lia. reflexivity. }
  split; [now rw index_count|]. split.
  { pose (values := map (interp g v (fun j => denv g v def.(dtype) E tuple (S j))) args).
    pose (n := count_uniform_parameters kn mib).
    have param_split : firstn mib.(ind_npars) values =
      firstn n values ++ firstn (mib.(ind_npars) - n) (skipn n values).
    { rw -firstn_add. f_equal. unfold n. lia. }
    fold values. rw param_split.
    exact (fequal (fun vs => vs ++ firstn (mib.(ind_npars) - n) (skipn n values)) (sym fixed_eq)). }
  unfold elim_carrier_arguments. rw -app_assoc.
  eapply elim_decoded_input_carrier; [exact telescope|exact fit|exact fixed_eq].
Qed.

End CarrierTupleAlignment.

Module RawUniformArguments.
Module Gen := PCUICEliminators.
Module U := PCUICUniformParameters.
Import UniformArguments.

Local Lemma split_uniform_assumptions ctx n prefix suffix :
  n <= context_assumptions ctx ->
  Gen.split_parameter_prefix n ctx = (prefix, suffix) ->
  context_assumptions prefix = n.
Proof.
  induction ctx as [|[na [value|] A s] ctx IH] in n, prefix, suffix |- *.
  - intros enough. destruct n; [now intros [= <- <-]|cbn in enough; lia].
  - intros enough. destruct n; cbn in *; [now intros [= <- <-]|].
    destruct (Gen.split_parameter_prefix (S n) ctx) as [pre tail] eqn:split.
    intros [= <- <-]. cbn. exact (IH _ _ _ enough split).
  - intros enough. destruct n; cbn in *; [now intros [= <- <-]|].
    destruct (Gen.split_parameter_prefix n ctx) as [pre tail] eqn:split.
    intros [= <- <-]. cbn. f_equal. exact (IH n pre tail ltac:(lia) split).
Qed.

(** Split the raw parameter declarations in binding order, counting only
    uniform assumptions and retaining any lets in their original scope. *)
Lemma raw_uniform_parameter_partition kn mib :
  context_assumptions mib.(ind_params) = mib.(ind_npars) ->
  ∑ uniform nonuniform,
    mib.(ind_params) = nonuniform ++ uniform ×
    context_assumptions uniform = U.count_uniform_parameters kn mib.
Proof.
  intros count.
  destruct (Gen.split_parameter_prefix (U.count_uniform_parameters kn mib)
    (List.rev mib.(ind_params))) as [prefix suffix] eqn:split.
  exists (List.rev prefix), (List.rev suffix). split.
  - pose proof (split_parameter_prefix_partition _ _ _ _ split) as partition.
    apply (f_equal (@List.rev context_decl)) in partition.
    now rw List.rev_involutive List.rev_app_distr in partition.
  - rw context_assumptions_rev.
    have enough : U.count_uniform_parameters kn mib <= context_assumptions (List.rev mib.(ind_params)).
    { rw context_assumptions_rev count. apply count_uniform_parameters_bound. }
    exact (split_uniform_assumptions _ _ _ _ enough split).
Qed.

Lemma raw_recursive_uniform_arguments kn mib component ctor uniform nonuniform
    q field locals ind instance args result_sort :
  In component mib.(ind_bodies) -> In ctor component.(ind_ctors) ->
  mib.(ind_params) = nonuniform ++ uniform ->
  context_assumptions uniform = U.count_uniform_parameters kn mib ->
  nth_error ctor.(cstr_args) q = Some field -> field.(decl_body) = None ->
  Gen.decompose_prod_decls field.(decl_type) field.(decl_sort) =
    (locals, tInd ind instance args, result_sort) ->
  eqb kn ind.(inductive_mind) && (ind.(inductive_ind) <? #|mib.(ind_bodies)|) ->
  firstn (context_assumptions uniform) args =
    Gen.context_arguments uniform
      (#|locals| + (#|ctor.(cstr_args)| - S q) + #|nonuniform|).
Proof.
  intros member constructor partition count field_at assumption view recursive.
  pose (refs := U.parameter_references (List.rev mib.(ind_params)) 0 []).
  assert (bound : q < #|ctor.(cstr_args)|) by (eapply nth_error_Some_length; exact field_at).
  have reversed := field_at. rw (nth_error_rev ctor.(cstr_args) q bound) in reversed.
  have count_bound : context_assumptions uniform <= U.uniform_fields kn #|mib.(ind_bodies)|
      mib.(ind_npars) refs (List.rev ctor.(cstr_args)).
  { rw count. exact (count_uniform_parameters_constructor kn mib component ctor member constructor). }
  pose proof (BodyTyping.RecursiveHypotheses.uniform_fields_nth_bound kn #|mib.(ind_bodies)| mib.(ind_npars)
    refs (List.rev ctor.(cstr_args)) (#|ctor.(cstr_args)| - S q) field
    (context_assumptions uniform) reversed assumption count_bound) as checked.
  pose proof (uniform_recursive_head kn #|mib.(ind_bodies)| mib.(ind_npars)
    (repeat None (#|ctor.(cstr_args)| - S q) ++ refs) _ field.(decl_sort) locals
    ind instance args result_sort (context_assumptions uniform) view recursive checked) as head.
  rw app_assoc -repeat_app in head.
  unfold refs in head. rw partition parameter_references_partition in head.
  pose proof (uniform_prefix_split_inserted uniform nonuniform args mib.(ind_npars)
    (#|locals| + (#|ctor.(cstr_args)| - S q)) 0) as derived.
  cbn [repeat] in derived. rw app_nil_l Nat.add_0_l in derived.
  apply derived. exact head.
Qed.
End RawUniformArguments.

Module RawFieldRead (Import Z : IZFU) (C : ChoiceOp Z).
Module Constructor := ConstructorSemantics Z C.
Import Constructor L.

(** Construct the smaller input using only the raw constructor declaration
    and its decoded field values. *)
Definition raw_field_input g v u kn mib ctor params fields q (field : context_decl) component head_args tuple :
    eliminator_input :=
  let w := subst_instance_valuation u v in
  let field_values := tenv g w (ctel ctor) (penv g w mib params) fields in
  let F := fun j => field_values (S q + j) in
  let ty := field.(decl_type) in
  let args := map (interp g w (denv g w ty F tuple)) head_args in
  let varying := skipn (count_uniform_parameters kn mib) args in
  let nnonuniform := mib.(ind_npars) - count_uniform_parameters kn mib in
  {| elim_component := component;
     elim_parameters := firstn nnonuniform varying;
     elim_indices := skipn nnonuniform varying;
     elim_scrutinee := unc ty (field_values q) tuple |}.

(** A well-typed raw recursive field application requests a smaller input
    at its native carrier coordinates. The sole uniformity fact identifies
    the leading arguments inherited from the parent. *)
Lemma raw_field_input_valid g v u kn mib ctor params fields q field ind head_args tuple uniform :
  let w := subst_instance_valuation u v in
  let field_values := tenv g w (ctel ctor) (penv g w mib params) fields in
  let F := fun j => field_values (S q + j) in
  let ty := field.(decl_type) in
  let args := map (interp g w (denv g w ty F tuple)) head_args in
  genv_ok g ->
  #|u| = #|abstract_instance mib.(ind_universes)| ->
  nth_error ctor.(cstr_args) q = Some field ->
  field.(decl_body) = None ->
  dconcl ty = tInd ind (abstract_ind_instance mib) head_args ->
  ind.(inductive_mind) = kn ->
  tsat g w (ctel ctor) (penv g w mib params) fields ->
  tuple ∈ dsetp_spine g w ty F ->
  uniform ≡ firstn (count_uniform_parameters kn mib) args ->
  let child := raw_field_input g v u kn mib ctor params fields q field ind.(inductive_ind) head_args tuple in
  child.(elim_scrutinee) ∈ g.(g_ind) (mkInd kn child.(elim_component)) u v
    (elim_carrier_arguments uniform child) ∧
  elim_raw_field_reads g kn mib u v uniform ctor params fields child.
Proof.
  cbn zeta.
  intros coherent length_u field_at assumption head same fields_fit tuple_fit prefix.
  pose (w := subst_instance_valuation u v).
  pose (field_values := tenv g w (ctel ctor) (penv g w mib params) fields).
  pose (F := fun j => field_values (S q + j)).
  pose (ty := field.(decl_type)).
  pose (args := map (interp g w (denv g w ty F tuple)) head_args).
  assert (trivial_ihs : Pure.rec_ih_spine g kn u v w (fun _ _ _ => TrueS) ctor field_values).
  { unfold Pure.rec_ih_spine; intros; exact ttS. }
  have typed_field := elim_ctor_field_member _ _ _ _ _ _ _ _ field_at assumption fields_fit.
  destruct (elim_recursive_field_ih g kn mib u v (fun _ _ _ => TrueS) ctor field_values
    q field ind head_args tuple coherent length_u trivial_ihs field_at assumption head same typed_field tuple_fit)
    as [child_member _].
  assert (coordinates : elim_carrier_arguments uniform
      (raw_field_input g v u kn mib ctor params fields q field ind.(inductive_ind) head_args tuple) ≡ args).
  { unfold elim_carrier_arguments, raw_field_input. cbn zeta.
    cbn [elim_parameters elim_indices]. fold w field_values F ty args.
    rw -app_assoc firstn_skipn.
    refine (trans (fequal (fun xs => xs ++ skipn (count_uniform_parameters kn mib) args) prefix) _).
    now rw firstn_skipn. }
  split.
  - refine (transpS (fun av => unc ty (field_values q) tuple ∈
      g.(g_ind) (mkInd kn ind.(inductive_ind)) u v av) (sym coordinates) _).
    destruct ind as [name component]. cbn in same |- *. subst name. exact child_member.
  - unfold elim_raw_field_reads. cbn zeta. exists q. rw field_at assumption head same eqb_refl.
    exists tuple. split; [exact tuple_fit|].
    unfold elim_input_matches. cbn [raw_field_input elim_component elim_scrutinee].
    split; [reflexivity|]. split; [exact (sym coordinates)|reflexivity].
Qed.
Module TupleArguments := CarrierTupleArguments Z.

Lemma raw_field_uniform_values g v u kn mib idecl ctor uniform nonuniform
    params fields q field locals ind instance head_args result_sort tuple :
  let w := subst_instance_valuation u v in
  let field_values := tenv g w (ctel ctor) (penv g w mib params) fields in
  let F := fun j => field_values (S q + j) in
  let ty := field.(decl_type) in
  let args := map (interp g w (denv g w ty F tuple)) head_args in
  In idecl mib.(ind_bodies) -> In ctor idecl.(ind_ctors) ->
  mib.(ind_params) = nonuniform ++ uniform ->
  context_assumptions uniform = count_uniform_parameters kn mib ->
  #|params| = context_assumptions mib.(ind_params) ->
  nth_error ctor.(cstr_args) q = Some field -> field.(decl_body) = None ->
  PCUICEliminators.decompose_prod_decls ty field.(decl_sort) =
    (locals, tInd ind instance head_args, result_sort) ->
  eqb kn ind.(inductive_mind) && (ind.(inductive_ind) <? #|mib.(ind_bodies)|) ->
  tuple ∈ dsetp_spine g w ty F ->
  firstn (count_uniform_parameters kn mib) params ≡
  firstn (count_uniform_parameters kn mib) args.
Proof.
  cbn zeta.
  intros component constructor partition count param_count field_at assumption view recursive fit.
  pose (w := subst_instance_valuation u v).
  pose (field_values := tenv g w (ctel ctor) (penv g w mib params) fields).
  pose (F := fun j => field_values (S q + j)).
  pose (ty := field.(decl_type)).
  pose (D := denv g w ty F tuple).
  pose (prefix := firstn (context_assumptions uniform) params).
  pose (offset := (#|locals| + (#|ctor.(cstr_args)| - S q) + #|nonuniform|)%nat).
  assert (bound : q < #|ctor.(cstr_args)|) by (eapply nth_error_Some_length; exact field_at).
  assert (prefix_count : #|prefix| = context_assumptions uniform).
  { unfold prefix. apply List.firstn_length_le.
    rw param_count partition context_assumptions_app. lia. }
  destruct (elim_tuple_arguments_fit _ _ _ _ _ _ _ _ _ view fit) as [_ [_ denv_eq]].
  assert (outside_fields : forall j,
    D (offset + j) ≡ tenv g w (List.rev uniform) junk prefix j).
  { intro j. refine (trans (sym (denv_eq _)) _).
    unfold offset.
    replace (#|locals| + (#|ctor.(cstr_args)| - S q) + #|nonuniform| + j)
      with (#|List.rev locals| + ((#|ctor.(cstr_args)| - S q) + (#|nonuniform| + j)))
      by (rw List.length_rev; lia).
    refine (trans (tenv_shift _ _ _ _ _ _) _). unfold F, field_values.
    replace (S q + (#|ctor.(cstr_args)| - S q + (#|nonuniform| + j)))
      with (#|ctel ctor| + (#|nonuniform| + j)) by (unfold ctel; rw List.length_rev; lia).
    refine (trans (tenv_shift _ _ _ _ _ _) _).
    unfold penv, ptel. rw partition List.rev_app_distr.
    refine (trans (tenv_app _ _ _ _ _ _ _) _).
    replace (#|nonuniform| + j) with (#|List.rev nonuniform| + j) by now rw List.length_rev.
    refine (trans (tenv_shift _ _ _ _ _ _) _).
    assert (enough : context_assumptions (List.rev uniform) <= #|prefix|)
      by (rw context_assumptions_rev prefix_count; reflexivity).
    have pref := tenv_args_app g w (List.rev uniform) junk prefix
      (skipn (context_assumptions uniform) params) enough j.
    unfold prefix in pref. now rw firstn_skipn in pref. }
  pose proof (RawUniformArguments.raw_recursive_uniform_arguments kn mib idecl ctor uniform
    nonuniform q field locals ind instance head_args result_sort component constructor partition count
    field_at assumption view recursive) as raw_prefix.
  fold w F ty D. rw -count. fold prefix. rw firstn_map raw_prefix.
  fold offset.
  pose proof (lift_context_arguments_above uniform 0 offset 0 (Nat.le_refl 0)) as lifted.
  rw Nat.add_0_r in lifted. rw -lifted map_map.
  apply sym.
  refine (trans _ (TupleArguments.interp_telescope_arguments g w (List.rev uniform) junk prefix _)).
  - rw List.rev_involutive. apply map_eqS, Forall_All, Forall_forall.
    intros arg _. constructor. refine (trans (interp_lift0 _ _ _ _ _) _).
    now apply interp_ext.
  - now rw context_assumptions_rev.
Qed.

(** Reading the arguments back from an encoded tuple preserves their order.
    Definitions in the telescope consume no tuple entry. *)
(** The generator and the model strip the same product and let binders. *)
Lemma raw_field_inductive_conclusion ty s locals ind instance head_args result_sort :
  PCUICEliminators.decompose_prod_decls ty s =
    (locals, tInd ind instance head_args, result_sort) ->
  dconcl ty = tInd ind instance head_args.
Proof.
  induction ty in s, locals, result_sort |- *;
    cbn [PCUICEliminators.decompose_prod_decls dconcl]; try discriminate.
  - destruct (PCUICEliminators.decompose_prod_decls ty2 sB)
      as [[ctx head] rs] eqn:body.
    intro view. replace head with (tInd ind instance head_args) in body by congruence.
    exact (IHty2 _ _ _ body).
  - destruct (PCUICEliminators.decompose_prod_decls ty3 s)
      as [[ctx head] rs] eqn:body.
    intro view. replace head with (tInd ind instance head_args) in body by congruence.
    exact (IHty3 _ _ _ body).
  - congruence.
Qed.

(** Constructor fitting and the abstract instance restriction suffice
    for a raw field to produce a smaller input in the inductive carrier. *)
Lemma raw_field_input_from_constructor g v u kn mib j idecl ctor k uniform nonuniform
    params indices fields q field locals component instance head_args result_sort tuple :
  let w := subst_instance_valuation u v in
  let values := tenv g w (ctel ctor) (penv g w mib params) fields in
  let F := fun j => values (S q + j) in
  genv_ok g ->
  #|u| = #|abstract_instance mib.(ind_universes)| ->
  recursive_instances_are_abstract kn mib ->
  nth_error mib.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  mib.(ind_params) = nonuniform ++ uniform ->
  context_assumptions uniform = count_uniform_parameters kn mib ->
  #|params| = context_assumptions mib.(ind_params) ->
  nth_error ctor.(cstr_args) q = Some field ->
  field.(decl_body) = None ->
  PCUICEliminators.decompose_prod_decls field.(decl_type) field.(decl_sort) =
    (locals, tInd (mkInd kn component) instance head_args, result_sort) ->
  component < #|mib.(ind_bodies)| ->
  ctor_fits g w mib idecl params indices k fields ->
  tuple ∈ dsetp_spine g w field.(decl_type) F ->
  let fixed := firstn (count_uniform_parameters kn mib) params in
  let child := raw_field_input g v u kn mib ctor params fields q field component head_args tuple in
  child.(elim_scrutinee) ∈ g.(g_ind) (mkInd kn component) u v
    (elim_carrier_arguments fixed child) ∧
  elim_raw_field_reads g kn mib u v fixed ctor params fields child.
Proof.
  cbn zeta.
  intros coherent length_u instances at_component at_ctor partition nu nparams field_at
    assumption shape component_bound fits args_fit.
  have in_idecl : In idecl mib.(ind_bodies) by eapply nth_error_In; eassumption.
  have in_ctor : In ctor idecl.(ind_ctors) by eapply nth_error_In; eassumption.
  have component_instances := nth_error_all at_component instances.
  have constructor_instances := nth_error_all at_ctor component_instances.
  have field_instance := nth_error_all field_at constructor_instances.
  have head := raw_field_inductive_conclusion _ _ _ _ _ _ _ shape.
  have same_instance := elim_recursive_head_instance _ _ _ _ _ _
    (field_instance assumption) head eq_refl.
  subst instance.
  unfold ctor_fits in fits. rw at_ctor in fits. destruct fits as [_ [fields_fit _]].
  apply (raw_field_input_valid g v u kn mib ctor params fields q field (mkInd kn component)
    head_args tuple _ coherent length_u field_at assumption head eq_refl fields_fit args_fit).
  apply (raw_field_uniform_values g v u kn mib idecl ctor uniform nonuniform
    params fields q field locals (mkInd kn component) (abstract_ind_instance mib)
    head_args result_sort tuple in_idecl in_ctor partition nu nparams field_at assumption shape).
  - cbn. rw eqb_refl. now apply Nat.ltb_lt.
  - exact args_fit.
Qed.

Lemma elim_tuple_arguments_enc ty s Δ head rs args :
  PCUICEliminators.decompose_prod_decls ty s = (Δ, head, rs) ->
  #|args| = context_assumptions Δ ->
  elim_tuple_arguments ty (enc args) ≡ args.
Proof.
  induction ty in s, Δ, head, rs, args |- *;
    cbn [PCUICEliminators.decompose_prod_decls];
    try solve [
      intros view arity; inversion view; subst;
      destruct args; [reflexivity|discriminate arity]
    ].
  - destruct (PCUICEliminators.decompose_prod_decls ty2 sB) as [[ctx result] sort] eqn:rest.
    intros view arity. inversion view; subst.
    rw context_assumptions_app in arity.
    destruct args as [|a args]; [cbn in arity; lia|].
    have tail_count : #|args| = context_assumptions ctx by (cbn in arity; lia).
    cbn [enc elim_tuple_arguments].
    refine (trans (fequal2 cons (pfst_pair a (enc args)) _) _).
    + exact (fequal (elim_tuple_arguments ty2) (psnd_pair a (enc args))).
    + exact (fequal (cons a) (IHty2 _ _ _ _ _ rest tail_count)).
  - destruct (PCUICEliminators.decompose_prod_decls ty3 s) as [[ctx result] sort] eqn:rest.
    intros view arity. inversion view; subst.
    rw context_assumptions_app in arity.
    have tail_count : #|args| = context_assumptions ctx by (cbn in arity; lia).
    exact (IHty3 _ _ _ _ _ rest tail_count).
Qed.

(** A well-formed encoded tuple supplies exactly the assumptions of its
    type. This accounts for lets without inspecting their values. *)
Lemma encoded_tuple_argument_count g v ty sd Δ head rs E args :
  PCUICEliminators.decompose_prod_decls ty sd = (Δ, head, rs) ->
  enc args ∈ dsetp_spine g v ty E ->
  #|args| ≡ context_assumptions Δ.
Proof.
  induction ty in sd, Δ, head, rs, E, args |- *;
    cbn [PCUICEliminators.decompose_prod_decls];
    try solve [
      intros [= <- <- <-] fit; destruct args as [|a args]; [reflexivity|];
      cbn [enc dsetp_spine] in fit;
      destruct (pair_not_empty _ _ (fstS (in_oneS _) fit))
    ].
  - destruct (PCUICEliminators.decompose_prod_decls ty2 sB)
      as [[ctx result] sort] eqn:body.
    intros [= <- <- <-] fit.
    apply in_dsetp_spine_prod in fit.
    destruct fit as [first [_ [tail [tail_fit paired]]]].
    destruct args as [|arg args].
    + cbn [enc] in paired. destruct (pair_not_empty _ _ (sym paired)).
    + cbn [enc] in paired.
      destruct (pair_inj _ _ _ _ paired) as [same_arg same_tail].
      have fit := transpS (fun a => tail ∈ dsetp_spine g v ty2 (scons a E))
        (sym same_arg) tail_fit.
      have fit' := transpS (fun tuple => tuple ∈ dsetp_spine g v ty2 (scons arg E))
        (sym same_tail) fit.
      rw context_assumptions_app. cbn [context_assumptions decl_body length vass].
      rw Nat.add_1_r. exact (fequal S (IHty2 _ _ _ _ _ _ body fit')).
  - destruct (PCUICEliminators.decompose_prod_decls ty3 sd)
      as [[ctx result] sort] eqn:body.
    intros [= <- <- <-] fit.
    rw context_assumptions_app. cbn [context_assumptions decl_body vdef].
    rw Nat.add_0_r. exact (IHty3 _ _ _ _ _ _ body fit).
Qed.

(** A branch hypothesis uses the raw field's local types and lets.
    Its erasure is governed by the motive, which can differ from the
    sort of the field's output. *)
Fixpoint raw_hypothesis_curry g w (s : sort) ty E (leaf : ZFSet -> ZFSet) : ZFSet :=
  match ty with
  | tProd _ _ _ dom codom =>
      if Sort.is_propositional s then ∅
      else lam (interp g w E dom) (fun a =>
        raw_hypothesis_curry g w s codom (scons a E) (fun args => leaf ⟨ a ; args ⟩))
  | tLetIn _ _ value _ body _ =>
      raw_hypothesis_curry g w s body (scons (interp g w E value) E) leaf
  | _ => leaf ∅
  end.

Definition raw_field_hypothesis g v u kn mib ctor params fields q field component head_args s
    (recur : eliminator_input -> ZFSet) : ZFSet :=
  let w := subst_instance_valuation u v in
  let values := tenv g w (ctel ctor) (penv g w mib params) fields in
  let F := fun j => values (S q + j) in
  raw_hypothesis_curry g w s field.(decl_type) F (fun tuple =>
    recur (raw_field_input g v u kn mib ctor params fields q field component head_args tuple)).




Lemma tenv_concatenate g v T U E args rest i :
  #|args| = context_assumptions T ->
  tenv g v (T ++ U) E (args ++ rest) i ≡
  tenv g v U (tenv g v T E args) rest i.
Proof.
  intro count.
  refine (trans (tenv_app _ _ _ _ _ _ _) _).
  rw -count skipn_all_app.
  apply tenv_ext. intro j. apply tenv_args_app. now rw count.
Qed.

(** Keep the already checked fixed arguments, append the child's varying
    parameters and indices, and append its scrutinee. The two suffix
    premises describe the actual, possibly annotated types. *)

(** If the structural-domain arguments evaluate to the raw child
    coordinates, reading the rebuilt tuple recovers that exact input. *)
Lemma child_tuple_decode_coordinates g v ty E tuple j nparams nuniform
    args (uniform varying indices : list ZFSet) child :
  #|uniform| = nuniform ->
  #|varying| = nparams - nuniform ->
  map (interp g v (fun i => denv g v ty E tuple (S i))) args ≡ uniform ++ varying ++ indices ->
  denv g v ty E tuple 0 ≡ child ->
  elim_decode_input g v ty E tuple j nparams nuniform args ≡
  {| elim_component := j; elim_parameters := varying;
     elim_indices := indices; elim_scrutinee := child |}.
Proof.
  intros uniform_count varying_count arguments scrutinee.
  unfold elim_decode_input. cbn zeta.
  refine (trans (fequal2 (fun values x =>
    {| elim_component := j;
       elim_parameters := firstn (nparams - nuniform) (skipn nuniform values);
       elim_indices := skipn (nparams - nuniform) (skipn nuniform values);
       elim_scrutinee := x |}) arguments scrutinee) _).
  assert (skip_uniform : skipn nuniform (uniform ++ varying ++ indices) = varying ++ indices).
  { now rw -uniform_count skipn_all_app. }
  rw skip_uniform -(varying_count) skipn_all_app firstn_app firstn_all Nat.sub_diag /= app_nil_r.
  reflexivity.
Qed.

Module Alignment := CarrierTupleAlignment Z C.

(** The rebuilt tuple retains the parent’s fixed arguments and decodes to
    the raw child’s own varying parameters, indices, and scrutinee. *)
Lemma decode_rebuilt_child g v ty sd E na sA ind u args prefix result rs
    num_uniform fixed_count nparams (fixed varying indices : list ZFSet) child :
  Gen.decompose_prod_decls ty sd =
    (vass na sA (tInd ind u args) :: prefix, result, rs) ->
  args = firstn num_uniform (Gen.context_arguments prefix 0) ++
    skipn fixed_count (Gen.context_arguments prefix 0) ->
  num_uniform <= fixed_count ->
  #|fixed| = fixed_count ->
  #|varying| = nparams - num_uniform ->
  let tuple := enc (fixed ++ varying ++ indices ++ [child]) in
  tuple ∈ dsetp_spine g v ty E ->
  firstn fixed_count (elim_tuple_arguments ty tuple) ≡ fixed ∧
  elim_decode_input g v ty E tuple ind.(inductive_ind) nparams num_uniform args ≡
    {| elim_component := ind.(inductive_ind); elim_parameters := varying;
       elim_indices := indices; elim_scrutinee := child |}.
Proof.
  intros view projected enough fixed_count_eq varying_count. cbn zeta.
  set (values := fixed ++ varying ++ indices ++ [child]).
  set (tuple := enc values). intro fit.
  have arity := encoded_tuple_argument_count _ _ _ _ _ _ _ _ _ view fit.
  apply (Contract.eqS_nat_elim _ _ _ arity). intro arity_eq.
  pose (initial := fixed ++ varying ++ indices).
  have values_app : values = initial ++ [child].
  { unfold values, initial. now rw !app_assoc. }
  have initial_count : #|initial| = context_assumptions prefix.
  { rw values_app length_app in arity_eq.
    cbn [length context_assumptions decl_body vass] in arity_eq. lia. }
  have decoded := elim_tuple_arguments_enc _ _ _ _ _ _ view arity_eq.
  split.
  - refine (trans (fequal (firstn fixed_count) decoded) _).
    unfold values. rw -fixed_count_eq firstn_app firstn_all Nat.sub_diag /= app_nil_r.
    reflexivity.
  - apply (child_tuple_decode_coordinates _ _ _ _ _ _ _ _ _
      (firstn num_uniform fixed) varying indices child).
    + rw length_firstn fixed_count_eq Nat.min_l; assumption || reflexivity.
    + exact varying_count.
    + rw projected map_app -firstn_map -skipn_map.
      assert (prefix_values : map (interp g v (fun j => denv g v ty E tuple (S j)))
          (Gen.context_arguments prefix 0) ≡ initial).
      { refine (trans (Alignment.elim_tuple_preceding_values _ _ _ _ _ _ _ _ _ _ _ _ view fit)
          (trans (fequal (firstn (context_assumptions prefix)) decoded) _)).
        rw values_app -initial_count firstn_app firstn_all Nat.sub_diag /= app_nil_r.
        reflexivity. }
      refine (trans (fequal2 (@List.app ZFSet) (fequal (firstn num_uniform) prefix_values)
        (fequal (skipn fixed_count) prefix_values)) _).
      have bound : (num_uniform - #|fixed|)%nat = 0 by lia.
      unfold initial. rw firstn_app bound /= app_nil_r.
      rw (skipn_all_app_eq _ _ _ (eq_sym fixed_count_eq)). reflexivity.
    + destruct (elim_tuple_arguments_fit _ _ _ _ _ _ _ _ _ view fit)
        as [_ [_ env]].
      refine (trans (sym (env 0))
        (trans (fequal (fun xs => tenv g v (List.rev (vass na sA (tInd ind u args) :: prefix)) E xs 0) decoded) _)).
      rw values_app. cbn [List.rev].
      refine (trans (tenv_concatenate g v (List.rev prefix)
        [vass na sA (tInd ind u args)] E initial [child] 0 _) _).
      * now rw context_assumptions_rev.
      * reflexivity.
Qed.

(** A valid rebuilt tuple has enough coordinates to fill the whole
    varying parameter prefix selected by a raw field read. *)
Lemma decode_rebuilt_child_with_parameter_split g v ty sd E na sA ind u args prefix result rs
    num_uniform fixed_count nparams nindices (fixed varying indices : list ZFSet) child :
  Gen.decompose_prod_decls ty sd =
    (vass na sA (tInd ind u args) :: prefix, result, rs) ->
  args = firstn num_uniform (Gen.context_arguments prefix 0) ++
    skipn fixed_count (Gen.context_arguments prefix 0) ->
  (context_assumptions prefix = fixed_count + (nparams - num_uniform) + nindices)%nat ->
  num_uniform <= fixed_count ->
  #|fixed| = fixed_count ->
  #|varying| ≡ Nat.min (nparams - num_uniform) (#|varying| + #|indices|) ->
  let tuple := enc (fixed ++ varying ++ indices ++ [child]) in
  tuple ∈ dsetp_spine g v ty E ->
  firstn fixed_count (elim_tuple_arguments ty tuple) ≡ fixed ∧
  elim_decode_input g v ty E tuple ind.(inductive_ind) nparams num_uniform args ≡
    {| elim_component := ind.(inductive_ind); elim_parameters := varying;
       elim_indices := indices; elim_scrutinee := child |}.
Proof.
  intros view projected prefix_arity enough fixed_length split. cbn zeta.
  intros typed.
  have size := encoded_tuple_argument_count _ _ _ _ _ _ _ _ _ view typed.
  apply (Contract.eqS_nat_elim _ _ _ size). intros size_eq.
  apply (Contract.eqS_nat_elim _ _ _ split). intros parameter_count.
  eapply decode_rebuilt_child; try eassumption.
  rw !length_app in size_eq. cbn [length context_assumptions decl_body vass] in size_eq.
  rw prefix_arity fixed_length in size_eq.
  have enough_parameters : nparams - num_uniform <= #|varying| + #|indices| by lia.
  now rw (Nat.min_l _ _ enough_parameters) in parameter_count.
Qed.

End RawFieldRead.


Module CaseCoordinates.
Import BranchLayout.

Fixpoint case_coordinates (body : term) : option ((nat * list term) * term) :=
  match body with
  | tLambda _ _ _ _ _ b | tLetIn _ _ _ _ b _ =>
      option_map (fun '(depth, params, c) => (S depth, params, c)) (case_coordinates b)
  | tCase _ p c _ => Some (0, p.(pparams), c)
  | _ => None
  end.

Lemma case_coordinates_prefix
    body Δ ci p c brs :
  elim_body_prefix body Δ (tCase ci p c brs) ->
  case_coordinates body = Some (#|Δ|, p.(pparams), c).
Proof.
  intro prefix. remember (tCase ci p c brs) as core eqn:case_eq in prefix |- *.
  induction prefix in case_eq |- *; cbn [case_coordinates].
  - now inversion case_eq.
  - rw (IHprefix case_eq) length_app. cbn. now rw Nat.add_1_r.
  - rw (IHprefix case_eq) length_app. cbn. now rw Nat.add_1_r.
Qed.

Lemma case_coordinates_close Δ T s body depth params c :
  case_coordinates body = Some (depth, params, c) ->
  case_coordinates (it_mkLambda_or_LetIn Δ T s body) = Some (#|Δ| + depth, params, c).
Proof.
  induction Δ as [|[na [value|] A sA] Δ ih] in T, s, body, depth |- *; cbn; [easy|..].
  all: intros coords; rw PCUICUnivSubst.it_mkLambda_or_LetIn_cons;
    replace (S (#|Δ| + depth)) with (#|Δ| + S depth) by lia;
    apply ih; cbn [mkLambda_or_LetIn decl_body decl_name decl_type decl_sort case_coordinates];
    now rw coords.
Qed.

Lemma case_coordinates_retained body depth params c :
  case_coordinates body = Some (depth, params, c) ->
  case_coordinates (nl (annotation_skeleton body)) =
    Some (depth, map (fun t => nl (annotation_skeleton t)) params, nl (annotation_skeleton c)).
Proof.
  induction body in depth, params, c |- *; cbn [case_coordinates]; try discriminate.
  all: try solve [
    destruct (case_coordinates body3) as [[[d args] x]|] eqn:coords; cbn [option_map]; [|discriminate];
    intros h; inversion h; subst depth params c;
    specialize (IHbody3 d args x ltac:(first [exact coords|reflexivity]));
    cbn [annotation_skeleton nl case_coordinates]; now rw IHbody3
  ].
  intros [= <- <- <-]. cbn [annotation_skeleton nl nl_predicate pparams case_coordinates].
  first [reflexivity|now rw map_map].
Qed.

Lemma relative_context_arguments ctx offset :
  Forall (fun t => exists i, t = tRel i /\ offset <= i < offset + #|ctx|)
    (context_arguments ctx offset).
Proof.
  induction ctx as [|[na [value|] A s] ctx IH] in offset |- *; [constructor|..].
  all: rw BodyTyping.BranchResults.context_arguments_cons_offset List.Forall_app.
  all: split; [eapply Forall_impl; [exact (IH (S offset))|]; cbn [length]|].
  all: try solve [intros t [i [-> inside]]; exists i; split; [reflexivity|lia]].
  - constructor.
  - constructor; [|constructor]. exists offset. split; [reflexivity|]. cbn [length]. lia.
Qed.

Lemma make_case_coordinates kn mib i idecl u s uniform nonuniform nctors shared Γ data :
  make_case kn u mib s i idecl uniform nonuniform nctors shared Γ = Some data ->
  let depth := (#|nonuniform| + #|get_indices u idecl| + 1)%nat in
  case_coordinates data.(generated_value) = Some
    (0, context_arguments uniform ((#|mib.(ind_bodies)| + nctors) + depth)
      ++ context_arguments nonuniform (S #|get_indices u idecl|), tRel 0).
Proof.
  unfold make_case. intro generated. cbn zeta.
  match type of generated with
  | context [make_pred ?ctx ?pos ?pars ?inds ?value] =>
    destruct (make_pred ctx pos pars inds value) as [pred_return|]; [|discriminate]
  end.
  match type of generated with
  | context [map_option_out ?choices] =>
    destruct (map_option_out choices) as [branches|]; [|discriminate]
  end.
  match type of generated with
  | context [make_pred ?ctx ?pos ?pars ?inds ?value] =>
    destruct (make_pred ctx pos pars inds value) as [result|]; [|discriminate]
  end.
  now injection generated as <-.
Qed.

Lemma generated_eliminator_case_coordinates kn mib u s defs i final :
  gen_elim_block mib kn u s = Some defs ->
  nth_error defs i = Some final ->
  ∑ (component : one_inductive_body) (uniform nonuniform methods : context),
    nth_error mib.(ind_bodies) i = Some component ×
    get_params_sep (count_uniform_parameters kn mib) mib u = (uniform, nonuniform) ×
    #|methods| = #|constructors mib| ×
    let depth := (#|nonuniform| + #|get_indices u component| + 1)%nat in
    let extra := (#|mib.(ind_bodies)| + #|methods|)%nat in
    case_coordinates final.(dbody) =
      Some ((depth + extra + #|uniform|)%nat,
        context_arguments uniform (depth + extra) ++
        context_arguments nonuniform (S #|get_indices u component|), tRel 0).
Proof.
  intros generated selected.
  destruct (elim_generated_component_case _ _ _ _ _ _ _ generated selected)
    as (uniform & nonuniform & methods & ctx & Γ & component & data & component_at &
      count & split_params & methods_count & ctx_eq & methods_made & _ & made & body_eq).
  exists component, uniform, nonuniform, methods.
  split; [exact component_at|]. split; [exact split_params|]. split; [exact methods_count|].
  cbn zeta.
  set (depth := #|nonuniform| + #|get_indices u component| + 1).
  set (extra := #|mib.(ind_bodies)| + #|methods|).
  assert (ctx_length : #|ctx| = depth).
  { rw ctx_eq. unfold GenerationLayout.body_component_context, make_return_context, depth.
    rw lift_context_length. cbn [length]. rw length_app !lift_context_length. lia. }
  have coords := make_case_coordinates _ _ _ _ _ _ _ _ _ _ _ data made.
  cbn zeta in coords. fold depth extra in coords.
  rw body_eq. cbn [close_lambdas generated_value].
  have inner_coords := case_coordinates_close ctx
    data.(generated_type) data.(generated_sort) _ _ _ _ coords.
  have closed := case_coordinates_close
    (lift_context #|mib.(ind_bodies)| 0 (GenerationLayout.body_outer kn u mib s uniform nonuniform methods))
    (close_lambdas ctx data).(generated_type) (close_lambdas ctx data).(generated_sort)
    _ _ _ _ inner_coords.
  cbn [close_lambdas generated_value] in closed.
  rw closed.
  rw lift_context_length ctx_length Nat.add_0_r.
  unfold GenerationLayout.body_outer. rw !length_app make_pred_context_length.
  replace (#|methods| + (#|mib.(ind_bodies)| + #|uniform|) + depth)
    with (depth + extra + #|uniform|) by (unfold extra; lia).
  replace (extra + depth) with (depth + extra) by lia.
  unfold extra. now rw methods_count.
Qed.

Local Lemma retained_relative_terms x y :
  Forall (fun t => exists i, t = tRel i) y ->
  map (fun t => nl (annotation_skeleton t)) x =
    map (fun t => nl (annotation_skeleton t)) y ->
  x = y.
Proof.
  intros relatives. induction relatives as [|t ts [j ->] relatives IH] in x |- *;
    destruct x as [|t x]; cbn [map annotation_skeleton nl]; try discriminate.
  - reflexivity.
  - intros [= term_eq tail].
    destruct t; try discriminate term_eq. cbn in term_eq. injection term_eq as <-.
    now rw (IH _ tail).
Qed.

Lemma actual_eliminator_case_coordinates_from_layout kn mib u (s : sort) canonical i canonical_def
    (def : BasicAst.def sort term) Δ ci p c brs :
  gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dbody)) = nl (annotation_skeleton canonical_def.(dbody)) ->
  elim_body_prefix def.(dbody) Δ (tCase ci p c brs) ->
  ∑ (component : one_inductive_body) (uniform nonuniform methods : context),
    nth_error (guard_block_skeleton mib).(ind_bodies) i = Some component ×
    get_params_sep (count_uniform_parameters kn (guard_block_skeleton mib))
      (guard_block_skeleton mib) u = (uniform, nonuniform) ×
    #|methods| = #|constructors (guard_block_skeleton mib)| ×
    let depth := (#|nonuniform| + #|get_indices u component| + 1)%nat in
    let extra := (#|(guard_block_skeleton mib).(ind_bodies)| + #|methods|)%nat in
    #|Δ| = (depth + extra + #|uniform|)%nat ×
    p.(pparams) = context_arguments uniform (depth + extra) ++
      context_arguments nonuniform (S #|get_indices u component|) ×
    c = tRel 0.
Proof.
  intros generated chosen retained opened.
  destruct (generated_eliminator_case_coordinates _ _ _ _ _ _ _ generated chosen)
    as (component & uniform & nonuniform & methods & at_component & params & method_count & coords).
  exists component, uniform, nonuniform, methods.
  split; [exact at_component|]. split; [exact params|]. split; [exact method_count|].
  pose proof (case_coordinates_retained _ _ _ _ (case_coordinates_prefix _ _ _ _ _ _ opened)) as left.
  pose proof (case_coordinates_retained _ _ _ _ coords) as right.
  rw -retained left in right. cbn zeta in right |- *.
  injection right as count pars scrutinee.
  split; [exact count|]. split.
  - apply retained_relative_terms; [|exact pars].
    apply List.Forall_app. split; eapply Forall_impl; try eapply relative_context_arguments.
    all: intros term [j [-> _]]; now exists j.
  - destruct c; try discriminate scrutinee. cbn in scrutinee. now injection scrutinee as <-.
Qed.

Lemma canonical_case_parameters uniform nonuniform indices extra nparams args :
  nparams = (context_assumptions uniform + context_assumptions nonuniform)%nat ->
  args = context_arguments uniform (extra + #|nonuniform| + #|indices|) ++
         context_arguments nonuniform #|indices| ++ context_arguments indices 0 ->
  context_arguments uniform (#|nonuniform| + #|indices| + 1 + extra) ++
    context_arguments nonuniform (S #|indices|) =
  map (lift0 1) (firstn nparams args).
Proof.
  intros count ->. rw count.
  rw (app_assoc (context_arguments uniform _) (context_arguments nonuniform _) _).
  assert (length_eq : (context_assumptions uniform + context_assumptions nonuniform =
    length (context_arguments uniform (extra + #|nonuniform| + #|indices|) ++
      context_arguments nonuniform #|indices|))%nat).
  { now rw length_app !context_arguments_length. }
  rw length_eq firstn_app Nat.sub_diag firstn_all /= app_nil_r map_app.
  rw !lift_context_arguments_above; try lia.
  f_equal. f_equal. lia.
Qed.

Lemma case_parameters_are_assumption_arguments
    na sA domain prefix (params args : list term) nparams nuniform rest_count param :
  args = firstn nuniform (context_arguments prefix 0) ++
         skipn rest_count (context_arguments prefix 0) ->
  params = map (lift0 1) (firstn nparams args) ->
  In param params ->
  In param (context_arguments (vass na sA domain :: prefix) 0).
Proof.
  intros args_eq ->. rw in_map_iff. intros (arg & <- & arg_at).
  have firstn_member (n : nat) (ts : list term) :
    In arg (firstn n ts) -> In arg ts.
  { intro mem. rw -(firstn_skipn n ts).
    apply in_or_app. now left. }
  have skipn_member (n : nat) (ts : list term) :
    In arg (skipn n ts) -> In arg ts.
  { intro mem. rw -(firstn_skipn n ts). apply in_or_app. now right. }
  apply firstn_member in arg_at.
  rw args_eq in_app_iff in arg_at.
  have at_prefix : In arg (context_arguments prefix 0).
  { destruct arg_at as [arg_at|arg_at]; [eapply firstn_member|eapply skipn_member]; exact arg_at. }
  rw BodyTyping.BranchResults.context_arguments_cons_offset.
  apply in_or_app. left.
  rw -(lift_context_arguments_above prefix 0 1 0 (Nat.le_0_l _)).
  now apply in_map.
Qed.

End CaseCoordinates.

Module CaseSemanticCoordinates (Import Z : IZFU).
Module Import Entry := EntryLocality Z.
Import L CaseCoordinates.

Lemma accepted_case_coordinates_agree kn mib u (s : sort) canonical i canonical_def
    (def : BasicAst.def sort term) Δ ci p c brs component
    (uniform nonuniform methods prefix : context) na sA result result_sort args
    g v Eb Et tuple :
  let skeleton := guard_block_skeleton mib in
  let indices := get_indices u (guard_inductive_skeleton component) in
  let extra := (#|mib.(ind_bodies)| + #|methods|)%nat in
  let nuniform := count_uniform_parameters kn skeleton in
  gen_elim_block skeleton kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dbody)) = nl (annotation_skeleton canonical_def.(dbody)) ->
  elim_body_prefix def.(dbody) Δ (tCase ci p c brs) ->
  eliminator_entry_aligned def.(dtype) def.(dbody) ->
  nth_error mib.(ind_bodies) i = Some component ->
  get_params_sep nuniform skeleton u = (uniform, nonuniform) ->
  context_assumptions uniform = nuniform ->
  (context_assumptions uniform + context_assumptions nonuniform)%nat = mib.(ind_npars) ->
  #|methods| = #|constructors skeleton| ->
  #|prefix| = (#|indices| + #|nonuniform| +
    #|GenerationLayout.body_outer kn u skeleton s uniform nonuniform methods|)%nat ->
  (forall shift, context_arguments prefix shift =
    context_arguments
      ((lift_context extra #|nonuniform| indices ++ lift_context extra 0 nonuniform) ++
        GenerationLayout.body_outer kn u skeleton s uniform nonuniform methods) shift) ->
  args = context_arguments uniform (extra + #|nonuniform| + #|indices|) ++
    context_arguments nonuniform #|indices| ++ context_arguments indices 0 ->
  decompose_prod_decls def.(dtype) def.(dsort) =
    (vass na sA (tInd (mkInd kn i) u args) :: prefix, result, result_sort) ->
  let env := elim_entry_environment g v def.(dbody) Eb tuple in
  let declared_env := denv g v def.(dtype) Et tuple in
  map (interp g v env) p.(pparams) ≡
    firstn mib.(ind_npars) (map (interp g v (fun j => declared_env (S j))) args) ∧
  interp g v env c ≡ declared_env 0.
Proof.
  cbn zeta.
  set (skeleton := guard_block_skeleton mib).
  set (indices := get_indices u (guard_inductive_skeleton component)).
  set (extra := (#|mib.(ind_bodies)| + #|methods|)%nat).
  set (nuniform := count_uniform_parameters kn skeleton).
  intros generated chosen retained opened aligned component_at split_params uniform_count
    param_count methods_len prefix_len prefix_args structural telescope.
  destruct (actual_eliminator_case_coordinates_from_layout _ _ _ _ _ _ _ _ _ _ _ _ _
    generated chosen retained opened)
    as (skel_comp & uniform' & nonuniform' & methods' & skel_at & split' &
        methods_len' & len_opened & params & scrutinee).
  have skel_expected : nth_error skeleton.(ind_bodies) i =
    Some (guard_inductive_skeleton component).
  { unfold skeleton. cbn [guard_block_skeleton ind_bodies]. now rw nth_error_map component_at. }
  fold skeleton in skel_at. rw skel_expected in skel_at. injection skel_at as equal_component. subst skel_comp.
  fold skeleton in split'. fold nuniform in split'. rw split_params in split'.
  injection split' as equal_uniform equal_nonuniform. subst uniform' nonuniform'.
  have ncomponents : #|skeleton.(ind_bodies)| = #|mib.(ind_bodies)|
    by unfold skeleton; cbn [guard_block_skeleton ind_bodies]; now rw length_map.
  fold skeleton in methods_len'. fold indices in len_opened, params.
  have same_methods : #|methods'| = #|methods| by lia.
  rw ncomponents same_methods in len_opened.
  rw ncomponents same_methods in params.
  fold extra in len_opened, params.
  subst c. cbn zeta.
  have opened_size : #|Δ| = S #|prefix|.
  { rw len_opened prefix_len. unfold GenerationLayout.body_outer.
    rw !length_app make_pred_context_length ncomponents. unfold extra. lia. }
  have parameters_exact : p.(pparams) = map (lift0 1) (firstn mib.(ind_npars) args).
  { rw params. apply canonical_case_parameters; [exact (eq_sym param_count)|exact structural]. }
  have structural_projection :
    args = firstn nuniform (context_arguments prefix 0) ++
           skipn (nuniform + #|skeleton.(ind_bodies)| + context_assumptions methods)
             (context_arguments prefix 0).
  { eapply (StructuralTelescope.structural_arguments_drop_motives_and_methods kn u skeleton s);
      [exact uniform_count|reflexivity| |].
    - intro shift. specialize (prefix_args shift). now rw ncomponents.
    - now rw ncomponents. }
  eapply opened_case_coordinates_agree; [exact opened|exact aligned|exact telescope|exact opened_size| |exact parameters_exact].
  intros arg member.
  eapply case_parameters_are_assumption_arguments; eauto.
Qed.

End CaseSemanticCoordinates.

Module ElimModelView (Import Z : IZFU).
Include ModelCase.ModelCase Z.
Import L PCUICEnvironment ModelAbsSyntax.

Definition model_product_sort v sa sb :=
  if Sort.is_propositional sb then sProp
  else sType (Universe.make (Level.lzero, lvl v (Sort.sort_of_product sa sb))).

Lemma model_product_sort_propositional v sa sb :
  Sort.is_propositional (model_product_sort v sa sb) = Sort.is_propositional sb.
Proof. unfold model_product_sort. now destruct (Sort.is_propositional sb). Qed.

Lemma model_product_sort_level v sa sb :
  Sort.is_propositional sb = false ->
  lvl v (Sort.sort_of_product sProp (model_product_sort v sa sb)) =
    lvl v (Sort.sort_of_product sa sb).
Proof.
  unfold model_product_sort at 1. intros ->.
  change (val v (Universe.make (Level.lzero, lvl v (Sort.sort_of_product sa sb))) =
    lvl v (Sort.sort_of_product sa sb)).
  rewrite Universe.val_make. cbn. lia.
Qed.

Definition model_view_context (Γ : context) : context :=
  map (fun _ => vass erase_name Sort.type0 erase_dummy) Γ.

(** Retain the syntax read by the model, with the flags and numeric product
    bounds at the chosen universe valuation. *)
Fixpoint model_view v (t : term) : term :=
  match t with
  | tProd _ sa sb A B => tProd erase_name sProp (model_product_sort v sa sb) (model_view v A) (model_view v B)
  | tLambda _ _ sb A _ b => tLambda erase_name sProp (erase_sort sb) (model_view v A) erase_dummy (model_view v b)
  | tLetIn _ _ value _ body _ => tLetIn erase_name sProp (model_view v value) erase_dummy (model_view v body) erase_dummy
  | tApp _ _ sb _ _ f a => tApp erase_name sProp (erase_sort sb) erase_dummy erase_dummy (model_view v f) (model_view v a)
  | tInd ind u args => tInd ind u (map (model_view v) args)
  | tConstruct ind k u args => tConstruct ind k u (map (model_view v) args)
  | tCase ci p c brs =>
      tCase ci
        {| puinst := p.(puinst); psort := erase_sort p.(psort);
           pparams := map (model_view v) p.(pparams); pindices := [];
           pcontext := []; preturn := erase_dummy |}
        (model_view v c) (map_branches (model_view v) model_view_context brs)
  | tProj p _ _ s c => tProj p Instance.empty [] (erase_sort s) (model_view v c)
  | tFix defs i =>
      tFix (map (fun d => {| dname := erase_name; dsort := sProp;
        dtype := model_view v d.(dtype); dbody := model_view v d.(dbody); rarg := 0 |}) defs) i
  | tRel _ | tSort _ | tConst _ _ => t
  | _ => tCoFix [] 0
  end.

Lemma interp_model_view_box g v t :
  Box (forall E, interp g v E (model_view v t) ≡ interp g v E t).
Proof.
  induction t using term_forall_list_ind; constructor; intros E; cbn [model_view]; try reflexivity.
  - destruct IHt1 as [domain], IHt2 as [codomain].
    cbn [interp]. rw model_product_sort_propositional.
    destruct (Sort.is_propositional sB) eqn:proof.
    + apply propPi_ext; [exact (domain E)|intros a _; apply codomain].
    + rw (model_product_sort_level _ _ _ proof).
      apply setPi_ext; [exact (domain E)|intros a _; apply codomain].
  - destruct IHt1 as [domain], IHt3 as [body].
    cbn [interp]. rw erase_sort_propositional.
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [exact (domain E)|intros a _; apply body].
  - destruct IHt1 as [value], IHt3 as [body].
    cbn [interp]. refine (trans (body _) _).
    apply interp_ext. intros [|i]; [exact (value E)|reflexivity].
  - destruct IHt3 as [function], IHt4 as [argument].
    cbn [interp]. rw erase_sort_propositional.
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (function E) (argument E)).
  - cbn [interp]. apply fequal. rw map_map. apply map_eqS.
    eapply All_impl; [exact X|]. intros a [argument]. constructor. apply argument.
  - cbn [interp]. apply fequal. rw map_map. apply map_eqS.
    eapply All_impl; [exact X|]. intros a [argument]. constructor. apply argument.
  - destruct X as [params _]. destruct IHt as [scrutinee].
    rw !interp_tCase. cbn [psort]. rw erase_sort_propositional.
    destruct Sort.is_propositional; [reflexivity|].
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + cbn [pparams]. rw map_map. apply map_eqS.
      eapply All_impl; [exact params|]. intros a [argument]. constructor. apply argument.
    + apply scrutinee.
    + unfold case_val. cbn [puinst]. apply fequal.
      rw /map_branches mapi_map. apply mapi_eqS.
      eapply All_impl; [exact X0|]. intros br [_ [body]]. constructor. intros k.
      cbn [map_branch bcontext bbody]. rw /model_view_context length_map.
      apply body.
  - destruct IHt as [scrutinee]. cbn [interp]. rw erase_sort_propositional.
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (scrutinee E)).
  - rw !interp_tFix /fix_tys /fix_bods !length_map !map_map. apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact X|]. intros d [[ty] _].
      constructor. apply ty.
    + apply nth_map_fun_ext. eapply All_impl; [exact X|]. intros d [_ [body]].
      constructor. intros vals. apply body.
Qed.

Lemma interp_model_view g v E t :
  interp g v E (model_view v t) ≡ interp g v E t.
Proof. destruct (interp_model_view_box g v t) as [same]. apply same. Qed.

Lemma interp_model_view_ext g v E E' t t' :
  model_view v t = model_view v t' ->
  (forall j, E j ≡ E' j) ->
  interp g v E t ≡ interp g v E' t'.
Proof.
  intros view env.
  refine (trans (sym (interp_model_view g v E t)) _).
  rw view. exact (trans (interp_ext _ _ _ _ _ env) (interp_model_view g v E' t')).
Qed.

Definition decl_model_view v (d : context_decl) : term + term :=
  match d.(decl_body) with
  | Some b => inl (model_view v b)
  | None => inr (model_view v d.(decl_type))
  end.

(** Evaluating the symbolic product bounds gives exactly the model view. *)
Lemma model_view_of_sort_view v t :
  model_view v (model_sort_view t) = model_view v t.
Proof.
  induction t using term_forall_list_ind; cbn [model_view model_sort_view]; try reflexivity.
  - rw IHt1 IHt2. destruct sB, sA; reflexivity.
  - rw IHt1 IHt3. destruct sB; reflexivity.
  - now rw IHt1 IHt3.
  - rw IHt3 IHt4. destruct sB; reflexivity.
  - f_equal. rw map_map. now apply All_map_eq.
  - f_equal. rw map_map. now apply All_map_eq.
  - destruct X as [params _].
    assert (params_eq : map (model_view v) (map model_sort_view p.(pparams)) =
      map (model_view v) p.(pparams)).
    { rw map_map. now apply All_map_eq. }
    rw params_eq IHt.
    destruct p as [parameters indices return_sort instance context return_term].
    destruct return_sort; cbn [erase_sort]; f_equal.
    all: unfold map_branches; rw map_map; apply All_map_eq;
      eapply All_impl; [exact X0|]; intros branch [_ body];
      destruct branch as [context' body']; unfold map_branch; cbn [bcontext bbody] in *;
      now rw body /model_view_context map_map.
  - rw IHt. destruct sp; reflexivity.
  - f_equal. rw map_map. apply All_map_eq.
    eapply All_impl; [exact X|]. intros def [ty body].
    cbn [dtype dbody]. now rw ty body.
Qed.

Lemma model_view_eq_of_sort_views v lhs rhs :
  model_sort_view lhs = model_sort_view rhs -> model_view v lhs = model_view v rhs.
Proof.
  intros equal.
  now rw -(model_view_of_sort_view v lhs) -(model_view_of_sort_view v rhs) equal.
Qed.

(** A successful component check identifies its type, entry lets and branches
    at the projections whose annotations the graph uses. *)
Lemma checked_component_model_views (def canonical : BasicAst.def sort term) :
  check_component_model_view def canonical ->
  eliminator_type_model_view def.(dtype) = eliminator_type_model_view canonical.(dtype) ×
  eliminator_body_model_view def.(dbody) = eliminator_body_model_view canonical.(dbody).
Proof.
  unfold check_component_model_view.
  destruct (eliminator_body_model_view def.(dbody)) as [lets branches].
  destruct (eliminator_body_model_view canonical.(dbody)) as [canonical_lets canonical_branches].
  move/andP => [/andP [types let_values] branch_bodies].
  assert (reflect_terms : forall (terms expected : list term),
    forallb2 eqb_term terms expected -> terms = expected).
  { intros terms expected checked. apply forallb2_All2 in checked. apply All2_eq.
    eapply All2_impl; [exact checked|]. intros x y accepted. exact (eqb_term_spec _ _ accepted). }
  split; [exact (eqb_term_spec _ _ types)|].
  now rw (reflect_terms _ _ let_values) (reflect_terms _ _ branch_bodies).
Qed.

(** A telescope projection keeps only the term read from each declaration
    by the model. *)
Definition projected_declaration (d : context_decl) : term + term :=
  match d.(decl_body) with
  | Some value => inl value
  | None => inr d.(decl_type)
  end.

Definition declaration_sort_view (d : context_decl) : term + term :=
  match projected_declaration d with
  | inl value => inl (model_sort_view value)
  | inr domain => inr (model_sort_view domain)
  end.

Lemma equal_declaration_sort_views v ctx ctx' :
  map declaration_sort_view ctx = map declaration_sort_view ctx' ->
  map (decl_model_view v) ctx = map (decl_model_view v) ctx'.
Proof.
  intros equal.
  pose (evaluate (decl : term + term) :=
    match decl with inl value => inl (model_view v value) | inr domain => inr (model_view v domain) end).
  pose proof (f_equal (map evaluate) equal) as same.
  rw !map_map in same.
  assert (evaluate_decl : forall d, evaluate (declaration_sort_view d) = decl_model_view v d).
  { intros d. unfold evaluate, declaration_sort_view, decl_model_view, projected_declaration.
    destruct d.(decl_body); now rw model_view_of_sort_view. }
  now rw (map_ext _ _ ctx evaluate_decl) (map_ext _ _ ctx' evaluate_decl) in same.
Qed.

Lemma decompose_eliminator_type_model_view ty s projected_sort :
  let '(ctx, head, _) := PCUICEliminators.decompose_prod_decls ty s in
  let '(projected_ctx, projected_head, _) := PCUICEliminators.decompose_prod_decls
    (eliminator_type_model_view ty) projected_sort in
  map projected_declaration projected_ctx = map declaration_sort_view ctx ×
  projected_head = model_sort_view head.
Proof.
  induction ty in s, projected_sort |- *;
    cbn [eliminator_type_model_view model_sort_view PCUICEliminators.decompose_prod_decls];
    try (split; reflexivity).
  - specialize (IHty2 sB (if Sort.is_propositional sB then sProp else Sort.type0)).
    destruct (PCUICEliminators.decompose_prod_decls ty2 sB) as [[ctx head] last].
    destruct (PCUICEliminators.decompose_prod_decls (eliminator_type_model_view ty2)
      (if Sort.is_propositional sB then sProp else Sort.type0)) as [[projected_ctx projected_head] last'].
    destruct IHty2 as [ctx_eq head_eq]. split; [now rw !map_app ctx_eq|exact head_eq].
  - specialize (IHty3 s projected_sort).
    destruct (PCUICEliminators.decompose_prod_decls ty3 s) as [[ctx head] last].
    destruct (PCUICEliminators.decompose_prod_decls (eliminator_type_model_view ty3)
      projected_sort) as [[projected_ctx projected_head] last'].
    destruct IHty3 as [ctx_eq head_eq]. split; [now rw !map_app ctx_eq|exact head_eq].
Qed.

Lemma decompose_model_sort_view ty s projected_sort :
  let '(ctx, head, _) := PCUICEliminators.decompose_prod_decls ty s in
  let '(projected_ctx, projected_head, _) := PCUICEliminators.decompose_prod_decls
    (model_sort_view ty) projected_sort in
  map projected_declaration projected_ctx = map declaration_sort_view ctx ×
  projected_head = model_sort_view head.
Proof.
  induction ty in s, projected_sort |- *;
    cbn [model_sort_view PCUICEliminators.decompose_prod_decls];
    try (split; reflexivity).
  - specialize (IHty2 sB (if Sort.is_propositional sB then sProp else Sort.sort_of_product sA sB)).
    destruct (PCUICEliminators.decompose_prod_decls ty2 sB) as [[ctx head] last].
    destruct (PCUICEliminators.decompose_prod_decls (model_sort_view ty2)
      (if Sort.is_propositional sB then sProp else Sort.sort_of_product sA sB)) as [[projected_ctx projected_head] last'] eqn:projected.
    destruct IHty2 as [ctx_eq head_eq]. rw ?projected. split; [now rw !map_app ctx_eq|exact head_eq].
  - specialize (IHty3 s projected_sort).
    destruct (PCUICEliminators.decompose_prod_decls ty3 s) as [[ctx head] last].
    destruct (PCUICEliminators.decompose_prod_decls (model_sort_view ty3)
      projected_sort) as [[projected_ctx projected_head] last'] eqn:projected.
    destruct IHty3 as [ctx_eq head_eq]. rw ?projected. split; [now rw !map_app ctx_eq|exact head_eq].
Qed.


(** Project the telescope of an ordinary term that occurs inside the main
    eliminator type, for example the type of one selected constructor method. *)
Lemma equal_model_sort_view_telescope v ty raw_ty s raw_s ctx raw_ctx head raw_head rs raw_rs :
  model_sort_view ty = model_sort_view raw_ty ->
  PCUICEliminators.decompose_prod_decls ty s = (ctx, head, rs) ->
  PCUICEliminators.decompose_prod_decls raw_ty raw_s = (raw_ctx, raw_head, raw_rs) ->
  map (decl_model_view v) ctx = map (decl_model_view v) raw_ctx ×
  (model_sort_view head = model_sort_view raw_head) ×
  map declaration_sort_view ctx = map declaration_sort_view raw_ctx.
Proof.
  intros projected decomposed raw_decomposed.
  pose proof (decompose_model_sort_view ty s sProp) as actual.
  pose proof (decompose_model_sort_view raw_ty raw_s sProp) as raw.
  rw projected decomposed in actual. rw raw_decomposed in raw.
  destruct (PCUICEliminators.decompose_prod_decls (model_sort_view raw_ty) sProp)
    as [[projected_ctx projected_head] projected_sort].
  destruct actual as [actual actual_head], raw as [raw raw_head_view].
  split; [|exact (eq_trans (eq_sym actual_head) raw_head_view,
    eq_trans (eq_sym actual) raw)].
  pose (evaluate := fun decl : term + term =>
    match decl with inl value => inl (model_view v value) | inr domain => inr (model_view v domain) end).
  pose proof (f_equal (map evaluate) (eq_trans (eq_sym actual) raw)) as contexts.
  rw !map_map in contexts.
  have evaluate_decl decl : evaluate (declaration_sort_view decl) = decl_model_view v decl.
  { unfold evaluate, declaration_sort_view, decl_model_view, projected_declaration.
    destruct decl.(decl_body); now rw model_view_of_sort_view. }
  now rw (map_ext _ _ ctx evaluate_decl) (map_ext _ _ raw_ctx evaluate_decl) in contexts.
Qed.


(** Select the projected domain of an assumption in the same telescope slot. *)
Lemma selected_assumption_model_sort_view ctx raw_ctx q decl raw_decl :
  map declaration_sort_view ctx = map declaration_sort_view raw_ctx ->
  nth_error ctx q = Some decl ->
  nth_error raw_ctx q = Some raw_decl ->
  raw_decl.(decl_body) = None ->
  model_sort_view decl.(decl_type) = model_sort_view raw_decl.(decl_type).
Proof.
  intros projected chosen raw_chosen assumption.
  pose proof (f_equal (fun ctx => nth_error ctx q) projected) as selected.
  rw !nth_error_map chosen raw_chosen /= in selected.
  unfold declaration_sort_view, projected_declaration in selected.
  rw assumption in selected. destruct decl.(decl_body); [discriminate|].
  now injection selected.
Qed.

Lemma selected_method_model_sort_view ty raw_ty s raw_s ctx raw_ctx head raw_head rs raw_rs
    q decl raw_decl :
  eliminator_type_model_view ty = eliminator_type_model_view raw_ty ->
  PCUICEliminators.decompose_prod_decls ty s = (ctx, head, rs) ->
  PCUICEliminators.decompose_prod_decls raw_ty raw_s = (raw_ctx, raw_head, raw_rs) ->
  nth_error ctx q = Some decl ->
  nth_error raw_ctx q = Some raw_decl ->
  raw_decl.(decl_body) = None ->
  model_sort_view decl.(decl_type) = model_sort_view raw_decl.(decl_type).
Proof.
  intros projected decomposed raw_decomposed chosen raw_chosen assumption.
  pose proof (decompose_eliminator_type_model_view ty s sProp) as actual.
  pose proof (decompose_eliminator_type_model_view raw_ty raw_s sProp) as raw.
  rw projected decomposed in actual. rw raw_decomposed in raw.
  destruct (PCUICEliminators.decompose_prod_decls (eliminator_type_model_view raw_ty) sProp)
    as [[projected_ctx projected_head] projected_sort].
  destruct actual as [actual _], raw as [raw _].
  pose proof (f_equal (fun ctx => nth_error ctx q) (eq_trans (eq_sym actual) raw)) as selected.
  rw !nth_error_map chosen raw_chosen /= in selected.
  unfold declaration_sort_view, projected_declaration in selected.
  rw assumption in selected. destruct decl.(decl_body); [discriminate|].
  now injection selected.
Qed.

Lemma equal_eliminator_type_model_views v ty ty' s s' :
  eliminator_type_model_view ty = eliminator_type_model_view ty' ->
  let '(ctx, head, _) := PCUICEliminators.decompose_prod_decls ty s in
  let '(ctx', head', _) := PCUICEliminators.decompose_prod_decls ty' s' in
  map (decl_model_view v) ctx = map (decl_model_view v) ctx' ×
  model_view v head = model_view v head'.
Proof.
  intros equal.
  pose proof (decompose_eliminator_type_model_view ty s sProp) as actual.
  pose proof (decompose_eliminator_type_model_view ty' s' sProp) as canonical.
  rw equal in actual.
  destruct (PCUICEliminators.decompose_prod_decls (eliminator_type_model_view ty') sProp)
    as [[projected_ctx projected_head] projected_sort].
  destruct (PCUICEliminators.decompose_prod_decls ty s) as [[ctx head] last].
  destruct (PCUICEliminators.decompose_prod_decls ty' s') as [[ctx' head'] last'].
  destruct actual as [actual_ctx actual_head], canonical as [canonical_ctx canonical_head].
  split; [|apply model_view_eq_of_sort_views; exact (eq_trans (eq_sym actual_head) canonical_head)].
  apply equal_declaration_sort_views. exact (eq_trans (eq_sym actual_ctx) canonical_ctx).
Qed.

(** The same values satisfy two telescopes with matching model views.
    Local definitions consume no argument and extend both environments
    with the same interpreted value. *)
Lemma telescope_model_view g v T T' E E' args :
  map (decl_model_view v) T = map (decl_model_view v) T' ->
  (forall j, E j ≡ E' j) ->
  tsat g v T E args ->
  tsat g v T' E' args ∧ (forall j, tenv g v T E args j ≡ tenv g v T' E' args j).
Proof.
  induction T as [|[na [b|] A s] T IH] in T', E, E', args |- *;
    destruct T' as [|[na' [b'|] A' s'] T'];
    cbn [map decl_model_view decl_body decl_type tsat tenv]; try discriminate.
  - intros _ env _. exact (mkAndS ttS env).
  - intros [= body tail] env fits.
    apply IH; [exact tail| |exact fits].
    apply scons_ext; [eapply interp_model_view_ext|]; eassumption.
  - intros [= domain tail] env [arg fits].
    destruct (IH _ _ _ _ tail (scons_ext _ _ _ _ (eqS_refl _) env) fits)
      as [tail_fits values].
    split; [split|exact values].
    + refine (transpS (fun X => _ ∈ X) _ arg).
      eapply interp_model_view_ext; eassumption.
    + exact tail_fits.
Qed.

End ElimModelView.

Module BranchBoundary (Import Z : IZFU) (C : ChoiceOp Z).
Module SortView := ElimModelView Z.
Module Descriptors := ElimGuardBranchDescriptors Z C.
Module Constructor := Descriptors.Constructor.
Module Graph := Constructor.Graph.
Module Entry := EntryLocality Z.
Module Raw := RawFieldRead Z C.
Module ArgumentValues := CarrierTupleArguments Z.
Module CaseAlignment := CaseSemanticCoordinates Z.
Import Graph L Descriptors BranchLayout BranchDescriptors HypothesisTransport.
Import OptionMonadNotation.

(** View all actual components against one generated block and one declaration.
    Each index provides its own actual telescope and branch descriptors. *)
(** Successful generation returns one fixpoint for each inductive body. *)
Local Lemma generated_block_component_count kn mib u s defs :
  Gen.gen_elim_block mib kn u s = Some defs ->
  #|defs| = #|mib.(ind_bodies)|.
Proof.
  unfold Gen.gen_elim_block.
  destruct (Gen.get_params_sep _ _ _) as [uniform nonuniform].
  destruct (Gen.make_ctor_context _ _ _ _ _ _ _ _ _ _); [|discriminate].
  destruct (map_option_out _) as [types|]; [|discriminate].
  intros generated.
  have arity := map_option_out_length _ _ generated.
  rw mapi_length in arity. exact (eq_sym arity).
Qed.

Record eliminator_component_metadata := {
  component_idecl : one_inductive_body;
  component_arguments : list term;
  component_branches : list eliminator_branch
}.

(** The metadata retains the actual annotated telescope and checked branch layout. *)
Definition describes_eliminator_component kn mib u (s : sort) (canonical : mfixpoint)
    i (def : BasicAst.def sort term)
    (entry : eliminator_component_metadata) : Type :=
  let component := entry.(component_idecl) in
  let args := entry.(component_arguments) in
  let descriptors := entry.(component_branches) in
  ∑ (uniform nonuniform methods prefix : context) na sA result result_sort,
  nth_error mib.(ind_bodies) i = Some component ×
  PCUICEliminators.get_params_sep
    (count_uniform_parameters kn (guard_block_skeleton mib)) (guard_block_skeleton mib) u =
    (uniform, nonuniform) ×
  context_assumptions methods = #|PCUICEliminators.constructors mib| ×
  #|methods| = #|PCUICEliminators.constructors mib| ×
  #|prefix| = (#|PCUICEliminators.get_indices u (guard_inductive_skeleton component)| +
    #|nonuniform| + #|GenerationLayout.body_outer kn u (guard_block_skeleton mib)
      s uniform nonuniform methods|)%nat ×
  (forall offset, PCUICEliminators.context_arguments prefix offset =
    PCUICEliminators.context_arguments
      ((lift_context (#|mib.(ind_bodies)| + #|methods|) #|nonuniform|
          (PCUICEliminators.get_indices u (guard_inductive_skeleton component)) ++
        lift_context (#|mib.(ind_bodies)| + #|methods|) 0 nonuniform) ++
        GenerationLayout.body_outer kn u (guard_block_skeleton mib) s uniform nonuniform methods)
      offset) ×
  args =
    PCUICEliminators.context_arguments uniform
      (#|mib.(ind_bodies)| + #|methods| + #|nonuniform| +
        #|PCUICEliminators.get_indices u (guard_inductive_skeleton component)|) ++
    PCUICEliminators.context_arguments nonuniform
      #|PCUICEliminators.get_indices u (guard_inductive_skeleton component)| ++
    PCUICEliminators.context_arguments
      (PCUICEliminators.get_indices u (guard_inductive_skeleton component)) 0 ×
  PCUICEliminators.decompose_prod_decls def.(dtype) def.(dsort) =
    (vass na sA (tInd (mkInd kn i) u args) :: prefix, result, result_sort) ×
  elim_case_focus def.(dbody) =
    Some ({| ci_ind := mkInd kn i; ci_npar := mib.(ind_npars);
             ci_relevance := relevance_of_sort s |}, u) ×
  eliminator_entry_aligned def.(dtype) def.(dbody) ×
  All2i (describes_constructor_branch kn mib u i def component) 0
    component.(ind_ctors) descriptors ×
  (∑ canonical_def, nth_error canonical i = Some canonical_def ×
    PCUICNamelessDef.nl (annotation_skeleton def.(dtype)) =
    PCUICNamelessDef.nl (annotation_skeleton canonical_def.(dtype)) ×
    PCUICNamelessDef.nl (annotation_skeleton def.(dbody)) =
    PCUICNamelessDef.nl (annotation_skeleton canonical_def.(dbody))).

Lemma accepted_eliminator_block_components (Σ : global_env_ext) Γ defs :
  check_fix Σ Γ defs ->
  ∑ kn mib u, ∑ s : sort, ∑ canonical,
    lookup_env Σ.1 kn = Some (InductiveDecl mib) ×
    Gen.gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ×
    #|defs| = #|mib.(ind_bodies)| ×
    (forall i def, nth_error defs i = Some def ->
      ∑ entry : eliminator_component_metadata, describes_eliminator_component kn mib u s canonical i def entry).
Proof.
  intros guarded.
  destruct (accepted_eliminator_block_layout _ _ _ guarded)
    as (kn & mib & u & s & canonical & found & generated & same_count & view).
  exists kn, mib, u, s, canonical. split; [exact found|]. split; [exact generated|]. split.
  { rw same_count (generated_block_component_count _ _ _ _ _ generated).
    cbn [guard_block_skeleton ind_bodies]. apply length_map. }
  intros i def chosen.
  destruct (view i def chosen) as (canonical_def & canonical_at & _ & same_type & same_body).
  destruct (StructuralTelescope.eliminator_structural_telescope_from_layout _ _ _ _ _ _ _ _
    generated canonical_at same_type)
    as (component & uniform & nonuniform & methods & prefix & na & sA & result &
        result_sort & args & component_at & split_params & method_count & methods_length & prefix_length &
        prefix_arguments & args_layout & telescope).
  destruct (constructor_branch_descriptors_from_layout _ _ _ _ _ _ _ _ _
    generated canonical_at same_body component_at) as [descriptors aligned].
  exists {| component_idecl := component; component_arguments := args;
            component_branches := descriptors |}.
  exists uniform, nonuniform, methods, prefix, na, sA, result, result_sort.
  split; [exact component_at|]. split; [exact split_params|].
  split; [exact method_count|]. split; [exact methods_length|].
  split; [exact prefix_length|]. split; [exact prefix_arguments|].
  split; [exact args_layout|]. split; [exact telescope|].
  split.
  - exact (eliminator_case_focus_from_layout _ _ _ _ _ _ _ _ generated canonical_at same_body).
  - split; [exact (accepted_eliminator_entry_aligned _ _ _ _ _ guarded chosen)|].
    split; [exact aligned|]. exists canonical_def. exact (canonical_at, (same_type, same_body)).
Qed.

(** Turn an indexed lookup into an equally ordered list, keeping the
    component evidence at its original index. *)
Local Lemma collect_indexed_components {A B : Type} (R : nat -> A -> B -> Type) n (defs : list A) :
  (forall j def, nth_error defs j = Some def -> ∑ entry, R (n + j)%nat def entry) ->
  ∑ entries, All2i R n defs entries.
Proof.
  induction defs as [|def defs IH] in n |- *; intro view.
  - exists []. constructor.
  - destruct (view 0 def eq_refl) as [entry entry_ok]. rw Nat.add_0_r in entry_ok.
    assert (tail_view : forall j body, nth_error defs j = Some body ->
      ∑ metadata, R (S n + j)%nat body metadata).
    { intros j body at_body. replace (S n + j)%nat with (n + S j)%nat by lia.
      exact (view (S j) body at_body). }
    destruct (IH (S n) tail_view) as [entries entries_ok].
    exists (entry :: entries). now constructor.
Defined.

Lemma accepted_eliminator_block_metadata (Σ : global_env_ext) Γ defs :
  check_fix Σ Γ defs ->
  ∑ kn mib u, ∑ s : sort, ∑ canonical entries,
    lookup_env Σ.1 kn = Some (InductiveDecl mib) ×
    Gen.gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ×
    #|defs| = #|mib.(ind_bodies)| ×
    All2i (describes_eliminator_component kn mib u s canonical) 0 defs entries.
Proof.
  intros guarded.
  destruct (accepted_eliminator_block_components _ _ _ guarded)
    as (kn & mib & u & s & canonical & declared & generated & size & view).
  destruct (collect_indexed_components _ 0 defs view) as [entries entries_ok].
  exists kn, mib, u, s, canonical, entries.
  exact (declared, (generated, (size, entries_ok))).
Defined.

(** The uniform parameters, motives and methods precede the varying
    binders and structural argument. Contexts are stored innermost first. *)
Local Definition fixed_argument_telescope kn mib u idecl (def : BasicAst.def sort term) : context :=
  let '(_, nonuniform) := get_params_sep (count_uniform_parameters kn mib) mib u in
  let '(telescope, _, _) := decompose_prod_decls def.(dtype) def.(dsort) in
  skipn (S (#|nonuniform| + #|get_indices u idecl|)) telescope.

(** The fixed part of an accepted component has one argument for each
    uniform parameter, motive, and constructor method. *)
Local Lemma fixed_argument_telescope_observations kn mib u s i idecl def canonical canonical_def :
  context_assumptions mib.(ind_params) = mib.(ind_npars) ->
  nth_error mib.(ind_bodies) i = Some idecl ->
  gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton canonical_def.(dtype)) ->
  (context_assumptions (fixed_argument_telescope kn mib u idecl def) =
    (count_uniform_parameters kn mib + #|mib.(ind_bodies)| + #|constructors mib|)%nat) ×
  (elim_binder_kinds (fixed_argument_telescope kn mib u idecl def) =
    elim_outer_kinds kn (guard_block_skeleton mib) u).
Proof.
  intros parameter_count at_idecl generated at_canonical retained.
  destruct (StructuralTelescope.generated_eliminator_structural_telescope
    _ _ _ _ _ _ _ generated at_canonical)
    as (component & uniform & nonuniform & methods & result & at_component &
      skel_split & method_count & methods_length & canonical_telescope).
  cbn [guard_block_skeleton ind_bodies] in at_component.
  rw nth_error_map at_idecl in at_component.
  injection at_component as <-.
  have uniform_count := fst (Raw.Alignment.uniform_context_counts
    kn mib u uniform nonuniform parameter_count skel_split).
  unfold fixed_argument_telescope.
  destruct (get_params_sep (count_uniform_parameters kn mib) mib u)
    as [raw_uniform raw_nonuniform] eqn:raw_split.
  destruct (decompose_prod_decls def.(dtype) def.(dsort))
    as [[telescope actual_result] actual_sort] eqn:actual_telescope.
  destruct (StructuralTelescope.retained_method_telescope _ _ _ _ _ _ _ _ _ _
    retained actual_telescope canonical_telescope) as [same_context _].
  set (cut := S (#|raw_nonuniform| + #|get_indices u idecl|)).
  set (skeleton := guard_block_skeleton mib) in *.
  set (varying := make_return_context kn u i (guard_inductive_skeleton idecl)
    uniform nonuniform (#|skeleton.(ind_bodies)| + #|methods|)) in *.
  set (outer := GenerationLayout.body_outer kn u skeleton s uniform nonuniform methods) in *.
  have cut_length : cut = #|varying|.
  { unfold cut, varying, skeleton in *.
    rw count_uniform_parameters_skeleton
      PCUICFixElimGuardEliminators.Regeneration.get_params_sep_skeleton raw_split in skel_split.
    injection skel_split as _ <-.
    rw make_return_context_length PCUICFixElimGuardEliminators.Regeneration.get_indices_skeleton.
    unfold recursive_skeleton_context, map_context_su. rw !length_map. lia. }
  have same_suffix :
    nlctx (recursive_skeleton_context (skipn cut telescope)) =
    nlctx (recursive_skeleton_context outer).
  { have suffix := f_equal (skipn cut) same_context.
    unfold nlctx, recursive_skeleton_context, map_context_su in suffix |- *.
    rw !skipn_map (skipn_all_app_eq _ _ _ cut_length) in suffix. exact suffix. }
  have preserves_count ctx :
    context_assumptions (nlctx (recursive_skeleton_context ctx)) = context_assumptions ctx.
  { induction ctx as [|[na [value|] A sd] ctx IH]; [reflexivity| |].
    all: cbn [nlctx recursive_skeleton_context map_context_su map_decl_su map_decl_anon
      map context_assumptions decl_body option_map]; now rw IH. }
  split.
  2: { have keeps_kinds ctx :
         elim_binder_kinds (nlctx (recursive_skeleton_context ctx)) = elim_binder_kinds ctx.
       { induction ctx as [|[na [value|] A sd] ctx IH]; [reflexivity| |].
         all: unfold elim_binder_kinds in IH; cbn [elim_binder_kinds nlctx recursive_skeleton_context map_context_su map_decl_su
           map_decl_anon map decl_body option_map]; now rw IH. }
       rw -(keeps_kinds _) same_suffix keeps_kinds.
       have assumption_count : is_assumption_context methods = true.
       { have all_assumptions ctx : context_assumptions ctx = #|ctx| -> is_assumption_context ctx = true.
         { induction ctx as [|[na [value|] A sr] ctx IH]; [reflexivity| |].
           - have bound := context_assumptions_length_bound ctx.
             cbn [context_assumptions length decl_body]. lia.
           - cbn [context_assumptions length decl_body is_assumption_context].
             intros count. exact (IH (Nat.succ_inj _ _ count)). }
         apply all_assumptions. now rw method_count methods_length. }
       unfold outer, GenerationLayout.body_outer.
       exact (elim_body_outer_kinds _ _ _ _ _ _ _ skel_split assumption_count methods_length). }
  rw -(preserves_count _) same_suffix preserves_count.
  unfold outer, GenerationLayout.body_outer.
  rw !context_assumptions_app method_count uniform_count.
  rw (assumption_context_length _ (make_pred_context_assumptions _ _ _ _ _ _))
    make_pred_context_length.
  have component_count : #|skeleton.(ind_bodies)| = #|mib.(ind_bodies)|
    by (unfold skeleton; cbn [guard_block_skeleton ind_bodies]; apply length_map).
  rw component_count. unfold skeleton. rw StructuralTelescope.constructors_skeleton_count.
  lia.
Qed.

Local Lemma fixed_argument_telescope_arity kn mib u s i idecl def canonical canonical_def :
  context_assumptions mib.(ind_params) = mib.(ind_npars) ->
  nth_error mib.(ind_bodies) i = Some idecl ->
  gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton canonical_def.(dtype)) ->
  context_assumptions (fixed_argument_telescope kn mib u idecl def) =
    (count_uniform_parameters kn mib + #|mib.(ind_bodies)| + #|constructors mib|)%nat.
Proof.
  intros params component generated selected retained.
  exact (fixed_argument_telescope_observations _ _ _ _ _ _ _ _ _
    params component generated selected retained).1.
Qed.

(** Both the closed calls and the actual component type bind the fixed
    prefix in the same order. Only declaration kinds affect their arguments. *)
Local Lemma fixed_argument_telescope_arguments kn mib u s i idecl def canonical canonical_def outer :
  context_assumptions mib.(ind_params) = mib.(ind_npars) ->
  nth_error mib.(ind_bodies) i = Some idecl ->
  gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton canonical_def.(dtype)) ->
  elim_binder_kinds outer = elim_outer_kinds kn (guard_block_skeleton mib) u ->
  context_arguments outer 0 = context_arguments (fixed_argument_telescope kn mib u idecl def) 0.
Proof.
  intros params component generated selected retained kinds.
  apply elim_context_arguments_from_kinds.
  rw kinds.
  exact (eq_sym (fixed_argument_telescope_observations _ _ _ _ _ _ _ _ _
    params component generated selected retained).2).
Qed.

(** Split the original declaration first. The generator instantiates each
    of the two resulting telescopes without changing the split. *)
Local Lemma get_params_sep_from_raw_partition kn mib u :
  context_assumptions mib.(ind_params) = mib.(ind_npars) ->
  ∑ uniform nonuniform,
    mib.(ind_params) = nonuniform ++ uniform ×
    context_assumptions uniform = count_uniform_parameters kn mib ×
    get_params_sep (count_uniform_parameters kn mib) mib u =
      (subst_instance u uniform, subst_instance u nonuniform).
Proof.
  intros parameter_count.
  set (n := count_uniform_parameters kn mib).
  destruct (split_parameter_prefix n (List.rev mib.(ind_params)))
    as [prefix suffix] eqn:split.
  have generated :
    get_params_sep n mib u = (subst_instance u (List.rev prefix), subst_instance u (List.rev suffix)).
  { unfold get_params_sep.
    now rw -PCUICUnivSubstitutionConv.subst_instance_rev
      PCUICFixElimGuardUniverses.split_parameter_prefix_subst_instance split
      !PCUICUnivSubstitutionConv.subst_instance_rev. }
  exists (List.rev prefix), (List.rev suffix).
  split.
  - have partition := split_parameter_prefix_partition _ _ _ _ split.
    apply (f_equal (@List.rev context_decl)) in partition.
    now rw List.rev_involutive List.rev_app_distr in partition.
  - split; [|exact generated].
    have counts := get_params_sep_counts n mib u _ _ parameter_count
      (count_uniform_parameters_bound kn mib) generated.
    exact (eq_trans (eq_sym (context_assumptions_subst_instance u (List.rev prefix))) (proj1 counts)).
Qed.

(** The varying part has the generated return shape. Motives and methods
    occur between the uniform parameters and varying binders. ElimGuard
    identifies the shapes up to binder names and erased annotations. *)
Local Lemma varying_argument_telescope_shape kn mib u s i idecl def canonical canonical_def
    raw_uniform raw_nonuniform telescope result result_sort :
  get_params_sep (count_uniform_parameters kn mib) mib u = (raw_uniform, raw_nonuniform) ->
  nth_error mib.(ind_bodies) i = Some idecl ->
  gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton canonical_def.(dtype)) ->
  decompose_prod_decls def.(dtype) def.(dsort) = (telescope, result, result_sort) ->
  let extra := (#|mib.(ind_bodies)| + #|constructors mib|)%nat in
  let cut := S (#|raw_nonuniform| + #|get_indices u idecl|) in
  (nlctx (recursive_skeleton_context (firstn cut telescope)) =
    nlctx (recursive_skeleton_context (make_return_context kn u i idecl raw_uniform raw_nonuniform extra))) ×
  (nlctx (recursive_skeleton_context (skipn extra (skipn cut telescope))) =
    nlctx (recursive_skeleton_context raw_uniform)) ×
  (#|firstn extra (skipn cut telescope)| = extra) ×
  (context_assumptions (firstn cut telescope) =
    S (context_assumptions raw_nonuniform + context_assumptions (get_indices u idecl))) ×
  (context_assumptions (skipn extra (skipn cut telescope)) = context_assumptions raw_uniform).
Proof.
  intros raw_split at_idecl generated at_canonical retained actual_telescope.
  cbn zeta.
  destruct (StructuralTelescope.generated_eliminator_structural_telescope
    _ _ _ _ _ _ _ generated at_canonical)
    as (component & uniform & nonuniform & methods & canonical_result & at_component &
      skel_split & method_count & methods_length & canonical_telescope).
  cbn [guard_block_skeleton ind_bodies] in at_component.
  rw nth_error_map at_idecl in at_component.
  injection at_component as <-.
  destruct (StructuralTelescope.retained_method_telescope _ _ _ _ _ _ _ _ _ _
    retained actual_telescope canonical_telescope) as [same_context _].
  rw count_uniform_parameters_skeleton
    PCUICFixElimGuardEliminators.Regeneration.get_params_sep_skeleton raw_split in skel_split.
  injection skel_split as uniform_eq nonuniform_eq.
  set (cut := S (#|raw_nonuniform| + #|get_indices u idecl|)).
  set (skeleton := guard_block_skeleton mib) in *.
  set (canonical_varying := make_return_context kn u i (guard_inductive_skeleton idecl)
    uniform nonuniform (#|skeleton.(ind_bodies)| + #|methods|)) in *.
  set (outer := GenerationLayout.body_outer kn u skeleton s uniform nonuniform methods) in *.
  have cut_length : cut = #|canonical_varying|.
  { unfold cut, canonical_varying.
    rw make_return_context_length PCUICFixElimGuardEliminators.Regeneration.get_indices_skeleton
      -nonuniform_eq !PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_length.
    lia. }
  have same_varying :
    nlctx (recursive_skeleton_context (firstn cut telescope)) =
    nlctx (recursive_skeleton_context canonical_varying).
  { have prefix := f_equal (firstn cut) same_context.
    unfold nlctx, recursive_skeleton_context, map_context_su in prefix |- *.
    rw !firstn_map (firstn_app_left _ _ _ cut_length) in prefix.
    exact prefix. }
  have method_size : #|methods| = #|constructors mib|
    by (rewrite methods_length; apply StructuralTelescope.constructors_skeleton_count).
  have component_size : #|skeleton.(ind_bodies)| = #|mib.(ind_bodies)|
    by (unfold skeleton; cbn [guard_block_skeleton ind_bodies]; apply length_map).
  have varying_shape :
    nlctx (recursive_skeleton_context (firstn cut telescope)) =
    nlctx (recursive_skeleton_context
      (make_return_context kn u i idecl raw_uniform raw_nonuniform
        (#|mib.(ind_bodies)| + #|constructors mib|))).
  { rw same_varying. unfold canonical_varying. rw method_size component_size.
    f_equal. symmetry.
    apply PCUICFixElimGuardEliminators.Regeneration.make_return_context_skeleton.
    - now rw -uniform_eq PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_idempotent.
    - now rw -nonuniform_eq PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_idempotent. }
  have same_outer :
    nlctx (recursive_skeleton_context (skipn cut telescope)) =
    nlctx (recursive_skeleton_context outer).
  { have suffix := f_equal (skipn cut) same_context.
    unfold nlctx, recursive_skeleton_context, map_context_su in suffix |- *.
    rw !skipn_map (skipn_all_app_eq _ _ _ cut_length) in suffix. exact suffix. }
  set (extra := (#|mib.(ind_bodies)| + #|constructors mib|)%nat).
  set (methods_motives := methods ++ make_pred_context kn u skeleton s uniform nonuniform).
  have outer_split : outer = methods_motives ++ uniform.
  { unfold outer, methods_motives, GenerationLayout.body_outer. now rw app_assoc. }
  have methods_motives_length : extra = #|methods_motives|.
  { unfold extra, methods_motives.
    rw length_app make_pred_context_length method_size component_size. lia. }
  have same_uniform :
    nlctx (recursive_skeleton_context (skipn extra (skipn cut telescope))) =
    nlctx (recursive_skeleton_context raw_uniform).
  { rw outer_split in same_outer.
    have suffix := f_equal (skipn extra) same_outer.
    unfold nlctx, recursive_skeleton_context, map_context_su in suffix.
    rw !skipn_map (skipn_all_app_eq _ _ _ methods_motives_length) in suffix.
    change (nlctx (recursive_skeleton_context (skipn extra (skipn cut telescope))) =
      nlctx (recursive_skeleton_context uniform)) in suffix.
    rewrite -uniform_eq PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_idempotent in suffix.
    exact suffix. }
  have extra_length : #|firstn extra (skipn cut telescope)| = extra.
  { have outer_length := f_equal (@length context_decl) same_outer.
    unfold nlctx, recursive_skeleton_context, map_context_su in outer_length.
    rw !length_map outer_split length_app -methods_motives_length in outer_length.
    rw firstn_length outer_length Nat.min_l; lia. }
  have preserves_count ctx :
    context_assumptions (nlctx (recursive_skeleton_context ctx)) = context_assumptions ctx.
  { induction ctx as [|[na [value|] A sd] ctx IH]; [reflexivity| |].
    all: cbn [nlctx recursive_skeleton_context map_context_su map_decl_su map_decl_anon
      map context_assumptions decl_body option_map]; now rw IH. }
  split; [exact varying_shape|]. split; [exact same_uniform|]. split; [exact extra_length|].
  split.
  - rw -(preserves_count _) varying_shape preserves_count.
    unfold make_return_context.
    cbn [context_assumptions vass decl_body].
    rw context_assumptions_app !context_assumptions_lift_context. lia.
  - now rw -(preserves_count _) same_uniform preserves_count.
Qed.

Local Lemma fixed_argument_telescope_fit g v E kn mib u idecl def tuple count :
  tuple ∈ dsetp_spine g v def.(dtype) E ->
  context_assumptions (fixed_argument_telescope kn mib u idecl def) = count ->
  tsat g v (List.rev (fixed_argument_telescope kn mib u idecl def)) E
    (firstn count (Constructor.elim_tuple_arguments def.(dtype) tuple)).
Proof.
  unfold fixed_argument_telescope.
  destruct (get_params_sep (count_uniform_parameters kn mib) mib u)
    as [uniform nonuniform].
  destruct (decompose_prod_decls def.(dtype) def.(dsort)) as [[telescope result] rs] eqn:view.
  intros tuple_fit arity.
  destruct (Constructor.elim_tuple_arguments_fit _ _ _ _ _ _ _ _ _ view tuple_fit)
    as [sat [_ _]].
  set (n := S (#|nonuniform| + #|get_indices u idecl|)) in *.
  set (fixed := List.rev (skipn n telescope)) in *.
  set (varying := List.rev (firstn n telescope)).
  set (values := Constructor.elim_tuple_arguments def.(dtype) tuple) in *.
  have split_context : List.rev telescope = fixed ++ varying.
  { unfold fixed, varying. rewrite <- List.rev_app_distr, firstn_skipn. reflexivity. }
  rewrite split_context in sat.
  have fixed_fit := fstS (fstS (tsat_app g v fixed varying E values) sat).
  have enough : context_assumptions fixed <= #|values|.
  { unfold values. rw (Constructor.elim_tuple_arguments_length _ _ _ _ _ _ view).
    have count_eq := f_equal context_assumptions split_context.
    rw context_assumptions_rev context_assumptions_app in count_eq. lia. }
  have fixed_arity : context_assumptions fixed = count by
    (unfold fixed; now rw context_assumptions_rev).
  apply (tsat_args_app g v fixed E _ (skipn count values)).
  - rw length_firstn fixed_arity Nat.min_l; lia.
  - now rw firstn_skipn.
Qed.

(** The structural domain reads the uniform arguments and the varying
    arguments from the prefix, skipping the motives and constructor methods. *)
Local Lemma constructor_carrier_completes_telescope g v E prefix na sA ind u args
    (fixed varying indices : list ZFSet) nup value :
  nup <= #|fixed| ->
  args = firstn nup (context_arguments prefix 0) ++
    skipn #|fixed| (context_arguments prefix 0) ->
  context_assumptions prefix = #|fixed ++ varying ++ indices| ->
  tsat g v (List.rev prefix) E (fixed ++ varying ++ indices) ->
  value ∈ g.(g_ind) ind u v ((firstn nup fixed ++ varying) ++ indices) ->
  tsat g v (List.rev (vass na sA (tInd ind u args) :: prefix)) E
    ((fixed ++ varying ++ indices) ++ [value]).
Proof.
  intros uniform_bound argument_layout prefix_count prefix_fit carrier.
  set (values := fixed ++ varying ++ indices) in *.
  have count : context_assumptions (List.rev prefix) = #|values|
    by now rw context_assumptions_rev.
  assert (read_values :
    map (interp g v (tenv g v (List.rev prefix) E values)) (context_arguments prefix 0) ≡ values).
  { replace (context_arguments prefix 0) with
      (context_arguments (List.rev (List.rev prefix)) 0) by now rw List.rev_involutive.
    exact (ArgumentValues.interp_telescope_arguments g v (List.rev prefix) E values (eq_sym count)). }
  assert (arguments_at_values :
    map (interp g v (tenv g v (List.rev prefix) E values)) args ≡
      (firstn nup fixed ++ varying) ++ indices).
  { rw argument_layout map_app -firstn_map -skipn_map.
    refine (trans (fequal2 (@List.app ZFSet) (fequal (firstn nup) read_values)
      (fequal (skipn #|fixed|) read_values)) _).
    have cut : (nup - #|fixed|)%nat = 0 by lia.
    unfold values. rw firstn_app cut /= app_nil_r skipn_all_app.
    now rw app_assoc. }
  cbn [List.rev].
  apply (sndS (tsat_app g v _ _ E _)).
  have enough : context_assumptions (List.rev prefix) <= #|values| by lia.
  split.
  - exact (sndS (SortView.tsat_args_app_iff g v (List.rev prefix) E values [value] enough) prefix_fit).
  - rw count skipn_all_app.
    cbn [tsat vass decl_body decl_type hd tl interp]. split; [|exact ttS].
    refine (transpS (fun X => value ∈ X) _ carrier).
    apply (fequal (g.(g_ind) ind u v)).
    refine (trans (sym arguments_at_values) _).
    apply map_eqS, Forall_All, Forall_forall.
    intros argument _. constructor. apply interp_ext. intro j.
    exact (sym (tenv_args_app g v (List.rev prefix) E values [value] enough j)).
Qed.

(** Insert an extra block of declarations between the two telescopes. *)
Lemma varying_telescope_insert_prefix g v nonuniform indices
    (E E' : nat -> ZFSet) extra varying_args index_args :
  (forall j, E' (extra + j) ≡ E j) ->
  #|varying_args| = context_assumptions nonuniform ->
  tsat g v (List.rev nonuniform) E varying_args ->
  tsat g v (List.rev indices) (tenv g v (List.rev nonuniform) E varying_args) index_args ->
  tsat g v (List.rev
    (lift_context extra #|nonuniform| indices ++ lift_context extra 0 nonuniform))
    E' (varying_args ++ index_args).
Proof.
  intros prefix varying_count varying_fit indices_fit.
  set (varying := lift_context extra 0 nonuniform).
  set (indexed := lift_context extra #|nonuniform| indices).
  set (extended := tenv g v (List.rev varying) E' varying_args).
  assert (shifted_varying : tsat g v (List.rev varying) E' varying_args).
  { unfold varying. apply (sndS (tsat_lift_context _ _ _ _ _ _ _)).
    eapply tsat_ext; [|exact varying_fit]. intro j. cbn. exact (sym (prefix j)). }
  assert (shifted_indices : tsat g v (List.rev indexed) extended index_args).
  { unfold indexed. apply (sndS (tsat_lift_context _ _ _ _ _ _ _)).
    eapply tsat_ext; [|exact indices_fit]. intro j.
    destruct (Nat.ltb_spec j #|nonuniform|) as [inside|outside].
    - unfold extended, varying.
      refine (trans _ (sym (tenv_lift_context _ _ _ _ _ _ _ _ inside))).
      apply tenv_ext. intro q. cbn. exact (sym (prefix q)).
    - pose (offset := j - #|nonuniform|).
      have left_position : j = (#|List.rev nonuniform| + offset)%nat
        by (unfold offset; rewrite List.length_rev; lia).
      have right_position : (extra + j)%nat = (#|List.rev varying| + (extra + offset))%nat
        by (unfold varying, offset; rw List.length_rev; len; lia).
      pose proof (tenv_shift g v (List.rev nonuniform) E varying_args offset) as raw_value.
      pose proof (tenv_shift g v (List.rev varying) E' varying_args (extra + offset)) as shifted_value.
      rw -left_position in raw_value.
      rw -right_position in shifted_value.
      exact (trans raw_value (trans (sym (prefix offset)) (sym shifted_value))).
  }
  rewrite List.rev_app_distr. fold varying indexed.
  have count : context_assumptions (List.rev varying) = #|varying_args|.
  { unfold varying. now rewrite context_assumptions_rev context_assumptions_lift_context. }
  apply (sndS (tsat_app _ _ _ _ _ _)).
  split.
  - apply (sndS (tsat_args_app_iff _ _ _ _ _ _ (Nat.eq_le_incl _ _ count))).
    exact shifted_varying.
  - rewrite count skipn_all_app.
    eapply tsat_ext; [|exact shifted_indices]. intro j. apply sym, tenv_args_app. lia.
Qed.
(** Transport a declared parameter and index telescope to its instantiated
    form under the fixed arguments of the eliminator. *)
Lemma instantiated_varying_telescope_fit g v u (P : kername -> bool)
    raw_uniform raw_nonuniform raw_indices extra E uniform_args varying_args index_args :
  genv_ok g ->
  ModelTelescope.tclosed P #|raw_uniform| (List.rev raw_nonuniform) ->
  ModelTelescope.tclosed P #|(raw_nonuniform ++ raw_uniform)| (List.rev raw_indices) ->
  #|uniform_args| = context_assumptions raw_uniform ->
  #|varying_args| = context_assumptions raw_nonuniform ->
  let w := subst_instance_valuation u v in
  let params := List.rev (raw_nonuniform ++ raw_uniform) in
  tsat g w params junk (uniform_args ++ varying_args) ->
  tsat g w (List.rev raw_indices)
    (tenv g w params junk (uniform_args ++ varying_args)) index_args ->
  (forall j, j < #|raw_uniform| ->
    E (extra + j) ≡ tenv g w (List.rev raw_uniform) junk uniform_args j) ->
  tsat g v (List.rev
    (lift_context extra #|raw_nonuniform| (subst_instance u raw_indices) ++
     lift_context extra 0 (subst_instance u raw_nonuniform))) E (varying_args ++ index_args).
Proof.
  cbn zeta.
  intros coherent closed_varying closed_indices count_uniform count_varying
    raw_parameters raw_index_fits uniform_environment.
  set (w := subst_instance_valuation u v) in *.
  set (source := fun j => E (extra + j)%nat).
  set (uniform := List.rev raw_uniform) in *.
  set (varying := List.rev raw_nonuniform) in *.
  set (raw_env := tenv g w uniform junk uniform_args).
  have count : #|uniform_args| = context_assumptions uniform
    by (unfold uniform; now rw context_assumptions_rev).
  rewrite List.rev_app_distr in raw_parameters, raw_index_fits. fold uniform varying in raw_parameters, raw_index_fits, closed_varying.
  destruct (fstS (tsat_app _ _ _ _ _ _) raw_parameters) as [_ raw_varying_fits].
  rw -count skipn_all_app in raw_varying_fits.
  assert (varying_fits : tsat g w varying raw_env varying_args).
  { eapply tsat_ext; [|exact raw_varying_fits]. intro j. unfold raw_env.
    apply tenv_args_app. lia. }
  assert (raw_index_split : tsat g w (List.rev raw_indices)
    (tenv g w varying raw_env varying_args) index_args).
  { eapply tsat_ext; [|exact raw_index_fits]. intro j.
    refine (trans (tenv_app _ _ _ _ _ _ _) _).
    rw -count skipn_all_app.
    apply tenv_ext. intro k. unfold raw_env. apply tenv_args_app. lia. }
  assert (agree : forall j, j < #|raw_uniform| -> raw_env j ≡ source j).
  { intros j bound. apply sym, uniform_environment, bound. }
  destruct (tclosed_sem g w P _ varying raw_env source varying_args closed_varying agree)
    as [transfer env].
  assert (source_index_fits : tsat g w (List.rev raw_indices)
    (tenv g w varying source varying_args) index_args).
  { assert (env_indices : forall j, j < #|raw_nonuniform ++ raw_uniform| ->
      tenv g w varying raw_env varying_args j ≡ tenv g w varying source varying_args j).
    { intros j bound. apply env. unfold varying. rw List.length_rev. rewrite length_app in bound.
      exact bound. }
    exact (fstS (fstS (tclosed_sem g w P _ _ _ _ _ closed_indices env_indices)) raw_index_split). }
  assert (inst_varying : tsat g v (List.rev (subst_instance u raw_nonuniform)) source varying_args).
  { apply (sndS (fstS (tsat_subst_instance _ _ _ _ _ _ coherent))).
    exact (fstS transfer varying_fits). }
  assert (inst_indices : tsat g v (List.rev (subst_instance u raw_indices))
    (tenv g v (List.rev (subst_instance u raw_nonuniform)) source varying_args) index_args).
  { apply (sndS (fstS (tsat_subst_instance _ _ _ _ _ _ coherent))).
    eapply tsat_ext; [|exact source_index_fits].
    intro j. apply sym. exact (sndS (tsat_subst_instance _ _ _ _ _ _ coherent) j). }
  have context_lift : #|raw_nonuniform| = #|subst_instance u raw_nonuniform| by len.
  rewrite context_lift.
  eapply varying_telescope_insert_prefix; [intros; reflexivity| |exact inst_varying|exact inst_indices].
  now rewrite context_assumptions_subst_instance.
Qed.

(** On the uniform parameters, the actual fixed environment agrees with
    the declaration's environment. Motives and methods occur before
    these variables in the innermost-first local assignment. *)
Lemma fixed_environment_uniform_values g v u (P : kername -> bool)
    raw_uniform actual_uniform extra E uniform_args extra_args :
  genv_ok g ->
  ModelTelescope.tclosed P 0 (List.rev raw_uniform) ->
  map (SortView.decl_model_view v) (List.rev (subst_instance u raw_uniform)) =
    map (SortView.decl_model_view v) (List.rev actual_uniform) ->
  #|uniform_args| = context_assumptions actual_uniform ->
  tsat g (subst_instance_valuation u v) (List.rev raw_uniform) junk uniform_args ->
  forall j, j < #|raw_uniform| ->
    tenv g v (List.rev (extra ++ actual_uniform)) E (uniform_args ++ extra_args)
      (#|extra| + j) ≡
    tenv g (subst_instance_valuation u v) (List.rev raw_uniform) junk uniform_args j.
Proof.
  intros coherent closed same_view arity fit j in_uniform.
  set (w := subst_instance_valuation u v) in *.
  destruct (tclosed_sem g w P 0 (List.rev raw_uniform) junk E uniform_args closed
    (fun k impossible => match Nat.nlt_0_r k impossible with end)) as [change_env raw_env].
  assert (instantiated_fit : tsat g v (List.rev (subst_instance u raw_uniform)) E uniform_args).
  { apply (sndS (fstS (tsat_subst_instance _ _ _ _ _ _ coherent))).
    exact (fstS change_env fit). }
  destruct (SortView.telescope_model_view _ _ _ _ _ _ _ same_view
    (fun _ => eqS_refl _) instantiated_fit) as [_ instantiated_env].
  rw List.rev_app_distr.
  refine (trans (tenv_app _ _ _ _ _ _ _) _).
  have position : (#|extra| + j)%nat = (#|List.rev extra| + j)%nat
    by now rw List.length_rev.
  rw position.
  refine (trans (tenv_shift _ _ _ _ _ _) _).
  refine (trans (tenv_args_app _ _ _ _ _ _ _ _) _).
  { rewrite context_assumptions_rev. lia. }
  refine (trans (sym (instantiated_env j)) _).
  refine (trans (sndS (tsat_subst_instance _ _ _ _ _ _ coherent) j) _).
  apply sym, raw_env. rewrite List.length_rev Nat.add_0_r. exact in_uniform.
Qed.

(** Use the case selected by the same block view that supplies the type
    and the method descriptors. The body typing comes from the fix rule. *)
Lemma case_typing_from_fix_prems {cf : checker_flags} (Σ : global_env_ext) g Γ mfix
    i def ci u :
  Graph.fix_prems (gc := elim_guard_checker) Σ g Γ mfix ->
  nth_error mfix i = Some def ->
  elim_case_focus def.(dbody) = Some (ci, u) ->
  ∑ Δ p scrutinee branches,
    elim_body_prefix def.(dbody) Δ (tCase ci p scrutinee branches) ×
    p.(puinst) = u ×
    @elim_case_evidence cf elim_guard_checker
      Σ (Γ ,,, fix_context mfix ,,, Δ) ci p scrutinee branches.
Proof.
  intros (_ & _ & _ & bodies & _ & _) component focus.
  destruct (All_nth_error _ _ _ _ _ bodies component) as [[typed_body _] _].
  cbn in typed_body. rw fix_context_length in typed_body.
  exact (elim_case_focus_typing _ _ _ _ _ _ typed_body focus).
Qed.

(** Relate the branch descriptor's lookup in the body to lookup in the
    branch list of the opened case. *)
Lemma described_selected_case_branch kn mib u i def idecl k ctor descriptor
    Δ ci p scrutinee branches :
  describes_constructor_branch kn mib u i def idecl k ctor descriptor ->
  elim_body_prefix def.(dbody) Δ (tCase ci p scrutinee branches) ->
  ∑ actual, nth_error branches k = Some actual ×
    descriptor.(elim_branch_depth) = #|actual.(bcontext)|.
Proof.
  intros described opened.
  destruct described as (depth & actual & spine & outer & local_depth & at_body &
    depth_eq & _ & _ & _ & _).
  destruct (nth_error branches k) as [branch|] eqn:chosen.
  - have actual_at := BranchLayout.elim_branch_at_prefix _ _ _ _ _ _ _ _ opened chosen.
    rw at_body in actual_at. injection actual_at as _ <-.
    exists actual. exact (eq_refl, depth_eq).
  - rewrite (BranchLayout.elim_branch_at_body_prefix _ _ _ opened) in at_body.
    cbn [BranchLayout.elim_branch_at] in at_body. now rw chosen in at_body.
Qed.

(** Retrieve the constructor argument and its inductive arguments from
    the position retained by the checked branch descriptor. *)
Definition raw_hypothesis_source (ctor : constructor_body) (source_position : nat)
    : option (context_decl * list term) :=
  let* arg := nth_error ctor.(cstr_args) source_position in
  match PCUICEliminators.decompose_prod_decls arg.(decl_type) arg.(decl_sort) with
  | (_, tInd _ _ head_args, _) => Some (arg, head_args)
  | _ => None
  end.

Lemma described_raw_hypothesis_source kn ctor nnonuniform outer nfix depth lifting argument
    source_position locals component nonuniform indices scrutinee :
  describes_argument nnonuniform outer nfix depth (guard_constructor_skeleton ctor).(cstr_args)
    kn lifting argument (MethodHypothesis source_position locals component nonuniform indices scrutinee) ->
  ∑ arg arg_locals instance head_args result_sort,
    raw_hypothesis_source ctor source_position = Some (arg, head_args) ×
    component < nfix ×
    nth_error ctor.(cstr_args) source_position = Some arg ×
    arg.(decl_body) = None ×
    PCUICEliminators.decompose_prod_decls arg.(decl_type) arg.(decl_sort) =
      (arg_locals, tInd (mkInd kn component) instance head_args, result_sort).
Proof.
  intros [view described].
  destruct view as [position bound|
    argument actual_locals core actual_component fixed varying structural
      position source_locals source_args field_spine in_block in_scope raw_field
      peeled locals_count call fixed_args field field_args locals_exact varying_exact];
      [discriminate|].
  cbn [describe_argument] in described.
  inversion described; subst source_position actual_locals actual_component scrutinee.
  destruct raw_field as (raw & raw_locals & instance & args & rs & field_at & assumption & exposed & _).
  destruct (StructuralTelescope.raw_skeleton_recursive_field _ _ _ _ _ _ _ _
    field_at assumption exposed)
    as (arg & arg_locals & head_args & result_sort & at_arg & arg_assumption & arg_type & _ & _).
  exists arg, arg_locals, instance, head_args, result_sort.
  split; [|exact (in_block, (at_arg, (arg_assumption, arg_type)))].
  unfold raw_hypothesis_source.
  now rw at_arg arg_type.
Qed.

(** Ordinary method arguments use the decoded branch environment. Recursive
    arguments use the raw constructor telescope to build their hypotheses. *)
Definition raw_method_argument g v u kn mib ctor params fields s branch_environment
    (recur : Raw.Constructor.eliminator_input -> ZFSet) (arg : eliminator_argument) : ZFSet :=
  match arg with
  | MethodArgument arg => interp g v branch_environment arg
  | MethodHypothesis source_position _ component _ _ _ =>
    match raw_hypothesis_source ctor source_position with
    | Some (field, head_args) =>
      Raw.raw_field_hypothesis g v u kn mib ctor params fields source_position field component head_args s recur
    | None => ∅
    end
  end.

(** A hypothesis calls the recursion parameter only on tuples in the
    spine of the original constructor argument. *)
Definition raw_method_argument_reads g v u kn mib ctor params fields
    (arg : eliminator_argument) (input : Raw.Constructor.eliminator_input) : SProp :=
  match arg with
  | MethodArgument _ => FalseS
  | MethodHypothesis source_position _ component _ _ _ =>
    match raw_hypothesis_source ctor source_position with
    | Some (field, head_args) =>
      let w := subst_instance_valuation u v in
      let values := tenv g w (ctel ctor) (penv g w mib params) fields in
      let F := fun j => values (S source_position + j) in
      exS ZFSet (fun tuple =>
        tuple ∈ dsetp_spine g w field.(decl_type) F ∧
        input ≡ Raw.raw_field_input g v u kn mib ctor params fields
          source_position field component head_args tuple)
    | None => FalseS
    end
  end.

Definition raw_constructor_reads g v u kn mib ctor params fields
    (descriptor : eliminator_branch) (input : Raw.Constructor.eliminator_input) : SProp :=
  exS nat (fun slot =>
    match nth_error descriptor.(elim_method_arguments) slot with
    | Some arg => raw_method_argument_reads g v u kn mib ctor params fields arg input
    | None => FalseS
    end).

(** Every tuple admitted by a selected recursive argument is a read of
    the constructor step. The IH uses exactly these tuples. *)
Local Lemma selected_hypothesis_tuple_is_read g v u kn mib ctor params fields
    descriptor slot locals component varying indices scrutinee source_position arg head_args tuple :
  nth_error descriptor.(elim_method_arguments) slot =
    Some (MethodHypothesis source_position locals component varying indices scrutinee) ->
  raw_hypothesis_source ctor source_position = Some (arg, head_args) ->
  let w := subst_instance_valuation u v in
  let values := tenv g w (ctel ctor) (penv g w mib params) fields in
  tuple ∈ dsetp_spine g w arg.(decl_type) (fun j => values (S source_position + j)) ->
  raw_constructor_reads g v u kn mib ctor params fields descriptor
    (Raw.raw_field_input g v u kn mib ctor params fields source_position arg component head_args tuple).
Proof.
  intros selected source. cbn zeta. intros fits.
  exists slot. rw selected. cbn [raw_method_argument_reads]. rw source.
  exists tuple. exact (mkAndS fits (eqS_refl _)).
Qed.

(** The child splits the raw field's application coordinates after the
    expected non-uniform parameter count. *)
Lemma raw_constructor_read_parameter_count g v u kn mib ctor params fields descriptor input :
  raw_constructor_reads g v u kn mib ctor params fields descriptor input ->
  #|Raw.Constructor.elim_parameters input| ≡
  Nat.min (mib.(ind_npars) - count_uniform_parameters kn mib)
    (#|Raw.Constructor.elim_parameters input| + #|Raw.Constructor.elim_indices input|).
Proof.
  intros [slot reads].
  destruct (nth_error descriptor.(elim_method_arguments) slot)
    as [[arg|source_position locals component varying indices scrutinee]|]; try destruct reads.
  cbn [raw_method_argument_reads] in reads.
  destruct (raw_hypothesis_source ctor source_position) as [[field args]|];
    [|destruct reads].
  destruct reads as [tuple [_ is_input]].
  refine (transpS (fun child => _) (sym is_input) _).
  unfold Raw.raw_field_input. cbn [Raw.Constructor.elim_parameters Raw.Constructor.elim_indices].
  now rw -length_app firstn_skipn length_firstn.
Qed.

(** A read has the arities and telescope membership of the raw inductive
    declaration, before the callee's annotated binders are considered. *)
Local Definition raw_recursive_input_fits g v u kn (mib : mutual_inductive_body)
    (idecl : one_inductive_body) uniform (input : Raw.Constructor.eliminator_input) : SProp :=
  let nuniform := count_uniform_parameters kn mib in
  let w := subst_instance_valuation u v in
  let child_params := uniform ++ Raw.Constructor.elim_parameters input in
  let child_indices := Raw.Constructor.elim_indices input in
  #|Raw.Constructor.elim_parameters input| ≡ mib.(ind_npars) - nuniform ∧
  #|child_indices| ≡ context_assumptions idecl.(ind_indices) ∧
  tsat g w (ptel mib) junk child_params ∧
  tsat g w (List.rev idecl.(ind_indices)) (penv g w mib child_params) child_indices ∧
  Raw.Constructor.elim_scrutinee input ∈
    g.(g_ind) (mkInd kn (Raw.Constructor.elim_component input)) u v
      (child_params ++ child_indices).

(** Every recursive read in a described method comes from the declared
    constructor and belongs to the carrier of its mutual component. *)
Lemma described_method_argument_reads g v u kn mib j idecl ctor k uniform nonuniform
    params indices fields outer depth argument arg input :
  genv_ok g ->
  #|u| = #|abstract_instance mib.(ind_universes)| ->
  recursive_instances_are_abstract kn mib ->
  nth_error mib.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  mib.(ind_params) = nonuniform ++ uniform ->
  context_assumptions uniform = count_uniform_parameters kn mib ->
  #|params| = context_assumptions mib.(ind_params) ->
  ctor_fits g (subst_instance_valuation u v) mib idecl params indices k fields ->
  describes_argument (mib.(ind_npars) - count_uniform_parameters kn (guard_block_skeleton mib))
    outer #|mib.(ind_bodies)| depth (guard_constructor_skeleton ctor).(cstr_args) kn
    (elim_field_lifting kn (guard_block_skeleton mib) u (guard_inductive_skeleton idecl)) argument arg ->
  raw_method_argument_reads g v u kn mib ctor params fields arg input ->
  let fixed := firstn (count_uniform_parameters kn mib) params in
  Raw.Constructor.elim_scrutinee input ∈
    g.(g_ind) (mkInd kn (Raw.Constructor.elim_component input)) u v
      (Raw.Constructor.elim_carrier_arguments fixed input) ∧
  Raw.Constructor.elim_raw_field_reads g kn mib u v fixed ctor params fields input.
Proof.
  intros coherent length_u instances at_component at_ctor partition nu nparams fits described reads.
  destruct arg as [arg|source_position locals component arg_params arg_indices scrutinee]; [destruct reads|].
  destruct (described_raw_hypothesis_source _ _ _ _ _ _ _ _ _ _ _ _ _ _ described)
    as (field & field_locals & instance & head_args & result_sort & source &
      in_block & field_at & assumption & shape).
  cbn [raw_method_argument_reads] in reads. rw source in reads.
  destruct reads as [tuple [in_tuple same_input]].
  refine (transpS (fun child => _) (sym same_input) _).
  exact (Raw.raw_field_input_from_constructor g v u kn mib j idecl ctor k uniform nonuniform
    params indices fields source_position field field_locals component instance head_args result_sort tuple
    coherent length_u instances at_component at_ctor partition nu nparams field_at
    assumption shape in_block fits in_tuple).
Qed.

(** The slots read by the graph correspond to the ordinary arguments and
    hypotheses in the actual constructor branch. *)
Lemma described_constructor_reads g v u kn mib j def idecl ctor k
    uniform nonuniform params indices fields descriptor input :
  genv_ok g ->
  #|u| = #|abstract_instance mib.(ind_universes)| ->
  recursive_instances_are_abstract kn mib ->
  nth_error mib.(ind_bodies) j = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  mib.(ind_params) = nonuniform ++ uniform ->
  context_assumptions uniform = count_uniform_parameters kn mib ->
  #|params| = context_assumptions mib.(ind_params) ->
  ctor_fits g (subst_instance_valuation u v) mib idecl params indices k fields ->
  describes_constructor_branch kn mib u j def idecl k ctor descriptor ->
  raw_constructor_reads g v u kn mib ctor params fields descriptor input ->
  let fixed := firstn (count_uniform_parameters kn mib) params in
  Raw.Constructor.elim_scrutinee input ∈
    g.(g_ind) (mkInd kn (Raw.Constructor.elim_component input)) u v
      (Raw.Constructor.elim_carrier_arguments fixed input) ∧
  Raw.Constructor.elim_raw_field_reads g kn mib u v fixed ctor params fields input.
Proof.
  intros coherent length_u instances at_component at_ctor partition nu nparams fits described reads.
  destruct described as (depth & actual & spine & outer & local_depth & _ & _ & _ & _ & _ & arguments & _).
  destruct reads as [slot reads].
  destruct (nth_error descriptor.(elim_method_arguments) slot) as [arg|] eqn:at_arg;
    [|destruct reads].
  destruct (All2_nth_error_Some_r slot arg arguments at_arg) as [argument [_ shape]].
  exact (described_method_argument_reads g v u kn mib j idecl ctor k uniform nonuniform
    params indices fields outer local_depth argument arg input coherent length_u instances
    at_component at_ctor partition nu nparams fits shape reads).
Qed.

(** Apply the constructor method to its arguments in interleaved order. *)
Definition raw_constructor_step g v u kn mib ctor params fields s branch_environment
    (descriptor : eliminator_branch) (recur : Raw.Constructor.eliminator_input -> ZFSet) :=
  if Sort.is_propositional s then ∅
  else apps (branch_environment descriptor.(elim_method_position))
    (map (raw_method_argument g v u kn mib ctor params fields s branch_environment recur)
      descriptor.(elim_method_arguments)).

(** The child keeps the selected function's uniforms, motives and methods. *)
Definition raw_recursive_call_tuple (fixed : list ZFSet)
    (input : Raw.Constructor.eliminator_input) : nat * ZFSet :=
  (Raw.Constructor.elim_component input,
    enc (fixed ++ Raw.Constructor.elim_parameters input ++
      Raw.Constructor.elim_indices input ++ [Raw.Constructor.elim_scrutinee input])).

(** The selected constructor must fit the parameters, indices, and
    structural value decoded from the parent application's declared type. *)
Local Definition parent_constructor_coordinates g v E kn mib
    (def : BasicAst.def sort term) i tuple params indices value : SProp :=
  match decompose_prod_decls def.(dtype) def.(dsort) with
  | (decl :: _, _, _) =>
    match decl.(decl_body), decl.(decl_type) with
    | None, tInd _ _ arguments =>
      let nuniform := count_uniform_parameters kn mib in
      let input := Constructor.elim_decode_input g v def.(dtype) E tuple i
        mib.(ind_npars) nuniform arguments in
      let uniform := firstn nuniform (Constructor.elim_tuple_arguments def.(dtype) tuple) in
      params ≡ uniform ++ Constructor.elim_parameters input ∧
      indices ≡ Constructor.elim_indices input ∧
      value ≡ Constructor.elim_scrutinee input
    | _, _ => FalseS
    end
  | _ => FalseS
  end.

(** The case decoder reads the constructor telescope in de Bruijn order,
    including the values of local definitions. *)
Local Definition constructor_branch_assignment_agrees g v u kn mib i k ctor
    params fields value : SProp :=
  g.(g_branch) (mkInd kn i) k u v params value ≡
  map (tenv g (subst_instance_valuation u v) (ctel ctor)
    (penv g (subst_instance_valuation u v) mib params) fields)
    (seq 0 #|ctor.(cstr_args)|).

Local Lemma branch_constructor_declaration_value g v u kn mib i k ctor
    params fields value (E : nat -> ZFSet) position :
  constructor_branch_assignment_agrees g v u kn mib i k ctor params fields value ->
  position < #|ctor.(cstr_args)| ->
  ctx_env #|ctor.(cstr_args)| (g.(g_branch) (mkInd kn i) k u v params value) E position ≡
  tenv g (subst_instance_valuation u v) (ctel ctor)
    (penv g (subst_instance_valuation u v) mib params) fields position.
Proof.
  intros agrees bound. unfold ctx_env.
  rewrite (proj2 (Nat.ltb_lt _ _) bound).
  unfold constructor_branch_assignment_agrees in agrees.
  refine (trans (fequal (fun xs => nth position xs ∅) agrees) _).
  have selected : nth_error
      (map (tenv g (subst_instance_valuation u v) (ctel ctor)
        (penv g (subst_instance_valuation u v) mib params) fields)
        (seq 0 #|ctor.(cstr_args)|)) position =
    Some (tenv g (subst_instance_valuation u v) (ctel ctor)
      (penv g (subst_instance_valuation u v) mib params) fields position).
  { rewrite nth_error_map nth_error_seq.
    now rewrite (proj2 (Nat.ltb_lt _ _) bound). }
  rewrite (nth_error_nth _ _ _ selected). reflexivity.
Qed.

(** The local semantic laws for one generated method application. *)
Definition constructor_step_evidence
    (g : genv) (v : valuation) (E : nat -> ZFSet) (mfix : mfixpoint) (i : nat)
    (def : BasicAst.def sort term) (kn : kername) (mib : mutual_inductive_body)
    (u : Instance.t) (s : sort) (tuple : ZFSet) (ctor : constructor_body) (k : nat)
    (actual : branch term) (descriptor : eliminator_branch) (params field_values : list ZFSet)
    (decoded_scrutinee : ZFSet) : Type :=
  let fixed_count := (count_uniform_parameters kn mib + #|mib.(ind_bodies)| +
    #|PCUICEliminators.constructors mib|)%nat in
  let fixed := firstn fixed_count (Constructor.elim_tuple_arguments def.(dtype) tuple) in
  let call_tuple := raw_recursive_call_tuple fixed in
  let field_assignments := g.(g_branch) (mkInd kn i) k u v params decoded_scrutinee in
  let raw_fields := field_values in
  let graph_opened := Entry.elim_entry_environment g v def.(dbody)
    (ctx_env #|mfix| [] E) tuple in
  let graph_branch := ctx_env descriptor.(elim_branch_depth) field_assignments graph_opened in
  let target j args := interp g v (denv g v (fdty mfix j) E args) (dconcl (fdty mfix j)) in
  let reads := raw_constructor_reads g v u kn mib ctor params raw_fields descriptor in
  let step recur := raw_constructor_step g v u kn mib ctor params raw_fields s graph_branch descriptor
    (fun input => recur (call_tuple input)) in
  Box (
    (forall input, reads input ->
      let child := call_tuple input in
      if child.1 <? #|mfix| then child.2 ∈ dsetp_spine g v (fdty mfix child.1) E else FalseS) ∧
    (forall recur : nat * ZFSet -> ZFSet,
      (forall input, reads input -> recur (call_tuple input) ∈ target (call_tuple input).1 (call_tuple input).2) ->
      step recur ∈ target i tuple ∧
      (Sort.is_propositional s = false ->
        forall candidate : nat * ZFSet -> ZFSet,
        (forall input, reads input -> candidate (call_tuple input) ≡ recur (call_tuple input)) ->
        let recursive_values := Graph.eliminator_values g v E mfix (fun j args => candidate (j, args)) in
        let actual_opened := Entry.elim_entry_environment g v def.(dbody)
          (ctx_env #|mfix| (List.rev recursive_values) E) tuple in
        step recur ≡ interp g v (ctx_env #|actual.(bcontext)| field_assignments actual_opened) actual.(bbody)))).

(* A case must occur at the result of the declared telescope. *)
Local Fixpoint case_at_declared_result (ty body : term) : bool :=
  match ty, body with
  | tProd _ _ _ _ B, tLambda _ _ _ _ _ b
  | tLetIn _ _ _ _ B _, tLetIn _ _ _ _ b _ => case_at_declared_result B b
  | tProd _ _ _ _ _, _ | tLetIn _ _ _ _ _ _, _ => false
  | _, tCase _ _ _ _ => true
  | _, _ => false
  end.

Local Fixpoint informative_result_path (ty : term) : bool :=
  match ty with
  | tProd _ _ sB _ B => negb (Sort.is_propositional sB) && informative_result_path B
  | tLetIn _ _ _ _ B _ => informative_result_path B
  | _ => true
  end.

Local Lemma informative_result_path_model_view ty :
  informative_result_path (eliminator_type_model_view ty) = informative_result_path ty.
Proof.
  induction ty; cbn [eliminator_type_model_view model_sort_view informative_result_path];
    try reflexivity.
  - rw IHty2. destruct sB; reflexivity.
  - exact IHty3.
Qed.

Local Lemma informative_result_path_products (ctx : context) s result :
  Sort.is_propositional s = false ->
  informative_result_path result = true ->
  informative_result_path (it_mkProd_or_LetIn ctx s result) = true.
Proof.
  induction ctx as [|[na [value|] A sd] ctx IH] in s, result |- *; intros informative path;
    [exact path| |].
  - rw it_mkProd_or_LetIn_cons. apply IH; assumption.
  - rw it_mkProd_or_LetIn_cons. apply IH.
    + destruct s, sd; try discriminate informative; reflexivity.
    + cbn [mkProd_or_LetIn decl_body decl_name decl_type decl_sort informative_result_path].
      now rw informative.
Qed.

Local Lemma generated_informative_result_path kn mib u s defs i def :
  Gen.gen_elim_block mib kn u s = Some defs ->
  nth_error defs i = Some def ->
  Sort.is_propositional s = false ->
  informative_result_path def.(dtype) = true.
Proof.
  intros generated chosen informative.
  destruct (StructuralTelescope.generated_eliminator_structural_entry
    _ _ _ _ _ _ _ generated chosen)
    as (component & uniform & nonuniform & methods & result & _ & _ & _ & _ & _ & _ & _ & value & made & -> & closed).
  rw closed. apply informative_result_path_products; [exact informative|].
  pose proof (make_pred_isApp _ _ _ _ _ _ made) as is_app.
  destruct value as [result ty sort]. cbn in is_app |- *.
  now destruct result; try discriminate is_app.
Qed.

Local Lemma informative_product_telescope (ctx : context) s :
  Sort.is_propositional s = false ->
  Sort.is_propositional (it_sort_of_prod ctx s) = false.
Proof.
  induction ctx as [|[na [value|] A sd] ctx IH] in s |- *; intros informative;
    cbn [it_sort_of_prod fold_left sort_of_prod_or_LetIn decl_body decl_sort].
  - exact informative.
  - exact (IH _ informative).
  - apply IH. destruct s, sd; try discriminate informative; reflexivity.
Qed.

Local Lemma informative_app_spine_tel (ctx : context) s result values args :
  Sort.is_propositional s = false ->
  forallb (fun a => negb (Sort.is_propositional a.(aa_scod)))
    (app_spine_tel ctx s result values args) = true.
Proof.
  induction ctx as [|[na [value|] A sd] ctx IH] in values, args |- *;
    intros informative; cbn [app_spine_tel decl_body].
  - reflexivity.
  - now apply IH.
  - destruct args as [|arg args]; [reflexivity|].
    cbn [forallb aa_scod]. rw (informative_product_telescope _ _ informative).
    now apply IH.
Qed.

Local Lemma projected_application_codomain_flags t :
  map (fun a => Sort.is_propositional a.(aa_scod)) (snd (decompose_app (model_sort_view t))) =
  map (fun a => Sort.is_propositional a.(aa_scod)) (snd (decompose_app t)).
Proof.
  unfold decompose_app.
  enough (flags : forall term acc acc',
    map (fun a => Sort.is_propositional a.(aa_scod)) acc =
      map (fun a => Sort.is_propositional a.(aa_scod)) acc' ->
    map (fun a => Sort.is_propositional a.(aa_scod)) (snd (decompose_app_rec (model_sort_view term) acc)) =
    map (fun a => Sort.is_propositional a.(aa_scod)) (snd (decompose_app_rec term acc'))).
  { apply flags. reflexivity. }
  clear t. induction term; intros acc acc' tail;
    cbn [model_sort_view decompose_app_rec snd]; try exact tail.
  apply IHterm3. cbn [map aa_scod]. destruct sB; now rw tail.
Qed.

Local Lemma projected_motive_application_flags t :
  forallb (fun a => negb (Sort.is_propositional a.(aa_scod)))
    (snd (decompose_app (model_sort_view t))) =
  forallb (fun a => negb (Sort.is_propositional a.(aa_scod)))
    (snd (decompose_app t)).
Proof.
  pose proof (f_equal (forallb negb) (projected_application_codomain_flags t)) as flags.
  now rw !forallb_map in flags.
Qed.

Local Lemma projected_recursive_hypothesis_flags argument :
  informative_recursive_hypothesis (model_sort_view argument) = informative_recursive_hypothesis argument.
Proof.
  induction argument; cbn [model_sort_view informative_recursive_hypothesis]; try reflexivity.
  - rw IHargument3. destruct sB; reflexivity.
  - exact IHargument3.
  - exact (projected_motive_application_flags (tApp na sA sB argument1 argument2 argument3 argument4)).
Qed.

Local Lemma projected_method_operand_flags t :
  forallb informative_recursive_hypothesis (map aa_arg (snd (decompose_app (model_sort_view t)))) =
  forallb informative_recursive_hypothesis (map aa_arg (snd (decompose_app t))).
Proof.
  unfold decompose_app.
  enough (flags : forall term acc acc',
    forallb informative_recursive_hypothesis (map aa_arg acc) =
      forallb informative_recursive_hypothesis (map aa_arg acc') ->
    forallb informative_recursive_hypothesis (map aa_arg (snd (decompose_app_rec (model_sort_view term) acc))) =
    forallb informative_recursive_hypothesis (map aa_arg (snd (decompose_app_rec term acc')))).
  { apply flags. reflexivity. }
  clear t. induction term; intros acc acc' tail;
    cbn [model_sort_view decompose_app_rec snd]; try exact tail.
  apply IHterm3. cbn [map forallb aa_arg]. now rw projected_recursive_hypothesis_flags tail.
Qed.

(** Applications keep the operand views in their original order. *)
Local Lemma projected_application_arguments t :
  map aa_arg (snd (decompose_app (model_sort_view t))) =
  map model_sort_view (map aa_arg (snd (decompose_app t))).
Proof.
  unfold decompose_app.
  enough (arguments : forall term acc acc',
    map aa_arg acc = map model_sort_view (map aa_arg acc') ->
    map aa_arg (snd (decompose_app_rec (model_sort_view term) acc)) =
      map model_sort_view (map aa_arg (snd (decompose_app_rec term acc')))).
  { apply arguments. reflexivity. }
  clear t. induction term; intros acc acc' tail;
    cbn [model_sort_view decompose_app_rec snd]; try exact tail.
  apply IHterm3. cbn [map aa_arg]. now rw tail.
Qed.

Local Lemma peel_model_sort_view body :
  let '(locals, core) := peel_eliminator_hypothesis body in
  let '(projected_locals, projected_core) := peel_eliminator_hypothesis (model_sort_view body) in
  map SortView.projected_declaration projected_locals = map SortView.declaration_sort_view locals ×
  projected_core = model_sort_view core.
Proof.
  induction body; cbn [peel_eliminator_hypothesis model_sort_view]; try (split; reflexivity).
  all: destruct (peel_eliminator_hypothesis body3) as [locals core];
    destruct (peel_eliminator_hypothesis (model_sort_view body3)) as [projected_locals projected_core];
    destruct IHbody3 as [local_views core_view]; split; [now rw !map_app local_views|exact core_view].
Qed.

Local Lemma equal_hypothesis_model_views v body raw locals core raw_locals raw_core :
  peel_eliminator_hypothesis body = (locals, core) ->
  peel_eliminator_hypothesis raw = (raw_locals, raw_core) ->
  model_sort_view body = model_sort_view raw ->
  map (SortView.decl_model_view v) locals = map (SortView.decl_model_view v) raw_locals ×
  model_sort_view core = model_sort_view raw_core.
Proof.
  intros opened raw_opened same.
  pose proof (peel_model_sort_view body) as left.
  pose proof (peel_model_sort_view raw) as right.
  rw opened same in left. rw raw_opened in right.
  destruct (peel_eliminator_hypothesis (model_sort_view raw)) as [tel term].
  destruct left as [locals_view core_view], right as [raw_locals_view raw_core_view].
  split; [apply SortView.equal_declaration_sort_views|].
  - exact (eq_trans (eq_sym locals_view) raw_locals_view).
  - exact (eq_trans (eq_sym core_view) raw_core_view).
Qed.

Local Lemma equal_application_argument_sort_views h h' spine spine' :
  model_sort_view (mkApps (tRel h) spine) = model_sort_view (mkApps (tRel h') spine') ->
  map (fun a => model_sort_view a.(aa_arg)) spine = map (fun a => model_sort_view a.(aa_arg)) spine'.
Proof.
  intros same.
  pose proof (projected_application_arguments (mkApps (tRel h) spine)) as left.
  pose proof (projected_application_arguments (mkApps (tRel h') spine')) as right.
  rw same in left. rw decompose_app_mkApps //= map_map in left.
  rw decompose_app_mkApps //= map_map in right.
  exact (eq_trans (eq_sym left) right).
Qed.

Local Lemma projected_application_head t :
  fst (decompose_app (model_sort_view t)) = model_sort_view (fst (decompose_app t)).
Proof.
  unfold decompose_app.
  enough (heads : forall term acc acc',
    fst (decompose_app_rec (model_sort_view term) acc) =
    model_sort_view (fst (decompose_app_rec term acc'))).
  { apply heads. }
  clear t. induction term; intros acc acc';
    cbn [model_sort_view decompose_app_rec fst]; try reflexivity.
  apply IHterm3.
Qed.

Local Lemma projected_relative_application_head h h' spine spine' :
  model_sort_view (mkApps (tRel h) spine) = model_sort_view (mkApps (tRel h') spine') -> h = h'.
Proof.
  intros equal.
  pose proof (f_equal (fun t => fst (decompose_app t)) equal) as heads.
  cbn beta in heads.
  rw !projected_application_head !decompose_app_mkApps //= in heads.
  now injection heads.
Qed.

(** Transport the method IH's terminal application from its raw generation.
    Its last argument is the constructor field applied to the local arguments. *)
Local Lemma checked_hypothesis_terminal_annotations v method raw_method local_field raw_local_field
    spine raw_spine field_spine raw_field_spine varying indices raw_varying raw_indices :
  model_sort_view (mkApps (tRel method) spine) = model_sort_view (mkApps (tRel raw_method) raw_spine) ->
  map aa_arg spine = varying ++ indices ++ [mkApps (tRel local_field) field_spine] ->
  map aa_arg raw_spine = raw_varying ++ raw_indices ++ [mkApps (tRel raw_local_field) raw_field_spine] ->
  #|varying| = #|raw_varying| ->
  forallb (fun a => negb (Sort.is_propositional a.(aa_scod))) raw_spine = true ->
  forallb (fun a => negb (Sort.is_propositional a.(aa_scod))) spine = true /\
  map (SortView.model_view v) varying = map (SortView.model_view v) raw_varying /\
  map (SortView.model_view v) indices = map (SortView.model_view v) raw_indices /\
  map (fun a => Sort.is_propositional a.(aa_scod)) field_spine =
    map (fun a => Sort.is_propositional a.(aa_scod)) raw_field_spine.
Proof.
  intros equal args raw_args varying_width raw_flags.
  split.
  { pose proof (projected_motive_application_flags (mkApps (tRel method) spine)) as transferred.
    rw equal projected_motive_application_flags !decompose_app_mkApps //= raw_flags in transferred.
    symmetry. exact transferred. }
  have arguments := equal_application_argument_sort_views _ _ _ _ equal.
  rw -(map_map aa_arg model_sort_view spine) -(map_map aa_arg model_sort_view raw_spine)
    args raw_args !map_app in arguments.
  cbn [map] in arguments. rw !app_assoc in arguments.
  have fields := f_equal (fun xs => last xs (tSort sProp)) arguments.
  cbn beta in fields. rw !last_last in fields.
  have field_flags := f_equal (fun t => map (fun a => Sort.is_propositional a.(aa_scod))
    (snd (decompose_app t))) fields.
  cbn beta in field_flags.
  rw !projected_application_codomain_flags !decompose_app_mkApps //= in field_flags.
  rw fields in arguments. apply app_inv_tail in arguments.
  have projected_varying_width : #|map model_sort_view varying| = #|map model_sort_view raw_varying|.
  { now rw !length_map. }
  assert (split_at_width : forall left left' right right' : list term,
    #|left| = #|left'| -> left ++ right = left' ++ right' -> left = left' /\ right = right').
  { induction left as [|a left IH]; intros [|a' left'] right right' width combined;
      cbn in width, combined |- *; try discriminate.
    - now split.
    - injection width as width. injection combined as <- combined.
      destruct (IH _ _ _ width combined) as [-> ->]. now split. }
  destruct (split_at_width _ _ _ _ projected_varying_width arguments) as [prefix suffix].
  have evaluate : forall left right, map model_sort_view left = map model_sort_view right ->
      map (SortView.model_view v) left = map (SortView.model_view v) right.
  { intros left right same.
    apply (f_equal (map (SortView.model_view v))) in same.
    rw !map_map !(map_ext _ _ _ (SortView.model_view_of_sort_view v)) in same.
    exact same. }
  exact (conj (evaluate _ _ prefix) (conj (evaluate _ _ suffix) field_flags)).
Qed.

Local Lemma peel_relative_application h spine :
  peel_eliminator_hypothesis (mkApps (tRel h) spine) = ([], mkApps (tRel h) spine).
Proof.
  destruct spine using rev_ind; [reflexivity|].
  now rw mkApps_app.
Qed.

Local Lemma projected_branch_body body k depth branch :
  elim_branch_at body k = Some (depth, branch) ->
  nth_error (eliminator_body_model_view body).2 k = Some (model_sort_view branch.(bbody)).
Proof.
  induction body in depth, branch |- *; cbn [elim_branch_at eliminator_body_model_view]; try discriminate.
  - destruct (elim_branch_at body3 k) as [[n br]|] eqn:selected; [|discriminate].
    intros [= _ <-]. now apply (IHbody3 n br).
  - destruct (elim_branch_at body3 k) as [[n br]|] eqn:selected; [|discriminate].
    intros [= _ <-]. specialize (IHbody3 n br eq_refl).
    now destruct (eliminator_body_model_view body3).
  - destruct (nth_error brs k) as [br|] eqn:selected; [|discriminate].
    intros [= _ <-]. cbn [snd]. now rw nth_error_map selected.
Qed.

Local Lemma checked_branch_application_flags kn mib u s raw i raw_def idecl k ctor
    (def : BasicAst.def sort term) depth branch method spine :
  gen_elim_block mib kn u s = Some raw ->
  nth_error raw i = Some raw_def ->
  nth_error mib.(ind_bodies) i = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  eliminator_body_model_view def.(dbody) = eliminator_body_model_view raw_def.(dbody) ->
  elim_branch_at def.(dbody) k = Some (depth, branch) ->
  branch.(bbody) = mkApps (tRel method) spine ->
  Sort.is_propositional s = false ->
  forallb (fun a => negb (Sort.is_propositional a.(aa_scod))) spine = true ×
  forallb informative_recursive_hypothesis (map aa_arg spine) = true.
Proof.
  intros generated chosen selected ctor_at projected actual_at applied informative.
  destruct (BranchDescriptors.elim_generated_closed_method_arguments_with_origins
    _ _ _ _ _ _ _ _ _ _ generated chosen selected ctor_at)
    as (raw_depth & raw_branch & raw_spine & raw_at & raw_call & _ & flags & raw_operands & _ & _).
  pose proof (projected_branch_body _ _ _ _ actual_at) as actual.
  pose proof (projected_branch_body _ _ _ _ raw_at) as canonical.
  rw projected canonical in actual. injection actual as same.
  assert (raw_flags : forallb (fun a => negb (Sort.is_propositional a.(aa_scod))) raw_spine = true).
  { apply forallb_forall. intros a inside.
    now rw (proj1 (Forall_forall _ _) flags a inside) informative. }
  pose proof (projected_motive_application_flags branch.(bbody)) as transferred.
  pose proof (projected_method_operand_flags branch.(bbody)) as operands.
  rw -same projected_motive_application_flags applied raw_call in transferred.
  rw -same projected_method_operand_flags applied raw_call in operands.
  rw !decompose_app_mkApps //= raw_flags in transferred.
  rw !decompose_app_mkApps //= (raw_operands informative) in operands.
  exact (eq_sym transferred, eq_sym operands).
Qed.

(** The model and the generator strip the same product and let binders. *)
Local Lemma dconcl_of_decompose_prod ty sd telescope result rs :
  decompose_prod_decls ty sd = (telescope, result, rs) ->
  dconcl ty = result.
Proof.
  induction ty in sd, telescope, result, rs |- *;
    cbn [decompose_prod_decls dconcl]; try congruence.
  - destruct (decompose_prod_decls ty2 sB) as [[ctx head] last] eqn:body.
    intros [= <- <- <-]. exact (IHty2 _ _ _ _ body).
  - destruct (decompose_prod_decls ty3 sd) as [[ctx head] last] eqn:body.
    intros [= <- <- <-]. exact (IHty3 _ _ _ _ body).
Qed.

Local Lemma generated_motive_application_flags kn mib u s defs i def T head rs :
  Gen.gen_elim_block mib kn u s = Some defs ->
  nth_error defs i = Some def ->
  Gen.decompose_prod_decls def.(dtype) def.(dsort) = (T, head, rs) ->
  forallb (fun a => negb (Sort.is_propositional a.(aa_scod))) (snd (decompose_app head)) = true.
Proof.
  intros generated chosen decomposed.
  destruct (StructuralTelescope.generated_eliminator_structural_entry
    _ _ _ _ _ _ _ generated chosen)
    as (component & uniform & nonuniform & methods & result & found & _ & _ & _ & type_view & _ &
        _ & value & made & -> & _).
  rw decomposed in type_view. injection type_view as _ -> _.
  pose proof (BodyTyping.Instantiation.return_expression_spine kn u mib s uniform nonuniform
    methods i component value found made) as applied.
  rw applied decompose_app_mkApps //.
  cbn [snd]. unfold app_spine. apply informative_app_spine_tel.
  destruct s; reflexivity.
Qed.

Local Lemma exposes_informative_case_from_telescope ty body :
  case_at_declared_result ty body ->
  informative_result_path ty ->
  Entry.exposes_informative_case ty body.
Proof.
  induction ty in body |- *; destruct body;
    cbn [case_at_declared_result informative_result_path Entry.exposes_informative_case];
    try discriminate; try reflexivity.
  - intros shape path. apply andb_prop in path as [head tail].
    rw head. now apply IHty2.
  - apply IHty3.
Qed.

Local Lemma case_at_declared_result_from_lengths ty sd body Δ ci p c brs T result sr :
  elim_body_prefix body Δ (tCase ci p c brs) ->
  eliminator_entry_aligned ty body ->
  decompose_prod_decls ty sd = (T, result, sr) ->
  #|Δ| = #|T| ->
  case_at_declared_result ty body.
Proof.
  intros prefix.
  induction prefix in ty, sd, T, result, sr |- *; destruct ty;
    cbn [eliminator_entry_aligned case_at_declared_result decompose_prod_decls];
    try discriminate; try reflexivity.
  all: match goal with
    | |- context [decompose_prod_decls ?tail ?sort] =>
      destruct (decompose_prod_decls tail sort) as [[ctx head] last] eqn:decomposed
    end;
    intros aligned [= <- <- <-] size;
    rewrite !length_app in size; cbn in size.
  all: try lia.
  all: eapply IHprefix; [exact aligned|exact decomposed|lia].
Qed.

Local Lemma accepted_case_at_declared_result {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) (Γ : context) (g : genv) (v : valuation)
    (E : nat -> ZFSet) (mfix : mfixpoint) (i : nat)
    (def : BasicAst.def sort term)
    (kn : kername) (mib : mutual_inductive_body)
    (idecl : one_inductive_body) (u : Instance.t) (s : sort)
    (canonical : mfixpoint) (canonical_def : BasicAst.def sort term)
    (Δ : context) (ci : case_info) (p : predicate term) (scrutinee : term)
    (branches : list (branch term)) :
  wf (gc := elim_guard_checker) Σ.1 ->
  Graph.fix_prems (gc := elim_guard_checker) Σ g Γ mfix ->
  genv_ok g ->
  Raw.Constructor.Pos.inductive_environment Raw.Constructor.Pure.current_inductive_operations Σ.1 g ->
  satisfies v (global_ext_constraints Σ) ->
  sat_ctx g v E Γ ->
  nth_error mfix i = Some def ->
  declared_inductive Σ.1 (mkInd kn i) mib idecl ->
  PCUICEliminators.gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton canonical_def.(dtype)) ->
  nl (annotation_skeleton def.(dbody)) = nl (annotation_skeleton canonical_def.(dbody)) ->
  elim_body_prefix def.(dbody) Δ (tCase ci p scrutinee branches) ->
  ci.(ci_ind) = mkInd kn i ->
  p.(puinst) = u ->
  case_at_declared_result def.(dtype) def.(dbody).
Proof.
  intros _ _ _ _ _ _ _ _ generated canonical_at retained_type retained_body opened _ _.
  have aligned := generated_eliminator_entry_aligned _ _ _ _ _ _ _ generated canonical_at.
  assert (actual_aligned : eliminator_entry_aligned def.(dtype) def.(dbody)).
  { rw -eliminator_entry_aligned_retained retained_type retained_body
      eliminator_entry_aligned_retained. exact aligned. }
  destruct (StructuralTelescope.generated_eliminator_structural_telescope
    _ _ _ _ _ _ _ generated canonical_at)
    as (component & uniform & nonuniform & methods & result & at_component &
        params & _ & method_count & canonical_type).
  destruct (CaseCoordinates.actual_eliminator_case_coordinates_from_layout
    kn mib u s canonical i canonical_def def Δ ci p scrutinee branches
    generated canonical_at retained_body opened)
    as (body_component & body_uniform & body_nonuniform & body_methods &
        at_body_component & body_params & body_method_count & body_size & _).
  rw at_component in at_body_component. injection at_body_component as <-.
  rw params in body_params. injection body_params as <- <-.
  destruct (decompose_prod_decls def.(dtype) def.(dsort))
    as [[T actual_result] actual_sort] eqn:actual_type.
  destruct (StructuralTelescope.retained_method_telescope
    _ _ _ _ _ _ _ _ _ _ retained_type actual_type canonical_type) as [context_eq _].
  have type_size := f_equal (@length context_decl) context_eq.
  unfold nlctx, recursive_skeleton_context, map_context_su in type_size.
  rw !length_map in type_size.
  unfold GenerationLayout.body_outer in type_size.
  rw !length_app make_return_context_length make_pred_context_length in type_size.
  eapply case_at_declared_result_from_lengths; [exact opened|exact actual_aligned|exact actual_type|lia].
Qed.

(** Opening an actual branch consumes the argument list of the declared
    type. It evaluates lets from the body prefix in their displayed order. *)
Local Lemma opened_entry_telescope_environment g v body Δ core ty E tuple j :
  elim_body_prefix body Δ core ->
  eliminator_entry_aligned ty body ->
  Entry.elim_entry_environment g v body E tuple j =
  tenv g v (List.rev Δ) E (Constructor.elim_tuple_arguments ty tuple) j.
Proof.
  intro prefix.
  induction prefix in ty, E, tuple, j |- *; destruct ty;
    cbn [eliminator_entry_aligned Entry.elim_entry_environment
      Constructor.elim_tuple_arguments];
    try discriminate; try reflexivity.
  all: rewrite List.rev_app_distr; cbn [List.rev app tenv decl_body hd tl];
    exact (IHprefix _ _ _ _).
Qed.

(** Entry environments use only the values of local definitions. *)
Local Definition entry_definition_views v (ctx : context) : list (option term) :=
  map (fun d => option_map (SortView.model_view v) d.(decl_body)) ctx.

Local Lemma entry_tenv_definition_views g v T T' E E' args :
  entry_definition_views v T = entry_definition_views v T' ->
  (forall j, E j ≡ E' j) ->
  forall j, tenv g v T E args j ≡ tenv g v T' E' args j.
Proof.
  induction T as [|[na [b|] A s] T IH] in T', E, E', args |- *;
    destruct T' as [|[na' [b'|] A' s'] T'];
    cbn [entry_definition_views map decl_body tsat tenv option_map]; try discriminate.
  - intros _ env. exact env.
  - intros [= body tail] env.
    apply IH; [exact tail|].
    apply scons_ext; [eapply SortView.interp_model_view_ext|]; eassumption.
  - intros [= tail] env.
    apply IH; [exact tail|].
    apply scons_ext; [reflexivity|exact env].
Qed.

Local Lemma opened_entry_declared_values g v body Δ core ty sd T head r Eb Et inputs nfix :
  elim_body_prefix body Δ core ->
  eliminator_entry_aligned ty body ->
  decompose_prod_decls ty sd = (T, head, r) ->
  inputs ∈ dsetp_spine g v ty Et ->
  entry_definition_views v (List.rev Δ) =
    entry_definition_views v (List.rev (lift_context nfix 0 T)) ->
  (forall j, Eb (nfix + j) ≡ Et j) ->
  forall j, j < #|T| ->
    Entry.elim_entry_environment g v body Eb inputs j ≡ denv g v ty Et inputs j.
Proof.
  intros prefix aligned telescope fit views env j inside.
  rewrite (opened_entry_telescope_environment _ _ _ _ _ _ _ _ _ prefix aligned).
  refine (trans (entry_tenv_definition_views _ _ _ _ _ _ _ views (fun k => eqS_refl _) j) _).
  refine (trans (tenv_lift_context _ _ _ _ _ _ _ _ inside) _).
  refine (trans (tenv_ext _ _ _ _ _ _ ltac:(intro k; cbn; apply env) j) _).
  destruct (Constructor.elim_tuple_arguments_fit _ _ _ _ _ _ _ _ _ telescope fit)
    as [_ [_ values]].
  exact (values j).
Qed.

Local Definition recursive_hypothesis_sort_constraints
    (spine : list app_annot) (descriptor : eliminator_branch) : Prop :=
  forall position argument source_position locals component varying indices scrutinee,
    nth_error (map aa_arg spine) position = Some argument ->
    nth_error descriptor.(elim_method_arguments) position =
      Some (MethodHypothesis source_position locals component varying indices scrutinee) ->
    informative_recursive_hypothesis argument = true.

(** Compare the remaining sort annotations after establishing the
    syntactic layout of the uniform and varying arguments. *)
Local Definition callee_telescope_sort_constraints v kn mib u j child_idecl
    uniform nonuniform telescope : Type :=
  let extra := (#|mib.(ind_bodies)| + #|constructors mib|)%nat in
    let cut := S (#|nonuniform| + #|get_indices u child_idecl|) in
    let actual_uniform := skipn extra (skipn cut telescope) in
    let actual_return := firstn cut telescope in
    let raw_return := make_return_context kn u j child_idecl uniform nonuniform extra in
    (nlctx (recursive_skeleton_context actual_uniform) = nlctx (recursive_skeleton_context uniform) ->
      map (SortView.decl_model_view v) (List.rev uniform) =
      map (SortView.decl_model_view v) (List.rev actual_uniform)) ×
    (nlctx (recursive_skeleton_context actual_return) = nlctx (recursive_skeleton_context raw_return) ->
      map (SortView.decl_model_view v) (List.rev (tl raw_return)) =
      map (SortView.decl_model_view v) (List.rev (tl actual_return))).

(** Record the application codomain flags in the order the native
    telescope consumes arguments. Local definitions consume no argument. *)
Local Fixpoint field_telescope_application_flags (ty : term) : list bool :=
  match ty with
  | tProd _ _ sort _ body =>
      Sort.is_propositional sort :: field_telescope_application_flags body
  | tLetIn _ _ _ _ body _ => field_telescope_application_flags body
  | _ => []
  end.

Local Lemma field_telescope_application_flags_lift ty n k :
  field_telescope_application_flags (lift n k ty) = field_telescope_application_flags ty.
Proof.
  induction ty in k |- *; cbn [lift field_telescope_application_flags]; try reflexivity.
  - now rw IHty2.
  - exact (IHty3 _).
Qed.

Local Lemma field_telescope_application_flags_instance ty u :
  field_telescope_application_flags (subst_instance u ty) = field_telescope_application_flags ty.
Proof.
  induction ty; cbn [subst_instance subst_instance_constr field_telescope_application_flags]; try reflexivity.
  - change (Sort.is_propositional (subst_instance_sort u sB) ::
      field_telescope_application_flags (subst_instance u ty2) =
      Sort.is_propositional sB :: field_telescope_application_flags ty2).
    rw IHty2. now destruct sB.
  - exact IHty3.
Qed.

Local Lemma apply_source_type_codomain_flags ty s head values args out :
  apply_source_type ty s head values args = Some out ->
  ∑ spine, out.(generated_value) = mkApps head spine ×
    map (fun a => Sort.is_propositional a.(aa_scod)) spine = field_telescope_application_flags ty.
Proof.
  induction ty in s, head, values, args |- *; cbn [apply_source_type field_telescope_application_flags];
    try solve [destruct args; [intros [= <-]; now exists []|discriminate]].
  - destruct args as [|arg args]; [discriminate|].
    intros generated.
    destruct (IHty2 _ _ _ _ generated) as [spine [made flags]].
    exists (mk_app_annot na sA sB (subst values 0 ty1) (subst values 1 ty2) arg :: spine).
    split; [exact made|]. cbn [map aa_scod]. now rw flags.
  - apply IHty3.
Qed.

Local Lemma generated_field_application_flags u (ctor : constructor_body) varying indices extra Γ locals q field args out :
  let fields := lift_context (S indices) 0 (lift_context extra varying (get_args u ctor).1) in
  nth_error ctor.(cstr_args) q = Some field ->
  apply_source_rel (locals ++ (fields ++ Γ)) (q + #|locals|) args = Some out ->
  ∑ spine, out.(generated_value) = mkApps (tRel (q + #|locals|)) spine ×
    map (fun a => Sort.is_propositional a.(aa_scod)) spine =
    field_telescope_application_flags field.(decl_type).
Proof.
  cbn beta zeta. intros field_at applied.
  pose (fields := lift_context (S indices) 0 (lift_context extra varying (get_args u ctor).1)).
  fold fields in applied.
  assert (lifted_at : ∑ lifted,
    nth_error fields q = Some lifted ×
    field_telescope_application_flags lifted.(decl_type) = field_telescope_application_flags field.(decl_type)).
  { unfold fields, get_args. cbn [fst].
    rw !nth_error_lift_context lift_context_length subst_instance_length.
    change (nth_error (subst_instance u ctor.(cstr_args)) q) with
      (nth_error (map (subst_instance u) ctor.(cstr_args)) q).
    rw nth_error_map field_at. cbn [option_map].
    eexists. split; [reflexivity|].
    cbn [map_decl decl_type].
    rw !field_telescope_application_flags_lift field_telescope_application_flags_instance.
    now destruct field. }
  destruct lifted_at as [lifted [lifted_at flags]].
  assert (lookup : nth_error (locals ++ (fields ++ Γ)) (q + #|locals|) = Some lifted).
  { rewrite (Nat.add_comm q) (nth_error_app_ge locals _ _ (Nat.le_add_r _ _)).
    replace (#|locals| + q - #|locals|)%nat with q by lia.
    exact (eq_trans (nth_error_app_lt fields Γ q (nth_error_Some_length lifted_at)) lifted_at). }
  unfold apply_source_rel in applied. rw lookup in applied.
  destruct (apply_source_type_codomain_flags _ _ _ _ _ _ applied) as [spine [made copied]].
  exists spine. split; [exact made|].
  now rw copied field_telescope_application_flags_lift flags.
Qed.

Local Lemma elim_field_lifting_skeleton kn mib u idecl :
  elim_field_lifting kn (guard_block_skeleton mib) u (guard_inductive_skeleton idecl) =
  elim_field_lifting kn mib u idecl.
Proof.
  unfold elim_field_lifting.
  rw count_uniform_parameters_skeleton PCUICFixElimGuardEliminators.Regeneration.get_params_sep_skeleton.
  destruct (get_params_sep (count_uniform_parameters kn mib) mib u) as [uniform nonuniform].
  cbn beta iota zeta.
  rw PCUICFixElimGuardEliminators.Regeneration.get_indices_skeleton
    !PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_length
    PCUICFixElimGuardEliminators.Regeneration.context_arguments_skeleton
    StructuralTelescope.constructors_skeleton_count.
  cbn [guard_block_skeleton ind_bodies]. now rw length_map.
Qed.

Local Lemma elim_outer_kinds_skeleton kn mib u :
  elim_outer_kinds kn (guard_block_skeleton mib) u = elim_outer_kinds kn mib u.
Proof.
  unfold elim_outer_kinds.
  rw count_uniform_parameters_skeleton PCUICFixElimGuardEliminators.Regeneration.get_params_sep_skeleton
    StructuralTelescope.constructors_skeleton_count.
  destruct (get_params_sep (count_uniform_parameters kn mib) mib u) as [uniform nonuniform].
  cbn [fst guard_block_skeleton ind_bodies]. rw length_map.
  f_equal. unfold elim_binder_kinds, recursive_skeleton_context, map_context_su.
  rw map_map. apply map_ext. now intros [na [value|] ty s].
Qed.

Local Lemma elim_binder_kinds_argument_count (left right : context) n m :
  elim_binder_kinds left = elim_binder_kinds right ->
  #|context_arguments left n| = #|context_arguments right m|.
Proof.
  intros equal.
  have same := f_equal (@length term) (elim_context_arguments_from_kinds left right n equal).
  now rw !context_arguments_length in same |- *.
Qed.

(** Compare the annotations the model reads on one selected recursive
    argument. The binder and argument comparisons take the retained
    syntax equalities from the generator trace as premises. *)
Local Definition recursive_field_annotation_constraints (v : valuation) ctor kn outer nfix depth lifting
    argument
    (view : actual_eliminator_argument outer nfix depth
      (guard_constructor_skeleton ctor).(cstr_args) kn lifting argument) : Prop.
Proof.
  destruct view as [q bound|
    argument locals core component fixed varying structural q open_locals open_args
      field_spine in_block in_scope raw_field peeled
      locals_count core_eq fixed_exact structural_eq field_exact locals_exact varying_exact].
  - exact True.
  - refine (forall (field : context_decl) native_locals instance head_args result_sort,
      nth_error ctor.(cstr_args) q = Some field ->
      decompose_prod_decls field.(decl_type) field.(decl_sort) =
        (native_locals, tInd (mkInd kn component) instance head_args, result_sort) ->
      let raw_width := #|ctor.(cstr_args)| in
      let branch_locals := lift_raw_recursive_locals lifting raw_width q native_locals in
      let branch_varying := skipn lifting.(field_uniform_arguments)
        (lift_raw_recursive_args lifting raw_width q #|native_locals| head_args) in
      map (fun annot => Sort.is_propositional annot.(aa_scod)) field_spine =
        field_telescope_application_flags field.(decl_type) /\
      (map retained_hypothesis_decl locals = map retained_hypothesis_decl branch_locals ->
        map (SortView.decl_model_view v) locals = map (SortView.decl_model_view v) branch_locals) /\
      (map (fun annot => nl (annotation_skeleton annot.(aa_arg))) varying =
          map (fun t => nl (annotation_skeleton t)) branch_varying ->
        map (fun annot => SortView.model_view v annot.(aa_arg)) varying =
          map (SortView.model_view v) branch_varying)).
Defined.

Local Lemma projected_generated_recursive_field v kn mib u idecl (ctor : constructor_body)
    outer depth argument
    (view : actual_eliminator_argument outer #|mib.(ind_bodies)| depth
      (guard_constructor_skeleton ctor).(cstr_args) kn
      (elim_field_lifting kn (guard_block_skeleton mib) u (guard_inductive_skeleton idecl)) argument)
    raw_outer raw_depth Γ raw :
  let varying := #|(get_params_sep (count_uniform_parameters kn mib) mib u).2| in
  let fields := lift_context (S #|get_indices u idecl|) 0
    (lift_context (#|mib.(ind_bodies)| + #|constructors mib|) varying (get_args u ctor).1) in
  elim_binder_kinds outer = elim_binder_kinds raw_outer ->
  generated_method_argument kn mib (fields ++ Γ) raw_outer raw_depth ctor.(cstr_args)
    (elim_field_lifting kn mib u idecl) raw ->
  model_sort_view argument = model_sort_view raw ->
  recursive_field_annotation_constraints v ctor kn outer #|mib.(ind_bodies)| depth _ argument view.
Proof.
  cbn beta zeta. intros common_outer generated checked.
  destruct view as [position bound|argument locals core component fixed varying structural
    q open_locals open_args field_spine in_block in_scope source peeled locals_count core_eq
    fixed_args structural_eq field_args locals_eq varying_eq]; [exact I|].
  cbn [recursive_field_annotation_constraints].
  intros field native_locals native_u head_args result_sort field_at native_type.
  destruct generated as [position bound|raw_q ty sd proof bound trace native].
  - destruct (equal_hypothesis_model_views v argument (tRel position) locals core [] (tRel position)
      peeled eq_refl checked) as [_ core_sort].
    rw core_eq app_assoc mkApps_app in core_sort. cbn [mkApps model_sort_view] in core_sort.
    discriminate.
  - destruct trace as [raw_locals raw_ind raw_u raw_args raw_sort child raw_field raw_call raw_spine
        raw_exposed raw_mind child_at raw_field_applied raw_call_applied raw_core raw_arguments raw_closed].
    destruct native as (source_field & source_locals & source_u & source_args & source_sort &
      source_at & source_assumption & source_shape & lifted_locals & lifted_args).
    assert (raw_peeled : peel_eliminator_hypothesis proof = (raw_locals, raw_call.(generated_value))).
    { rw raw_closed. pose proof (peel_eliminator_hypothesis_close raw_locals raw_call.(generated_type)
        raw_call.(generated_sort) raw_call.(generated_value) [] raw_call.(generated_value)) as close.
      apply close. rw raw_core. apply peel_relative_application. }
    destruct (equal_hypothesis_model_views v _ _ _ _ _ _ peeled raw_peeled checked) as [local_views cores].
    have same_local_count := f_equal (@length _) local_views.
    rw !length_map in same_local_count.
    rw core_eq raw_core in cores.
    have operands := equal_application_argument_sort_views _ _ _ _ cores.
    rw -(map_map aa_arg model_sort_view (fixed ++ varying ++ [structural]))
      -(map_map aa_arg model_sort_view raw_spine) in operands.
    rw raw_arguments !map_app in operands. cbn [map aa_arg] in operands.
    assert (structural_projection : model_sort_view structural.(aa_arg) = model_sort_view raw_field.(generated_value)).
    { pose proof (f_equal (fun xs => last xs (tSort sProp)) operands) as last_equation.
      cbn beta in last_equation. rw !app_assoc !last_last in last_equation.
      exact last_equation. }
    destruct (generated_field_application_flags _ _ _ _ _ _ _ _ _ _ _ source_at raw_field_applied)
      as [raw_field_spine [raw_field_shape raw_field_flags]].
    pose proof structural_projection as same_source_term.
    rw structural_eq raw_field_shape in structural_projection.
    have positions := projected_relative_application_head _ _ _ _ structural_projection.
    assert (same_field : q = raw_q) by lia. subst raw_q.
    rw source_at in field_at. injection field_at as <-.
    rewrite source_shape in native_type.
    injection native_type as same_locals same_ind same_instance same_args same_sort.
    subst native_locals native_u head_args result_sort.
    split.
    + pose proof (f_equal (fun t => map (fun a => Sort.is_propositional a.(aa_scod))
        (snd (decompose_app t))) structural_projection) as flags.
      cbn beta in flags.
      rw !projected_application_codomain_flags !decompose_app_mkApps //= in flags.
      now rw flags raw_field_flags.
    + rewrite !elim_field_lifting_skeleton. split.
      * intros _. now rw -lifted_locals.
      * intros _. rw -lifted_args.
        assert (fixed_width : #|map model_sort_view (map aa_arg fixed)| =
          #|map model_sort_view
            (map (lift0 #|raw_locals|) (context_arguments raw_outer raw_depth))|).
        { rw fixed_args !length_map.
          now apply elim_binder_kinds_argument_count. }
        assert (suffix : forall left right tail tail' : list term,
          #|left| = #|right| -> left ++ tail = right ++ tail' -> tail = tail').
        { intros left right tail tail' same_width same_list.
          apply (f_equal (skipn #|left|)) in same_list.
          rw skipn_app skipn_all Nat.sub_diag /= same_width
            skipn_app skipn_all Nat.sub_diag /= in same_list.
          exact same_list. }
        pose proof (suffix _ _ _ _ fixed_width operands) as varying_operands.
        rw same_source_term in varying_operands.
        apply app_inv_tail in varying_operands.
        pose proof (f_equal (map (SortView.model_view v)) varying_operands) as evaluate.
        rw !map_map in evaluate |- *.
        have eval : forall t, SortView.model_view v (model_sort_view t) = SortView.model_view v t.
        { apply SortView.model_view_of_sort_view. }
        have eval_argument : forall a : app_annot,
          SortView.model_view v (model_sort_view a.(aa_arg)) = SortView.model_view v a.(aa_arg).
        { intros a. apply eval. }
        rw (map_ext _ _ varying eval_argument) (map_ext _ _ _ eval) in evaluate.
        exact evaluate.
Qed.

Local Lemma checked_recursive_field_annotations v kn mib u idecl (ctor : constructor_body)
    raw raw_def i k (def : BasicAst.def sort term) body_depth branch method spine outer depth position argument
    (view : actual_eliminator_argument outer #|mib.(ind_bodies)| depth
      (guard_constructor_skeleton ctor).(cstr_args) kn
      (elim_field_lifting kn (guard_block_skeleton mib) u (guard_inductive_skeleton idecl)) argument) s :
  gen_elim_block mib kn u s = Some raw ->
  nth_error raw i = Some raw_def ->
  nth_error mib.(ind_bodies) i = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  eliminator_body_model_view def.(dbody) = eliminator_body_model_view raw_def.(dbody) ->
  elim_branch_at def.(dbody) k = Some (body_depth, branch) ->
  branch.(bbody) = mkApps (tRel method) spine ->
  elim_binder_kinds outer = elim_outer_kinds kn (guard_block_skeleton mib) u ->
  nth_error (map aa_arg spine) position = Some argument ->
  recursive_field_annotation_constraints v ctor kn outer #|mib.(ind_bodies)| depth _ argument view.
Proof.
  intros generated chosen selected ctor_at projected actual_at applied outer_kinds arg_at.
  destruct (BranchDescriptors.elim_generated_closed_method_arguments_with_origins
    _ _ _ _ _ _ _ _ _ _ generated chosen selected ctor_at)
    as (raw_depth & raw_branch & raw_spine & raw_at & raw_call & _ & _ & _ & _ & classify).
  destruct (classify raw_spine eq_refl)
    as (raw_outer & raw_locals & _ & _ & [Γ raw_args] & _ & raw_kinds & _ & _).
  pose proof (projected_branch_body _ _ _ _ actual_at) as actual.
  pose proof (projected_branch_body _ _ _ _ raw_at) as canonical.
  rw projected canonical in actual. injection actual as same.
  rw applied raw_call in same.
  pose proof (equal_application_argument_sort_views _ _ _ _ same) as arguments.
  rw -(map_map aa_arg model_sort_view spine) -(map_map aa_arg model_sort_view raw_spine) in arguments.
  pose proof (f_equal (fun xs => nth_error xs position) arguments) as argument_view.
  cbn beta in argument_view.
  rw (@List.nth_error_map term term model_sort_view position (map aa_arg spine))
    (@List.nth_error_map term term model_sort_view position (map aa_arg raw_spine)) arg_at in argument_view.
  destruct (nth_error (map aa_arg raw_spine) position) as [raw_arg|] eqn:raw_arg_at;
    [|discriminate].
  injection argument_view as same_argument.
  eapply projected_generated_recursive_field; [|exact (All_nth_error _ _ _ _ _ raw_args raw_arg_at)|exact (eq_sym same_argument)].
  now rw outer_kinds raw_kinds elim_outer_kinds_skeleton.
Qed.

Local Definition retained_entry_definitions (ctx : context) : list (option term) :=
  map (fun d => option_map (fun t => nl (annotation_skeleton t)) d.(decl_body)) ctx.

Local Definition entry_sort_views (ctx : context) : list (option term) :=
  map (fun decl => option_map model_sort_view decl.(decl_body)) ctx.

Local Definition entry_let_values (ctx : context) : list term :=
  List.concat (map (fun decl =>
    match decl.(decl_body) with
    | Some value => [model_sort_view value]
    | None => []
    end) ctx).

Local Lemma entry_let_values_app (left right : context) :
  entry_let_values (left ++ right) = entry_let_values left ++ entry_let_values right.
Proof. unfold entry_let_values. now rw map_app concat_app. Qed.

Local Lemma entry_sort_views_from_let_values (left right : context) :
  map (fun decl => option_map (fun t => nl (annotation_skeleton t)) decl.(decl_body)) left =
  map (fun decl => option_map (fun t => nl (annotation_skeleton t)) decl.(decl_body)) right ->
  entry_let_values left = entry_let_values right ->
  entry_sort_views left = entry_sort_views right.
Proof.
  induction left as [|[na [value|] A s] left IH] in right |- *;
    destruct right as [|[na' [value'|] A' s'] right]; try discriminate;
    cbn [map entry_sort_views entry_let_values concat option_map decl_body app];
    try reflexivity.
  - intros retained values. injection retained as _ tail_retained.
    injection values as head tail_values.
    exact (f_equal2 cons (f_equal (@Some term) head) (IH _ tail_retained tail_values)).
  - intros retained values. injection retained as tail_retained.
    exact (f_equal (cons None) (IH _ tail_retained values)).
Qed.

Local Lemma entry_sort_views_lift
    (commute : forall n k t, model_sort_view (lift n k t) = lift n k (model_sort_view t))
    left right n k :
  entry_sort_views left = entry_sort_views right ->
  entry_sort_views (lift_context n k left) = entry_sort_views (lift_context n k right).
Proof.
  induction left as [|[na [value|] A s] left IH] in right |- *;
    destruct right as [|[na' [value'|] A' s'] right];
    cbn [entry_sort_views decl_body option_map map]; try discriminate; try reflexivity;
    intros same.
  - injection same as values tails.
    have size := f_equal (@List.length (option term)) tails.
    unfold entry_sort_views in size. rw !length_map in size.
    change (entry_sort_views (lift_context n k (vdef na s value A :: left)) =
      entry_sort_views (lift_context n k (vdef na' s' value' A' :: right))).
    rw !lift_context_snoc0.
    change (Some (model_sort_view (lift n (#|left| + k) value)) ::
        entry_sort_views (lift_context n k left) =
      Some (model_sort_view (lift n (#|right| + k) value')) ::
        entry_sort_views (lift_context n k right)).
    rw !commute size values. f_equal. exact (IH _ tails).
  - injection same as tails.
    change (entry_sort_views (lift_context n k (vass na s A :: left)) =
      entry_sort_views (lift_context n k (vass na' s' A' :: right))).
    rw !lift_context_snoc0.
    change (None :: entry_sort_views (lift_context n k left) =
      None :: entry_sort_views (lift_context n k right)).
    f_equal. exact (IH _ tails).
Qed.

Local Lemma projected_body_entry_lets body :
  (eliminator_body_model_view body).1 =
  entry_let_values (List.rev (HypothesisTransport.peel_eliminator_hypothesis body).1).
Proof.
  induction body; cbn [eliminator_body_model_view HypothesisTransport.peel_eliminator_hypothesis];
    try reflexivity;
    destruct (HypothesisTransport.peel_eliminator_hypothesis body3) as [ctx core];
    cbn [fst] in IHbody3 |- *; rw List.rev_app_distr entry_let_values_app;
    cbn [List.rev entry_let_values map concat decl_body app].
  - exact IHbody3.
  - destruct (eliminator_body_model_view body3) as [lets branches]. cbn in IHbody3.
    exact (f_equal (cons (model_sort_view body1)) IHbody3).
Qed.

Local Lemma projected_type_entry_lets ty raw_ty sort raw_sort Δ result result_sort raw_Δ raw_result raw_result_sort :
  eliminator_type_model_view ty = eliminator_type_model_view raw_ty ->
  decompose_prod_decls ty sort = (Δ, result, result_sort) ->
  decompose_prod_decls raw_ty raw_sort = (raw_Δ, raw_result, raw_result_sort) ->
  entry_sort_views Δ = entry_sort_views raw_Δ.
Proof.
  intros same left right.
  pose proof (SortView.decompose_eliminator_type_model_view ty sort sProp) as actual.
  pose proof (SortView.decompose_eliminator_type_model_view raw_ty raw_sort sProp) as raw.
  rw same left in actual. rw right in raw.
  destruct (decompose_prod_decls (eliminator_type_model_view raw_ty) sProp)
    as [[projected_ctx projected_head] projected_sort].
  destruct actual as [actual _], raw as [raw _].
  pose (body := fun decl : term + term => match decl with inl value => Some value | inr _ => None end).
  pose proof (f_equal (map body) (eq_trans (eq_sym actual) raw)) as values.
  rw !map_map in values.
  have body_view : forall decl, body (SortView.declaration_sort_view decl) =
    option_map model_sort_view decl.(decl_body).
  { intros [na [value|] A s]; reflexivity. }
  now rw (map_ext _ _ Δ body_view) (map_ext _ _ raw_Δ body_view) in values.
Qed.

Local Lemma projected_entry_sort_views
    (commute : forall n k t, model_sort_view (lift n k t) = lift n k (model_sort_view t))
    body raw_body nfix T raw_T Δ :
  entry_sort_views T = entry_sort_views raw_T ->
  eliminator_body_model_view body = eliminator_body_model_view raw_body ->
  (HypothesisTransport.peel_eliminator_hypothesis body).1 = Δ ->
  (HypothesisTransport.peel_eliminator_hypothesis raw_body).1 = lift_context nfix 0 raw_T ->
  map (fun decl => option_map (fun t => nl (annotation_skeleton t)) decl.(decl_body)) (List.rev Δ) =
  map (fun decl => option_map (fun t => nl (annotation_skeleton t)) decl.(decl_body))
    (List.rev (lift_context nfix 0 T)) ->
  entry_sort_views (List.rev Δ) = entry_sort_views (List.rev (lift_context nfix 0 T)).
Proof.
  intros types bodies opened raw_opened retained.
  apply entry_sort_views_from_let_values; [exact retained|].
  pose proof (projected_body_entry_lets body) as left.
  pose proof (projected_body_entry_lets raw_body) as right.
  rw opened in left. rw raw_opened in right.
  rw -left bodies right.
  pose proof (entry_sort_views_lift commute _ _ nfix 0 types) as lifted.
  unfold entry_let_values. f_equal.
  pose (keep := fun value : option term => match value with Some value => [value] | None => [] end).
  pose proof (f_equal (map keep) (f_equal (@List.rev (option term)) lifted)) as values.
  unfold entry_sort_views in values.
  rw -!map_rev !map_map in values.
  have evaluate : forall decl : context_decl,
    keep (option_map model_sort_view decl.(decl_body)) =
    match decl.(decl_body) with Some value => [model_sort_view value] | None => [] end.
  { intros [na [value|] A s]; reflexivity. }
  rw (map_ext _ _ _ evaluate) (map_ext _ _ _ evaluate) in values.
  symmetry. exact values.
Qed.


(** The checked projections compare the actual entry let values with a
    generated type and body, which share their telescope up to lifting. *)
Local Lemma accepted_entry_definition_views
    (commute : forall n k t, model_sort_view (lift n k t) = lift n k (model_sort_view t))
    v kn mib u s defs i (def raw : BasicAst.def sort term) Δ core T result rs :
  gen_elim_block mib kn u s = Some defs ->
  nth_error defs i = Some raw ->
  eliminator_type_model_view def.(dtype) = eliminator_type_model_view raw.(dtype) ->
  eliminator_body_model_view def.(dbody) = eliminator_body_model_view raw.(dbody) ->
  elim_body_prefix def.(dbody) Δ core ->
  decompose_prod_decls def.(dtype) def.(dsort) = (T, result, rs) ->
  retained_entry_definitions (List.rev Δ) =
    retained_entry_definitions (List.rev (lift_context #|defs| 0 T)) ->
  entry_definition_views v (List.rev Δ) =
    entry_definition_views v (List.rev (lift_context #|defs| 0 T)).
Proof.
  intros generated chosen types bodies opened decomposed retained.
  destruct (StructuralTelescope.generated_eliminator_closed_entry _ _ _ _ _ _ _ generated chosen)
    as (raw_ctx & raw_result & raw_sort & raw_type & raw_body).
  have type_lets := projected_type_entry_lets _ _ _ _ _ _ _ _ _ _ types decomposed raw_type.
  have body_prefix := f_equal fst (CanonicalEntryOpening.peel_body_entry _ _ _ opened).
  have symbolic := projected_entry_sort_views commute _ _ _ _ _ _ type_lets bodies
    body_prefix raw_body retained.
  pose proof (f_equal (map (option_map (SortView.model_view v))) symbolic) as evaluated.
  unfold entry_sort_views in evaluated. rw !map_map in evaluated.
  have evaluate : forall decl : context_decl,
    option_map (SortView.model_view v) (option_map model_sort_view decl.(decl_body)) =
    option_map (SortView.model_view v) decl.(decl_body).
  { intros [na [value|] A sd]; cbn [decl_body option_map]; now rw ?SortView.model_view_of_sort_view. }
  unfold entry_definition_views.
  now rw (map_ext _ _ _ evaluate) (map_ext _ _ _ evaluate) in evaluated.
Qed.

(** Read the two result flags from a component's successful sort check. *)
Local Lemma eliminator_result_sort_decompose ty s result_sort :
  eliminator_result_sort ty s = Some result_sort ->
  (PCUICEliminators.decompose_prod_decls ty s).2 = result_sort.
Proof.
  induction ty in s |- *; simpl; try discriminate.
  - specialize (IHty2 sB).
    destruct (PCUICEliminators.decompose_prod_decls ty2 sB) as [[ctx head] rs].
    exact IHty2.
  - specialize (IHty3 s).
    destruct (PCUICEliminators.decompose_prod_decls ty3 s) as [[ctx head] rs].
    exact IHty3.
  - now intros [= <-].
Qed.

Local Lemma checked_component_result_sorts s (def : BasicAst.def sort term)
    Δ ci p scrutinee branches :
  check_result_sorts s def ->
  elim_body_prefix def.(dbody) Δ (tCase ci p scrutinee branches) ->
  let '(_, _, result_sort) := PCUICEliminators.decompose_prod_decls def.(dtype) def.(dsort) in
  Sort.is_propositional s = Sort.is_propositional p.(psort) ×
  Sort.is_propositional s = Sort.is_propositional result_sort.
Proof.
  intros checked prefix.
  assert (prefix_sort : forall body telescope core,
    elim_body_prefix body telescope core -> match_result_sort body = match_result_sort core).
  { intros body telescope core opened. induction opened; simpl; auto. }
  unfold check_result_sorts in checked.
  rw (prefix_sort _ _ _ prefix) in checked.
  destruct (eliminator_result_sort def.(dtype) def.(dsort)) as [checked_sort|] eqn:result_check;
    [|discriminate].
  pose proof (eliminator_result_sort_decompose _ _ _ result_check) as same_sort.
  destruct (PCUICEliminators.decompose_prod_decls def.(dtype) def.(dsort))
    as [[telescope result] result_sort].
  cbn in same_sort. subst result_sort.
  apply andb_true_iff in checked as [declared_sort case_sort].
  split; now apply Bool.eqb_prop.
Qed.

Local Lemma eliminator_sort_retained_type width (def def' : BasicAst.def sort term) :
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton def'.(dtype)) ->
  eliminator_sort width def = eliminator_sort width def'.
Proof.
  intros same_type.
  rw -(PCUICFixElimGuardEliminators.Regeneration.eliminator_sort_skeleton width def)
    -(PCUICFixElimGuardEliminators.Regeneration.eliminator_sort_skeleton width def')
    -(eliminator_sort_nl width (skeleton_def def))
    -(eliminator_sort_nl width (skeleton_def def')).
  unfold eliminator_sort. cbn [skeleton_def map_def_su map_def_anon dtype dsort].
  now rw same_type.
Qed.

(** The target sort used by the guard is the first motive's codomain in
    every canonical component of the same block. *)
Local Lemma accepted_component_annotations_at_generated_sort {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) Γ mfix i def kn mib idecl u s canonical canonical_def :
  wf (gc := elim_guard_checker) Σ.1 ->
  check_fix Σ Γ mfix ->
  nth_error mfix i = Some def ->
  declared_inductive Σ.1 (mkInd kn i) mib idecl ->
  Gen.gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton canonical_def.(dtype)) ->
  nl (annotation_skeleton def.(dbody)) = nl (annotation_skeleton canonical_def.(dbody)) ->
  check_result_sorts s def ×
  ∑ raw raw_def,
    Gen.gen_elim_block mib kn u s = Some raw ×
    #|raw| = #|mfix| ×
    nth_error raw i = Some raw_def ×
    (eliminator_type_model_view def.(dtype) = eliminator_type_model_view raw_def.(dtype) ×
     eliminator_body_model_view def.(dbody) = eliminator_body_model_view raw_def.(dbody)) ×
    forallb2 check_component_model_view mfix raw.
Proof.
  intros wf_env guarded chosen declared generated canonical_at retained_type retained_body.
  destruct (check_fix_generated_layout_with_model _ _ _ guarded)
    as (checked_kn & checked_mib & checked_u & checked_s & checked_canonical & raw &
        checked_at & checked_generation & accepted_eq & sorts & raw_generation & raw_model).
  destruct (retained_eliminator_definition_at _ _ _ _ accepted_eq chosen)
    as (checked_def & checked_def_at & _ & checked_type & checked_body).
  pose proof (eliminator_case_focus_from_layout _ _ _ _ _ _ _ _ generated canonical_at retained_body)
    as focus.
  pose proof (eliminator_case_focus_from_layout _ _ _ _ _ _ _ _ checked_generation checked_def_at checked_body)
    as checked_focus.
  rw focus in checked_focus.
  injection checked_focus as same_kn same_parameters same_relevance same_instance.
  subst checked_kn checked_u.
  have declared_at := declared_minductive_to_gen (wfΣ := wf_env) (proj1 declared).
  change (lookup_env Σ.1 kn = Some (InductiveDecl mib)) in declared_at.
  rw checked_at in declared_at. injection declared_at as <-.
  pose proof (StructuralTelescope.generated_eliminator_motive_sort _ _ _ _ _ _ _ generated canonical_at)
    as target_sort.
  pose proof (StructuralTelescope.generated_eliminator_motive_sort _ _ _ _ _ _ _ checked_generation checked_def_at)
    as checked_target_sort.
  rw -(eliminator_sort_retained_type _ def canonical_def retained_type) in target_sort.
  rw -(eliminator_sort_retained_type _ def checked_def checked_type) target_sort in checked_target_sort.
  injection checked_target_sort as <-.
  split; [exact (nth_error_forallb chosen sorts)|].
  have size := forallb2_length _ _ _ raw_model.
  destruct (All2_nth_error_Some _ _ (forallb2_All2 raw_model) chosen) as [raw_def [raw_at checked]].
  exists raw, raw_def.
  exact (raw_generation, (eq_sym size, (raw_at, (SortView.checked_component_model_views _ _ checked, raw_model)))).
Qed.

(** The component-specific return arguments precede a common telescope
    of uniform parameters, motives and methods in the declared type. *)
Local Lemma generated_fixed_argument_telescope kn mib u s defs i idecl def :
  gen_elim_block mib kn u s = Some defs ->
  nth_error defs i = Some def ->
  nth_error mib.(ind_bodies) i = Some idecl ->
  ∑ uniform nonuniform methods,
    get_params_sep (count_uniform_parameters kn mib) mib u = (uniform, nonuniform) ×
    make_ctor_context kn u mib s uniform nonuniform
      (make_pred_context kn u mib s uniform nonuniform) (constructors mib) 0 [] = Some methods ×
    fixed_argument_telescope kn mib u idecl def =
      GenerationLayout.body_outer kn u mib s uniform nonuniform methods.
Proof.
  intros generated chosen selected.
  destruct (StructuralTelescope.generated_eliminator_structural_entry _ _ _ _ _ _ _ generated chosen)
    as (component & uniform & nonuniform & methods & result & found & split &
      assumptions & count & telescope & _ & made_methods & _).
  rw selected in found. injection found as <-.
  exists uniform, nonuniform, methods. split; [exact split|].
  split; [exact made_methods|].
  unfold fixed_argument_telescope. rw split telescope. cbn [fst snd].
  apply skipn_all_app_eq. rw make_return_context_length. lia.
Qed.

Local Lemma checked_fixed_argument_telescope_views v kn mib u idecl
    (def raw : BasicAst.def sort term) :
  eliminator_type_model_view def.(dtype) = eliminator_type_model_view raw.(dtype) ->
  map (SortView.decl_model_view v) (List.rev (fixed_argument_telescope kn mib u idecl def)) =
    map (SortView.decl_model_view v) (List.rev (fixed_argument_telescope kn mib u idecl raw)).
Proof.
  intros checked.
  have projected := SortView.equal_eliminator_type_model_views v def.(dtype) raw.(dtype)
    def.(dsort) raw.(dsort) checked.
  unfold fixed_argument_telescope.
  destruct (get_params_sep (count_uniform_parameters kn mib) mib u) as [uniform nonuniform].
  destruct (decompose_prod_decls def.(dtype) def.(dsort)) as [[ctx result] rs].
  destruct (decompose_prod_decls raw.(dtype) raw.(dsort)) as [[raw_ctx raw_result] raw_rs].
  destruct projected as [telescope _].
  now rw !map_rev -!skipn_map telescope.
Qed.

Local Lemma accepted_fixed_argument_telescope_views v kn mib u s defs i j
    idecl child_idecl (def callee raw raw_callee : BasicAst.def sort term) :
  gen_elim_block mib kn u s = Some defs ->
  nth_error defs i = Some raw ->
  nth_error defs j = Some raw_callee ->
  nth_error mib.(ind_bodies) i = Some idecl ->
  nth_error mib.(ind_bodies) j = Some child_idecl ->
  eliminator_type_model_view def.(dtype) = eliminator_type_model_view raw.(dtype) ->
  eliminator_type_model_view callee.(dtype) = eliminator_type_model_view raw_callee.(dtype) ->
  map (SortView.decl_model_view v) (List.rev (fixed_argument_telescope kn mib u idecl def)) =
    map (SortView.decl_model_view v) (List.rev (fixed_argument_telescope kn mib u child_idecl callee)).
Proof.
  intros generated chosen chosen_callee selected selected_callee projected projected_callee.
  destruct (generated_fixed_argument_telescope _ _ _ _ _ _ _ _ generated chosen selected)
    as (uniform & nonuniform & methods & split & made_methods & telescope).
  destruct (generated_fixed_argument_telescope _ _ _ _ _ _ _ _ generated chosen_callee selected_callee)
    as (uniform' & nonuniform' & methods' & split' & made_methods' & telescope').
  rw split in split'. injection split' as <- <-.
  rw made_methods in made_methods'. injection made_methods' as <-.
  now rw (checked_fixed_argument_telescope_views _ _ _ _ _ _ _ projected)
    (checked_fixed_argument_telescope_views _ _ _ _ _ _ _ projected_callee)
    telescope telescope'.
Qed.

(** The checked callee telescope preserves the interpretations of the
    uniform parameters and the varying parameters and indices. *)
Local Lemma accepted_callee_telescope_views v kn mib u s defs j child_idecl
    (callee raw : BasicAst.def sort term) uniform nonuniform telescope result rs :
  gen_elim_block mib kn u s = Some defs ->
  nth_error defs j = Some raw ->
  nth_error mib.(ind_bodies) j = Some child_idecl ->
  eliminator_type_model_view callee.(dtype) = eliminator_type_model_view raw.(dtype) ->
  get_params_sep (count_uniform_parameters kn mib) mib u = (uniform, nonuniform) ->
  decompose_prod_decls callee.(dtype) callee.(dsort) = (telescope, result, rs) ->
  callee_telescope_sort_constraints v kn mib u j child_idecl uniform nonuniform telescope.
Proof.
  intros generated chosen selected projected split typed_telescope.
  destruct (StructuralTelescope.generated_eliminator_structural_telescope
    _ _ _ _ _ _ _ generated chosen)
    as (component & raw_uniform & raw_nonuniform & methods & raw_result & found & raw_split &
      assumptions & count & raw_telescope).
  rw selected in found. injection found as <-.
  rw split in raw_split. injection raw_split as <- <-.
  rw count in raw_telescope.
  have projected_ctx := SortView.equal_eliminator_type_model_views v callee.(dtype) raw.(dtype)
    callee.(dsort) raw.(dsort) projected.
  rw typed_telescope raw_telescope in projected_ctx.
  destruct projected_ctx as [contexts _].
  unfold callee_telescope_sort_constraints. cbn zeta.
  set (extra := (#|mib.(ind_bodies)| + #|constructors mib|)%nat) in *.
  set (cut := S (#|nonuniform| + #|get_indices u child_idecl|)) in *.
  set (raw_return := make_return_context kn u j child_idecl uniform nonuniform extra) in *.
  have return_size : cut = #|raw_return|.
  { unfold cut, raw_return. rw make_return_context_length. lia. }
  split; intros _.
  - rw !map_rev -!skipn_map contexts !skipn_map
      (skipn_all_app_eq _ _ _ return_size).
    unfold GenerationLayout.body_outer. rw app_assoc.
    have prefix_size : extra = #|methods ++ make_pred_context kn u mib s uniform nonuniform|.
    { rw length_app make_pred_context_length count. unfold extra. lia. }
    now rw (skipn_all_app_eq _ _ _ prefix_size).
  - have map_tail ctx :
      map (SortView.decl_model_view v) (tl ctx) = tl (map (SortView.decl_model_view v) ctx).
    { by destruct ctx. }
    rw !map_rev !map_tail -firstn_map contexts firstn_map.
    now rw (firstn_app_left _ _ _ return_size).
Qed.

Local Lemma accepted_eliminator_sort_agreement {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) (Γ : context) (mfix : mfixpoint) (i : nat)
    (def : BasicAst.def sort term)
    (kn : kername) (mib : mutual_inductive_body)
    (idecl : one_inductive_body) (u : Instance.t) (s : sort)
    (canonical : mfixpoint) (canonical_def : BasicAst.def sort term)
    (Δ : context) (ci : case_info) (p : predicate term) (scrutinee : term)
    (branches : list (branch term)) :
  (* Assumptions *)
  wf (gc := elim_guard_checker) Σ.1 ->
  check_fix Σ Γ mfix ->
  @typing cf elim_guard_checker Σ Γ def.(dtype) (tSort def.(dsort)) ->
  @typing cf elim_guard_checker Σ (Γ ,,, fix_context mfix) def.(dbody)
    (lift0 #|fix_context mfix| def.(dtype)) ->
  nth_error mfix i = Some def ->
  declared_inductive Σ.1 (mkInd kn i) mib idecl ->
  PCUICEliminators.gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton canonical_def.(dtype)) ->
  nl (annotation_skeleton def.(dbody)) = nl (annotation_skeleton canonical_def.(dbody)) ->
  elim_body_prefix def.(dbody) Δ (tCase ci p scrutinee branches) ->
  ci.(ci_ind) = mkInd kn i ->
  p.(puinst) = u ->
  let '(_, _, result_sort) := PCUICEliminators.decompose_prod_decls def.(dtype) def.(dsort) in
  (* Conclusion *)
  Sort.is_propositional s = Sort.is_propositional p.(psort) ×
  Sort.is_propositional s = Sort.is_propositional result_sort ×
  (Sort.is_propositional s = false -> informative_result_path def.(dtype) = true) ×
  (forall v T result rs,
    satisfies v (global_ext_constraints Σ) ->
    decompose_prod_decls def.(dtype) def.(dsort) = (T, result, rs) ->
    retained_entry_definitions (List.rev Δ) =
      retained_entry_definitions (List.rev (lift_context #|mfix| 0 T)) ->
    entry_definition_views v (List.rev Δ) =
      entry_definition_views v (List.rev (lift_context #|mfix| 0 T))) ×
  (forall v j callee child_idecl,
    satisfies v (global_ext_constraints Σ) ->
    nth_error mfix j = Some callee ->
    nth_error mib.(ind_bodies) j = Some child_idecl ->
    map (SortView.decl_model_view v) (List.rev (fixed_argument_telescope kn mib u idecl def)) =
    map (SortView.decl_model_view v) (List.rev (fixed_argument_telescope kn mib u child_idecl callee))) ×
  (forall v j callee child_idecl uniform nonuniform telescope result rs,
    satisfies v (global_ext_constraints Σ) ->
    nth_error mfix j = Some callee ->
    nth_error mib.(ind_bodies) j = Some child_idecl ->
    get_params_sep (count_uniform_parameters kn mib) mib u = (uniform, nonuniform) ->
    decompose_prod_decls callee.(dtype) callee.(dsort) = (telescope, result, rs) ->
    callee_telescope_sort_constraints v kn mib u j child_idecl uniform nonuniform telescope ×
    (Sort.is_propositional s = false -> informative_result_path callee.(dtype) = true)) ×
  (* Every component's motive computes a type, including propositions. *)
  (forall j callee position spine,
    nth_error mfix j = Some callee ->
    dconcl callee.(dtype) = mkApps (tRel position) spine ->
    forallb (fun a => negb (Sort.is_propositional a.(aa_scod))) spine = true) ×
  (Sort.is_propositional s = false ->
    forall k branch ctor descriptor spine,
      nth_error idecl.(ind_ctors) k = Some ctor ->
      nth_error branches k = Some branch ->
      describes_constructor_branch kn mib u i def idecl k ctor descriptor ->
      branch.(bbody) = mkApps (tRel descriptor.(elim_method_position)) spine ->
      forallb (fun a => negb (Sort.is_propositional a.(aa_scod))) spine = true ×
      recursive_hypothesis_sort_constraints spine descriptor) ×
  (forall v k branch ctor descriptor spine outer depth position argument
      (view : actual_eliminator_argument outer #|mib.(ind_bodies)| depth
        (guard_constructor_skeleton ctor).(cstr_args) kn
        (elim_field_lifting kn (guard_block_skeleton mib) u (guard_inductive_skeleton idecl))
        argument),
    satisfies v (global_ext_constraints Σ) ->
    Sort.is_propositional s = false ->
    nth_error idecl.(ind_ctors) k = Some ctor ->
    nth_error branches k = Some branch ->
    describes_constructor_branch kn mib u i def idecl k ctor descriptor ->
    branch.(bbody) = mkApps (tRel descriptor.(elim_method_position)) spine ->
    elim_binder_kinds outer = elim_outer_kinds kn (guard_block_skeleton mib) u ->
    nth_error (map aa_arg spine) position = Some argument ->
    nth_error descriptor.(elim_method_arguments) position =
      Some (describe_argument
        (mib.(ind_npars) - count_uniform_parameters kn (guard_block_skeleton mib))
        _ _ _ _ _ _ _ view) ->
    recursive_field_annotation_constraints v ctor _ _ _ _ _ _ view).
Proof.
  intros wf_env guarded typed_decl typed_body chosen declared
    generated canonical_at retained_type retained_body opened same_ind same_instance.
  destruct (accepted_component_annotations_at_generated_sort Σ Γ mfix i def kn mib idecl u s
    canonical canonical_def wf_env guarded chosen declared generated canonical_at
    retained_type retained_body)
    as (checked & raw & raw_def & raw_generation & raw_size & raw_at & [same_type same_body] & raw_views).
  pose proof (checked_component_result_sorts s def Δ ci p scrutinee branches checked opened) as flags.
  assert (path : Sort.is_propositional s = false -> informative_result_path def.(dtype) = true).
  { intros informative.
    rw -(informative_result_path_model_view def.(dtype)) same_type informative_result_path_model_view.
    eapply generated_informative_result_path; eassumption. }
  assert (entry : forall v T result rs,
    satisfies v (global_ext_constraints Σ) ->
    decompose_prod_decls def.(dtype) def.(dsort) = (T, result, rs) ->
    retained_entry_definitions (List.rev Δ) =
      retained_entry_definitions (List.rev (lift_context #|mfix| 0 T)) ->
    entry_definition_views v (List.rev Δ) =
      entry_definition_views v (List.rev (lift_context #|mfix| 0 T))).
  { intros v T result rs _ decomposed retained.
    rw -raw_size in retained |- *.
    exact (accepted_entry_definition_views model_sort_view_lift v kn mib u s raw i def raw_def
      Δ (tCase ci p scrutinee branches) T result rs raw_generation raw_at same_type same_body
      opened decomposed retained). }
  have raw_matches := forallb2_All2 raw_views.
  assert (fixed_views : forall v j callee child_idecl,
    satisfies v (global_ext_constraints Σ) ->
    nth_error mfix j = Some callee ->
    nth_error mib.(ind_bodies) j = Some child_idecl ->
    map (SortView.decl_model_view v) (List.rev (fixed_argument_telescope kn mib u idecl def)) =
    map (SortView.decl_model_view v) (List.rev (fixed_argument_telescope kn mib u child_idecl callee))).
  { intros v j callee child_idecl _ at_callee child_at.
    destruct (All2_nth_error_Some _ _ raw_matches at_callee) as [raw_callee [raw_callee_at child_checked]].
    pose proof (SortView.checked_component_model_views _ _ child_checked) as [child_projection _].
    exact (accepted_fixed_argument_telescope_views v kn mib u s raw i j
      idecl child_idecl def callee raw_def raw_callee raw_generation raw_at raw_callee_at
      (proj2 declared) child_at same_type child_projection). }
  assert (varying_views : forall v j callee child_idecl uniform nonuniform telescope result rs,
    satisfies v (global_ext_constraints Σ) ->
    nth_error mfix j = Some callee ->
    nth_error mib.(ind_bodies) j = Some child_idecl ->
    get_params_sep (count_uniform_parameters kn mib) mib u = (uniform, nonuniform) ->
    decompose_prod_decls callee.(dtype) callee.(dsort) = (telescope, result, rs) ->
    callee_telescope_sort_constraints v kn mib u j child_idecl uniform nonuniform telescope ×
    (Sort.is_propositional s = false -> informative_result_path callee.(dtype) = true)).
  { intros v j callee child_idecl uniform nonuniform telescope result rs _ at_callee child_at split decomposed.
    destruct (All2_nth_error_Some _ _ raw_matches at_callee) as [raw_callee [raw_callee_at child_checked]].
    pose proof (SortView.checked_component_model_views _ _ child_checked) as [child_projection _].
    split.
    - eapply accepted_callee_telescope_views; eassumption.
    - intros informative.
      rw -(informative_result_path_model_view callee.(dtype)) child_projection informative_result_path_model_view.
      eapply generated_informative_result_path; eassumption. }
  assert (motive_flags : forall j callee position spine,
    nth_error mfix j = Some callee ->
    dconcl callee.(dtype) = mkApps (tRel position) spine ->
    forallb (fun a => negb (Sort.is_propositional a.(aa_scod))) spine = true).
  { intros j callee position spine at_callee applied.
    destruct (All2_nth_error_Some _ _ raw_matches at_callee) as [raw_callee [raw_callee_at child_checked]].
    pose proof (SortView.checked_component_model_views _ _ child_checked) as [child_projection _].
    pose proof (SortView.decompose_eliminator_type_model_view callee.(dtype) callee.(dsort) sProp)
      as child_view.
    pose proof (SortView.decompose_eliminator_type_model_view raw_callee.(dtype) raw_callee.(dsort) sProp)
      as raw_child_view.
    rw child_projection in child_view.
    destruct (decompose_prod_decls (eliminator_type_model_view raw_callee.(dtype)) sProp)
      as [[projected_ctx projected_head] projected_sort].
    destruct (decompose_prod_decls callee.(dtype) callee.(dsort)) as [[child_ctx child_result] child_sort] eqn:child_type.
    destruct (decompose_prod_decls raw_callee.(dtype) raw_callee.(dsort))
      as [[raw_child_ctx raw_child_result] raw_child_sort] eqn:raw_child_type.
    destruct child_view as [_ head], raw_child_view as [_ raw_head].
    have same := eq_trans (eq_sym head) raw_head.
    have canonical_flags := generated_motive_application_flags _ _ _ _ _ _ _ _ _ _
      raw_generation raw_callee_at raw_child_type.
    rw (dconcl_of_decompose_prod _ _ _ _ _ child_type) in applied.
    subst child_result.
    pose proof (projected_motive_application_flags (mkApps (tRel position) spine)) as transferred.
    now rw same projected_motive_application_flags canonical_flags decompose_app_mkApps // in transferred. }
  assert (outer_flags : Sort.is_propositional s = false ->
    forall k branch ctor descriptor spine,
      nth_error idecl.(ind_ctors) k = Some ctor ->
      nth_error branches k = Some branch ->
      describes_constructor_branch kn mib u i def idecl k ctor descriptor ->
      branch.(bbody) = mkApps (tRel descriptor.(elim_method_position)) spine ->
      forallb (fun a => negb (Sort.is_propositional a.(aa_scod))) spine = true ×
      recursive_hypothesis_sort_constraints spine descriptor).
  { intros informative k branch ctor descriptor spine ctor_at branch_at _ applied.
    have picked := elim_branch_at_prefix _ _ _ _ _ _ _ _ opened branch_at.
    destruct (checked_branch_application_flags _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      raw_generation raw_at (proj2 declared) ctor_at same_body picked applied informative)
      as [applications operands].
    split; [exact applications|].
    intros position argument source_position locals component varying indices structural_arg argument_at _.
    exact (nth_error_forallb argument_at operands). }
  assert (field_views :(forall v k branch ctor descriptor spine outer depth position argument
      (view : actual_eliminator_argument outer #|mib.(ind_bodies)| depth
        (guard_constructor_skeleton ctor).(cstr_args) kn
        (elim_field_lifting kn (guard_block_skeleton mib) u (guard_inductive_skeleton idecl))
        argument),
    satisfies v (global_ext_constraints Σ) ->
    Sort.is_propositional s = false ->
    nth_error idecl.(ind_ctors) k = Some ctor ->
    nth_error branches k = Some branch ->
    describes_constructor_branch kn mib u i def idecl k ctor descriptor ->
    branch.(bbody) = mkApps (tRel descriptor.(elim_method_position)) spine ->
    elim_binder_kinds outer = elim_outer_kinds kn (guard_block_skeleton mib) u ->
    nth_error (map aa_arg spine) position = Some argument ->
    nth_error descriptor.(elim_method_arguments) position =
      Some (describe_argument
        (mib.(ind_npars) - count_uniform_parameters kn (guard_block_skeleton mib))
        _ _ _ _ _ _ _ view) ->
    recursive_field_annotation_constraints v ctor _ _ _ _ _ _ view)).
  { intros v k branch ctor descriptor spine outer depth position argument view
      _ _ ctor_at branch_at _ applied outer_kinds arg_at _.
    have picked := elim_branch_at_prefix _ _ _ _ _ _ _ _ opened branch_at.
    eapply checked_recursive_field_annotations; try eassumption. exact (proj2 declared). }
  destruct (PCUICEliminators.decompose_prod_decls def.(dtype) def.(dsort))
    as [[telescope result] result_sort].
  exact (flags.1, (flags.2, (path, (entry, (fixed_views, (varying_views, (motive_flags, (outer_flags, field_views)))))))).
Qed.

Local Lemma accepted_case_sort_agreement {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) (Γ : context) (g : genv) (v : valuation)
    (E : nat -> ZFSet) (mfix : mfixpoint) (i : nat)
    (def : BasicAst.def sort term)
    (kn : kername) (mib : mutual_inductive_body)
    (idecl : one_inductive_body) (u : Instance.t) (s : sort)
    (canonical : mfixpoint) (canonical_def : BasicAst.def sort term)
    (Δ : context) (ci : case_info) (p : predicate term) (scrutinee : term)
    (branches : list (branch term)) :
  wf (gc := elim_guard_checker) Σ.1 ->
  Graph.fix_prems (gc := elim_guard_checker) Σ g Γ mfix ->
  genv_ok g ->
  Raw.Constructor.Pos.inductive_environment Raw.Constructor.Pure.current_inductive_operations Σ.1 g ->
  satisfies v (global_ext_constraints Σ) ->
  sat_ctx g v E Γ ->
  nth_error mfix i = Some def ->
  declared_inductive Σ.1 (mkInd kn i) mib idecl ->
  PCUICEliminators.gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton canonical_def.(dtype)) ->
  nl (annotation_skeleton def.(dbody)) = nl (annotation_skeleton canonical_def.(dbody)) ->
  elim_body_prefix def.(dbody) Δ (tCase ci p scrutinee branches) ->
  ci.(ci_ind) = mkInd kn i ->
  p.(puinst) = u ->
  let '(_, _, result_sort) := PCUICEliminators.decompose_prod_decls def.(dtype) def.(dsort) in
  Sort.is_propositional s = Sort.is_propositional p.(psort) ×
  Sort.is_propositional s = Sort.is_propositional result_sort ×
  (Sort.is_propositional s = false -> Entry.exposes_informative_case def.(dtype) def.(dbody) = true).
Proof.
  intros wf_env premises coherent environment valuation local chosen declared
    generated canonical_at retained_type retained_body opened same_ind same_instance.
  assert (flags :
    let '(_, _, result_sort) := PCUICEliminators.decompose_prod_decls def.(dtype) def.(dsort) in
    Sort.is_propositional s = Sort.is_propositional p.(psort) ×
    Sort.is_propositional s = Sort.is_propositional result_sort ×
    (Sort.is_propositional s = false -> informative_result_path def.(dtype) = true)).
  { destruct (Graph.fix_prems_component_typing _ _ _ _ _ _ premises chosen) as [typed_decl typed_body].
    pose proof (accepted_eliminator_sort_agreement Σ Γ mfix i def kn mib idecl u s
      canonical canonical_def Δ ci p scrutinee branches wf_env premises.2.1 typed_decl typed_body
      chosen declared generated canonical_at retained_type retained_body opened same_ind same_instance)
      as sorts.
    destruct (decompose_prod_decls def.(dtype) def.(dsort)) as [[ctx result] rs].
    destruct sorts as [case_sort [leaf_sort [path _]]].
    exact (case_sort, (leaf_sort, path)). }
  destruct (PCUICEliminators.decompose_prod_decls def.(dtype) def.(dsort)) as [[prefix result] result_sort].
  destruct flags as [case_sort [leaf_sort path]].
  split; [exact case_sort|]. split; [exact leaf_sort|].
  intros informative. apply exposes_informative_case_from_telescope.
  - eapply accepted_case_at_declared_result; eassumption.
  - now apply path.
Qed.

Local Lemma raw_constructor_read_component_bound g v u kn mib i def idecl k ctor
    params fields descriptor input :
  describes_constructor_branch kn mib u i def idecl k ctor descriptor ->
  raw_constructor_reads g v u kn mib ctor params fields descriptor input ->
  if Raw.Constructor.elim_component input <? #|mib.(ind_bodies)|
    then TrueS else FalseS.
Proof.
  intros (_ & actual & spine & outer & depth & _ & _ & _ & _ & _ & arguments & _) [position reads].
  destruct (nth_error descriptor.(elim_method_arguments) position)
    as [slot|] eqn:at_slot; [|destruct reads].
  destruct (All2_nth_error_Some_r position slot arguments at_slot) as [argument [_ shape]].
  destruct slot as [term|source_position locals component varying indices scrutinee]; [destruct reads|].
  destruct (described_raw_hypothesis_source _ _ _ _ _ _ _ _ _ _ _ _ _ _ shape)
    as (field & field_locals & instance & head_args & result_sort &
      source & in_block & field_at & assumption & field_shape).
  cbn [raw_method_argument_reads] in reads. rw source in reads.
  destruct reads as [tuple [tuple_fit same_input]].
  refine (transpS (fun child =>
    if Raw.Constructor.elim_component child <? #|mib.(ind_bodies)| then TrueS else FalseS)
    (sym same_input) _).
  cbn [Raw.raw_field_input Raw.Constructor.elim_component].
  rw (proj2 (Nat.ltb_lt _ _) in_block). exact ttS.
Qed.

(** The declaration read by a selected case identifies the generated block
    against which ElimGuard checked the mutual definitions. *)
Local Lemma accepted_case_block_layout {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) Γ mfix i def kn mib idecl u Δ ci p scrutinee branches :
  wf (gc := elim_guard_checker) Σ.1 ->
  check_fix Σ Γ mfix ->
  nth_error mfix i = Some def ->
  declared_inductive Σ.1 (mkInd kn i) mib idecl ->
  elim_body_prefix def.(dbody) Δ (tCase ci p scrutinee branches) ->
  ci.(ci_ind) = mkInd kn i ->
  p.(puinst) = u ->
  ∑ checked_sort checked_canonical,
    gen_elim_block (guard_block_skeleton mib) kn u checked_sort = Some checked_canonical ×
    #|mfix| = #|mib.(ind_bodies)| ×
    (forall j callee, nth_error mfix j = Some callee ->
      ∑ entry, describes_eliminator_component kn mib u checked_sort checked_canonical j callee entry).
Proof.
  intros wf_env guarded chosen declared opened same_ind same_instance.
  destruct (accepted_eliminator_block_components Σ Γ mfix guarded)
    as (checked_kn & checked_mib & checked_u & checked_s & checked_canonical &
      checked_at & generated & count & components).
  destruct (components i def chosen) as [entry described].
  destruct described as (uniform & nonuniform & methods & prefix & na & sA & result &
    result_sort & component_at & split_params & method_count & method_length & prefix_length &
    prefix_arguments & args_layout & telescope & focus & aligned & descriptors & retained).
  assert (actual_focus : elim_case_focus def.(dbody) = Some (ci, p.(puinst))).
  { enough (forall body ctx core, elim_body_prefix body ctx core ->
        elim_case_focus body = elim_case_focus core) as focus_prefix.
    - exact (focus_prefix _ _ _ opened).
    - intros body ctx core path. induction path; cbn [elim_case_focus]; auto. }
  rewrite actual_focus in focus. injection focus as same_case same_universes.
  assert (same_kn : checked_kn = kn).
  { pose proof (f_equal (fun ci => ci.(ci_ind).(inductive_mind)) same_case) as names.
    rewrite same_ind in names. exact (eq_sym names). }
  subst checked_kn.
  rewrite same_instance in same_universes. subst checked_u.
  have declared_at := declared_minductive_to_gen (wfΣ := wf_env) (proj1 declared).
  change (lookup_env Σ.1 kn = Some (InductiveDecl mib)) in declared_at.
  rewrite checked_at in declared_at. injection declared_at as <-. exists checked_s, checked_canonical. exact (generated, (count, components)).
Qed.

(** Assemble the actual callee telescope using the fixed arguments and the
    native typing of the recursive constructor argument. *)
Local Lemma rebuilt_call_telescope_fit {cf : checker_flags}
    (Σ : global_env) g v E kn mib u callee entry checked_sort checked_canonical input fixed :
  genv_ok g ->
  Raw.Constructor.Pos.inductive_environment Raw.Constructor.Pure.current_inductive_operations Σ g ->
  declared_minductive Σ kn mib ->
  context_assumptions mib.(ind_params) = mib.(ind_npars) ->
  gen_elim_block (guard_block_skeleton mib) kn u checked_sort = Some checked_canonical ->
  describes_eliminator_component kn mib u checked_sort checked_canonical
    (Raw.Constructor.elim_component input) callee entry ->
  #|fixed| ≡ (count_uniform_parameters kn mib + #|mib.(ind_bodies)| + #|constructors mib|)%nat ->
  tsat g v (List.rev (fixed_argument_telescope kn mib u entry.(component_idecl) callee)) E fixed ->
  raw_recursive_input_fits g v u kn mib entry.(component_idecl)
    (firstn (count_uniform_parameters kn mib) fixed) input ->
  (forall uniform nonuniform telescope result rs,
    get_params_sep (count_uniform_parameters kn mib) mib u = (uniform, nonuniform) ->
    decompose_prod_decls callee.(dtype) callee.(dsort) = (telescope, result, rs) ->
    callee_telescope_sort_constraints v kn mib u (Raw.Constructor.elim_component input)
      entry.(component_idecl) uniform nonuniform telescope) ->
  (raw_recursive_call_tuple fixed input).2 ∈ dsetp_spine g v callee.(dtype) E.
Proof.
  intros coherent model declared parameter_count generated described fixed_size fixed_fit native relocated_sorts.
  destruct described as (skel_uniform & skel_nonuniform & methods & prefix & na & sA & result &
    result_sort & component_at & split_params & method_count & method_length & prefix_length &
    prefix_arguments & args_layout & telescope & _ & _ & _ & canonical_def & canonical_at &
    retained_type & _).
  set (idecl := entry.(component_idecl)) in component_at.
  set (j := Raw.Constructor.elim_component input) in *.
  set (child := Raw.Constructor.elim_scrutinee input).
  set (indices := Raw.Constructor.elim_indices input).
  set (varying := Raw.Constructor.elim_parameters input).
  set (nuniform := count_uniform_parameters kn mib).
  set (extra := (#|mib.(ind_bodies)| + #|constructors mib|)%nat).
  set (uniform_args := firstn nuniform fixed).
  set (extra_args := skipn nuniform fixed).
  apply (Raw.Constructor.Contract.eqS_nat_elim _ _ _ fixed_size). intros fixed_arity.
  have uniform_bound : nuniform <= #|fixed| by (unfold nuniform; lia).
  have uniform_size : #|uniform_args| = nuniform by
    (unfold uniform_args; rw length_firstn Nat.min_l).
  have fixed_values : uniform_args ++ extra_args = fixed by apply firstn_skipn.
  destruct (get_params_sep_from_raw_partition kn mib u parameter_count)
    as (raw_uniform & raw_nonuniform & partition & raw_uniform_count & raw_split).
  fold nuniform in raw_uniform_count, raw_split.
  set (uniform := subst_instance u raw_uniform) in raw_split.
  set (nonuniform := subst_instance u raw_nonuniform) in raw_split.
  set (cut := S (#|nonuniform| + #|get_indices u idecl|)).
  set (struct := vass na sA (tInd (mkInd kn j) u entry.(component_arguments))) in telescope.
  set (full := struct :: prefix) in telescope.
  pose proof (varying_argument_telescope_shape kn mib u checked_sort j idecl callee checked_canonical
    canonical_def uniform nonuniform full result result_sort raw_split component_at generated
    canonical_at retained_type telescope)
    as (return_shape & uniform_shape & extra_length & return_count & uniform_count).
  fold extra cut in return_shape, uniform_shape, extra_length, return_count, uniform_count.
  destruct (relocated_sorts uniform nonuniform full result result_sort raw_split telescope)
    as [uniform_sorts return_sorts].
  specialize (uniform_sorts uniform_shape). specialize (return_sorts return_shape).
  set (fixed_ctx := skipn cut full).
  set (actual_uniform := skipn extra fixed_ctx).
  set (actual_extra := firstn extra fixed_ctx).
  set (actual_varying := tl (firstn cut full)).
  have fixed_layout : actual_extra ++ actual_uniform = fixed_ctx by apply firstn_skipn.
  have prefix_layout : actual_varying ++ fixed_ctx = prefix.
  { unfold actual_varying, fixed_ctx, cut, full. cbn [firstn skipn tl].
    apply firstn_skipn. }
  assert (fixed_sat : tsat g v (List.rev fixed_ctx) E fixed).
  { unfold fixed_ctx, cut. unfold fixed_argument_telescope in fixed_fit.
    now rw raw_split telescope in fixed_fit. }
  have declared_child : declared_inductive Σ (mkInd kn j) mib idecl by split; assumption.
  have closed := Raw.Constructor.Pos.ind_env_closed _ _ _ model _ _ _ declared_child.
  have parameter_closed := ic_params _ _ _ closed.
  rw partition List.rev_app_distr tclosed_app List.length_rev Nat.add_0_r in parameter_closed.
  apply andb_prop in parameter_closed as [uniform_closed nonuniform_closed].
  have index_closed := Raw.Constructor.Pos.ind_env_idxcl _ _ _ model _ _ _ declared_child.
  rw partition in index_closed.
  unfold raw_recursive_input_fits in native. fold nuniform uniform_args varying indices child in native.
  destruct native as [varying_size [index_size [native_params [native_indices child_carrier]]]].
  have varying_count : (mib.(ind_npars) - nuniform)%nat = context_assumptions raw_nonuniform.
  { rw partition context_assumptions_app raw_uniform_count in parameter_count. lia. }
  rw varying_count in varying_size.
  apply (Raw.Constructor.Contract.eqS_nat_elim _ _ _ varying_size). intros varying_arity.
  apply (Raw.Constructor.Contract.eqS_nat_elim _ _ _ index_size). intros index_arity.
  have uniform_arity : #|uniform_args| = context_assumptions raw_uniform by
    now rw uniform_size raw_uniform_count.
  unfold penv, ptel in native_params, native_indices.
  assert (raw_uniform_fit : tsat g (subst_instance_valuation u v) (List.rev raw_uniform) junk uniform_args).
  { rw partition List.rev_app_distr in native_params.
    eapply (tsat_args_app _ _ _ _ _ varying).
    - rw context_assumptions_rev. lia.
    - exact (fstS (fstS (tsat_app _ _ _ _ _ _) native_params)). }
  have actual_uniform_arity : #|uniform_args| = context_assumptions actual_uniform.
  { unfold actual_uniform, fixed_ctx. rw uniform_count. unfold uniform.
    now rw context_assumptions_subst_instance. }
  set (fixed_env := tenv g v (List.rev fixed_ctx) E fixed).
  assert (uniform_env : forall k, k < #|raw_uniform| ->
    fixed_env (extra + k) ≡
      tenv g (subst_instance_valuation u v) (List.rev raw_uniform) junk uniform_args k).
  { intros k bounded. unfold fixed_env. rw -fixed_layout -fixed_values -extra_length.
    exact (fixed_environment_uniform_values g v u (declared_name Σ) raw_uniform actual_uniform
      actual_extra E uniform_args extra_args coherent uniform_closed uniform_sorts
      actual_uniform_arity raw_uniform_fit k bounded). }
  assert (raw_varying_fit : tsat g v (List.rev
    (lift_context extra #|nonuniform| (get_indices u idecl) ++ lift_context extra 0 nonuniform))
    fixed_env (varying ++ indices)).
  { rw partition in native_params, native_indices.
    unfold nonuniform, get_indices.
    rw (subst_instance_length u raw_nonuniform).
    exact (instantiated_varying_telescope_fit g v u (declared_name Σ) raw_uniform raw_nonuniform
      idecl.(ind_indices) extra fixed_env uniform_args varying indices coherent nonuniform_closed
      index_closed uniform_arity varying_arity native_params native_indices uniform_env). }
  assert (actual_varying_fit : tsat g v (List.rev actual_varying) fixed_env (varying ++ indices)).
  { exact (fstS (SortView.telescope_model_view _ _ _ _ _ _ _
      return_sorts (fun _ => eqS_refl _) raw_varying_fit)). }
  have varying_context_count : context_assumptions actual_varying = (#|varying| + #|indices|)%nat.
  { change (S (context_assumptions actual_varying) =
      S (context_assumptions nonuniform + context_assumptions (get_indices u idecl))) in return_count.
    apply Nat.succ_inj in return_count. rw return_count varying_arity index_arity.
    unfold nonuniform, get_indices. now rw !context_assumptions_subst_instance. }
  have fixed_context_count : context_assumptions fixed_ctx = #|fixed|.
  { rw fixed_arity.
    have arity := fixed_argument_telescope_arity kn mib u checked_sort j idecl callee
      checked_canonical canonical_def parameter_count component_at generated canonical_at retained_type.
    unfold fixed_argument_telescope in arity. rw raw_split telescope in arity.
    exact arity. }
  have prefix_count : context_assumptions prefix = #|fixed ++ varying ++ indices|.
  { rw -prefix_layout context_assumptions_app varying_context_count fixed_context_count
      !length_app. lia. }
  have enough_fixed : context_assumptions (List.rev fixed_ctx) <= #|fixed|
    by (rw context_assumptions_rev fixed_context_count).
  assert (prefix_fit : tsat g v (List.rev prefix) E (fixed ++ varying ++ indices)).
  { rw -prefix_layout List.rev_app_distr.
    apply (sndS (tsat_app _ _ _ _ _ _)). split.
    - exact (sndS (SortView.tsat_args_app_iff g v (List.rev fixed_ctx) E
        fixed (varying ++ indices) enough_fixed) fixed_sat).
    - rw context_assumptions_rev fixed_context_count skipn_all_app.
      eapply tsat_ext; [|exact actual_varying_fit]. intro k.
      unfold fixed_env. apply sym, tenv_args_app. exact enough_fixed. }
  have projected : entry.(component_arguments) =
    firstn nuniform (context_arguments prefix 0) ++ skipn #|fixed| (context_arguments prefix 0).
  { rw fixed_arity.
    have selected_uniform := fst (Raw.Alignment.uniform_context_counts kn mib u skel_uniform
      skel_nonuniform parameter_count split_params).
    have same_count : #|(guard_block_skeleton mib).(ind_bodies)| = #|mib.(ind_bodies)|
      by (cbn [guard_block_skeleton ind_bodies]; now rw length_map).
    rewrite -same_count.
    eapply (StructuralTelescope.structural_arguments_drop_motives_and_methods kn u
      (guard_block_skeleton mib) checked_sort);
      [exact selected_uniform|exact method_count| |].
    - intro shift. specialize (prefix_arguments shift). now rw same_count.
    - now rw same_count. }
  cbn [raw_recursive_call_tuple snd]. fold varying indices child.
  replace (fixed ++ varying ++ indices ++ [child]) with ((fixed ++ varying ++ indices) ++ [child])
    by now rewrite <- !app_assoc.
  eapply Graph.elim_tuple_arguments_intro; [exact telescope| |].
  - unfold full, struct. cbn [context_assumptions decl_body vass].
    rewrite length_app -prefix_count. cbn. lia.
  - unfold full, struct.
    exact (constructor_carrier_completes_telescope g v E prefix na sA (mkInd kn j) u
      entry.(component_arguments) fixed varying indices nuniform child
      uniform_bound projected prefix_count prefix_fit child_carrier).
Qed.

Local Lemma accepted_recursive_read_tuple_valid {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) (Γ : context) (g : genv) (v : valuation)
    (E : nat -> ZFSet) (mfix : mfixpoint) (i : nat)
    (def : BasicAst.def sort term)
    (kn : kername) (mib : mutual_inductive_body)
    (idecl : one_inductive_body) (u : Instance.t) (s : sort)
    (canonical : mfixpoint) (canonical_def : BasicAst.def sort term)
    (Δ : context) (ci : case_info) (p : predicate term) (scrutinee : term)
    (branches : list (branch term))
     (tuple : ZFSet) (ctor : constructor_body) (k : nat) (actual : branch term)
    (descriptor : eliminator_branch) (params indices field_values : list ZFSet)
    (decoded_scrutinee : ZFSet) :
  wf (gc := elim_guard_checker) Σ.1 ->
  Graph.fix_prems (gc := elim_guard_checker) Σ g Γ mfix ->
  genv_ok g ->
  Raw.Constructor.Pos.inductive_environment Raw.Constructor.Pure.current_inductive_operations Σ.1 g ->
  satisfies v (global_ext_constraints Σ) ->
  sat_ctx g v E Γ ->
  nth_error mfix i = Some def ->
  declared_inductive Σ.1 (mkInd kn i) mib idecl ->
  PCUICEliminators.gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton canonical_def.(dtype)) ->
  nl (annotation_skeleton def.(dbody)) = nl (annotation_skeleton canonical_def.(dbody)) ->
  elim_body_prefix def.(dbody) Δ (tCase ci p scrutinee branches) ->
  ci.(ci_ind) = mkInd kn i ->
  p.(puinst) = u ->
  tuple ∈ dsetp_spine g v def.(dtype) E ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  parent_constructor_coordinates g v E kn mib def i tuple params indices decoded_scrutinee ->
  ctor_fits g (subst_instance_valuation u v) mib idecl params indices k field_values ->
  decoded_scrutinee ≡ ctor_val idecl k field_values ->
  nth_error branches k = Some actual ->
  describes_constructor_branch kn mib u i def idecl k ctor descriptor ->
  let fixed_count := (count_uniform_parameters kn mib + #|mib.(ind_bodies)| +
    #|PCUICEliminators.constructors mib|)%nat in
  let fixed := firstn fixed_count (Constructor.elim_tuple_arguments def.(dtype) tuple) in
  let reads := raw_constructor_reads g v u kn mib ctor params field_values descriptor in
  (forall input callee child_idecl, reads input ->
    nth_error mfix (Raw.Constructor.elim_component input) = Some callee ->
    nth_error mib.(ind_bodies) (Raw.Constructor.elim_component input) = Some child_idecl ->
    Box (#|fixed| ≡ fixed_count ∧ raw_recursive_input_fits g v u kn mib child_idecl
      (firstn (count_uniform_parameters kn mib) fixed) input)) ->
  forall input, reads input ->
    let child := raw_recursive_call_tuple fixed input in
    if child.1 <? #|mfix| then child.2 ∈ dsetp_spine g v (fdty mfix child.1) E else FalseS.
Proof.
  intros wf_env premises coherent environment valuation local chosen declared
    generated canonical_at retained_type retained_body opened same_ind same_instance
    tuple_fit at_ctor coordinates fits encoded at_branch described.
  cbn zeta. intros native_reads input reads.
  destruct (accepted_case_block_layout Σ Γ mfix i def kn mib idecl u Δ ci p scrutinee branches
    wf_env premises.2.1 chosen declared opened same_ind same_instance)
    as (checked_sort & checked_canonical & checked_generated & count & components).
  have bound := raw_constructor_read_component_bound g v u kn mib i def idecl k ctor
    params field_values descriptor input described reads.
  rewrite -count in bound.
  destruct (nth_error mfix (Raw.Constructor.elim_component input))
    as [callee|] eqn:at_callee.
  2: { apply nth_error_None in at_callee.
       rewrite (proj2 (Nat.ltb_ge _ _) at_callee) in bound. destruct bound. }
  destruct (components _ _ at_callee) as [callee_entry callee_layout].
  pose proof callee_layout as child.
  destruct child as (_ & _ & _ & _ & _ & _ & _ & _ & at_child & _).
  have native_fit := native_reads input callee callee_entry.(component_idecl)
    reads at_callee at_child.
  destruct (Graph.fix_prems_component_typing _ _ _ _ _ _ premises chosen) as [typed_decl typed_body].
  pose proof (accepted_eliminator_sort_agreement Σ Γ mfix i def kn mib idecl u s
    canonical canonical_def Δ ci p scrutinee branches wf_env premises.2.1 typed_decl typed_body
    chosen declared generated canonical_at retained_type retained_body opened same_ind same_instance)
    as sorts.
  have parameter_count : context_assumptions mib.(ind_params) = mib.(ind_npars).
  { have block_at := declared_minductive_to_gen (wfΣ := wf_env) (proj1 declared).
    destruct (lookup_on_global_env wf_env block_at) as [earlier [_ [_ formed]]].
    exact (onNpars formed). }
  have fixed_arity := fixed_argument_telescope_arity kn mib u s i idecl def
    canonical canonical_def parameter_count (proj2 declared) generated canonical_at retained_type.
  assert (fixed_fit :
    Box (tsat g v (List.rev (fixed_argument_telescope kn mib u callee_entry.(component_idecl) callee)) E
      (firstn (count_uniform_parameters kn mib + #|mib.(ind_bodies)| + #|PCUICEliminators.constructors mib|)
        (Constructor.elim_tuple_arguments def.(dtype) tuple)))).
  { constructor.
    destruct (decompose_prod_decls def.(dtype) def.(dsort)) as [[ctx result] rs].
    destruct sorts as [_ [_ [_ [_ [fixed_views _]]]]].
    exact (fstS (SortView.telescope_model_view _ _ _ _ _ _ _
      (fixed_views v _ _ _ valuation at_callee at_child) (fun _ => eqS_refl _)
      (fixed_argument_telescope_fit g v E kn mib u idecl def tuple _ tuple_fit fixed_arity))). }
  destruct native_fit as [native_fit].
  destruct fixed_fit as [fixed_fit].
  cbn [raw_recursive_call_tuple fst snd].
  rw (proj2 (Nat.ltb_lt _ _) (nth_error_Some_length at_callee)).
  unfold fdty. rw at_callee.
  destruct (decompose_prod_decls def.(dtype) def.(dsort)) as [[ctx result] rs].
  destruct sorts as [_ [_ [_ [_ [_ [varying_sorts _]]]]]].
  eapply rebuilt_call_telescope_fit; try eassumption.
  - exact (proj1 declared).
  - exact (fstS native_fit).
  - exact (sndS native_fit).
  - intros uniform nonuniform telescope result_sort head_sort split shape.
    exact (varying_sorts v _ callee callee_entry.(component_idecl)
      uniform nonuniform telescope result_sort head_sort valuation at_callee at_child split shape).1.
Qed.

Local Lemma case_prefix_declaration_kinds ty sd body Δ core T result sr :
  elim_body_prefix body Δ core ->
  case_at_declared_result ty body ->
  decompose_prod_decls ty sd = (T, result, sr) ->
  map (fun d => isSome d.(decl_body)) Δ =
  map (fun d => isSome d.(decl_body)) T.
Proof.
  intros prefix.
  induction prefix in ty, sd, T, result, sr |- *; destruct ty;
    cbn [case_at_declared_result decompose_prod_decls]; try discriminate;
    try solve [intros _ [= <- <- <-]; reflexivity].
  all: match goal with
    | |- context [decompose_prod_decls ?tail ?sort] =>
      destruct (decompose_prod_decls tail sort) as [[ctx head] last] eqn:decomposed
    end.
  all: intros shape [= <- <- <-]; rw !map_app; cbn;
    now rewrite (IHprefix _ _ _ _ _ shape decomposed).
Qed.

(* A candidate only needs to be read at the one valid recursive input. *)
Local Lemma unc_cur_at_informative_tuple g v ty E F tuple :
  informative_result_path ty ->
  tuple ∈ dsetp_spine g v ty E ->
  unc ty (cur g v ty E F) tuple ≡ F tuple.
Proof.
  intros informative fit. apply unc_cur.
  clear F.
  induction ty in E, tuple, informative, fit |- *;
    try exact fit;
    try solve [exact (IHty3 _ _ informative fit)].
  cbn [informative_result_path] in informative.
  apply andb_prop in informative as [head tail].
  apply negb_true_iff in head.
  apply in_dsetp_spine_prod in fit.
  destruct fit as [arg [arg_fit [rest [rest_fit pair]]]].
  destruct (sym pair).
  apply pair_in_dset; [exact head|exact arg_fit|].
  exact (IHty2 _ _ tail rest_fit).
Qed.

(* A full application consumes the assumptions of the callee telescope.
   Lets in the telescope consume no argument from the encoded tuple. *)
Local Lemma apps_eq_unc_encoded ty sd Δ result sr f args :
  decompose_prod_decls ty sd = (Δ, result, sr) ->
  #|args| = context_assumptions Δ ->
  apps f args ≡ unc ty f (enc args).
Proof.
  induction ty in sd, Δ, result, sr, f, args |- *; cbn [decompose_prod_decls];
    try solve [intros [= <- <- <-] arity; destruct args; [reflexivity|discriminate arity]].
  - destruct (decompose_prod_decls ty2 sB) as [[ctx head] last] eqn:decomposed.
    intros [= <- <- <-] arity.
    rw context_assumptions_app in arity.
    destruct args as [|arg args]; [cbn in arity; lia|].
    cbn [apps unc enc].
    refine (trans (IHty2 _ _ _ _ _ _ decomposed _) _).
    + cbn in arity. lia.
    + exact (fequal2 (fun a tail => unc ty2 (app f a) tail)
        (sym (pfst_pair arg (enc args))) (sym (psnd_pair arg (enc args)))).
  - destruct (decompose_prod_decls ty3 sd) as [[ctx head] last] eqn:decomposed.
    intros [= <- <- <-] arity.
    rw context_assumptions_app in arity.
    apply (IHty3 _ _ _ _ _ _ decomposed).
    cbn in arity. lia.
Qed.

Local Lemma apply_candidate_at_informative_tuple g v ty sd E F Δ result sr args :
  decompose_prod_decls ty sd = (Δ, result, sr) ->
  #|args| = context_assumptions Δ ->
  informative_result_path ty ->
  enc args ∈ dsetp_spine g v ty E ->
  apps (cur g v ty E F) args ≡ F (enc args).
Proof.
  intros telescope arity informative fit.
  refine (trans (apps_eq_unc_encoded _ _ _ _ _ _ _ telescope arity) _).
  now apply unc_cur_at_informative_tuple.
Qed.

Local Lemma interp_informative_spine g v assignment head spine :
  forallb (fun annot => negb (Sort.is_propositional annot.(aa_scod))) spine = true ->
  interp g v assignment (mkApps head spine) ≡
  apps (interp g v assignment head) (map (fun annot => interp g v assignment annot.(aa_arg)) spine).
Proof.
  induction spine as [|annot spine IH] in head |- *; cbn [mkApps map apps forallb].
  - intros _. reflexivity.
  - intros informative. apply andb_prop in informative as [head_sort tail_sort].
    apply negb_true_iff in head_sort.
    refine (trans (IH _ tail_sort) _).
    cbn [mkApp interp]. now rw head_sort.
Qed.

(* The descriptor identifies the application in the selected actual branch. *)
(* Opening lambda binders reads the tuple, independently of the ambient
   values for the recursive functions. *)
Local Lemma opened_assumption_independent g v body Δ core E E' tuple q decl :
  elim_body_prefix body Δ core ->
  nth_error Δ q = Some decl ->
  decl.(decl_body) = None ->
  Entry.elim_entry_environment g v body E tuple q =
  Entry.elim_entry_environment g v body E' tuple q.
Proof.
  intros prefix.
  induction prefix in E, E', tuple, q, decl |- *;
    cbn [Entry.elim_entry_environment].
  - now destruct q.
  - intros found assumption.
    destruct (Nat.ltb_spec q #|Δ|) as [inside|outside].
    + rw nth_error_app1 in found; [exact inside|].
      now eapply IHprefix.
    + have in_whole := nth_error_Some_length found.
      rw length_app /= in in_whole.
      assert (last : q = #|Δ|) by lia. subst q.
      pose proof (Entry.entry_after_opening g v _ _ _ (scons (pfst tuple) E) (psnd tuple) 0 prefix) as left.
      pose proof (Entry.entry_after_opening g v _ _ _ (scons (pfst tuple) E') (psnd tuple) 0 prefix) as right.
      rw Nat.add_0_r in left, right. now rw left right.
  - intros found assumption.
    destruct (Nat.ltb_spec q #|Δ|) as [inside|outside].
    + rw nth_error_app1 in found; [exact inside|].
      now eapply IHprefix.
    + rw nth_error_app_ge in found; [exact outside|].
      destruct (q - #|Δ|); [|now destruct n].
      injection found as <-. discriminate assumption.
Qed.

(* A fully applied recursive head reads the candidate at exactly the
   reconstructed tuple, when the actual arguments have those values. *)
Local Lemma recursive_spine_reads_candidate g v E ty sd Δ result sr
    (candidate : ZFSet -> ZFSet) assignment position spine args :
  decompose_prod_decls ty sd = (Δ, result, sr) ->
  #|args| = context_assumptions Δ ->
  informative_result_path ty ->
  enc args ∈ dsetp_spine g v ty E ->
  forallb (fun annot => negb (Sort.is_propositional annot.(aa_scod))) spine = true ->
  assignment position ≡ cur g v ty E candidate ->
  map (fun annot => interp g v assignment annot.(aa_arg)) spine ≡ args ->
  interp g v assignment (mkApps (tRel position) spine) ≡ candidate (enc args).
Proof.
  intros telescope arity informative fit flags head values.
  refine (trans (interp_informative_spine g v assignment (tRel position) spine flags) _).
  cbn [interp].
  refine (trans (fequal2 apps head values) _).
  exact (apply_candidate_at_informative_tuple g v ty sd E candidate Δ result sr args
    telescope arity informative fit).
Qed.

(** A tuple's nested pair encoding has a unique number of entries. *)
Local Lemma encoded_argument_count (xs ys : list ZFSet) :
  enc xs ≡ enc ys -> #|xs| ≡ #|ys|.
Proof.
  induction xs as [|x xs IH] in ys |- *; destruct ys as [|y ys]; cbn [enc length].
  - intros _. reflexivity.
  - intros eq. destruct (pair_not_empty _ _ (sym eq)).
  - intros eq. destruct (pair_not_empty _ _ eq).
  - intros eq. exact (fequal S (IH _ (sndS (pair_inj _ _ _ _ eq)))).
Qed.

Local Lemma recursive_spine_reads_fit_candidate g v E ty (sd : sort)
    (candidate : ZFSet -> ZFSet) assignment position spine args :
  informative_result_path ty ->
  enc args ∈ dsetp_spine g v ty E ->
  forallb (fun annot => negb (Sort.is_propositional annot.(aa_scod))) spine = true ->
  assignment position ≡ cur g v ty E candidate ->
  map (fun annot => interp g v assignment annot.(aa_arg)) spine ≡ args ->
  interp g v assignment (mkApps (tRel position) spine) ≡ candidate (enc args).
Proof.
  intros informative fit flags head values.
  destruct (decompose_prod_decls ty sd) as [[ctx result] rs] eqn:telescope.
  destruct (Constructor.elim_tuple_arguments_fit _ _ _ _ _ _ _ _ _ telescope fit)
    as [_ [roundtrip _]].
  have count := encoded_argument_count _ _ (sym roundtrip).
  rewrite (Constructor.elim_tuple_arguments_length _ _ _ _ _ _ telescope) in count.
  apply (Raw.Constructor.Contract.eqS_nat_elim _ _ _ count).
  intros arity. eapply recursive_spine_reads_candidate; eassumption.
Qed.

Local Lemma selected_branch_application kn mib u i def idecl k ctor descriptor
    Δ ci p scrutinee branches actual :
  describes_constructor_branch kn mib u i def idecl k ctor descriptor ->
  elim_body_prefix def.(dbody) Δ (tCase ci p scrutinee branches) ->
  nth_error branches k = Some actual ->
  ∑ spine, actual.(bbody) = mkApps (tRel descriptor.(elim_method_position)) spine.
Proof.
  intros described opened at_branch.
  destruct described as (depth & source & spine & outer & local_depth &
    at_body & _ & _ & body & _ & _).
  have selected := BranchLayout.elim_branch_at_prefix _ _ _ _ _ _ _ _ opened at_branch.
  rw at_body in selected. injection selected as _ <-.
  now exists spine.
Qed.

Local Lemma all_counted_decls_are_assumptions (ctx : context) q decl :
  context_assumptions ctx = #|ctx| ->
  nth_error ctx q = Some decl ->
  decl.(decl_body) = None.
Proof.
  induction ctx as [|[na [value|] A s] ctx IH] in q |- *;
    cbn [length context_assumptions decl_body]; intros counted found.
  - now destruct q.
  - have h := context_assumptions_length_bound ctx. simpl in counted. lia.
  - destruct q as [|q]; cbn [nth_error] in found.
    + now injection found as <-.
    + apply (IH q); [simpl in counted; lia|exact found].
Qed.

Local Lemma accepted_actual_method_type_slot kn mib u s i
    (def : BasicAst.def sort term) idecl k ctor descriptor
    canonical canonical_def Δ ci p scrutinee branches actual :
  nth_error mib.(ind_bodies) i = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton canonical_def.(dtype)) ->
  nl (annotation_skeleton def.(dbody)) = nl (annotation_skeleton canonical_def.(dbody)) ->
  elim_body_prefix def.(dbody) Δ (tCase ci p scrutinee branches) ->
  nth_error branches k = Some actual ->
  describes_constructor_branch kn mib u i def idecl k ctor descriptor ->
  ∑ q decl, descriptor.(elim_method_position) = (#|actual.(bcontext)| + q)%nat ×
    nth_error (fst (fst (decompose_prod_decls def.(dtype) def.(dsort)))) q = Some decl ×
    decl.(decl_body) = None.
Proof.
  intros component_at ctor_at generated canonical_at retained_type retained_body
    opened actual_at described.
  destruct (BranchDescriptors.eliminator_method_arguments_from_layout
    kn mib u s canonical i canonical_def def generated canonical_at retained_body
    idecl k ctor component_at ctor_at)
    as (depth & body_branch & spine & outer & locals & branch_at & branch_size & _).
  have selected := BranchLayout.elim_branch_at_prefix _ _ _ _ _ _ _ _ opened actual_at.
  rw branch_at in selected. injection selected as _ <-.
  destruct described as (_ & _ & _ & _ & _ & _ & _ & position & _).
  pose (skeleton := guard_block_skeleton mib).
  have component_skel : nth_error skeleton.(ind_bodies) i =
      Some (guard_inductive_skeleton idecl).
  { unfold skeleton. cbn [guard_block_skeleton ind_bodies]. now rw nth_error_map component_at. }
  have ctor_skel : nth_error (guard_inductive_skeleton idecl).(ind_ctors) k =
      Some (guard_constructor_skeleton ctor).
  { cbn [guard_inductive_skeleton ind_ctors]. now rw nth_error_map ctor_at. }
  destruct (StructuralTelescope.generated_eliminator_structural_telescope
    _ _ _ _ _ _ _ generated canonical_at)
    as (component & uniform & nonuniform & methods & result & found_component &
        params & assumptions & method_count & canonical_type).
  fold skeleton in found_component, params, assumptions, method_count, canonical_type.
  rw component_skel in found_component. injection found_component as <-.
  have ctor_position := PCUICEliminatorsCorrect.constructors_nth _ _ _ _ _ component_skel ctor_skel.
  have ctor_bound := nth_error_Some_length ctor_position.
  pose (previous := fold_left (fun n body => n + #|body.(ind_ctors)|)
    (firstn i skeleton.(ind_bodies)) 0).
  pose (slot := (#|constructors skeleton| - S (previous + k))%nat).
  pose (varying := make_return_context kn u i (guard_inductive_skeleton idecl)
    uniform nonuniform (#|skeleton.(ind_bodies)| + #|methods|)).
  pose (q := (#|varying| + slot)%nat).
  have slot_bound : slot < #|methods| by (unfold slot; lia).
  destruct (nth_error methods slot) as [canonical_decl|] eqn:decl_at.
  2: { apply nth_error_None in decl_at. lia. }
  have canonical_assumption : canonical_decl.(decl_body) = None.
  { eapply all_counted_decls_are_assumptions; [|exact decl_at]. now rw assumptions method_count. }
  have method_at : nth_error
      (varying ++ GenerationLayout.body_outer kn u skeleton s uniform nonuniform methods)
      q = Some canonical_decl.
  { unfold q.
    rewrite (nth_error_app_ge varying (GenerationLayout.body_outer kn u skeleton s uniform nonuniform methods)
      (#|varying| + slot)%nat (Nat.le_add_r _ _)).
    replace (#|varying| + slot - #|varying|)%nat with slot by lia.
    unfold GenerationLayout.body_outer.
    rw nth_error_app1; [exact slot_bound|exact decl_at]. }
  destruct (decompose_prod_decls def.(dtype) def.(dsort))
    as [[T actual_result] actual_sort] eqn:actual_type.
  destruct (StructuralTelescope.retained_method_telescope
    _ _ _ _ _ _ _ _ _ _ retained_type actual_type canonical_type) as [context_eq _].
  fold varying in context_eq.
  destruct (StructuralTelescope.retained_method_binder_at _ _ _ _ context_eq method_at)
    as [actual_decl [actual_found [body_kind _]]].
  exists q, actual_decl. split; [|split; [exact actual_found|]].
  - unfold elim_method_index in position. fold skeleton in position. rw params in position.
    fold previous slot in position.
    assert (fields_size : #|(guard_constructor_skeleton ctor).(cstr_args)| = #|ctor.(cstr_args)|).
    { cbn [guard_constructor_skeleton cstr_args].
      unfold recursive_skeleton_context, map_context_su. now rw length_map. }
    rw fields_size -branch_size in position.
    unfold q, varying. rw make_return_context_length. lia.
  - rw canonical_assumption in body_kind.
    destruct actual_decl as [na [value|] A s']; [discriminate|reflexivity].
Qed.

(** The method value comes from an assumption of the parent telescope.
    Opening the body reads that argument independently of the recursive values. *)
Local Lemma accepted_method_head_member g v E ambient tuple kn mib u s i
    (def : BasicAst.def sort term) idecl k ctor descriptor
    canonical canonical_def Δ ci p scrutinee branches actual fields :
  nth_error mib.(ind_bodies) i = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton canonical_def.(dtype)) ->
  nl (annotation_skeleton def.(dbody)) = nl (annotation_skeleton canonical_def.(dbody)) ->
  elim_body_prefix def.(dbody) Δ (tCase ci p scrutinee branches) ->
  case_at_declared_result def.(dtype) def.(dbody) ->
  nth_error branches k = Some actual ->
  describes_constructor_branch kn mib u i def idecl k ctor descriptor ->
  tuple ∈ dsetp_spine g v def.(dtype) E ->
  ∑ q decl,
    descriptor.(elim_method_position) = (#|actual.(bcontext)| + q)%nat ×
    nth_error (fst (fst (decompose_prod_decls def.(dtype) def.(dsort)))) q = Some decl ×
    decl.(decl_body) = None ×
    Box (ctx_env descriptor.(elim_branch_depth) fields
      (Entry.elim_entry_environment g v def.(dbody) ambient tuple)
      descriptor.(elim_method_position) ∈
      interp g v (fun j => denv g v def.(dtype) E tuple (S q + j)) decl.(decl_type)).
Proof.
  intros component_at ctor_at generated canonical_at retained_type retained_body
    opened case_at_result at_branch described tuple_fit.
  destruct (accepted_actual_method_type_slot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    component_at ctor_at generated canonical_at retained_type retained_body opened at_branch described)
    as (q & decl & position & found & assumption).
  destruct (described_selected_case_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _
    described opened) as [branch [selected width]].
  rw at_branch in selected. injection selected as <-.
  destruct (decompose_prod_decls def.(dtype) def.(dsort))
    as [[T result] result_sort] eqn:telescope.
  cbn in found.
  exists q, decl. split; [exact position|]. split; [exact found|].
  split; [exact assumption|]. constructor.
  have q_bound := nth_error_Some_length found.
  have reversed : nth_error (List.rev T) (#|T| - S q) = Some decl
    by now rw -nth_error_rev.
  destruct (Constructor.elim_tuple_arguments_fit _ _ _ _ _ _ _ _ _ telescope tuple_fit)
    as [typed [_ env_eq]].
  have member := tsat_nth g v _ _ _ _ _ typed reversed assumption.
  rw List.length_rev in member.
  replace (#|T| - S (#|T| - S q)) with q in member by lia.
  replace (#|T| - (#|T| - S q)) with (S q) in member by lia.
  assert (declared_member : denv g v def.(dtype) E tuple q ∈
    interp g v (fun j => denv g v def.(dtype) E tuple (S q + j)) decl.(decl_type)).
  { refine (transpS (fun x => x ∈ _) (env_eq q) _).
    refine (transpS (fun X => _ ∈ X) _ member).
    apply interp_ext. intro j. exact (env_eq (S q + j)). }
  have kinds := case_prefix_declaration_kinds _ _ _ _ _ _ _ _ opened case_at_result telescope.
  have lengths := f_equal (@length bool) kinds. rw !length_map in lengths.
  assert (aligned : eliminator_entry_aligned def.(dtype) def.(dbody)).
  { rw -eliminator_entry_aligned_retained retained_type retained_body eliminator_entry_aligned_retained.
    eapply generated_eliminator_entry_aligned; eassumption. }
  assert (actual_is_declared :
    Entry.elim_entry_environment g v def.(dbody) ambient tuple q ≡
    denv g v def.(dtype) E tuple q).
  { eapply Entry.opened_declared_assumption_agrees; try eassumption.
    now symmetry. }
  rewrite position width. unfold ctx_env at 1.
  rw (proj2 (Nat.ltb_ge _ _) (Nat.le_add_r _ _)).
  replace (#|actual.(bcontext)| + q - #|actual.(bcontext)|)%nat with q by lia.
  exact (transpS (fun x => x ∈ _) (sym actual_is_declared) declared_member).
Qed.

(** The erased binder names and sort annotations preserve arity. *)
Local Lemma retained_context_assumption_count ctx :
  context_assumptions (nlctx (recursive_skeleton_context ctx)) = context_assumptions ctx.
Proof.
  induction ctx as [|[na [value|] A s] ctx IH]; [reflexivity| |].
  all: cbn [nlctx recursive_skeleton_context map_context_su map map_decl_su
    map_decl_anon context_assumptions decl_body option_map]; now rw IH.
Qed.

(** Locate the actual method in the corresponding generated block, and
    recover both its retained type and the number of arguments it consumes. *)
Local Lemma accepted_method_declaration_layout kn mib u s i
    (def : BasicAst.def sort term) idecl k ctor descriptor
    canonical canonical_def Δ ci p scrutinee branches actual q decl :
  nth_error mib.(ind_bodies) i = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton canonical_def.(dtype)) ->
  nl (annotation_skeleton def.(dbody)) = nl (annotation_skeleton canonical_def.(dbody)) ->
  elim_body_prefix def.(dbody) Δ (tCase ci p scrutinee branches) ->
  nth_error branches k = Some actual ->
  describes_constructor_branch kn mib u i def idecl k ctor descriptor ->
  descriptor.(elim_method_position) = (#|actual.(bcontext)| + q)%nat ->
  nth_error (decompose_prod_decls def.(dtype) def.(dsort)).1.1 q = Some decl ->
  let skeleton := guard_block_skeleton mib in
  let previous := fold_left (fun n body => (n + #|body.(ind_ctors)|)%nat)
    (firstn i skeleton.(ind_bodies)) 0 in
  let slot := (#|constructors skeleton| - S (previous + k))%nat in
  ∑ uniform nonuniform methods canonical_decl,
    get_params_sep (count_uniform_parameters kn skeleton) skeleton u = (uniform, nonuniform) ×
    make_ctor_context kn u skeleton s uniform nonuniform
      (make_pred_context kn u skeleton s uniform nonuniform) (constructors skeleton) 0 [] = Some methods ×
    nth_error methods slot = Some canonical_decl ×
    q = (#|make_return_context kn u i (guard_inductive_skeleton idecl) uniform nonuniform
      (#|skeleton.(ind_bodies)| + #|methods|)| + slot)%nat ×
    nl (annotation_skeleton decl.(decl_type)) =
      nl (annotation_skeleton canonical_decl.(decl_type)) ×
    #|descriptor.(elim_method_arguments)| =
      context_assumptions (decompose_prod_decls decl.(decl_type) decl.(decl_sort)).1.1.
Proof.
  intros component_at ctor_at generated canonical_at retained_type retained_body
    opened actual_at described actual_position found.
  pose (skeleton := guard_block_skeleton mib).
  have idecl_skel : nth_error skeleton.(ind_bodies) i = Some (guard_inductive_skeleton idecl).
  { unfold skeleton. cbn [guard_block_skeleton ind_bodies]. now rw nth_error_map component_at. }
  have ctor_skel : nth_error (guard_inductive_skeleton idecl).(ind_ctors) k =
      Some (guard_constructor_skeleton ctor).
  { cbn [guard_inductive_skeleton ind_ctors]. now rw nth_error_map ctor_at. }
  destruct (BranchDescriptors.elim_generated_closed_method_arguments_with_origins
    _ _ _ _ _ _ _ _ _ _ generated canonical_at idecl_skel ctor_skel)
    as (depth & canonical_branch & canonical_spine & canonical_branch_at & canonical_call &
      canonical_width & _ & _ &
      (uniform & nonuniform & methods & canonical_decl & params & methods_made & method_at & arity) &
      _).
  destruct (elim_branch_at_retained_equal _ _ _ _ _ retained_body canonical_branch_at)
    as [matched [matched_at same_branch]].
  pose proof (elim_branch_at_prefix _ _ _ _ _ _ _ _ opened actual_at) as selected.
  rw matched_at in selected. injection selected as depth_eq <-.
  destruct described as (actual_depth & actual' & spine & outer & local_depth &
    actual'_at & _ & position & body & _ & arguments & _).
  rw matched_at in actual'_at. injection actual'_at as <- <-.
  have same_body := f_equal bbody same_branch.
  cbn [elim_retained_branch nl_branch map_branch bbody] in same_body.
  destruct (elim_method_application_retained_equal _ _ _ _ same_body canonical_call)
    as [actual_spine [actual_call same_args]].
  rw -position in actual_call.
  destruct (mkApps_notApp_inj (tRel _) (tRel _) spine actual_spine eq_refl eq_refl
    (eq_trans (eq_sym body) actual_call)) as [_ <-].
  have argument_count := f_equal (@length term) same_args.
  rw !length_map in argument_count.
  have applied_count : #|descriptor.(elim_method_arguments)| = #|canonical_spine|.
  { now rewrite -(All2_length arguments) length_map argument_count. }

  destruct (StructuralTelescope.generated_eliminator_structural_entry
    _ _ _ _ _ _ _ generated canonical_at)
    as (component & uniform' & nonuniform' & methods' & result &
      at_component & params' & _ & methods_count & canonical_type & _ & methods_made' & _).
  fold skeleton in at_component, params', methods_count, canonical_type, methods_made'.
  rw idecl_skel in at_component. injection at_component as <-.
  fold skeleton in params, methods_made, method_at, canonical_call, position.
  rw params in params'. injection params' as <- <-.
  rw methods_made in methods_made'. injection methods_made' as <-.
  pose (previous := fold_left (fun n body => (n + #|body.(ind_ctors)|)%nat)
    (firstn i skeleton.(ind_bodies)) 0).
  pose (slot := (#|constructors skeleton| - S (previous + k))%nat).
  pose (varying := make_return_context kn u i (guard_inductive_skeleton idecl)
    uniform nonuniform (#|skeleton.(ind_bodies)| + #|methods|)).
  assert (actual_width : #|matched.(bcontext)| = #|(guard_constructor_skeleton ctor).(cstr_args)|).
  { have same_length := f_equal (fun br => #|br.(bcontext)|) same_branch.
    unfold elim_retained_branch, nl_branch, map_branch, erased_context in same_length.
    cbn [bcontext] in same_length. now rw !length_map canonical_width in same_length. }
  have q_exact : q = (#|varying| + slot)%nat.
  { unfold elim_method_index in position. fold skeleton in position. rw params in position.
    fold previous slot in position. rw actual_width in actual_position.
    unfold varying. rw make_return_context_length. lia. }
  have closed_method : nth_error
      (varying ++ GenerationLayout.body_outer kn u skeleton s uniform nonuniform methods)
      q = Some canonical_decl.
  { rw q_exact. unfold GenerationLayout.body_outer.
    rewrite (nth_error_app_ge varying _ _ (Nat.le_add_r _ _)).
    replace (#|varying| + slot - #|varying|)%nat with slot by lia.
    rewrite nth_error_app1; [exact (nth_error_Some_length method_at)|exact method_at]. }
  destruct (decompose_prod_decls def.(dtype) def.(dsort))
    as [[T actual_result] actual_sort] eqn:actual_type.
  destruct (StructuralTelescope.retained_method_telescope
    _ _ _ _ _ _ _ _ _ _ retained_type actual_type canonical_type) as [context_eq _].
  destruct (StructuralTelescope.retained_method_binder_at _ _ _ _ context_eq closed_method)
    as [actual_decl [actual_found [_ retained_decl]]].
  cbn [fst] in found. rw actual_found in found. injection found as <-.
  destruct (decompose_prod_decls actual_decl.(decl_type) actual_decl.(decl_sort))
    as [[actual_tel actual_head] actual_result_sort] eqn:actual_shape.
  destruct (decompose_prod_decls canonical_decl.(decl_type) canonical_decl.(decl_sort))
    as [[canonical_tel canonical_head] canonical_result_sort] eqn:canonical_shape.
  destruct (StructuralTelescope.retained_method_telescope
    _ _ _ _ _ _ _ _ _ _ retained_decl actual_shape canonical_shape) as [same_tel _].
  have count := f_equal context_assumptions same_tel.
  rewrite !retained_context_assumption_count in count.
  exists uniform, nonuniform, methods, canonical_decl.
  split; [exact params|]. split; [exact methods_made|]. split; [exact method_at|].
  split; [exact q_exact|]. split; [exact retained_decl|].
  cbn [fst]. exact (eq_trans applied_count (eq_trans arity (eq_sym count))).
Qed.

(** Evaluate a method's ordinary arguments in the selected constructor
    witness environment. Recursive arguments use that same witness to
    construct their hypotheses. For a proof-valued scrutinee, the
    scrutinee itself may carry no information about the witness. *)
Local Definition native_method_arguments g v u kn mib ctor params fields s
    (opened : nat -> ZFSet) (descriptor : eliminator_branch)
    (recur : Raw.Constructor.eliminator_input -> ZFSet) : list ZFSet :=
  let w := subst_instance_valuation u v in
  let assignments := map (tenv g w (ctel ctor) (penv g w mib params) fields)
    (seq 0 #|ctor.(cstr_args)|) in
  let branch_environment := ctx_env descriptor.(elim_branch_depth) assignments opened in
  map (raw_method_argument g v u kn mib ctor params fields s branch_environment recur)
    descriptor.(elim_method_arguments).

(** A decoder equation suffices to reuse the witness arguments when
    interpreting the actual constructor branch. *)
Local Lemma native_method_arguments_decode g v u kn mib i k ctor params fields value s
    opened descriptor recur :
  constructor_branch_assignment_agrees g v u kn mib i k ctor params fields value ->
  map (raw_method_argument g v u kn mib ctor params fields s
    (ctx_env descriptor.(elim_branch_depth) (g.(g_branch) (mkInd kn i) k u v params value) opened)
    recur) descriptor.(elim_method_arguments) ≡
  native_method_arguments g v u kn mib ctor params fields s opened descriptor recur.
Proof.
  unfold constructor_branch_assignment_agrees, native_method_arguments.
  exact (fun agrees => fequal (fun assignments =>
    map (raw_method_argument g v u kn mib ctor params fields s
      (ctx_env descriptor.(elim_branch_depth) assignments opened) recur)
      descriptor.(elim_method_arguments)) agrees).
Qed.

(** Inside the declared constructor context the witness assignment
    supplies the value of each declaration, including let definitions. *)
Local Lemma native_constructor_argument_value g v u mib ctor params fields
    (opened : nat -> ZFSet) depth q :
  q < #|ctor.(cstr_args)| ->
  q < depth ->
  let w := subst_instance_valuation u v in
  let values := tenv g w (ctel ctor) (penv g w mib params) fields in
  ctx_env depth (map values (seq 0 #|ctor.(cstr_args)|)) opened q ≡ values q.
Proof.
  intros at_field at_depth. cbn zeta.
  unfold ctx_env. rewrite (proj2 (Nat.ltb_lt _ _) at_depth).
  set (values := tenv g _ _ _ _).
  assert (at_value : nth_error (map values (seq 0 #|ctor.(cstr_args)|)) q = Some (values q)).
  { rewrite nth_error_map nth_error_seq.
    now rewrite (proj2 (Nat.ltb_lt _ _) at_field). }
  rewrite (nth_error_nth _ _ _ at_value). reflexivity.
Qed.

(** Each remaining binder aligns with the generated induction hypothesis.
    At the end, the value provided by the recursive read inhabits the motive. *)
Local Fixpoint hypothesis_type_fit g v w (s : sort) (ty hyp : term)
    (native actual : nat -> ZFSet) (leaf : ZFSet -> ZFSet) : SProp :=
  match ty with
  | tProd _ _ _ dom codom =>
      match hyp with
      | tProd _ _ sB dom' codom' =>
          if Bool.eqb (Sort.is_propositional s) (Sort.is_propositional sB) then
            interp g w native dom ≡ interp g v actual dom' ∧
            (forall a, a ∈ interp g v actual dom' ->
              hypothesis_type_fit g v w s codom codom' (scons a native) (scons a actual)
                (fun args => leaf ⟨ a ; args ⟩))
          else FalseS
      | _ => FalseS
      end
  | tLetIn _ _ value _ body _ =>
      match hyp with
      | tLetIn _ _ value' _ body' _ =>
          hypothesis_type_fit g v w s body body' (scons (interp g w native value) native)
            (scons (interp g v actual value') actual) leaf
      | _ => FalseS
      end
  | _ => leaf ∅ ∈ interp g v actual hyp
  end.

Local Lemma raw_hypothesis_curry_member g v w s ty hyp native actual leaf :
  headok g v actual hyp ->
  hypothesis_type_fit g v w s ty hyp native actual leaf ->
  Raw.raw_hypothesis_curry g w s ty native leaf ∈ interp g v actual hyp.
Proof.
  induction ty in hyp, native, actual, leaf |- *;
    cbn [Raw.raw_hypothesis_curry hypothesis_type_fit];
    try solve [intros _ member; exact member];
    destruct hyp;
    cbn [hypothesis_type_fit headok];
    try solve [intros _ []].
  - intros [_ sorted]. cbn [interp].
    destruct (Sort.is_propositional s) eqn:motive,
      (Sort.is_propositional sB0) eqn:propositional; cbn [Bool.eqb];
      try solve [intros []].
    + intros [_ body]. apply empty_in_propPi. intros arg member.
      destruct (sorted arg member) as [codomain ready].
      pose proof (IHty2 _ _ _ _ ready (body arg member)) as result.
      rw (interp_sort_prop v _ propositional) in codomain.
      exact (transpS (fun x => x ∈ _) (in_prop_empty _ _ codomain result) result).
    + intros [domain body].
      refine (transpS (fun X => X ∈ _) (sym (lam_ext _ _ _ _ domain _)) _).
      * intros a _. reflexivity.
      * apply lam_in_pi.
        -- intros arg member. apply lvl_product_cod; [exact propositional|].
           exact (fstS (sorted arg member)).
        -- intros arg member. exact (IHty2 _ _ _ _ (sndS (sorted arg member)) (body arg member)).
  - cbn [interp]. apply IHty3.
Qed.

(** Check the next assumption's type using the supplied prefix of the
    method arguments. This can be used before the remaining arguments
    have been proved to fit. *)


Local Fixpoint hypothesis_telescope_agreement g v w ty body E E' leaf : SProp :=
  match ty, body with
  | tProd _ _ _ dom codom, tLambda _ _ body_sort dom' _ body' =>
      if Sort.is_propositional body_sort then FalseS else
      interp g w E dom ≡ interp g v E' dom' ∧
      (forall a, a ∈ interp g w E dom ->
        hypothesis_telescope_agreement g v w codom body' (scons a E) (scons a E')
          (fun args => leaf (setMkPair a args)))
  | tLetIn _ _ value _ codom _, tLetIn _ _ value' _ body' _ =>
      hypothesis_telescope_agreement g v w codom body'
        (scons (interp g w E value) E) (scons (interp g v E' value') E') leaf
  | tProd _ _ _ _ _, _ | tLetIn _ _ _ _ _ _, _ => FalseS
  | _, _ => leaf ∅ ≡ interp g v E' body
  end.

(** Compare the binder domains and let values of the actual hypothesis
    with the declared recursive argument, before comparing their conclusions. *)
Local Fixpoint hypothesis_local_binder_agreement g v w
    (native actual : nat -> ZFSet) (ty body : term) : SProp :=
  match ty, body with
  | tProd _ _ _ dom codom, tLambda _ _ body_sort dom' _ body' =>
      if Sort.is_propositional body_sort then FalseS else
      interp g w native dom ≡ interp g v actual dom' ∧
      (forall a, a ∈ interp g w native dom ->
        hypothesis_local_binder_agreement g v w (scons a native) (scons a actual) codom body')
  | tLetIn _ _ value _ codom _, tLetIn _ _ value' _ body' _ =>
      interp g w native value ≡ interp g v actual value' ∧
      hypothesis_local_binder_agreement g v w
        (scons (interp g w native value) native)
        (scons (interp g v actual value') actual) codom body'
  | tProd _ _ _ _ _, _ | tLetIn _ _ _ _ _ _, _
  | _, tLambda _ _ _ _ _ _ | _, tLetIn _ _ _ _ _ _ => FalseS
  | _, _ => TrueS
  end.

Local Lemma open_hypothesis_preserves_ambient g v body locals core E tuple j :
  peel_eliminator_hypothesis body = (locals, core) ->
  Entry.elim_entry_environment g v body E tuple (#|locals| + j) = E j.
Proof.
  induction body in locals, core, E, tuple, j |- *;
    cbn [peel_eliminator_hypothesis Entry.elim_entry_environment];
    try solve [intros [= <- <-]; reflexivity].
  all: destruct (peel_eliminator_hypothesis body3) as [inner call] eqn:peeled;
    intros [= <- <-]; rw length_app /=;
    replace (#|inner| + 1 + j)%nat with (#|inner| + S j)%nat by lia;
    exact (IHbody3 _ _ _ _ _ eq_refl).
Qed.

(** The two openings assign the same values to corresponding local
    declarations. The outer assignments can otherwise be unrelated. *)
Local Lemma open_hypothesis_local_values g v w
    (native actual : nat -> ZFSet) ty body locals core tuple shared :
  peel_eliminator_hypothesis body = (locals, core) ->
  hypothesis_local_binder_agreement g v w native actual ty body ->
  tuple ∈ dsetp_spine g w ty native ->
  (forall j, j < shared -> actual j ≡ native j) ->
  forall j, j < #|locals| + shared ->
    Entry.elim_entry_environment g v body actual tuple j ≡ denv g w ty native tuple j.
Proof.
  induction ty in native, actual, body, locals, core, tuple, shared |- *;
    destruct body; cbn [peel_eliminator_hypothesis hypothesis_local_binder_agreement
      Entry.elim_entry_environment denv];
    try solve [intros _ []];
    try solve [intros [= <- <-] _ _ eq j bound; exact (eq j bound)].
  - destruct (peel_eliminator_hypothesis body3) as [inner call] eqn:peeled.
    intros [= <- <-]. destruct (Sort.is_propositional sB0); [intros []|].
    intros [_ sub] fit agrees j bound.
    apply in_dsetp_spine_prod in fit.
    destruct fit as [arg [arg_fit [tail [tail_fit tuple_eq]]]].
    destruct (sym tuple_eq).
    refine (trans _ (trans
      (IHty2 (scons arg native) (scons arg actual) body3 inner call tail (S shared)
        peeled (sub arg arg_fit) tail_fit _ j _) _)).
    + exact (fequal2 (fun a t => Entry.elim_entry_environment g v body3 (scons a actual) t j)
        (pfst_pair _ _) (psnd_pair _ _)).
    + intros [|k] in_prefix; [reflexivity|]. apply agrees. lia.
    + rw length_app /= in bound. lia.
    + exact (fequal2 (fun a t => denv g w ty2 (scons a native) t j)
        (sym (pfst_pair _ _)) (sym (psnd_pair _ _))).
  - destruct (peel_eliminator_hypothesis body3) as [inner call] eqn:peeled.
    intros [= <- <-] [same_value sub] fit agrees j bound.
    refine (IHty3 _ _ body3 inner call tuple (S shared) peeled sub fit _ j _).
    + intros [|k] in_prefix; [exact (sym same_value)|]. apply agrees. lia.
    + rw length_app /= in bound. lia.
Qed.

Local Lemma hypothesis_telescope_agreement_from_leaf g v w
    (native actual : nat -> ZFSet) ty body locals core leaf :
  peel_eliminator_hypothesis body = (locals, core) ->
  hypothesis_local_binder_agreement g v w native actual ty body ->
  (forall tuple, tuple ∈ dsetp_spine g w ty native ->
    leaf tuple ≡ interp g v (Entry.elim_entry_environment g v body actual tuple) core) ->
  hypothesis_telescope_agreement g v w ty body native actual leaf.
Proof.
  induction ty in native, actual, body, locals, core, leaf |- *;
    destruct body; cbn [peel_eliminator_hypothesis hypothesis_local_binder_agreement
      hypothesis_telescope_agreement Entry.elim_entry_environment];
    try solve [intros _ []];
    try solve [intros [= <- <-] _ at_leaf; exact (at_leaf ∅ empty_in_oneS)].
  - destruct (peel_eliminator_hypothesis body3) as [inner call] eqn:peeled.
    intros [= <- <-]. destruct (Sort.is_propositional sB0); [intros []|].
    intros [domain sub] at_leaf; split; [exact domain|].
    intros arg arg_mem. eapply IHty2; [exact peeled|exact (sub arg arg_mem)|].
    intros tail tail_mem.
    refine (trans (at_leaf _ (pair_in_dsetp_spine _ _ _ _ _ _ _ _ _ _ arg_mem tail_mem)) _).
    apply interp_ext. intro j.
    exact (fequal2 (fun a t => Entry.elim_entry_environment g v body3 (scons a actual) t j)
      (pfst_pair _ _) (psnd_pair _ _)).
  - destruct (peel_eliminator_hypothesis body3) as [inner call] eqn:peeled.
    intros [= <- <-] [_ sub] at_leaf.
    eapply IHty3; [exact peeled|exact sub|exact at_leaf].
Qed.

Local Lemma interp_hypothesis_telescope_agrees g v w s ty body E E' leaf :
  Sort.is_propositional s = false ->
  hypothesis_telescope_agreement g v w ty body E E' leaf ->
  Raw.raw_hypothesis_curry g w s ty E leaf ≡ interp g v E' body.
Proof.
  intros informative.
  induction ty in body, E, E', leaf |- *;
    cbn [Raw.raw_hypothesis_curry];
    try solve [intro agrees; exact agrees];
    destruct body; cbn [hypothesis_telescope_agreement interp];
    try solve [intros []].
  - destruct (Sort.is_propositional sB0); [intros []|].
    intros [domain agree]. rw informative.
    apply lam_ext; [exact domain|].
    intros a member. now apply IHty2, agree.
  - apply IHty3.
Qed.

(* Give the comparison one local goal per binder of a recursive field. *)
Local Definition raw_method_hypothesis_agreement g v u kn mib ctor params fields actual_env
    (recur : Raw.Constructor.eliminator_input -> ZFSet) argument slot : SProp :=
  match slot with
  | MethodArgument _ => FalseS
  | MethodHypothesis source_position _ component _ _ _ =>
    match raw_hypothesis_source ctor source_position with
    | None => FalseS
    | Some (field, head_args) =>
      let w := subst_instance_valuation u v in
      let values := tenv g w (ctel ctor) (penv g w mib params) fields in
      let field_env := fun j => values (S source_position + j) in
      hypothesis_telescope_agreement g v w field.(decl_type) argument field_env actual_env
        (fun tuple => recur (Raw.raw_field_input g v u kn mib ctor params fields
          source_position field component head_args tuple))
    end
  end.

(** Agreement needs the recursive values only on tuples fitting the raw
    field's telescope. Under a product, extend the tuple by one argument. *)
Local Lemma hypothesis_telescope_agreement_ext g v w ty body E E' leaf leaf' :
  hypothesis_telescope_agreement g v w ty body E E' leaf ->
  (forall tuple, tuple ∈ dsetp_spine g w ty E -> leaf' tuple ≡ leaf tuple) ->
  hypothesis_telescope_agreement g v w ty body E E' leaf'.
Proof.
  induction ty in body, E, E', leaf, leaf' |- *;
    cbn [hypothesis_telescope_agreement];
    try solve [
      intros same agree;
      exact (trans (agree ∅ empty_in_oneS) same)
    ];
    destruct body; cbn [hypothesis_telescope_agreement];
    try solve [intros []].
  - destruct (Sort.is_propositional sB0); [intros []|].
    intros [same_domain same_body] agree. split; [exact same_domain|].
    intros value member. eapply IHty2.
    + exact (same_body value member).
    + intros tuple fits. apply agree.
      exact (Graph.pair_in_dsetp_spine _ _ _ _ _ _ _ _ _ _ member fits).
  - exact (IHty3 _ _ _ _ _).
Qed.

Local Lemma raw_method_hypothesis_agreement_ext g v u kn mib ctor params fields
    actual_env recur recur' argument slot :
  (forall input, raw_method_argument_reads g v u kn mib ctor params fields slot input ->
    recur' input ≡ recur input) ->
  raw_method_hypothesis_agreement g v u kn mib ctor params fields actual_env recur argument slot ->
  raw_method_hypothesis_agreement g v u kn mib ctor params fields actual_env recur' argument slot.
Proof.
  destruct slot as [term|source_position locals component varying indices scrutinee]; [exact (fun _ h => h)|].
  cbn [raw_method_argument_reads raw_method_hypothesis_agreement].
  destruct (raw_hypothesis_source ctor source_position) as [[field head_args]|];
    [|exact (fun _ h => h)].
  cbn zeta. intros agree same.
  eapply hypothesis_telescope_agreement_ext; [exact same|].
  intros tuple fits. apply agree. exists tuple. split; [exact fits|reflexivity].
Qed.

(* A method slot is either a lookup in the constructor context, a lookup
   of a leading assumption, or an application that supplies an IH. *)
Local Definition branch_slot_agreement
    (hypothesis_agrees : term -> eliminator_argument -> SProp) (width : nat) (prefix : context)
    (argument : term) (slot : eliminator_argument) : Type :=
  match slot with
  | MethodArgument term =>
      ∑ q, argument = tRel q × term = tRel q ×
        ((q < width) + (∑ j decl, q = (width + j)%nat ×
          nth_error prefix j = Some decl × decl.(decl_body) = None))%type
  | MethodHypothesis _ _ _ _ _ _ =>
      Box (hypothesis_agrees argument slot)
  end.

Local Lemma branch_slot_values_agree g v body prefix core E E' tuple fields width
    kn mib u ctor params raw_fields s recur arguments slots :
  Sort.is_propositional s = false ->
  elim_body_prefix body prefix core ->
  let graph_env := ctx_env width fields (Entry.elim_entry_environment g v body E tuple) in
  let actual_env := ctx_env width fields (Entry.elim_entry_environment g v body E' tuple) in
  let evaluate := raw_method_argument g v u kn mib ctor params raw_fields s graph_env recur in
  All2 (branch_slot_agreement
    (raw_method_hypothesis_agreement g v u kn mib ctor params raw_fields actual_env recur)
    width prefix) arguments slots ->
  map evaluate slots ≡ map (interp g v actual_env) arguments.
Proof.
  intros informative opened graph_env actual_env evaluate related.
  induction related as [|argument slot arguments slots aligned rest IH]; cbn [map].
  - constructor.
  - refine (fequal2 (fun x y => x :: y) _ IH).
    destruct slot as [term|source_position locals component varying indices scrutinee].
    + destruct aligned as (q & actual_term & method_term & position).
      rewrite actual_term method_term.
      change (ctx_env width fields (Entry.elim_entry_environment g v body E tuple) q ≡
        ctx_env width fields (Entry.elim_entry_environment g v body E' tuple) q).
      unfold ctx_env.
      destruct position as [below|[j [decl [-> [found assumption]]]]].
      * now rw (proj2 (Nat.ltb_lt _ _) below).
      * rw (proj2 (Nat.ltb_ge _ _) (Nat.le_add_r _ _)).
        replace (width + j - width)%nat with j by lia.
        now rewrite (opened_assumption_independent g v body prefix core E E' tuple j decl opened found assumption).
    + destruct aligned as [same].
      cbn [raw_method_hypothesis_agreement] in same.
      unfold evaluate. cbn [raw_method_argument].
      destruct (raw_hypothesis_source ctor source_position)
        as [[field head_args]|]; [|destruct same].
      unfold Raw.raw_field_hypothesis.
      now apply interp_hypothesis_telescope_agrees.
Qed.

Local Lemma selected_branch_argument_layout kn mib u i def idecl k ctor descriptor
    Δ ci p scrutinee branches actual spine :
  describes_constructor_branch kn mib u i def idecl k ctor descriptor ->
  elim_body_prefix def.(dbody) Δ (tCase ci p scrutinee branches) ->
  nth_error branches k = Some actual ->
  actual.(bbody) = mkApps (tRel descriptor.(elim_method_position)) spine ->
  ∑ outer local_depth, All2 (describes_argument
    (mib.(ind_npars) - count_uniform_parameters kn (guard_block_skeleton mib))
    outer #|mib.(ind_bodies)| local_depth (guard_constructor_skeleton ctor).(cstr_args) kn
      (elim_field_lifting kn (guard_block_skeleton mib) u (guard_inductive_skeleton idecl)))
    (map aa_arg spine) descriptor.(elim_method_arguments) ×
    elim_binder_kinds outer = elim_outer_kinds kn (guard_block_skeleton mib) u ×
    (#|outer| + local_depth = #|actual.(bcontext)| + #|Δ|)%nat.
Proof.
  intros described opened at_branch body.
  destruct described as (depth & source & source_spine & outer & local_depth &
    at_body & _ & _ & source_body & scoped & arguments & outer_kinds).
  have selected := BranchLayout.elim_branch_at_prefix _ _ _ _ _ _ _ _ opened at_branch.
  rw at_body in selected. injection selected as <- <-.
  destruct (mkApps_notApp_inj (tRel _) (tRel _) source_spine spine eq_refl eq_refl
    (eq_trans (eq_sym source_body) body))
    as [_ <-].
  exists outer, local_depth. exact (arguments, (outer_kinds, scoped)).
Qed.

Local Lemma branch_slot_evidence_from_layout nuniform outer nfix depth raw_fields kn lifting
    (hypothesis_agrees : term -> eliminator_argument -> SProp) width prefix arguments slots :
  All2 (describes_argument nuniform outer nfix depth raw_fields kn lifting) arguments slots ->
  (forall q, In (tRel q) arguments ->
    ((q < width) + (∑ j decl, q = (width + j)%nat ×
      nth_error prefix j = Some decl × decl.(decl_body) = None))%type) ->
  (forall position argument source_position locals component varying indices scrutinee,
    nth_error arguments position = Some argument ->
    nth_error slots position = Some (MethodHypothesis source_position locals component varying indices scrutinee) ->
    hypothesis_agrees argument (MethodHypothesis source_position locals component varying indices scrutinee)) ->
  All2 (branch_slot_agreement hypothesis_agrees width prefix) arguments slots.
Proof.
  intros layout. induction layout as [|argument slot arguments slots aligned rest IH];
    intros ordinary recursive; [constructor|].
  constructor.
  - destruct slot as [term|source_position locals component varying indices scrutinee].
    + destruct aligned as [view described].
      destruct view; cbn [describe_argument] in described; [|discriminate].
      injection described as term_eq. subst term. exists i. split; [reflexivity|].
      split; [reflexivity|]. apply ordinary. now left.
    + constructor. exact (recursive 0 _ _ _ _ _ _ _ eq_refl eq_refl).
  - apply IH.
    + intros q member. apply ordinary. now right.
    + intros position argument' source_position locals component varying indices scrutinee at_argument at_slot.
      exact (recursive (S position) _ _ _ _ _ _ _ at_argument at_slot).
Qed.

(* A non-uniform method argument points to an assumption in the original
   lambda prefix. The generator's index skips the constructor and indices. *)
Local Lemma accepted_nonuniform_argument_body_slot kn mib u s i
    (def : BasicAst.def sort term) idecl canonical canonical_def
    Δ core width q :
  nth_error mib.(ind_bodies) i = Some idecl ->
  gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton canonical_def.(dtype)) ->
  elim_body_prefix def.(dbody) Δ core ->
  case_at_declared_result def.(dtype) def.(dbody) ->
  In (tRel q) (context_arguments
    (snd (get_params_sep
      (count_uniform_parameters kn (guard_block_skeleton mib)) (guard_block_skeleton mib) u))
    (width + S #|get_indices u (guard_inductive_skeleton idecl)|)) ->
  ∑ j decl, q = (width + j)%nat ×
    nth_error Δ j = Some decl × decl.(decl_body) = None.
Proof.
  intros component_at generated canonical_at retained_type opened case_at_result member.
  pose (skeleton := guard_block_skeleton mib).
  have component_skel : nth_error skeleton.(ind_bodies) i =
      Some (guard_inductive_skeleton idecl).
  { unfold skeleton. cbn [guard_block_skeleton ind_bodies]. now rw nth_error_map component_at. }
  destruct (StructuralTelescope.generated_eliminator_structural_telescope
    _ _ _ _ _ _ _ generated canonical_at)
    as (component & uniform & nonuniform & methods & result & found_component &
        params & _ & _ & canonical_type).
  fold skeleton in found_component, params, canonical_type.
  rw component_skel in found_component. injection found_component as <-.
  fold skeleton in member. rw params /= in member.
  destruct (decompose_prod_decls def.(dtype) def.(dsort))
    as [[T actual_result] actual_sort] eqn:actual_type.
  have body_kinds := case_prefix_declaration_kinds _ _ _ _ _ _ _ _
    opened case_at_result actual_type.
  destruct (StructuralTelescope.retained_method_telescope
    _ _ _ _ _ _ _ _ _ _ retained_type actual_type canonical_type) as [context_eq _].
  pose (j := (q - width)%nat).
  assert (at_position : q = (width + j)%nat).
  { destruct (Entry.context_arguments_assumption _ _ _ member) as (n & d & eq & _ & _).
    injection eq as eq. unfold j. lia. }
  assert (body_kind :
    option_map (fun d => isSome d.(decl_body)) (nth_error Δ j) = Some false).
  { destruct (Entry.context_arguments_assumption _ _ _ member)
      as (n & d & eq & found & assumption).
    injection eq as eq.
    pose (indices := get_indices u (guard_inductive_skeleton idecl)).
    pose (extra := (#|skeleton.(ind_bodies)| + #|methods|)%nat).
    pose (varying := make_return_context kn u i (guard_inductive_skeleton idecl)
      uniform nonuniform extra).
    have j_eq : j = (S #|indices| + n)%nat by (unfold j, indices; lia).
    have in_nonuniform := nth_error_Some_length found.
    have in_varying : j < #|varying|.
    { unfold varying. rw make_return_context_length. unfold indices in j_eq. lia. }
    pose (canonical_decl := lift_decl extra (#|nonuniform| - S n) d).
    assert (canonical_found : nth_error
      (varying ++ GenerationLayout.body_outer kn u skeleton s uniform nonuniform methods)
      j = Some canonical_decl).
    { rewrite (List.nth_error_app1 (n := j) varying _ in_varying).
      unfold varying, make_return_context. fold indices.
      rw j_eq. cbn [nth_error].
      change (nth_error (lift_context extra #|nonuniform| indices ++
        lift_context extra 0 nonuniform) (#|indices| + n)%nat = Some canonical_decl).
      assert (after_indices : #|lift_context extra #|nonuniform| indices| <= #|indices| + n)
        by (rw lift_context_length; lia).
      rewrite (nth_error_app_ge (lift_context extra #|nonuniform| indices)
        (lift_context extra 0 nonuniform) (#|indices| + n)%nat after_indices).
      rw lift_context_length.
      replace (#|indices| + n - #|indices|)%nat with n by lia.
      now rw nth_error_lift_context found. }
    fold varying in context_eq.
    destruct (StructuralTelescope.retained_method_binder_at _ _ _ _ context_eq canonical_found)
      as [actual_decl [actual_found [same_kind _]]].
    assert (canonical_assumption : canonical_decl.(decl_body) = None).
    { destruct d as [na [value|] A ds]; [discriminate assumption|reflexivity]. }
    rw canonical_assumption in same_kind.
    have eq_kinds := f_equal (fun ctx => nth_error ctx j) body_kinds.
    now rw !nth_error_map actual_found /= same_kind in eq_kinds. }
  destruct (nth_error Δ j) as [decl|] eqn:at_body; [|discriminate body_kind].
  exists j, decl. split; [exact at_position|]. split; [exact at_body|].
  destruct decl as [na [value|] A ds]; [discriminate body_kind|reflexivity].
Qed.

Local Lemma selected_ordinary_slot_from_layout kn mib u s i
    (def : BasicAst.def sort term) idecl canonical canonical_def
    Δ ci p scrutinee branches k ctor actual position spine q :
  nth_error mib.(ind_bodies) i = Some idecl ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton canonical_def.(dtype)) ->
  nl (annotation_skeleton def.(dbody)) = nl (annotation_skeleton canonical_def.(dbody)) ->
  elim_body_prefix def.(dbody) Δ (tCase ci p scrutinee branches) ->
  case_at_declared_result def.(dtype) def.(dbody) ->
  nth_error branches k = Some actual ->
  actual.(bbody) = mkApps (tRel position) spine ->
  In (tRel q) (map aa_arg spine) ->
  ((q < #|actual.(bcontext)|) + (∑ j decl, q = (#|actual.(bcontext)| + j)%nat ×
    nth_error Δ j = Some decl × decl.(decl_body) = None))%type.
Proof.
  intros component_at ctor_at generated canonical_at retained_type retained_body
    opened case_at_result at_branch body member.
  destruct (BranchDescriptors.eliminator_method_arguments_from_layout_with_origins
    kn mib u s canonical i canonical_def def generated canonical_at retained_body
    idecl k ctor component_at ctor_at)
    as (depth & source & source_spine & outer & local_depth & at_body & width &
      source_body & scope & arguments & origins & _).
  have selected := BranchLayout.elim_branch_at_prefix _ _ _ _ _ _ _ _ opened at_branch.
  rw at_body in selected. injection selected as _ <-.
  destruct (mkApps_notApp_inj (tRel _) (tRel _) source_spine spine eq_refl eq_refl
    (eq_trans (eq_sym source_body) body)) as [_ <-].
  destruct (q <? #|source.(bcontext)|) eqn:bound.
  - left. now apply Nat.ltb_lt.
  - right. apply Nat.ltb_ge in bound.
    eapply accepted_nonuniform_argument_body_slot; try eassumption.
    destruct (origins q member) as [below|nonuniform]; [lia|exact nonuniform].
Qed.

(** The recursive variable lies behind the constructor and entry binders,
    in the reversed list of candidate functions. *)
Local Lemma candidate_at_recursive_variable g v E mfix
    (candidate : nat * ZFSet -> ZFSet) body prefix core tuple width fields component :
  elim_body_prefix body prefix core ->
  component < #|mfix| ->
  ctx_env width fields (Entry.elim_entry_environment g v body
    (ctx_env #|mfix| (List.rev (Graph.eliminator_values g v E mfix
      (fun j args => candidate (j, args)))) E) tuple)
    (width + (#|prefix| + (#|mfix| - S component))) ≡
  cur g v (fdty mfix component) E (fun args => candidate (component, args)).
Proof.
  intros opened bound.
  unfold ctx_env at 1.
  rw (proj2 (Nat.ltb_ge _ _) (Nat.le_add_r _ _)).
  replace (width + (#|prefix| + (#|mfix| - S component)) - width)%nat
    with (#|prefix| + (#|mfix| - S component))%nat by lia.
  rw (Entry.entry_after_opening _ _ _ _ _ _ _ _ opened).
  unfold ctx_env.
  rw (proj2 (Nat.ltb_lt _ _) (ltac:(lia) : #|mfix| - S component < #|mfix|)).
  pose (values := Graph.eliminator_values g v E mfix (fun j args => candidate (j, args))).
  have reversed_bound : (#|mfix| - S component < #|values|)%nat.
  { unfold values. rw Graph.length_eliminator_values. lia. }
  rewrite (List.rev_nth values ∅ reversed_bound).
  unfold values. rw Graph.length_eliminator_values.
  replace (#|mfix| - S (#|mfix| - S component))%nat with component by lia.
  rw (Graph.nth_eliminator_values g v E mfix (fun j args => candidate (j, args)) component bound).
  reflexivity.
Qed.

(** Variable positions in the native field after inserting the scrutinee,
    indices, motives, and methods, and closing the recursive window. *)
Local Definition closed_field_reference locals older varying indices methods position j :=
  if j <? locals then j
  else if j <? locals + older then S position + j
  else if j <? locals + older + varying then S position + S indices + j
  else S position + S indices + methods + j.

Local Lemma relocated_field_reference locals older varying indices methods position j :
  lift_renaming (S position) locals
    (lift_renaming (S indices) (locals + older)
      (lift_renaming methods (locals + older + varying) j)) =
  closed_field_reference locals older varying indices methods position j.
Proof.
  unfold lift_renaming, closed_field_reference.
  repeat nat_compare_specs; lia.
Qed.

Local Lemma interp_closed_field_term g v u (E F : nat -> ZFSet) (P : kername -> bool)
    t locals older varying indices methods position uniform :
  genv_ok g ->
  wfm P (locals + older + varying + uniform) t ->
  (forall j, j < locals + older + varying + uniform ->
    E (closed_field_reference locals older varying indices methods position j) ≡ F j) ->
  interp g v E (lift (S position) locals
     (lift (S indices) (locals + older)
       (lift methods (locals + older + varying) (subst_instance u t)))) ≡
  interp g (subst_instance_valuation u v) F t.
Proof.
  intros coherent closed values.
  refine (trans _ (interp_subst_instance g v u t F coherent)).
  rw (lift_rename methods (locals + older + varying))
    (lift_rename (S indices) (locals + older))
    (lift_rename (S position) locals).
  rewrite (rename_compose _ _ _) (rename_compose _ _ _).
  refine (trans (interp_rename _ _ _ _ _) _).
  eapply interp_closed.
  - now apply wfm_subst_instance.
  - intros j bound. cbn [ssrfun.comp].
    rewrite relocated_field_reference. exact (values j bound).
Qed.

Section Relocation.
Context (u : Instance.t).
Context (older varying indices methods position uniform : nat).

Local Definition close_field_term (locals : nat) (t : term) : term :=
  lift (S position) locals
    (lift (S indices) (locals + older)
      (lift methods (locals + older + varying) (subst_instance u t))).

Local Definition close_field_telescope (locals : nat) (T : context) : context :=
  lift_context (S position) locals
    (lift_context (S indices) (locals + older)
      (lift_context methods (locals + older + varying) (subst_instance u T))).

Local Lemma close_field_telescope_snoc locals (T : context) (d : context_decl) :
  close_field_telescope locals (T ++ [d]) =
    close_field_telescope (S locals) T ++
    [map_decl_su (subst_instance u) (close_field_term locals) d].
Proof.
  change (close_field_telescope locals ([d] ,,, T) =
    [map_decl_su (subst_instance u) (close_field_term locals) d] ,,,
      close_field_telescope (S locals) T).
  unfold close_field_telescope.
  rw (subst_instance_app_ctx u [d] T).
  do 3 first [rw lift_context_app | fail 1].
  autorewrite with len.
  cbn [length Nat.add].
  f_equal; destruct d as [na [b|] A s]; reflexivity.
Qed.

Local Lemma close_field_term_interp g v (native actual : nat -> ZFSet) (P : kername -> bool)
    locals t :
  genv_ok g ->
  wfm P (locals + older + varying + uniform) t ->
  (forall j, j < locals + older + varying + uniform ->
    actual (closed_field_reference locals older varying indices methods position j) ≡ native j) ->
  interp g v actual (close_field_term locals t) ≡
  interp g (subst_instance_valuation u v) native t.
Proof.
  unfold close_field_term.
  apply interp_closed_field_term.
Qed.

End Relocation.

Local Lemma closed_field_reference_succ older varying indices methods position locals j :
  closed_field_reference (S locals) older varying indices methods position (S j) =
    S (closed_field_reference locals older varying indices methods position j).
Proof.
  unfold closed_field_reference.
  change ((if j <? locals then S j
    else if j <? locals + older then S position + S j
    else if j <? locals + older + varying then S position + S indices + S j
    else S position + S indices + methods + S j) =
    S (if j <? locals then j
    else if j <? locals + older then S position + j
    else if j <? locals + older + varying then S position + S indices + j
    else S position + S indices + methods + j)).
  destruct (j <? locals), (j <? locals + older), (j <? locals + older + varying); lia.
Qed.

Local Lemma closed_field_agreement_extend older varying indices methods position uniform
    (native actual : nat -> ZFSet) locals a a' :
  a' ≡ a ->
  (forall j, j < locals + older + varying + uniform ->
    actual (closed_field_reference locals older varying indices methods position j) ≡ native j) ->
  forall j, j < S locals + older + varying + uniform ->
    scons a' actual (closed_field_reference (S locals) older varying indices methods position j)
    ≡ scons a native j.
Proof.
  intros same agreement [|j] bound.
  - exact same.
  - rewrite closed_field_reference_succ. apply agreement. lia.
Qed.

Local Lemma close_field_telescope_at_branch (layout : recursive_field_lifting) raw_width position methods locals :
  position < raw_width ->
  layout.(field_inserted_binders) = methods ->
  close_field_telescope layout.(field_universes) (raw_width - S position)
    layout.(field_varying_parameters) layout.(field_indices) methods position 0 locals =
  lift_raw_recursive_locals layout raw_width position locals.
Proof.
  intros bound inserted.
  unfold close_field_telescope, lift_raw_recursive_locals.
  replace (0 + (raw_width - S position) + layout.(field_varying_parameters))%nat with
    (layout.(field_varying_parameters) + raw_width - S position)%nat by lia.
  now rw inserted.
Qed.

Local Lemma hypothesis_local_binders_from_model_view g v u (P : kername -> bool)
    older varying indices methods position uniform ty sd body
    (native actual : nat -> ZFSet) offset locals ind instance head_args rs actual_locals core :
  genv_ok g ->
  wfm P (offset + older + varying + uniform) ty ->
  informative_recursive_hypothesis body = true ->
  decompose_prod_decls ty sd = (locals, tInd ind instance head_args, rs) ->
  peel_eliminator_hypothesis body = (actual_locals, core) ->
  map (SortView.decl_model_view v) actual_locals =
    map (SortView.decl_model_view v)
      (close_field_telescope u older varying indices methods position offset locals) ->
  (forall j, j < offset + older + varying + uniform ->
    actual (closed_field_reference offset older varying indices methods position j) ≡ native j) ->
  hypothesis_local_binder_agreement g v (subst_instance_valuation u v) native actual ty body.
Proof.
  induction ty in sd, body, native, actual, offset, locals, ind, instance, head_args, rs, actual_locals, core |- *;
    try solve [cbn [decompose_prod_decls]; intros _ _ _ impossible; discriminate impossible];
    destruct body;
    cbn [decompose_prod_decls peel_eliminator_hypothesis hypothesis_local_binder_agreement
      informative_recursive_hypothesis];
    try solve [intros _ _ _ _ _ _ _; exact ttS].
  all: try match goal with
    | |- context [decompose_prod_decls ?tail ?s] =>
      destruct (decompose_prod_decls tail s) as [[inner head] inner_sort] eqn:peeled_type
    end.
  all: try match goal with
    | |- context [peel_eliminator_hypothesis ?tail] =>
      destruct (peel_eliminator_hypothesis tail) as [actual_inner inner_body] eqn:peeled_body
    end.
  all: try solve [
    intros _ _ _ native_shape [= <- <-] views _;
    have ctx_eq := f_equal (fun '(ctx, _, _) => ctx) native_shape;
    cbn in ctx_eq; subst locals;
    try rw close_field_telescope_snoc in views;
    try rw !map_app in views;
    cbn [map close_field_telescope SortView.decl_model_view decl_body map_decl_su vass vdef] in views;
    first [apply app_inj_tail in views as [_ impossible]; discriminate impossible
          | apply app_eq_nil in views as [_ impossible]; discriminate impossible
          | symmetry in views; apply app_eq_nil in views as [_ impossible]; discriminate impossible]
  ].
  - intros coherent closed informative [= <- head_eq <-] [= <- <-] views environment.
    rw close_field_telescope_snoc !map_app in views.
    apply app_inj_tail in views as [inner_views outer_view].
    cbn [map SortView.decl_model_view decl_body decl_type map_decl_su vass] in outer_view.
    injection outer_view as domain_view.
    apply andb_prop in informative as [flag informative]. apply negb_true_iff in flag.
    rw flag.
    cbn [wfm] in closed. apply andb_prop in closed as [domain_closed body_closed].
    split.
    + refine (trans (sym (close_field_term_interp u older varying indices methods
        position uniform g v native actual P offset ty1 coherent domain_closed environment)) _).
      apply SortView.interp_model_view_ext; [exact (eq_sym domain_view)|intros; reflexivity].
    + intros a member.
      rw head_eq in peeled_type.
      eapply (IHty2 _ _ _ _ (S offset)); [exact coherent|exact body_closed|exact informative|exact peeled_type
        |exact peeled_body|exact inner_views|].
      now eapply closed_field_agreement_extend.
  - intros coherent closed informative [= <- head_eq <-] [= <- <-] views environment.
    rw close_field_telescope_snoc !map_app in views.
    apply app_inj_tail in views as [inner_views outer_view].
    cbn [map SortView.decl_model_view decl_body decl_type map_decl_su vdef] in outer_view.
    injection outer_view as value_view.
    cbn [wfm] in closed.
    apply andb_prop in closed as [closed _].
    apply andb_prop in closed as [closed body_closed].
    apply andb_prop in closed as [value_closed _].
    assert (same_value : interp g (subst_instance_valuation u v) native ty1 ≡ interp g v actual body1).
    { refine (trans (sym (close_field_term_interp u older varying indices methods
        position uniform g v native actual P offset ty1 coherent value_closed environment)) _).
      apply SortView.interp_model_view_ext; [exact (eq_sym value_view)|intros; reflexivity]. }
    split; [exact same_value|].
    rw head_eq in peeled_type.
    eapply (IHty3 _ _ _ _ (S offset)); [exact coherent|exact body_closed|exact informative|exact peeled_type
      |exact peeled_body|exact inner_views|].
    exact (closed_field_agreement_extend older varying indices methods position uniform
      native actual offset _ _ (sym same_value) environment).
Qed.


Local Lemma close_field_term_at_branch (layout : recursive_field_lifting) raw_width position methods locals t :
  position < raw_width ->
  layout.(field_inserted_binders) = methods ->
  close_field_term layout.(field_universes) (raw_width - S position)
    layout.(field_varying_parameters) layout.(field_indices) methods position locals t =
  lift (S position) locals
    (lift (S layout.(field_indices)) (locals + (raw_width - S position))
      (lift layout.(field_inserted_binders)
        (locals + (layout.(field_varying_parameters) + raw_width - S position))
        (subst_instance layout.(field_universes) t))).
Proof.
  intros bound inserted.
  unfold close_field_term.
  replace (locals + (raw_width - S position) + layout.(field_varying_parameters))%nat with
    (locals + (layout.(field_varying_parameters) + raw_width - S position))%nat by lia.
  now rw inserted.
Qed.

(** The actual varying argument spine reads the same values as the
    corresponding native non-uniform parameters and indices. *)
Local Lemma recursive_varying_argument_values g v u kn mib ctor params fields position field component head_args tuple
    (actual : nat -> ZFSet) (P : kername -> bool) locals older varying indices methods uniform
    (actual_args : list app_annot) :
  let w := subst_instance_valuation u v in
  let field_values := tenv g w (ctel ctor) (penv g w mib params) fields in
  let field_env := fun j => field_values (S position + j) in
  let native := denv g w field.(decl_type) field_env tuple in
  let raw_input := Raw.raw_field_input g v u kn mib ctor params fields position field component head_args tuple in
  genv_ok g ->
  (forall arg, In arg head_args -> wfm P (locals + older + varying + uniform) arg) ->
  (forall j, j < locals + older + varying + uniform ->
    actual (closed_field_reference locals older varying indices methods position j) ≡ native j) ->
  map (fun annot => SortView.model_view v annot.(aa_arg)) actual_args =
  map (fun arg => SortView.model_view v
    (close_field_term u older varying indices methods position locals arg))
    (skipn (count_uniform_parameters kn mib) head_args) ->
  map (fun annot => interp g v actual annot.(aa_arg)) actual_args ≡
  Raw.Constructor.elim_parameters raw_input ++ Raw.Constructor.elim_indices raw_input.
Proof.
  cbn zeta.
  intros coherent scoped reference_values model_views.
  pose (w := subst_instance_valuation u v).
  pose (native := denv g w field.(decl_type)
    (fun j => tenv g w (ctel ctor) (penv g w mib params) fields (S position + j)) tuple).
  pose (varying_args := skipn (count_uniform_parameters kn mib) head_args).
  pose (close := close_field_term u older varying indices methods position locals).
  fold varying_args close in model_views.
  assert (actual_view :
    map (fun annot => interp g v actual annot.(aa_arg)) actual_args ≡
    map (fun annot => interp g v actual (SortView.model_view v annot.(aa_arg))) actual_args).
  { apply map_eqS, Forall_All, Forall_forall. intros annot _. constructor.
    exact (sym (SortView.interp_model_view g v actual annot.(aa_arg))). }
  refine (trans actual_view _).
  rewrite -(map_map (fun annot => SortView.model_view v annot.(aa_arg)) (interp g v actual)).
  rewrite model_views map_map.
  cbn [Raw.raw_field_input Raw.Constructor.elim_parameters Raw.Constructor.elim_indices].
  rewrite firstn_skipn skipn_map.
  fold varying_args native w.
  apply map_eqS, Forall_All, Forall_forall. intros arg member. constructor.
  refine (trans (SortView.interp_model_view g v actual (close arg)) _).
  apply (close_field_term_interp u older varying indices methods position uniform
    g v native actual P locals arg coherent).
  - apply scoped.
    rewrite -(firstn_skipn (count_uniform_parameters kn mib) head_args).
    apply in_or_app. right. exact member.
  - exact reference_values.
Qed.

(** An opened branch and the raw constructor agree on the variables in
    the field's scope once their constructor parameters agree. *)
Local Lemma closed_field_environment
    (actual native branch opened native_fields native_params : nat -> ZFSet)
    local_width field_width varying indices methods position uniform :
  position < field_width ->
  (forall j, j < local_width -> actual j ≡ native j) ->
  (forall j, actual (local_width + j) ≡ branch j) ->
  (forall j, native (local_width + j) ≡ native_fields (S position + j)) ->
  (forall j, j < field_width -> branch j ≡ native_fields j) ->
  (forall j, branch (field_width + j) ≡ opened j) ->
  (forall j, native_fields (field_width + j) ≡ native_params j) ->
  (forall j, j < varying + uniform ->
    opened (S indices + (if j <? varying then j else methods + j)) ≡ native_params j) ->
  forall j, let older := field_width - S position in
    j < local_width + older + varying + uniform ->
    actual (closed_field_reference local_width older varying indices methods position j) ≡ native j.
Proof.
  intros field_pos locals shift_actual shift_native fields shift_fields shift_native_fields parameters.
  intros j older bound. unfold closed_field_reference.
  destruct (Nat.ltb_spec j local_width) as [local|above_local]; [now apply locals|].
  destruct (Nat.ltb_spec j (local_width + older)) as [field|above_field].
  - assert (raw : S position + (j - local_width) < field_width) by (unfold older in *; lia).
    replace (S position + j)%nat with (local_width + (S position + (j - local_width)))%nat by lia.
    replace (native j) with (native (local_width + (j - local_width))%nat)
      by (f_equal; lia).
    refine (trans (shift_actual _) (trans (fields _ raw) (sym _))).
    apply shift_native.
  - set (param := j - (local_width + older)).
    have param_bound : param < varying + uniform by (unfold param; lia).
    assert (native_eq : native j ≡ native_params param).
    { replace (native j) with (native (local_width + (j - local_width))%nat)
        by (f_equal; lia).
      refine (trans (shift_native _) _).
      replace (S position + (j - local_width))%nat with (field_width + param)%nat
        by (unfold older, param in *; lia).
      apply shift_native_fields. }
    refine (trans _ (sym native_eq)).
    have read := parameters param param_bound.
    destruct (Nat.ltb_spec j (local_width + older + varying)) as [changing|uniform_arg].
    + rw (proj2 (Nat.ltb_lt param varying) ltac:(unfold param; lia)) in read.
      replace (S position + S indices + j)%nat with
        (local_width + (field_width + (S indices + param)))%nat
        by (unfold older, param in *; lia).
      exact (trans (shift_actual _) (trans (shift_fields _) read)).
    + rw (proj2 (Nat.ltb_ge param varying) ltac:(unfold param; lia)) in read.
      replace (S position + S indices + methods + j)%nat with
        (local_width + (field_width + (S indices + (methods + param))))%nat
        by (unfold older, param in *; lia).
      exact (trans (shift_actual _) (trans (shift_fields _) read)).
Qed.

Local Lemma retained_hypothesis_context ctx :
  map retained_hypothesis_decl ctx = nlctx (recursive_skeleton_context ctx).
Proof.
  unfold nlctx, recursive_skeleton_context, map_context_su.
  rw map_map. apply map_ext. now intros [na [b|] A s].
Qed.

Local Lemma relocated_field_locals_skeleton layout size pos locals :
  map retained_hypothesis_decl (lift_raw_recursive_locals layout size pos locals) =
  map retained_hypothesis_decl
    (lift_raw_recursive_locals layout size pos (recursive_skeleton_context locals)).
Proof.
  unfold lift_raw_recursive_locals.
  now rw !retained_hypothesis_context
    !PCUICFixElimGuardEliminators.Regeneration.skeleton_lift_context
    !PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_instance
    PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_idempotent.
Qed.

Local Lemma relocated_field_arguments_skeleton layout size pos locals args :
  let varying := skipn layout.(field_uniform_arguments) in
  let lift_args := lift_raw_recursive_args layout size pos locals in
  map (fun t => nl (annotation_skeleton t)) (varying (lift_args args)) =
  map (fun t => nl (annotation_skeleton t))
    (varying (lift_args (map annotation_skeleton args))).
Proof.
  intros varying lift_args. unfold varying. rewrite !map_skipn. f_equal.
  unfold lift_args, lift_raw_recursive_args. rewrite !map_map.
  apply map_ext. intros t.
  now rewrite !PCUICFixElimGuardEliminators.Regeneration.skeleton_lift
    !annotation_skeleton_subst_instance annotation_skeleton_idempotent.
Qed.
(** The fixed assumption variables are the first arguments of the entire
    input telescope, with the other declarations accounting for their offset. *)
Local Lemma telescope_fixed_argument_prefix (inner outer : context) count :
  context_assumptions outer = count ->
  firstn count (context_arguments (inner ++ outer) 0) =
    context_arguments outer #|inner|.
Proof.
  intro count_outer.
  rewrite ConstructorMethodTyping.context_arguments_app. cbn [Nat.add].
  have length_outer : length (context_arguments outer #|inner|) = count
    by now rewrite context_arguments_length.
  rewrite (firstn_app_left _ _ _ (eq_sym length_outer)).
  reflexivity.
Qed.

Local Lemma recursive_fixed_argument_values g v body Δ core ty sd inner parent_fixed outer result rs
    ambient E tuple width fields depth local_width (actual : nat -> ZFSet) spine count :
  elim_body_prefix body Δ core ->
  eliminator_entry_aligned ty body ->
  decompose_prod_decls ty sd = (inner ++ parent_fixed, result, rs) ->
  #|inner ++ parent_fixed| = #|Δ| ->
  context_arguments outer 0 = context_arguments parent_fixed 0 ->
  context_assumptions parent_fixed = count ->
  depth = (width + #|inner|)%nat ->
  (forall j, actual (local_width + j) ≡
    ctx_env width fields (Entry.elim_entry_environment g v body ambient tuple) j) ->
  map aa_arg spine = map (lift0 (local_width + depth)) (context_arguments outer 0) ->
  tuple ∈ dsetp_spine g v ty E ->
  map (fun annot => interp g v actual annot.(aa_arg)) spine ≡
    firstn count (Constructor.elim_tuple_arguments ty tuple).
Proof.
  intros opened aligned telescope scope same_fixed arity depth_eq extension actual_args fitted.
  pose (entry := Entry.elim_entry_environment g v body ambient tuple).
  have syntax_prefix := telescope_fixed_argument_prefix inner parent_fixed count arity.
  refine (trans _ (sym (Raw.Alignment.elim_tuple_argument_prefix g v ty sd
    (inner ++ parent_fixed) result rs E tuple count telescope fitted))).
  refine (trans _ (Entry.opened_arguments_agree g v body Δ core ty sd (inner ++ parent_fixed)
    result rs ambient E tuple (firstn count (context_arguments (inner ++ parent_fixed) 0))
    opened aligned telescope scope _)).
  2: { intros term member.
       rewrite -(firstn_skipn count (context_arguments (inner ++ parent_fixed) 0)).
       exact (in_or_app _ _ _ (or_introl member)). }
  rewrite -(map_map aa_arg (interp g v actual) spine).
  rewrite syntax_prefix actual_args same_fixed map_map.
  have lifted := lift_context_arguments_above parent_fixed 0 #|inner| 0 (Nat.le_refl 0).
  rw Nat.add_0_r in lifted. rewrite -lifted map_map.
  apply map_eqS, Forall_All, Forall_forall. intros term _. constructor.
  refine (trans (interp_lift0 _ _ _ _ _) (trans _ (sym (interp_lift0 _ _ _ _ _)))).
  apply interp_ext. intro j. rw depth_eq.
  replace (local_width + (width + #|inner|) + j)%nat with (local_width + (width + (#|inner| + j)))%nat by lia.
  refine (trans (extension _) _).
  change (ctx_env width fields entry (width + (#|inner| + j)) ≡ entry (#|inner| + j)).
  unfold ctx_env.
  rewrite (proj2 (Nat.ltb_ge _ _) (Nat.le_add_r _ _)).
  now replace (width + (#|inner| + j) - width)%nat with (#|inner| + j)%nat by lia.
Qed.

Local Lemma interp_field_spine_at_tuple g v w
    (actual field_env : nat -> ZFSet) ty head spine tuple :
  interp g v actual head ∈ interp g w field_env ty ->
  tuple ∈ dsetp_spine g w ty field_env ->
  map (fun annot => Sort.is_propositional annot.(aa_scod)) spine =
    field_telescope_application_flags ty ->
  map (fun annot => interp g v actual annot.(aa_arg)) spine ≡
    Constructor.elim_tuple_arguments ty tuple ->
  interp g v actual (mkApps head spine) ≡ unc ty (interp g v actual head) tuple.
Proof.
  induction ty in field_env, head, spine, tuple |- *;
    cbn [field_telescope_application_flags Constructor.elim_tuple_arguments unc];
    try solve [destruct spine; [intros; reflexivity|discriminate 3]].
  - destruct spine as [|annot spine]; [discriminate 3|].
    intros fn_mem tuple_mem [= same_flag flags] same_args.
    apply in_dsetp_spine_prod in tuple_mem.
    destruct tuple_mem as [arg [arg_mem [tail [tail_mem tuple_eq]]]].
    destruct (sym tuple_eq).
    cbn [map mkApps] in same_args |- *.
    have arg_eq := trans (fequal (hd ∅) same_args) (pfst_pair _ _).
    have tail_eq := trans (fequal (@List.tl ZFSet) same_args)
      (fequal (Constructor.elim_tuple_arguments ty2) (psnd_pair _ _)).
    assert (step_eq : interp g v actual (mkApp annot head) ≡
      app (interp g v actual head) arg).
    { cbn [mkApp interp]. rw same_flag.
      destruct (Sort.is_propositional sB) eqn:flag.
      - cbn [interp] in fn_mem. rw flag in fn_mem.
        apply sym.
        exact (trans (fequal (fun f => app f arg)
          (fstS (in_oneS _) (propPi_sub _ _ _ fn_mem))) (app_empty _)).
      - exact (fequal (app (interp g v actual head)) arg_eq). }
    assert (step_mem : interp g v actual (mkApp annot head) ∈
      interp g w (scons arg field_env) ty2).
    { cbn [interp] in fn_mem.
      destruct (Sort.is_propositional sB) eqn:flag; rewrite ?flag in fn_mem.
      - refine (transpS (fun f => f ∈ _) _ (propPi_app _ _ _ _ fn_mem arg_mem)).
        cbn [mkApp interp]. now rewrite same_flag ?flag.
      - exact (transpS (fun f => f ∈ _) (sym step_eq)
          (app_in_pi _ _ _ _ _ fn_mem arg_mem)). }
    refine (trans (IHty2 _ _ _ _ step_mem tail_mem flags tail_eq) _).
    exact (fequal2 (unc ty2) (trans step_eq (fequal (app (interp g v actual head))
      (sym (pfst_pair _ _)))) (sym (psnd_pair _ _))).
  - intros field_mem tuple_mem flags args.
    exact (IHty3 _ _ _ _ field_mem tuple_mem flags args).
Qed.

(** Under instantiated local binders, the displayed field arguments are
    precisely the values decoded from the native field's tuple. *)
Local Lemma field_spine_argument_values g v w
    (actual field_env : nat -> ZFSet) ty sd locals result rs spine tuple :
  decompose_prod_decls ty sd = (locals, result, rs) ->
  tuple ∈ dsetp_spine g w ty field_env ->
  map aa_arg spine = context_arguments locals 0 ->
  (forall j, j < #|locals| -> actual j ≡ denv g w ty field_env tuple j) ->
  map (fun annot => interp g v actual annot.(aa_arg)) spine ≡
    Constructor.elim_tuple_arguments ty tuple.
Proof.
  intros view fit spine_eq env_eq.
  destruct (Constructor.elim_tuple_arguments_fit _ _ _ _ _ _ _ _ _ view fit)
    as [_ [_ denv_eq]].
  pose (args := Constructor.elim_tuple_arguments ty tuple).
  rewrite -(map_map aa_arg (interp g v actual) spine) spine_eq.
  have count := Constructor.elim_tuple_arguments_length _ _ _ _ _ tuple view.
  rw -context_assumptions_rev in count.
  refine (trans _ (ArgumentValues.interp_telescope_arguments
    g w (List.rev locals) field_env args count)).
  rw List.rev_involutive.
  apply map_eqS, Forall_All, Forall_forall. intros term member. constructor.
  destruct (Entry.context_arguments_assumption _ _ _ member) as [j [decl [-> [found _]]]].
  exact (trans (env_eq j (nth_error_Some_length found)) (sym (denv_eq j))).
Qed.

(** A function-valued recursive field can be read under all the
    hypothesis binders without changing its native constructor semantics. *)
Local Lemma structural_field_reads_raw_input g
    kn mib parent k ctor u v params fields value
    (E actual : nat -> ZFSet) position field local_width spine
    component head_args tuple :
  constructor_branch_assignment_agrees g v u kn mib parent k ctor params fields value ->
  tsat g (subst_instance_valuation u v) (ctel ctor)
    (penv g (subst_instance_valuation u v) mib params) fields ->
  nth_error ctor.(cstr_args) position = Some field ->
  field.(decl_body) = None ->
  actual (position + local_width) ≡
    ctx_env #|ctor.(cstr_args)| (g.(g_branch) (mkInd kn parent) k u v params value) E position ->
  let w := subst_instance_valuation u v in
  let field_values := tenv g w (ctel ctor) (penv g w mib params) fields in
  let field_env := fun j => field_values (S position + j) in
  tuple ∈ dsetp_spine g w field.(decl_type) field_env ->
  map (fun annot => Sort.is_propositional annot.(aa_scod)) spine =
    field_telescope_application_flags field.(decl_type) ->
  map (fun annot => interp g v actual annot.(aa_arg)) spine ≡
    Constructor.elim_tuple_arguments field.(decl_type) tuple ->
  interp g v actual (mkApps (tRel (position + local_width)) spine) ≡
  Raw.Constructor.elim_scrutinee
    (Raw.raw_field_input g v u kn mib ctor params fields position field component head_args tuple).
Proof.
  cbn zeta.
  intros decoded ctor_fit at_field assumption shifted fit flags args.
  assert (head_eq : interp g v actual (tRel (position + local_width)) ≡
    tenv g (subst_instance_valuation u v) (ctel ctor)
      (penv g (subst_instance_valuation u v) mib params) fields position).
  { cbn [interp].
    exact (trans shifted
      (branch_constructor_declaration_value g v u kn mib parent k ctor params fields value
        E position decoded (nth_error_Some_length at_field))). }
  pose proof (Constructor.elim_ctor_field_member g (subst_instance_valuation u v)
    mib ctor params fields position field at_field assumption ctor_fit) as head_membership.
  assert (actual_membership : interp g v actual (tRel (position + local_width)) ∈
    interp g (subst_instance_valuation u v)
      (fun j => tenv g (subst_instance_valuation u v) (ctel ctor)
        (penv g (subst_instance_valuation u v) mib params) fields (S position + j)) field.(decl_type)).
  { exact (transpS (fun x => x ∈ _) (sym head_eq) head_membership). }
  refine (trans (interp_field_spine_at_tuple _ _ _ _ _ _ _ _ _ actual_membership fit flags args) _).
  cbn [Raw.raw_field_input Raw.Constructor.elim_scrutinee].
  exact (fequal (fun f => unc field.(decl_type) f tuple) head_eq).
Qed.

(** Reading the declaration in reverse order gives the number of earlier
    fields that can occur in its type. *)
Local Lemma constructor_field_scope P mib idecl ctor field k position :
  ind_closed P mib idecl ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  nth_error ctor.(cstr_args) position = Some field ->
  let depth := (#|ctor.(cstr_args)| - S position + #|mib.(ind_params)|)%nat in
  wfm P depth field.(decl_type) /\
  forall value, field.(decl_body) = Some value -> wfm P depth value.
Proof.
  intros closed at_ctor at_field.
  have ctor_scope : ModelTelescope.tclosed P #|mib.(ind_params)| (List.rev ctor.(cstr_args)).
  { have all := ic_ctors _ _ _ closed.
    apply Forall_forall with (x := ctor) in all; [exact (proj1 all)|].
    eapply nth_error_In. exact at_ctor. }
  have position_bound := nth_error_Some_length at_field.
  have reverse_slot : nth_error (List.rev ctor.(cstr_args))
    (#|ctor.(cstr_args)| - S position) = Some field.
  { now rewrite -nth_error_rev. }
  cbn zeta.
  split; [exact (ArgumentValues.tclosed_nth _ _ _ _ _ ctor_scope reverse_slot)|].
  revert ctor_scope reverse_slot.
  generalize (List.rev ctor.(cstr_args)), #|mib.(ind_params)|,
    (#|ctor.(cstr_args)| - S position)%nat.
  intros declarations cutoff q scoped selected value body.
  induction declarations as [|decl tail ih] in cutoff, q, scoped, selected |- *.
  - now destruct q.
  - cbn [ModelTelescope.tclosed] in scoped.
    move/andP: scoped => [/andP [_ scoped_body] scoped_tail].
    destruct q as [|q]; cbn [nth_error] in selected.
    + injection selected as <-. cbn. now rw body in scoped_body.
    + replace (S q + cutoff)%nat with (q + S cutoff)%nat by lia.
      exact (ih _ _ scoped_tail selected).
Qed.

(** Scope of the constructor argument type is inherited by every local
    declaration and every argument of the resulting inductive type. *)
Local Lemma inductive_field_decomposition_scope P cutoff ty sd locals ind u args result_sort :
  wfm P cutoff ty ->
  decompose_prod_decls ty sd = (locals, tInd ind u args, result_sort) ->
  ModelTelescope.tclosed P cutoff (List.rev locals) /\ forallb (wfm P (#|locals| + cutoff)) args.
Proof.
  induction ty in cutoff, sd, locals, result_sort |- *;
    cbn [wfm decompose_prod_decls]; try (intros _ bad; discriminate bad).
  - destruct (decompose_prod_decls ty2 sB) as [[ctx out] out_sort] eqn:view.
    move=> /andP [scope_domain scope_body] same.
    replace out with (tInd ind u args) in view by congruence.
    assert (locals = ctx ++ [vass na sA ty1]) as -> by congruence.
    assert (result_sort = out_sort) as -> by congruence.
    destruct (IHty2 _ _ _ _ scope_body view) as [scope_locals scope_args].
    rewrite List.rev_app_distr length_app /=.
    replace (#|ctx| + 1 + cutoff)%nat with (#|ctx| + S cutoff)%nat by lia.
    cbn [ModelTelescope.tclosed decl_type decl_body vass option_map].
    now rewrite scope_domain scope_locals scope_args.
  - destruct (decompose_prod_decls ty3 sd) as [[ctx out] out_sort] eqn:view.
    move=> /andP [/andP [/andP [scope_value scope_domain] scope_body] _] same.
    replace out with (tInd ind u args) in view by congruence.
    lazymatch type of same with
    | (?seen, _, _) = (_, _, _) => assert (locals = seen) as -> by congruence
    end.
    assert (result_sort = out_sort) as -> by congruence.
    destruct (IHty3 _ _ _ _ scope_body view) as [scope_locals scope_args].
    rewrite List.rev_app_distr length_app /=.
    replace (#|ctx| + 1 + cutoff)%nat with (#|ctx| + S cutoff)%nat by lia.
    cbn [ModelTelescope.tclosed decl_type decl_body vdef option_map].
    now rewrite scope_domain scope_value scope_locals scope_args.
  - move=> /andP [_ scope_args] same. inversion same; subst.
    exact (conj eq_refl scope_args).
Qed.

Local Lemma informative_hypothesis_core_flags argument locals core :
  peel_eliminator_hypothesis argument = (locals, core) ->
  informative_recursive_hypothesis argument = true ->
  forallb (fun annot => negb (Sort.is_propositional annot.(aa_scod)))
    (snd (decompose_app core)) = true.
Proof.
  induction argument in locals, core |- *;
    cbn [peel_eliminator_hypothesis informative_recursive_hypothesis];
    try solve [intros [= <- <-] flags; exact flags].
  all: destruct (peel_eliminator_hypothesis argument3) as [inner call] eqn:peeled;
    intros [= <- <-] flags.
  - apply andb_prop in flags as [_ flags]. exact (IHargument3 _ _ eq_refl flags).
  - exact (IHargument3 _ _ eq_refl flags).
Qed.

(** Reading the relocated varying parameter telescope gives the native
    parameter values, including lets. Later index values do not affect it. *)
Lemma lifted_varying_parameter_values g v u (P : kername -> bool)
    raw_uniform raw_nonuniform extra E uniform_args varying_args remaining j :
  genv_ok g ->
  ModelTelescope.tclosed P #|raw_uniform| (List.rev raw_nonuniform) ->
  #|uniform_args| = context_assumptions raw_uniform ->
  #|varying_args| = context_assumptions raw_nonuniform ->
  (forall i, i < #|raw_uniform| ->
    E (extra + i) ≡ tenv g (subst_instance_valuation u v) (List.rev raw_uniform) junk uniform_args i) ->
  j < #|raw_nonuniform| ->
  tenv g v (List.rev (lift_context extra 0 (subst_instance u raw_nonuniform))) E
      (varying_args ++ remaining) j ≡
  tenv g (subst_instance_valuation u v) (List.rev (raw_nonuniform ++ raw_uniform)) junk
      (uniform_args ++ varying_args) j.
Proof.
  intros coherent closed uniform_count varying_count shared scope.
  set (w := subst_instance_valuation u v).
  set (V := List.rev raw_nonuniform) in *.
  set (U := List.rev raw_uniform) in *.
  set (native := tenv g w U junk uniform_args).
  set (base := fun i => E (extra + i)%nat).
  set (lifted := List.rev (lift_context extra 0 (subst_instance u raw_nonuniform))).
  have kept : #|varying_args| >= context_assumptions lifted.
  { unfold lifted. now rw context_assumptions_rev context_assumptions_lift_context
      context_assumptions_subst_instance. }
  refine (trans (tenv_args_app g v lifted E _ _ kept j) _).
  unfold lifted.
  have within : j < #|subst_instance u raw_nonuniform|
    by (rewrite subst_instance_length; exact scope).
  refine (trans (tenv_lift_context g v extra 0 _ E varying_args j within) _).
  change (tenv g v (List.rev (subst_instance u raw_nonuniform)) base varying_args j ≡
    tenv g w (List.rev (raw_nonuniform ++ raw_uniform)) junk (uniform_args ++ varying_args) j).
  refine (trans (sndS (tsat_subst_instance g v u raw_nonuniform base varying_args coherent) j) _).
  have base_eq i : i < #|raw_uniform| -> base i ≡ native i := shared i.
  have point : j < #|V| + #|raw_uniform| by (unfold V; rw List.length_rev; lia).
  refine (trans (sndS (tclosed_sem g w P _ V base native varying_args closed base_eq) j point) _).
  rewrite List.rev_app_distr. fold U V.
  refine (trans _ (sym (tenv_app _ _ _ _ _ _ _))).
  rewrite context_assumptions_rev -uniform_count skipn_all_app.
  apply tenv_ext. intro i. unfold native. apply sym, tenv_args_app.
  now rewrite context_assumptions_rev -uniform_count.
Qed.

(** A position behind the varying declarations reads the original uniform
    assignment. The trailing varying values cannot change those lets. *)
Lemma native_parameter_uniform_read g w raw_uniform raw_nonuniform uniform_args varying_args j :
  #|uniform_args| = context_assumptions raw_uniform ->
  tenv g w (List.rev (raw_nonuniform ++ raw_uniform)) junk (uniform_args ++ varying_args)
      (#|raw_nonuniform| + j) ≡
  tenv g w (List.rev raw_uniform) junk uniform_args j.
Proof.
  intros uniform_count. rw List.rev_app_distr.
  refine (trans (tenv_app _ _ _ _ _ _ _) _).
  rewrite context_assumptions_rev -uniform_count skipn_all_app.
  replace #|raw_nonuniform| with #|List.rev raw_nonuniform| by now rw List.length_rev.
  refine (trans (tenv_shift _ _ _ _ _ _) _).
  apply tenv_args_app. now rewrite context_assumptions_rev -uniform_count.
Qed.

(** The actual varying telescope and the generated one assign the same
    values to the non-uniform parameters and to the outer fixed prefix. *)
Lemma varying_entry_native_parameters g v u (P : kername -> bool)
    raw_uniform raw_nonuniform raw_indices extra actual_varying
    (fixed_env : nat -> ZFSet) uniform_args varying_args remaining j :
  genv_ok g ->
  ModelTelescope.tclosed P #|raw_uniform| (List.rev raw_nonuniform) ->
  #|uniform_args| = context_assumptions raw_uniform ->
  #|varying_args| = context_assumptions raw_nonuniform ->
  (forall i, i < #|raw_uniform| ->
    fixed_env (extra + i) ≡
      tenv g (subst_instance_valuation u v) (List.rev raw_uniform) junk uniform_args i) ->
  let generated :=
    lift_context extra #|raw_nonuniform| (subst_instance u raw_indices) ++
    lift_context extra 0 (subst_instance u raw_nonuniform) in
  map (SortView.decl_model_view v) (List.rev actual_varying) =
    map (SortView.decl_model_view v) (List.rev generated) ->
  tsat g v (List.rev actual_varying) fixed_env (varying_args ++ remaining) ->
  j < #|raw_nonuniform ++ raw_uniform| ->
  tenv g v (List.rev actual_varying) fixed_env (varying_args ++ remaining)
      (#|raw_indices| + (if j <? #|raw_nonuniform| then j else extra + j)) ≡
  tenv g (subst_instance_valuation u v) (List.rev (raw_nonuniform ++ raw_uniform)) junk
      (uniform_args ++ varying_args) j.
Proof.
  intros coherent nonuniform_closed uniform_count varying_count shared.
  cbn zeta. intros model_views actual_fits within.
  set (raw_index_ctx := lift_context extra #|raw_nonuniform| (subst_instance u raw_indices)) in *.
  set (raw_varying_ctx := lift_context extra 0 (subst_instance u raw_nonuniform)) in *.
  pose proof (SortView.telescope_model_view _ _ _ _ _ _ _ model_views
    (fun _ => eqS_refl _) actual_fits) as [_ agreement].
  refine (trans (agreement _) _).
  rewrite List.rev_app_distr.
  refine (trans (tenv_app _ _ _ _ _ _ _) _).
  have index_width : #|raw_indices| = #|List.rev raw_index_ctx|.
  { unfold raw_index_ctx. now rw List.length_rev lift_context_length subst_instance_length. }
  rewrite index_width.
  refine (trans (tenv_shift _ _ _ _ _ _) _).
  destruct (Nat.ltb_spec j #|raw_nonuniform|) as [nonuniform|uniform].
  - exact (lifted_varying_parameter_values g v u P raw_uniform raw_nonuniform extra fixed_env
      uniform_args varying_args remaining j coherent nonuniform_closed uniform_count varying_count shared nonuniform).
  - set (i := (j - #|raw_nonuniform|)%nat).
    have j_eq : j = (#|raw_nonuniform| + i)%nat by (unfold i; lia).
    have offset : (extra + j)%nat = (#|List.rev raw_varying_ctx| + (extra + i))%nat.
    { unfold raw_varying_ctx, i. rw List.length_rev lift_context_length subst_instance_length. lia. }
    rewrite offset.
    refine (trans (tenv_shift _ _ _ _ _ _) (trans (shared i _) _)).
    { unfold i. rewrite length_app in within. lia. }
    rewrite j_eq. apply sym, native_parameter_uniform_read, uniform_count.
Qed.

(** Transfer the declared assignment to the native parameter coordinates
    of the selected constructor. The first entry opens the scrutinee,
    followed by the indices and varying declarations. *)
Lemma opened_native_parameters_from_entry g v u (P : kername -> bool)
    raw_uniform raw_nonuniform raw_indices actual_uniform actual_extra actual_varying
    (scrutinee : context_decl) (E opened : nat -> ZFSet)
    uniform_args extra_args varying_args remaining j :
  let w := subst_instance_valuation u v in
  let fixed := actual_extra ++ actual_uniform in
  let fixed_args := uniform_args ++ extra_args in
  let full := scrutinee :: actual_varying ++ fixed in
  let extra := #|actual_extra| in
  genv_ok g ->
  ModelTelescope.tclosed P 0 (List.rev raw_uniform) ->
  ModelTelescope.tclosed P #|raw_uniform| (List.rev raw_nonuniform) ->
  #|uniform_args| = context_assumptions raw_uniform ->
  #|uniform_args| = context_assumptions actual_uniform ->
  #|varying_args| = context_assumptions raw_nonuniform ->
  #|fixed_args| = context_assumptions fixed ->
  tsat g w (List.rev raw_uniform) junk uniform_args ->
  map (SortView.decl_model_view v) (List.rev (subst_instance u raw_uniform)) =
    map (SortView.decl_model_view v) (List.rev actual_uniform) ->
  let generated :=
    lift_context extra #|raw_nonuniform| (subst_instance u raw_indices) ++
    lift_context extra 0 (subst_instance u raw_nonuniform) in
  map (SortView.decl_model_view v) (List.rev actual_varying) =
    map (SortView.decl_model_view v) (List.rev generated) ->
  tsat g v (List.rev full) E (fixed_args ++ varying_args ++ remaining) ->
  (forall q, q < #|full| -> opened q ≡
    tenv g v (List.rev full) E (fixed_args ++ varying_args ++ remaining) q) ->
  j < #|raw_nonuniform ++ raw_uniform| ->
  opened (S (#|raw_indices| + (if j <? #|raw_nonuniform| then j else extra + j))) ≡
    tenv g w (List.rev (raw_nonuniform ++ raw_uniform)) junk (uniform_args ++ varying_args) j.
Proof.
  cbn zeta.
  intros coherent uniform_closed nonuniform_closed uniform_count actual_uniform_count
    varying_count fixed_count uniform_fits uniform_view varying_view fitted entry within.
  set (w := subst_instance_valuation u v) in *.
  set (fixed := actual_extra ++ actual_uniform) in *.
  set (fixed_args := uniform_args ++ extra_args) in *.
  set (full := scrutinee :: actual_varying ++ fixed) in *.
  set (extra := #|actual_extra|) in *.
  set (fixed_env := tenv g v (List.rev fixed) E fixed_args).
  assert (shared : forall i, i < #|raw_uniform| ->
    fixed_env (extra + i) ≡ tenv g w (List.rev raw_uniform) junk uniform_args i).
  { intros i bound. exact (fixed_environment_uniform_values g v u P
      raw_uniform actual_uniform actual_extra E uniform_args extra_args coherent uniform_closed
      uniform_view actual_uniform_count uniform_fits i bound). }
  have full_layout : List.rev full = List.rev fixed ++ List.rev actual_varying ++ [scrutinee].
  { unfold full. cbn [List.rev]. now rw List.rev_app_distr -app_assoc. }
  have fixed_width_rev : context_assumptions (List.rev fixed) = #|fixed_args|
    by now rw context_assumptions_rev.
  assert (remaining_fits :
    tsat g v (List.rev actual_varying ++ [scrutinee]) fixed_env (varying_args ++ remaining)).
  { rewrite full_layout in fitted.
    have tail := sndS (fstS (tsat_app _ _ _ _ _ _) fitted).
    rewrite fixed_width_rev skipn_all_app in tail.
    eapply tsat_ext; [|exact tail].
    intro q. apply tenv_args_app. lia. }
  assert (varying_fits : tsat g v (List.rev actual_varying) fixed_env (varying_args ++ remaining)).
  { exact (fstS (fstS (tsat_app _ _ _ _ _ _) remaining_fits)). }
  set (coord := (#|raw_indices| + (if j <? #|raw_nonuniform| then j else extra + j))%nat).
  have coord_fits : S coord < #|full|.
  { have width_uniform := f_equal (@length (term + term)) uniform_view.
    rw !length_map !List.length_rev subst_instance_length in width_uniform.
    have width_varying := f_equal (@length (term + term)) varying_view.
    rw !length_map !List.length_rev length_app !lift_context_length !subst_instance_length in width_varying.
    unfold full, fixed. cbn [length]. rw !length_app in within |- *.
    unfold coord. destruct (Nat.ltb_spec j #|raw_nonuniform|); lia. }
  refine (trans (entry _ coord_fits) _).
  rewrite full_layout.
  refine (trans (tenv_app _ _ _ _ _ _ _) _).
  rewrite fixed_width_rev skipn_all_app.
  refine (trans (tenv_ext _ _ _ _ _ _ _ _) _).
  1: { intro q. apply tenv_args_app. lia. }
  refine (trans (tenv_app _ _ _ _ _ _ _) _).
  replace (S coord) with (#|[scrutinee]| + coord)%nat by reflexivity.
  refine (trans (tenv_shift _ _ _ _ _ _) _).
  exact (varying_entry_native_parameters g v u P raw_uniform raw_nonuniform raw_indices extra
    actual_varying fixed_env uniform_args varying_args remaining j coherent nonuniform_closed
    uniform_count varying_count shared varying_view varying_fits within).
Qed.

(** Reading the non-uniform parameters from the inductive carrier is
    precisely the slice after the fixed arguments of the parent tuple. *)
Lemma decoded_varying_tuple_slice g v ty sd E tuple prefix na sA ind u args result rs
    fixed_count nparams nuniform j :
  decompose_prod_decls ty sd = (vass na sA (tInd ind u args) :: prefix, result, rs) ->
  tuple ∈ dsetp_spine g v ty E ->
  args = firstn nuniform (context_arguments prefix 0) ++
    skipn fixed_count (context_arguments prefix 0) ->
  nuniform <= context_assumptions prefix ->
  (nparams - nuniform)%nat <= context_assumptions prefix - fixed_count ->
  Constructor.elim_parameters (Constructor.elim_decode_input g v ty E tuple j nparams nuniform args) ≡
  firstn (nparams - nuniform) (skipn fixed_count (Constructor.elim_tuple_arguments ty tuple)).
Proof.
  intros view fitted layout uniform_bound varying_bound.
  cbn [Constructor.elim_decode_input Constructor.elim_parameters].
  rewrite layout map_app.
  have nup : nuniform = #|map (interp g v (fun a => denv g v ty E tuple (S a)))
    (firstn nuniform (context_arguments prefix 0))|.
  { now rw length_map length_firstn context_arguments_length (Nat.min_l _ _ uniform_bound). }
  rewrite (skipn_all_app_eq _ _ _ nup) -skipn_map.
  refine (trans (fequal (fun xs => firstn (nparams - nuniform) (skipn fixed_count xs))
    (Raw.Alignment.elim_tuple_preceding_values _ _ _ _ _ _ _ _ _ _ _ _ view fitted)) _).
  rw skipn_firstn_comm firstn_firstn.
  rw (Nat.min_l (nparams - nuniform) (context_assumptions prefix - fixed_count) varying_bound).
  reflexivity.
Qed.

(** The accepted parent's entry and the native constructor decoder assign
    the same values to parameters, including local definitions. *)
Local Lemma accepted_parent_parameter_values {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) g v E kn mib u s i idecl def canonical canonical_def layout_sort layout_canonical entry
    Δ core nfix recursive_values tuple params indices value :
  wf (gc := elim_guard_checker) Σ.1 ->
  genv_ok g ->
  Raw.Constructor.Pos.inductive_environment Raw.Constructor.Pure.current_inductive_operations Σ.1 g ->
  declared_inductive Σ.1 (mkInd kn i) mib idecl ->
  entry.(component_idecl) = idecl ->
  gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton canonical_def.(dtype)) ->
  describes_eliminator_component kn mib u layout_sort layout_canonical i def entry ->
  elim_body_prefix def.(dbody) Δ core ->
  tuple ∈ dsetp_spine g v def.(dtype) E ->
  parent_constructor_coordinates g v E kn mib def i tuple params indices value ->
  tsat g (subst_instance_valuation u v) (ptel mib) junk params ->
  (forall uniform nonuniform T result rs,
    get_params_sep (count_uniform_parameters kn mib) mib u = (uniform, nonuniform) ->
    decompose_prod_decls def.(dtype) def.(dsort) = (T, result, rs) ->
    callee_telescope_sort_constraints v kn mib u i idecl uniform nonuniform T) ->
  (forall T result rs,
    decompose_prod_decls def.(dtype) def.(dsort) = (T, result, rs) ->
    entry_definition_views v (List.rev Δ) =
    entry_definition_views v (List.rev (lift_context nfix 0 T))) ->
  let skeleton := guard_block_skeleton mib in
  let varying := #|snd (get_params_sep (count_uniform_parameters kn skeleton) skeleton u)| in
  let indices_width := #|get_indices u (guard_inductive_skeleton idecl)| in
  let extra := (#|mib.(ind_bodies)| + #|constructors mib|)%nat in
  Box (forall j, j < #|mib.(ind_params)| ->
    Entry.elim_entry_environment g v def.(dbody) (ctx_env nfix recursive_values E) tuple
      (S (indices_width + (if j <? varying then j else extra + j))) ≡
    penv g (subst_instance_valuation u v) mib params j) ×
  (let nuniform := count_uniform_parameters kn mib in
   let fixed_count := (nuniform + #|mib.(ind_bodies)| + #|constructors mib|)%nat in
   let varying_count := (mib.(ind_npars) - nuniform)%nat in
   let vals := Constructor.elim_tuple_arguments def.(dtype) tuple in
   let uniform_vals := firstn nuniform vals in
   let varying_vals := firstn varying_count (skipn fixed_count vals) in
   #|uniform_vals| = nuniform × #|varying_vals| = varying_count ×
   Box (params ≡ uniform_vals ++ varying_vals)).
Proof.
  intros wf_env coherent environment declared entry_idecl generated canonical_at retained_type
    described opened tuple_fit coordinates parameter_fit relocated_sorts entry_sorts.
  destruct described as (skel_uniform & skel_nonuniform & methods & prefix & na & sA & result &
    result_sort & component_at & skel_split & method_count & method_length & prefix_length &
    prefix_arguments & args_layout & telescope & _ & aligned & _).
  rw entry_idecl in component_at, prefix_length, prefix_arguments, args_layout.
  set (arguments := entry.(component_arguments)) in *.
  set (struct := vass na sA (tInd (mkInd kn i) u arguments)) in telescope.
  set (full := struct :: prefix) in telescope.
  cbn zeta.
  pose (skeleton := guard_block_skeleton mib).
  pose (nuniform := count_uniform_parameters kn mib).
  pose (extra := (#|mib.(ind_bodies)| + #|constructors mib|)%nat).
  pose (fixed_count := (nuniform + #|mib.(ind_bodies)| + #|constructors mib|)%nat).
  pose (varying_count := (mib.(ind_npars) - nuniform)%nat).
  have block_at := declared_minductive_to_gen (wfΣ := wf_env) (proj1 declared).
  have parameter_count : context_assumptions mib.(ind_params) = mib.(ind_npars).
  { destruct (lookup_on_global_env wf_env block_at) as [earlier [_ [_ formed]]].
    exact (onNpars formed). }
  have skel_uniform_count := fst (Raw.Alignment.uniform_context_counts kn mib u skel_uniform
    skel_nonuniform parameter_count skel_split).
  destruct (Raw.Alignment.eliminator_input_from_telescope g v E Σ kn mib u layout_sort i idecl
    def skel_uniform skel_nonuniform methods prefix na sA result result_sort arguments
    wf_env block_at skel_split method_count prefix_arguments args_layout telescope) as [prefix_count _].
  have parent_prefix_count : context_assumptions prefix =
    (fixed_count + varying_count + context_assumptions idecl.(ind_indices))%nat.
  { unfold fixed_count, extra, varying_count, nuniform. lia. }
  clear prefix_count. rename parent_prefix_count into prefix_count.
  have skel_components : #|skeleton.(ind_bodies)| = #|mib.(ind_bodies)|.
  { unfold skeleton. cbn [guard_block_skeleton ind_bodies]. apply length_map. }
  have projected : arguments =
    firstn nuniform (context_arguments prefix 0) ++ skipn fixed_count (context_arguments prefix 0).
  { unfold fixed_count. rewrite <- skel_components.
    eapply (StructuralTelescope.structural_arguments_drop_motives_and_methods kn u skeleton layout_sort);
      [exact skel_uniform_count|exact method_count| |].
    - intro shift. specialize (prefix_arguments shift). now rw skel_components.
    - now rw skel_components. }
  have varying_slice := decoded_varying_tuple_slice g v def.(dtype) def.(dsort) E tuple
    prefix na sA (mkInd kn i) u arguments result result_sort fixed_count mib.(ind_npars)
    nuniform i telescope tuple_fit projected ltac:(unfold fixed_count; lia) ltac:(fold varying_count; lia).
  destruct (get_params_sep_from_raw_partition kn mib u parameter_count)
    as (raw_uniform & raw_nonuniform & partition & raw_uniform_count & raw_split).
  fold nuniform in raw_uniform_count, raw_split.
  have raw_varying_count : context_assumptions raw_nonuniform = varying_count.
  { unfold varying_count. rewrite partition context_assumptions_app raw_uniform_count in parameter_count. lia. }
  set (uniform := subst_instance u raw_uniform) in raw_split.
  set (nonuniform := subst_instance u raw_nonuniform) in raw_split.
  set (cut := S (#|nonuniform| + #|get_indices u idecl|)).
  destruct (varying_argument_telescope_shape kn mib u s i idecl def canonical canonical_def
    uniform nonuniform full result result_sort raw_split component_at generated canonical_at
    retained_type telescope)
    as (return_shape & uniform_shape & extra_length & return_count & uniform_count).
  fold extra cut in return_shape, uniform_shape, extra_length, return_count, uniform_count.
  destruct (relocated_sorts uniform nonuniform full result result_sort raw_split telescope)
    as [uniform_sorts return_sorts].
  specialize (uniform_sorts uniform_shape). specialize (return_sorts return_shape).
  set (fixed_ctx := skipn cut full).
  set (actual_uniform := skipn extra fixed_ctx).
  set (actual_extra := firstn extra fixed_ctx).
  set (actual_varying := tl (firstn cut full)).
  have fixed_layout : actual_extra ++ actual_uniform = fixed_ctx by apply firstn_skipn.
  have prefix_layout : actual_varying ++ fixed_ctx = prefix.
  { unfold actual_varying, fixed_ctx, cut, full. cbn [firstn skipn tl]. apply firstn_skipn. }
  have fixed_arity : context_assumptions fixed_ctx = fixed_count.
  { change (context_assumptions (skipn cut full) = fixed_count).
    have arity := fixed_argument_telescope_arity kn mib u s i idecl def canonical canonical_def
      parameter_count component_at generated canonical_at retained_type.
    unfold fixed_argument_telescope in arity. now rewrite raw_split telescope in arity. }
  (* The tuple consumes assumptions. The environment also stores lets,
     so its offsets use lengths of the declaration lists. *)
  pose (vals := Constructor.elim_tuple_arguments def.(dtype) tuple).
  pose (fixed_vals := firstn fixed_count vals).
  pose (varying_vals := firstn varying_count (skipn fixed_count vals)).
  pose (uniform_vals := firstn nuniform vals).
  pose (extra_vals := skipn nuniform fixed_vals).
  pose (remaining := skipn varying_count (skipn fixed_count vals)).
  have vals_count : #|vals| = S (context_assumptions prefix).
  { unfold vals. rewrite (Constructor.elim_tuple_arguments_length _ _ _ _ _ _ telescope).
    reflexivity. }
  have count_uniform : #|uniform_vals| = context_assumptions raw_uniform.
  { unfold uniform_vals. rw length_firstn raw_uniform_count.
    apply Nat.min_l. unfold fixed_count in prefix_count. lia. }
  have count_actual_uniform : #|uniform_vals| = context_assumptions actual_uniform.
  { rewrite count_uniform. unfold actual_uniform, fixed_ctx.
    rewrite uniform_count. unfold uniform. now rw context_assumptions_subst_instance. }
  have count_varying : #|varying_vals| = context_assumptions raw_nonuniform.
  { unfold varying_vals. rw length_firstn length_skipn raw_varying_count.
    apply Nat.min_l. lia. }
  have vals_fixed : uniform_vals ++ extra_vals = fixed_vals.
  { transitivity (firstn nuniform fixed_vals ++ skipn nuniform fixed_vals).
    - unfold uniform_vals, extra_vals, fixed_vals.
      now rw firstn_firstn (Nat.min_l nuniform fixed_count ltac:(unfold fixed_count; lia)).
    - apply firstn_skipn. }
  have count_fixed : #|uniform_vals ++ extra_vals| = context_assumptions (actual_extra ++ actual_uniform).
  { rewrite vals_fixed fixed_layout fixed_arity.
    unfold fixed_vals. rewrite length_firstn. apply Nat.min_l. lia. }
  have vals_split : (uniform_vals ++ extra_vals) ++ varying_vals ++ remaining = vals.
  { unfold varying_vals, remaining. rewrite vals_fixed firstn_skipn.
    unfold fixed_vals. apply firstn_skipn. }
  assert (params_split : params ≡ uniform_vals ++ varying_vals).
  { unfold parent_constructor_coordinates in coordinates. rewrite telescope in coordinates.
    cbn [full struct vass decl_body decl_type] in coordinates.
    exact (trans (fstS coordinates) (fequal (List.app uniform_vals) varying_slice)). }
  split.
  2: { split; [exact (eq_trans count_uniform raw_uniform_count)|].
       split; [exact (eq_trans count_varying raw_varying_count)|].
       exact (box params_split). }
  constructor. intros j parameter_position.
  set (w := subst_instance_valuation u v).
  have native_scope := Raw.Constructor.Pos.ind_env_closed _ _ _ environment _ _ _ declared.
  have parameter_scope := ic_params _ _ _ native_scope.
  rw partition List.rev_app_distr tclosed_app List.length_rev Nat.add_0_r in parameter_scope.
  apply andb_prop in parameter_scope as [uniform_scope nonuniform_scope].
  assert (uniform_fits : tsat g w (List.rev raw_uniform) junk uniform_vals).
  { have split_fit := transpS (fun ps => tsat g w (ptel mib) junk ps) params_split parameter_fit.
    unfold ptel in split_fit. rewrite partition List.rev_app_distr in split_fit.
    eapply (tsat_args_app _ _ _ _ _ varying_vals).
    - rewrite context_assumptions_rev. lia.
    - exact (fstS (fstS (tsat_app _ _ _ _ _ _) split_fit)). }
  destruct (Constructor.elim_tuple_arguments_fit _ _ _ _ _ _ _ _ _ telescope tuple_fit)
    as [full_fit [_ declared_values]].
  have full_layout : full = struct :: actual_varying ++ (actual_extra ++ actual_uniform).
  { unfold full. now rw fixed_layout prefix_layout. }
  assert (opened_values : forall q, q < #|full| ->
    Entry.elim_entry_environment g v def.(dbody) (ctx_env nfix recursive_values E) tuple q ≡
      tenv g v (List.rev full) E vals q).
  { intros q bounds.
    refine (trans (opened_entry_declared_values g v def.(dbody) Δ core def.(dtype)
      def.(dsort) full result result_sort (ctx_env nfix recursive_values E) E tuple nfix opened
      aligned telescope tuple_fit (entry_sorts _ _ _ telescope) _ q bounds)
      (sym (declared_values q))).
    intro r. unfold ctx_env.
    rw (proj2 (Nat.ltb_ge _ _) (Nat.le_add_r _ _)).
    replace (nfix + r - nfix)%nat with r by lia. reflexivity. }
  have model_varying :
    map (SortView.decl_model_view v) (List.rev actual_varying) =
    map (SortView.decl_model_view v) (List.rev
      (lift_context #|actual_extra| #|raw_nonuniform| (subst_instance u idecl.(ind_indices)) ++
        lift_context #|actual_extra| 0 (subst_instance u raw_nonuniform))).
  { rewrite extra_length. symmetry.
    transitivity (map (SortView.decl_model_view v) (List.rev
      (tl (make_return_context kn u i idecl uniform nonuniform extra)))).
    - unfold make_return_context, get_indices, nonuniform. cbn [tl].
      now rw (subst_instance_length u raw_nonuniform).
    - exact return_sorts. }
  have native_position : j < #|raw_nonuniform ++ raw_uniform| by now rewrite <- partition.
  assert (entry_fit : tsat g v (List.rev (struct :: actual_varying ++ (actual_extra ++ actual_uniform)))
    E ((uniform_vals ++ extra_vals) ++ varying_vals ++ remaining)).
  { rewrite -full_layout vals_split. exact full_fit. }
  assert (entry_values : forall q,
    q < #|struct :: actual_varying ++ (actual_extra ++ actual_uniform)| ->
    Entry.elim_entry_environment g v def.(dbody) (ctx_env nfix recursive_values E) tuple q ≡
      tenv g v (List.rev (struct :: actual_varying ++ (actual_extra ++ actual_uniform))) E
        ((uniform_vals ++ extra_vals) ++ varying_vals ++ remaining) q).
  { intros q bounds. rewrite -full_layout in bounds.
    rewrite -full_layout vals_split. exact (opened_values q bounds). }
  have param_values := opened_native_parameters_from_entry g v u (declared_name Σ.1)
    raw_uniform raw_nonuniform idecl.(ind_indices) actual_uniform actual_extra actual_varying struct
    E (Entry.elim_entry_environment g v def.(dbody) (ctx_env nfix recursive_values E) tuple)
    uniform_vals extra_vals varying_vals remaining j coherent uniform_scope nonuniform_scope
    count_uniform count_actual_uniform count_varying count_fixed uniform_fits uniform_sorts
    model_varying entry_fit entry_values native_position.
  cbn zeta in param_values.
  have skel_varying_width :
    #|snd (get_params_sep (count_uniform_parameters kn (guard_block_skeleton mib))
      (guard_block_skeleton mib) u)| = #|raw_nonuniform|.
  { rw count_uniform_parameters_skeleton PCUICFixElimGuardEliminators.Regeneration.get_params_sep_skeleton raw_split /=.
    rw PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_length.
    unfold nonuniform. apply subst_instance_length. }
  have skel_index_width : #|get_indices u (guard_inductive_skeleton idecl)| = #|idecl.(ind_indices)|.
  { rw PCUICFixElimGuardEliminators.Regeneration.get_indices_skeleton
      PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_length.
    unfold get_indices. apply subst_instance_length. }
  rewrite extra_length in param_values.
  rewrite skel_varying_width skel_index_width.
  refine (trans param_values _).
  unfold penv, ptel. rewrite partition.
  exact (fequal (fun ps => tenv g w (List.rev (raw_nonuniform ++ raw_uniform)) junk ps j) (sym params_split)).
Qed.

(** Recover the native non-uniform parameter telescope from the full
    parameter fit. The constructor witness supplies the actual argument
    list, while the parent supplies the assignment to uniform binders. *)
Local Lemma native_nonuniform_parameter_fit g v u P mib raw_uniform raw_nonuniform extra
    (method_env : nat -> ZFSet) params uniform_args varying_args :
  genv_ok g ->
  mib.(ind_params) = raw_nonuniform ++ raw_uniform ->
  ModelTelescope.tclosed P #|raw_uniform| (List.rev raw_nonuniform) ->
  #|uniform_args| = context_assumptions raw_uniform ->
  params ≡ uniform_args ++ varying_args ->
  tsat g (subst_instance_valuation u v) (ptel mib) junk params ->
  (forall j, j < #|raw_uniform| ->
    method_env (extra + j) ≡
      penv g (subst_instance_valuation u v) mib params (#|raw_nonuniform| + j)) ->
  tsat g v (List.rev (lift_context extra 0 (subst_instance u raw_nonuniform)))
    method_env varying_args.
Proof.
  intros coherent partition scope uniform_count params_eq fitted shared.
  set (w := subst_instance_valuation u v) in *.
  have split_fit := transpS (fun ps => tsat g w (ptel mib) junk ps) params_eq fitted.
  unfold ptel in split_fit. rewrite partition List.rev_app_distr in split_fit.
  have varying_fit := sndS (fstS (tsat_app _ _ _ _ _ _) split_fit).
  rewrite context_assumptions_rev -uniform_count skipn_all_app in varying_fit.
  apply (sndS (tsat_lift_context _ _ _ _ _ _ _)).
  set (base := fun j => method_env (extra + j)%nat).
  change (tsat g v (List.rev (subst_instance u raw_nonuniform)) base varying_args).
  apply (sndS (fstS (tsat_subst_instance _ _ _ _ _ _ coherent))).
  assert (base_agrees : forall j, j < #|raw_uniform| ->
    tenv g w (List.rev raw_uniform) junk (uniform_args ++ varying_args) j ≡ base j).
  2: { exact (fstS (fstS (tclosed_sem g w P _ _ _ _ _ scope base_agrees)) varying_fit). }
  intros j inside. apply sym.
  refine (trans (shared j inside) _).
  unfold penv, ptel. rewrite partition.
  refine (trans (fequal (fun ps => tenv g w (List.rev (raw_nonuniform ++ raw_uniform))
    junk ps (#|raw_nonuniform| + j)) params_eq) _).
  refine (trans (native_parameter_uniform_read g w raw_uniform raw_nonuniform
    uniform_args varying_args j uniform_count) _).
  apply sym, tenv_args_app. now rewrite context_assumptions_rev -uniform_count.
Qed.

(** The ordinary arguments selected before the first constructor argument
    read the native non-uniform parameters in application order. *)
Local Lemma native_method_arguments_nonuniform_prefix g v u kn mib ctor params fields s
    opened descriptor recur raw_uniform raw_nonuniform uniform_args varying_args indices_width :
  mib.(ind_params) = raw_nonuniform ++ raw_uniform ->
  #|uniform_args| = context_assumptions raw_uniform ->
  #|varying_args| = context_assumptions raw_nonuniform ->
  params ≡ uniform_args ++ varying_args ->
  firstn (context_assumptions raw_nonuniform) descriptor.(elim_method_arguments) =
    map MethodArgument (context_arguments raw_nonuniform
      (descriptor.(elim_branch_depth) + S indices_width)) ->
  (forall j, j < #|raw_nonuniform| ->
    opened (S (indices_width + j)) ≡
      penv g (subst_instance_valuation u v) mib params j) ->
  firstn (context_assumptions raw_nonuniform)
    (native_method_arguments g v u kn mib ctor params fields s opened descriptor recur) ≡ varying_args.
Proof.
  intros partition uniform_count varying_count params_eq prefix opened_params.
  set (w := subst_instance_valuation u v) in *.
  set (depth := descriptor.(elim_branch_depth)) in *.
  set (native_uniform := tenv g w (List.rev raw_uniform) junk (uniform_args ++ varying_args)).
  set (native_varying := tenv g w (List.rev raw_nonuniform) native_uniform varying_args).
  assert (native_agrees : forall j, penv g w mib params j ≡ native_varying j).
  { intros j. unfold penv, ptel. rewrite partition List.rev_app_distr.
    refine (trans (fequal (fun ps => tenv g w
      (List.rev raw_uniform ++ List.rev raw_nonuniform) junk ps j) params_eq) _).
    refine (trans (tenv_app _ _ _ _ _ _ _) _).
    now rewrite context_assumptions_rev -uniform_count skipn_all_app. }
  unfold native_method_arguments. cbn zeta.
  rewrite firstn_map prefix map_map.
  refine (trans _ (ArgumentValues.interp_telescope_arguments g w (List.rev raw_nonuniform)
    native_uniform varying_args ltac:(now rewrite context_assumptions_rev))).
  rewrite List.rev_involutive.
  pose proof (lift_context_arguments_above raw_nonuniform 0 (depth + S indices_width)
    0 (Nat.le_0_l _)) as shifted.
  rewrite Nat.add_0_r in shifted.
  rewrite -shifted map_map.
  apply map_eqS, Forall_All, Forall_forall.
  intros term occurs. constructor.
  destruct (Entry.context_arguments_assumption _ _ _ occurs) as (j & d & rel & at_j & _).
  subst term. rewrite (lift_rel_ge (depth + S indices_width) j 0 (Nat.le_0_l _)).
  change (ctx_env depth
    (map (tenv g w (ctel ctor) (penv g w mib params) fields)
      (seq 0 #|ctor.(cstr_args)|)) opened (depth + S indices_width + j) ≡ native_varying j).
  unfold ctx_env.
  rewrite (proj2 (Nat.ltb_ge (depth + S indices_width + j) depth) ltac:(lia)).
  replace (depth + S indices_width + j - depth)%nat with (S (indices_width + j))%nat by lia.
  exact (trans (opened_params j (nth_error_Some_length at_j)) (native_agrees j)).
Qed.

(** The selected method is preceded by its motives and the already bound
    methods. Measured in the entire fixpoint they form the same uniform
    parameter coordinates. *)
Local Lemma selected_method_uniform_environment g v ty E tuple opened native
    q indices_width varying_width nmethods nmotives previous uniform_width :
  previous < nmethods ->
  q = (S (indices_width + varying_width) + (nmethods - S previous))%nat ->
  (forall j, j < uniform_width ->
    opened (S (indices_width + (nmotives + nmethods) + (varying_width + j))) ≡
      denv g v ty E tuple (S (indices_width + (nmotives + nmethods) + (varying_width + j)))) ->
  (forall j, j < uniform_width ->
    opened (S (indices_width + (nmotives + nmethods) + (varying_width + j))) ≡
      native (varying_width + j)%nat) ->
  forall j, j < uniform_width ->
    denv g v ty E tuple (S q + (nmotives + previous + j)) ≡
      native (varying_width + j)%nat.
Proof.
  intros previous_bound slot opened_declared opened_native j j_bound.
  replace (S q + (nmotives + previous + j))%nat with
    (S (indices_width + (nmotives + nmethods) + (varying_width + j))) by lia.
  exact (trans (sym (opened_declared j j_bound)) (opened_native j j_bound)).
Qed.

(** Start the actual method telescope with the native constructor
    parameters. Subsequent fields see those same values, including lets. *)
Local Lemma native_method_parameter_prefix_initializes g v u P mib raw_uniform raw_nonuniform extra
    actual_nonuniform (method_env : nat -> ZFSet) params uniform_args varying_args remaining :
  genv_ok g ->
  mib.(ind_params) = raw_nonuniform ++ raw_uniform ->
  ModelTelescope.tclosed P #|raw_uniform| (List.rev raw_nonuniform) ->
  #|uniform_args| = context_assumptions raw_uniform ->
  #|varying_args| = context_assumptions raw_nonuniform ->
  params ≡ uniform_args ++ varying_args ->
  tsat g (subst_instance_valuation u v) (ptel mib) junk params ->
  (forall j, j < #|raw_uniform| ->
    method_env (extra + j) ≡
      penv g (subst_instance_valuation u v) mib params (#|raw_nonuniform| + j)) ->
  map (SortView.decl_model_view v)
    (List.rev (lift_context extra 0 (subst_instance u raw_nonuniform))) =
  map (SortView.decl_model_view v) (List.rev actual_nonuniform) ->
  tsat g v (List.rev actual_nonuniform) method_env (varying_args ++ remaining) ∧
  (forall j, j < #|raw_nonuniform| ->
    tenv g v (List.rev actual_nonuniform) method_env (varying_args ++ remaining) j ≡
      penv g (subst_instance_valuation u v) mib params j).
Proof.
  intros coherent partition scope uniform_count varying_count params_eq fitted shared views.
  pose (w := subst_instance_valuation u v).
  pose (generated := lift_context extra 0 (subst_instance u raw_nonuniform)).
  assert (generated_fit : tsat g v (List.rev generated) method_env varying_args).
  { exact (native_nonuniform_parameter_fit g v u P mib raw_uniform raw_nonuniform extra
      method_env params uniform_args varying_args coherent partition scope uniform_count
      params_eq fitted shared). }
  have enough : context_assumptions (List.rev generated) <= #|varying_args|.
  { unfold generated. now rewrite context_assumptions_rev context_assumptions_lift_context
      context_assumptions_subst_instance varying_count. }
  have generated_fits := sndS (SortView.tsat_args_app_iff g v (List.rev generated)
    method_env varying_args remaining enough) generated_fit.
  destruct (SortView.telescope_model_view _ _ _ _ _ _ _
    views (fun j => eqS_refl (method_env j)) generated_fits) as [actual_fits actual_values].
  split; [exact actual_fits|].
  assert (uniform_native : forall j, j < #|raw_uniform| ->
    method_env (extra + j) ≡ tenv g w (List.rev raw_uniform) junk uniform_args j).
  { intros j within. refine (trans (shared j within) _).
    unfold penv, ptel. rewrite partition.
    refine (trans (fequal (fun ps => tenv g w (List.rev (raw_nonuniform ++ raw_uniform))
      junk ps (#|raw_nonuniform| + j)) params_eq) _).
    exact (native_parameter_uniform_read g w raw_uniform raw_nonuniform
      uniform_args varying_args j uniform_count). }
  intros j inside. refine (trans (sym (actual_values j)) _).
  refine (trans (lifted_varying_parameter_values g v u P raw_uniform raw_nonuniform extra
    method_env uniform_args varying_args remaining j coherent scope uniform_count
    varying_count uniform_native inside) _).
  unfold penv, ptel. rewrite partition.
  exact (fequal (fun ps => tenv g w (List.rev (raw_nonuniform ++ raw_uniform)) junk ps j) (sym params_eq)).
Qed.



(** Reading the motive from the method result and from the parent result
    reaches the same assumption, below all the constructor methods. *)
Local Lemma method_result_motive_value g v method_ty method_sd method_ctx result rs
    parent_env args q before after methods return_width components component :
  decompose_prod_decls method_ty method_sd = (method_ctx, result, rs) ->
  q = (return_width + after)%nat ->
  methods = (after + S before)%nat ->
  denv g v method_ty (fun j => parent_env (S q + j)%nat) args
    (#|method_ctx| + before + (components - S component))%nat ≡
  parent_env (return_width + methods + (components - S component))%nat.
Proof.
  intros method_shape -> ->.
  replace (#|method_ctx| + before + (components - S component))%nat with
    (#|method_ctx| + (before + (components - S component)))%nat by lia.
  change (Entry.denv g v method_ty (fun j => parent_env (S (return_width + after) + j)%nat)
    args (#|method_ctx| + (before + (components - S component)))%nat ≡
    parent_env (return_width + (after + S before) + (components - S component))%nat).
  rewrite (Entry.denv_after_opening _ _ _ _ _ _ _ _ _ _ method_shape).
  replace (S (return_width + after) + (before + (components - S component)))%nat
    with (return_width + (after + S before) + (components - S component))%nat by lia.
  reflexivity.
Qed.

(** A constructor term with the decoded parameters and fields denotes
    the scrutinee of the selected branch. *)
Local Lemma method_result_constructor_value {cf : checker_flags} operations Σ g
    (environment : Raw.Constructor.Pos.inductive_environment operations Σ g)
    kn i mib idecl k u v assignment arguments params fields value :
  declared_inductive Σ (mkInd kn i) mib idecl ->
  length params = mib.(ind_npars) ->
  map (interp g v assignment) arguments ≡ params ++ fields ->
  value ≡ ctor_val idecl k fields ->
  interp g v assignment (tConstruct (mkInd kn i) k u arguments) ≡ value.
Proof.
  intros declared params_count args encoded.
  cbn [interp].
  destruct (Raw.Constructor.Pos.ind_env_ctor operations _ _ environment
    (mkInd kn i) k mib idecl u v (params ++ fields) declared) as [ctor_eq].
  refine (trans (fequal (g.(g_ctor) (mkInd kn i) k u v) args) (trans ctor_eq _)).
  change (ctor_val idecl k (skipn mib.(ind_npars) (params ++ fields)) ≡ value).
  rewrite -params_count skipn_all_app.
  exact (sym encoded).
Qed.

(** The two result types apply the same motive to the instantiated
    non-uniform parameters, constructor indices, and constructor value. *)


Local Lemma method_headok_env_ext g v ty E E' :
  (forall j, E j ≡ E' j) ->
  headok g v E ty -> headok g v E' ty.
Proof.
  induction ty in E, E' |- *; cbn [headok];
    intros related ready; try exact ready.
  - destruct ready as [domain body]. split.
    + exact (IHty1 _ _ related domain).
    + intros a belongs.
      pose proof (interp_ext g v ty1 E E' related) as domains.
      pose proof (transpS (fun X => a ∈ X) (sym domains) belongs) as native.
      destruct (body a native) as [sorted well].
      assert (bound : forall j, scons a E j ≡ scons a E' j).
      { intros [|j]; [reflexivity|apply related]. }
      split.
      * exact (transpS (fun x => x ∈ interp_sort v sB)
          (interp_ext g v ty2 _ _ bound) sorted).
      * exact (IHty2 _ _ bound well).
  - eapply IHty3; [|exact ready]. intros [|j].
    + exact (interp_ext g v ty1 E E' related).
    + apply related.
  - exact (IHty3 _ _ related ready).
  - match type of ready with
    | exS _ (uniqueS (fix_sol _ (fix_tys _ _ _ ?block) _)) => rename block into m
    end.
    assert (types : fix_tys g v E m ≡ fix_tys g v E' m).
    { apply map_eqS, All_refl. intros d. constructor. now apply interp_ext. }
    assert (bodies : forall k vals,
      nth k (fix_bods g v E m) (fun _ => ∅) vals ≡
      nth k (fix_bods g v E' m) (fun _ => ∅) vals).
    { apply nth_map_fun_ext, All_refl. intros d. constructor.
      intros vals. apply interp_ext, ctx_env_ext, related. }
    destruct ready as [values [sol unique]]. exists values. split.
    + exact (fix_sol_ext _ _ _ _ _ _ types bodies sol).
    + intros other other_sol. apply unique.
      exact (fix_sol_ext _ _ _ _ _ _ (sym types) (fun k vals => sym (bodies k vals)) other_sol).
Qed.

Local Lemma tuple_assumption_headok g v ty sd (Δ : context) result s E tuple q decl :
  decompose_prod_decls ty sd = (Δ, result, s) ->
  headok g v E ty ->
  tuple ∈ dsetp_spine g v ty E ->
  nth_error Δ q = Some decl ->
  decl.(decl_body) = None ->
  exS (nat -> ZFSet) (fun local =>
    headok g v local decl.(decl_type) ∧
    forall j, local j ≡ denv g v ty E tuple (S q + j)).
Proof.
  induction ty in sd, Δ, result, s, E, tuple, q, decl |- *;
    cbn [decompose_prod_decls];
    try solve [intros [= <- <- <-] _ _ at_decl _; destruct q; discriminate].
  - destruct (decompose_prod_decls ty2 sB) as [[ctx head] sort] eqn:rest.
    intros [= <- <- <-] ok fits at_decl assumption.
    destruct (Nat.lt_ge_cases q #|ctx|) as [inside|outside].
    + rw (List.nth_error_app1 (n := q) ctx _ inside) in at_decl.
      apply in_dsetp_spine_prod in fits.
      destruct fits as [arg [arg_fit [tail [tail_fit pair]]]].
      destruct (sym pair). cbn [denv].
      refine (transp2S (fun a e => exS (nat -> ZFSet) (fun local =>
        headok g v local decl.(decl_type) ∧
        forall j, local j ≡ denv g v ty2 (scons a E) e (S q + j)))
        (sym (pfst_pair arg tail)) (sym (psnd_pair arg tail)) _).
      exact (IHty2 _ _ _ _ _ _ _ _ rest (sndS (sndS ok _ arg_fit)) tail_fit at_decl assumption).
    + have in_whole := nth_error_Some_length at_decl.
      rw length_app /= in in_whole.
      assert (last : q = #|ctx|) by lia. subst q.
      rw (nth_error_app_ge ctx _ #|ctx| (Nat.le_refl _)) Nat.sub_diag /= in at_decl.
      injection at_decl as <-. exists E. split; [exact (fstS ok)|].
      intros j. cbn [denv].
      replace (S #|ctx| + j)%nat with (#|ctx| + S j)%nat by lia.
      have opened := Entry.denv_after_opening g v ty2 sB ctx head sort
        (scons (pfst tuple) E) (psnd tuple) (S j) rest.
      change (denv g v ty2 (scons (pfst tuple) E) (psnd tuple) (#|ctx| + S j) = E j) in opened.
      now rw opened.
  - destruct (decompose_prod_decls ty3 sd) as [[ctx head] sort] eqn:rest.
    intros [= <- <- <-] ok fits at_decl assumption.
    destruct (Nat.lt_ge_cases q #|ctx|) as [inside|outside].
    + rw (List.nth_error_app1 (n := q) ctx _ inside) in at_decl.
      exact (IHty3 _ _ _ _ _ _ _ _ rest ok fits at_decl assumption).
    + have in_whole := nth_error_Some_length at_decl.
      rw length_app /= in in_whole.
      assert (last : q = #|ctx|) by lia. subst q.
      rw (nth_error_app_ge ctx _ #|ctx| (Nat.le_refl _)) Nat.sub_diag /= in at_decl.
      injection at_decl as <-. discriminate assumption.
Qed.

(** A successful method generation records the declarations emitted at each
    constructor argument. A let and an ordinary argument emit one declaration.
    A recursive argument immediately followed by its IH emits two. *)
Local Fixpoint generated_method_suffix kn mib s nuniform offset base
    (remaining : context) (processed : context) (recorded : list nat)
    (suffix : context) (final_positions : list nat) : Type :=
  match remaining with
  | [] => (suffix = [] × recorded = final_positions)%type
  | source :: tail =>
    let arg := map_decl (relocate_fields recorded #|processed|) source in
    let next := match arg.(decl_body) with
      | Some _ => Some None
      | None => make_rec_call_hyp kn mib s nuniform (arg :: processed ++ base)
          (offset + S #|processed|) 0 (lift0 1 arg.(decl_type)) arg.(decl_sort)
      end in
    ∑ hypothesis rest,
      next = Some hypothesis ×
      (let added := match hypothesis with
       | None => [arg]
       | Some ih => [vass (mkBindAnn nAnon (relevance_of_sort s)) ih.2 ih.1; arg]
       end in
       let positions := 0 :: map S recorded in
       let positions := match hypothesis with None => positions | Some _ => map S positions end in
       suffix = rest ++ added ×
       generated_method_suffix kn mib s nuniform offset base tail
         (added ++ processed) positions rest final_positions)
  end.

Local Lemma generated_method_suffix_of_success kn mib s nuniform offset base
    remaining processed recorded fields final_positions :
  make_args_and_rec_calls kn mib s nuniform offset base remaining processed recorded =
    Some (fields, final_positions) ->
  ∑ suffix, fields = suffix ++ processed ×
    generated_method_suffix kn mib s nuniform offset base remaining processed recorded
      suffix final_positions.
Proof.
  induction remaining as [|source tail ih] in processed, recorded |- *.
  - cbn [make_args_and_rec_calls interleave_induction_hypotheses map].
    intros [= <- <-]. exists []. exact (eq_refl, (eq_refl, eq_refl)).
  - rw make_args_and_rec_calls_cons. cbn zeta.
    pose (arg := map_decl (relocate_fields recorded #|processed|) source).
    pose (next := match arg.(decl_body) with
      | Some _ => Some None
      | None => make_rec_call_hyp kn mib s nuniform (arg :: processed ++ base)
          (offset + S #|processed|) 0 (lift0 1 arg.(decl_type)) arg.(decl_sort)
      end).
    fold arg next.
    destruct next as [[hyp|]|] eqn:chosen; [| |discriminate].
    + intro walk.
      pose (indhyp := vass (mkBindAnn nAnon (relevance_of_sort s)) hyp.2 hyp.1).
      destruct (ih _ _ walk) as [suffix [layout suffix_walk]].
      exists (suffix ++ [indhyp; arg]). split.
      * now rw layout -app_assoc.
      * exists (Some hyp), suffix. exact (chosen, (eq_refl, suffix_walk)).
    + intro walk.
      destruct (ih _ _ walk) as [suffix [layout suffix_walk]].
      exists (suffix ++ [arg]). split.
      * now rw layout -app_assoc.
      * exists None, suffix. exact (chosen, (eq_refl, suffix_walk)).
Qed.

Local Lemma tl_skipn_method_positions (positions : list nat) n :
  tl (skipn n positions) = skipn (S n) positions.
Proof. induction n in positions |- *; destruct positions; cbn; auto. Qed.

(** Traversing the remaining constructor fields shifts each previously
    recorded position by the number of declarations emitted. *)
Local Lemma generated_method_suffix_positions kn mib s nuniform offset base
    remaining processed recorded suffix final_positions :
  generated_method_suffix kn mib s nuniform offset base
    remaining processed recorded suffix final_positions ->
  skipn #|remaining| final_positions = map (Nat.add #|suffix|) recorded.
Proof.
  induction remaining as [|source tail IH] in processed, recorded, suffix |- *.
  - cbn [generated_method_suffix].
    intros [-> ->]. cbn. now rw map_id.
  - cbn [generated_method_suffix]. cbn zeta.
    intros (hypothesis & rest & _ & layout & walk).
    destruct hypothesis as [hyp|]; cbn beta iota zeta in layout, walk.
    all: subst suffix; rw length_app; cbn [length].
    all: pose proof (IH _ _ _ walk) as after; cbn [map] in after;
      try rw map_map in after.
    all: rw -tl_skipn_method_positions after; cbn [map tl]; rw ?map_map;
      apply map_ext; intros p; lia.
Qed.

(** The method records the selected field's eventual slot. Inverting the
    shifts of that slot gives exactly the earlier positions at its cursor. *)
Local Lemma generated_method_argument_position kn mib s nuniform offset base
    source remaining processed recorded suffix final_positions :
  generated_method_suffix kn mib s nuniform offset base
    (source :: remaining) processed recorded suffix final_positions ->
  ∑ j, nth_error final_positions #|remaining| = Some j ×
    recorded = map (fun p => (p - S j)%nat) (skipn (S #|remaining|) final_positions) ×
    S j = #|suffix| ×
    nth_error suffix j = Some (map_decl (relocate_fields recorded #|processed|) source).
Proof.
  cbn [generated_method_suffix]. cbn zeta.
  intros (hypothesis & rest & _ & layout & walk).
  pose proof (generated_method_suffix_positions _ _ _ _ _ _ _ _ _ _ _ walk) as after.
  destruct hypothesis as [hyp|]; cbn beta iota zeta in layout, after.
  all: subst suffix; cbn [map] in after;
    try rw map_map in after.
  1: exists (S #|rest|).
  2: exists #|rest|.
  all: split; [have head := f_equal (fun xs => nth_error xs 0) after;
      rw nth_error_skipn Nat.add_0_r in head; rw head; cbn [nth_error]; f_equal; lia|];
    split; [rw -tl_skipn_method_positions after; cbn [map tl]; rw !map_map;
      transitivity (map id recorded); [symmetry; apply map_id|apply map_ext; intros p; unfold id; lia]|];
    split; [rw length_app; cbn [length]; lia|].
  - rw (nth_error_app_ge rest _ (S #|rest|) (Nat.le_succ_diag_r _)).
    replace (S #|rest| - #|rest|)%nat with 1%nat by lia. reflexivity.
  - rw (nth_error_app_ge rest _ #|rest| (Nat.le_refl _)) Nat.sub_diag. reflexivity.
Qed.

(** Recover the exact relocated declaration for the field recorded at a
    final position in a successful interleaving. *)
Local Lemma generated_method_source_at kn mib s nuniform offset base
    remaining processed recorded suffix final_positions q source j :
  generated_method_suffix kn mib s nuniform offset base
    remaining processed recorded suffix final_positions ->
  nth_error (List.rev remaining) q = Some source ->
  nth_error final_positions q = Some j ->
  j < #|suffix| ×
  let positions := map (fun p => (p - S j)%nat) (skipn (S q) final_positions) in
  nth_error suffix j = Some
    (map_decl (relocate_fields positions (#|suffix| + #|processed| - S j)) source).
Proof.
  induction remaining as [|field tail IH] in processed, recorded, suffix |- *.
  - intros _ impossible. now destruct q.
  - intros walked at_source at_position.
    destruct (Nat.lt_ge_cases q #|tail|) as [pending|current].
    + change (nth_error (List.rev tail ++ [field]) q = Some source) in at_source.
      rw (List.nth_error_app1 (n := q) (List.rev tail) [field] ltac:(now rw List.length_rev)) in at_source.
      pose proof walked as step.
      cbn [generated_method_suffix] in step. cbn zeta in step.
      destruct step as (hypothesis & rest & _ & layout & next).
      destruct hypothesis as [hyp|]; cbn beta iota zeta in layout, next.
      all: subst suffix; destruct (IH _ _ _ next at_source at_position) as [valid entry].
      all: split; [rw length_app; cbn [length]; lia|].
      all: cbn zeta in entry |- *; rw length_app; cbn [length].
      all: rw (List.nth_error_app1 (n := j) rest _ valid).
      all: rw entry; match goal with
        | |- Some (map_decl (relocate_fields ?locations ?depth) ?decl) =
             Some (map_decl (relocate_fields ?locations ?target_depth) ?decl) =>
          replace depth with target_depth by (rw length_app; cbn [length]; lia); reflexivity
        end.
    + assert (at_last : q = #|tail|).
      { apply nth_error_Some_length in at_source. rw List.length_rev in at_source.
        cbn in at_source. lia. }
      subst q.
      change (nth_error (List.rev tail ++ [field]) #|tail| = Some source) in at_source.
      replace (#|tail|) with (#|List.rev tail|) in at_source by now rw List.length_rev.
      rw (nth_error_app_ge (List.rev tail) _ #|List.rev tail| (Nat.le_refl _)) Nat.sub_diag /= in at_source.
      injection at_source as <-.
      destruct (generated_method_argument_position _ _ _ _ _ _ _ _ _ _ _ _ walked)
        as [slot [record [locations [size argument]]]].
      rw record in at_position. injection at_position as <-.
      split; [lia|]. cbn zeta.
      rw -locations argument.
      now replace (#|suffix| + #|processed| - S slot)%nat with #|processed| by lia.
Qed.

Local Lemma generated_raw_method_argument kn mib u s ctor nuniform offset base extra varying
    fields positions q j raw :
  make_args_and_rec_calls kn mib s nuniform offset base
    (List.rev (lift_context extra varying (get_args u ctor).1)) [] [] =
    Some (fields, positions) ->
  nth_error ctor.(cstr_args) q = Some raw ->
  nth_error positions q = Some j ->
  j < #|fields| ×
  let recorded := map (fun p => (p - S j)%nat) (skipn (S q) positions) in
  nth_error fields j = Some
    (map_decl (relocate_fields recorded (#|fields| - S j))
      (map_decl (lift extra ((#|ctor.(cstr_args)| - S q) + varying))
        (subst_instance u raw))).
Proof.
  intros generated at_raw at_slot.
  destruct (generated_method_suffix_of_success _ _ _ _ _ _ _ _ _ _ _ generated)
    as [suffix [layout cursor]].
  rw app_nil_r in layout. subst suffix.
  pose (source := map_decl (lift extra ((#|ctor.(cstr_args)| - S q) + varying))
    (subst_instance u raw)).
  have at_source :
    nth_error (List.rev (List.rev (lift_context extra varying (get_args u ctor).1))) q =
    Some source.
  { unfold source, get_args. cbn [fst].
    rw List.rev_involutive nth_error_lift_context nth_error_map at_raw.
    cbn [option_map]. rw length_map. f_equal.
    replace (varying + #|ctor.(cstr_args)| - S q)%nat with
      (#|ctor.(cstr_args)| - S q + varying)%nat
      by (have bound := nth_error_Some_length at_raw; lia).
    reflexivity. }
  destruct (generated_method_source_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ cursor at_source at_slot)
    as [bound declaration].
  split; [exact bound|]. cbn zeta in declaration |- *.
  now rw Nat.add_0_r in declaration.
Qed.

(** Recover the hypothesis generator at the selected field's cursor. The
    declarations after the field in the completed method are exactly the
    declarations already emitted when the field was processed. *)
Local Lemma generated_method_source_hypothesis_at kn mib s nuniform offset base
    remaining processed recorded suffix final_positions q source j :
  generated_method_suffix kn mib s nuniform offset base
    remaining processed recorded suffix final_positions ->
  nth_error (List.rev remaining) q = Some source ->
  nth_error final_positions q = Some j ->
  j < #|suffix| ×
  let older := skipn (S j) (suffix ++ processed) in
  let positions := map (fun p => (p - S j)%nat) (skipn (S q) final_positions) in
  let arg := map_decl (relocate_fields positions #|older|) source in
  ∑ hypothesis,
    (match arg.(decl_body) with
      | Some _ => Some None
      | None => make_rec_call_hyp kn mib s nuniform (arg :: older ++ base)
          (offset + S #|older|) 0 (lift0 1 arg.(decl_type)) arg.(decl_sort)
     end = Some hypothesis) ×
    (forall ih, hypothesis = Some ih ->
       (0 < j)%nat ×
       nth_error suffix (Nat.pred j) =
         Some (vass (mkBindAnn nAnon (relevance_of_sort s)) ih.2 ih.1)).
Proof.
  induction remaining as [|field tail IH] in processed, recorded, suffix |- *.
  - intros _ impossible. now destruct q.
  - intros walked at_source at_position.
    pose proof walked as step.
    cbn [generated_method_suffix] in step. cbn zeta in step.
    destruct step as (hypothesis & rest & generated & layout & next).
    destruct (lt_dec q #|tail|) as [pending|current].
    + change (nth_error (List.rev tail ++ [field]) q = Some source) in at_source.
      rw (List.nth_error_app1 (n := q) (List.rev tail) [field]
        ltac:(now rw List.length_rev)) in at_source.
      destruct hypothesis as [hyp|]; cbn beta iota zeta in layout, next.
      all: subst suffix; destruct (IH _ _ _ next at_source at_position) as [valid entry].
      all: split; [rw length_app; cbn [length]; lia|].
      all: cbn zeta in entry |- *; rw -app_assoc;
        destruct entry as (selected & generated_selected & result); exists selected;
        split; [exact generated_selected|].
      all: intros ih chosen; destruct (result ih chosen) as [positive found];
        split; [exact positive|];
        now rw (List.nth_error_app1 (n := Nat.pred j) rest _ ltac:(lia)).
    + assert (at_last : q = #|tail|).
      { apply nth_error_Some_length in at_source. rw List.length_rev in at_source.
        cbn in at_source. lia. }
      subst q.
      change (nth_error (List.rev tail ++ [field]) #|tail| = Some source) in at_source.
      replace (#|tail|) with (#|List.rev tail|) in at_source by now rw List.length_rev.
      rw (nth_error_app_ge (List.rev tail) _ #|List.rev tail| (Nat.le_refl _)) Nat.sub_diag /= in at_source.
      injection at_source as <-.
      destruct (generated_method_argument_position _ _ _ _ _ _ _ _ _ _ _ _ walked)
        as [slot [record [locations [size argument]]]].
      rw record in at_position. injection at_position as <-.
      split; [lia|]. cbn zeta. rw -locations skipn_app size skipn_all Nat.sub_diag /=.
      exists hypothesis. split; [exact generated|].
      intros ih chosen. subst hypothesis. cbn beta iota zeta in layout.
      have successor : slot = S #|rest|.
      { rw layout length_app /= in size. lia. }
      subst slot. split; [lia|].
      rw layout. cbn [Nat.pred].
      now rw (nth_error_app_ge rest _ #|rest| (Nat.le_refl _)) Nat.sub_diag.
Qed.

(** The annotated method and its skeleton interleave the same constructor
    fields at the same positions. Their binder types can carry different caches. *)
(** Recover the annotated IH emitted immediately before the recorded
    recursive argument, together with the actual generator call. *)
Local Lemma generated_raw_method_hypothesis kn mib u s ctor nuniform offset base extra varying
    fields positions q j raw :
  make_args_and_rec_calls kn mib s nuniform offset base
    (List.rev (lift_context extra varying (get_args u ctor).1)) [] [] =
    Some (fields, positions) ->
  nth_error ctor.(cstr_args) q = Some raw ->
  nth_error positions q = Some j ->
  raw.(decl_body) = None ->
  recursive_field kn raw = 1 ->
  j < #|fields| ×
  let older := skipn (S j) fields in
  let recorded := map (fun p => (p - S j)%nat) (skipn (S q) positions) in
  let arg := map_decl (relocate_fields recorded #|older|)
    (map_decl (lift extra ((#|ctor.(cstr_args)| - S q) + varying)) (subst_instance u raw)) in
  ∑ ih,
    make_rec_call_hyp kn mib s nuniform (arg :: older ++ base)
      (offset + S #|older|) 0 (lift0 1 arg.(decl_type)) arg.(decl_sort) = Some (Some ih) ×
    (0 < j)%nat ×
    nth_error fields (Nat.pred j) =
      Some (vass (mkBindAnn nAnon (relevance_of_sort s)) ih.2 ih.1).
Proof.
  intros generated at_raw at_slot assumption recursive.
  destruct (generated_method_suffix_of_success _ _ _ _ _ _ _ _ _ _ _ generated)
    as [suffix [layout cursor]].
  rw app_nil_r in layout. subst suffix.
  pose (source := map_decl (lift extra ((#|ctor.(cstr_args)| - S q) + varying))
    (subst_instance u raw)).
  have at_source :
    nth_error (List.rev (List.rev (lift_context extra varying (get_args u ctor).1))) q =
    Some source.
  { unfold source, get_args. cbn [fst].
    rw List.rev_involutive nth_error_lift_context nth_error_map at_raw.
    cbn [option_map]. rw length_map. f_equal.
    replace (varying + #|ctor.(cstr_args)| - S q)%nat with
      (#|ctor.(cstr_args)| - S q + varying)%nat
      by (have bound := nth_error_Some_length at_raw; lia).
    reflexivity. }
  destruct (generated_method_source_hypothesis_at _ _ _ _ _ _ _ _ _ _ _ _ _ _
    cursor at_source at_slot) as [bound picked].
  cbn zeta in picked |- *. rw app_nil_r in picked.
  pose (older := skipn (S j) fields).
  pose (recorded := map (fun p => (p - S j)%nat) (skipn (S q) positions)).
  pose (arg := map_decl (relocate_fields recorded #|older|) source).
  fold older recorded arg in picked |- *.
  destruct picked as (hypothesis & made & at_hypothesis).
  have arg_body : arg.(decl_body) = None.
  { destruct raw as [na [value|] A sd]; [discriminate assumption|reflexivity]. }
  rw arg_body in made.
  have source_body : source.(decl_body) = None.
  { destruct raw as [na [value|] A sd]; [discriminate assumption|reflexivity]. }
  have presence := BodyTyping.FieldSubstitutions.relocated_rec_call_hyp_presence
    _ _ _ _ _ _ _ source recorded #|older| hypothesis source_body made.
  have recursive_arg : recursive_field kn source = 1.
  { destruct raw as [na [value|] A sd]; [discriminate assumption|].
    unfold recursive_field in recursive |- *.
    cbn [source map_decl decl_type decl_body subst_instance map_decl_su] in *.
    now rw recursive_signature_lift recursive_signature_instance. }
  rw recursive_arg in presence.
  destruct hypothesis as [ih|]; [|discriminate].
  split; [exact bound|]. exists ih. split; [exact made|apply at_hypothesis; reflexivity].
Qed.

Local Lemma matched_method_cursor_positions kn u mib s previous ctor
    uniform nonuniform outer uniform' nonuniform' outer'
    fields fields' positions positions' :
  recursive_skeleton_context uniform = recursive_skeleton_context uniform' ->
  recursive_skeleton_context nonuniform = recursive_skeleton_context nonuniform' ->
  recursive_skeleton_context outer = recursive_skeleton_context outer' ->
  let extra := (#|mib.(ind_bodies)| + previous)%nat in
  let skeleton := guard_block_skeleton mib in
  make_args_and_rec_calls kn mib s #|context_arguments uniform 0|
    (#|nonuniform| + previous)
    (lift_context extra 0 nonuniform ++ outer)
    (List.rev (lift_context extra #|nonuniform| (get_args u ctor).1)) [] [] =
    Some (fields, positions) ->
  make_args_and_rec_calls kn skeleton s #|context_arguments uniform' 0|
    (#|nonuniform'| + previous)
    (lift_context extra 0 nonuniform' ++ outer')
    (List.rev (lift_context extra #|nonuniform'| (get_args u (guard_constructor_skeleton ctor)).1))
    [] [] = Some (fields', positions') ->
  recursive_skeleton_context fields = recursive_skeleton_context fields' ×
  positions = positions'.
Proof.
  intros uniform_eq nonuniform_eq outer_eq. cbn zeta.
  intros raw generated.
  have nonuniform_length := PCUICFixElimGuardEliminators.Regeneration.same_skeleton_context_length
    _ _ nonuniform_eq.
  have uniform_arguments := PCUICFixElimGuardEliminators.Regeneration.same_skeleton_context_arguments
    _ _ 0 uniform_eq.
  rw -nonuniform_length -uniform_arguments in generated.
  have base_eq extra : recursive_skeleton_context (lift_context extra 0 nonuniform ++ outer) =
    recursive_skeleton_context (lift_context extra 0 nonuniform' ++ outer').
  { now rw !PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_app
      !PCUICFixElimGuardEliminators.Regeneration.skeleton_lift_context nonuniform_eq outer_eq. }
  have args_eq extra : recursive_skeleton_context
      (List.rev (lift_context extra #|nonuniform| (get_args u ctor).1)) =
    recursive_skeleton_context
      (List.rev (lift_context extra #|nonuniform| (get_args u (guard_constructor_skeleton ctor)).1)).
  { rw (PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_rev
      (lift_context extra #|nonuniform| (get_args u ctor).1))
      (PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_rev
        (lift_context extra #|nonuniform| (get_args u (guard_constructor_skeleton ctor)).1)).
    now rw !PCUICFixElimGuardEliminators.Regeneration.skeleton_lift_context
      PCUICFixElimGuardEliminators.Regeneration.get_args_skeleton /=
      PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_idempotent. }
  destruct (PCUICFixElimGuardEliminators.Regeneration.make_args_and_rec_calls_skeleton
    _ _ _ _ _ _ _ _ _ _ _ _ _ (base_eq _) (args_eq _) eq_refl raw)
    as [[canonical_fields canonical_positions] [canonical [same_fields same_positions]]].
  rw generated in canonical. injection canonical as <- <-.
  exact (same_fields, same_positions).
Qed.


Local Lemma generated_method_result_coordinates kn u mib s i k ctor uniform nonuniform previous
    outer ty :
  make_type_ctor kn u mib s i k ctor uniform nonuniform previous outer = Some ty ->
  let args := (get_args u ctor).1 in
  let indices := (get_args u ctor).2 in
  let extra := (#|mib.(ind_bodies)| + previous)%nat in
  ∑ (fields : context) positions spine,
    make_args_and_rec_calls kn mib s #|context_arguments uniform 0|
      (#|nonuniform| + previous)
      (lift_context extra 0 nonuniform ++ outer)
      (List.rev (lift_context extra #|nonuniform| args)) [] [] = Some (fields, positions) ×
    let ctx := fields ++ lift_context extra 0 nonuniform in
    let predicate := (#|ctx| + previous + (#|mib.(ind_bodies)| - S i))%nat in
    decompose_prod_decls ty.1 ty.2 = (ctx, mkApps (tRel predicate) spine, s) ×
    let params := context_arguments uniform (#|fields| + #|nonuniform| + extra) ++
      context_arguments nonuniform #|fields| in
    let values := List.rev (flat_map (fun di =>
      match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end)
      (combine args positions)) in
    let node := tConstruct (mkInd kn i) k u (params ++ values) in
    let indices' := map (fun t => relocate_fields positions #|fields|
      (lift extra (#|args| + #|nonuniform|) t)) indices in
    map aa_arg spine = context_arguments nonuniform #|fields| ++ indices' ++ [node].
Proof.
  intros generated. cbn zeta.
  destruct (BodyTyping.MethodApplications.make_type_ctor_data
    _ _ _ _ _ _ _ _ _ _ _ _ generated)
    as (fields & positions & walk & result & made & shape).
  cbn zeta in *.
  pose proof (make_pred_isApp _ _ _ _ _ _ made) as is_app.
  unfold make_pred in made.
  destruct (BranchLayout.elim_apply_rel_spine _ _ _ _ made) as [spine [body [args _]]].
  exists fields, positions, spine. split; [exact walk|].
  cbn zeta. split; [|exact args].
  rewrite shape.
  cbn [close_prods fst snd].
  rewrite (BodyTyping.Instantiation.decompose_closed_spine _ _ _ is_app) body.
  rewrite length_app lift_context_length. reflexivity.
Qed.

(** Parent result generation exposes the same motive below the full
    non-uniform parameter, index, scrutinee, and method prefix. *)


(** Inserting the method's induction hypotheses and preceding methods
    leaves the native constructor indices unchanged in the model. *)
Local Lemma interp_relocated_method_index g v u actual native (allowed : kername -> bool)
    positions depth raw_width varying_width uniform_width extra index :
  genv_ok g ->
  wfm allowed (raw_width + varying_width + uniform_width) index ->
  (forall j, j < raw_width + varying_width + uniform_width ->
    actual (field_renaming positions depth (lift_renaming extra (raw_width + varying_width) j)) ≡
      native j) ->
  interp g v actual (relocate_fields positions depth
    (lift extra (raw_width + varying_width) (subst_instance u index))) ≡
  interp g (subst_instance_valuation u v) native index.
Proof.
  intros coherent closed arguments.
  refine (trans _ (interp_subst_instance g v u index native coherent)).
  rewrite relocate_fields_rename lift_rename.
  refine (trans (interp_rename _ _ _ _ _) (trans (interp_rename _ _ _ _ _) _)).
  eapply interp_closed; [now apply wfm_subst_instance|exact arguments].
Qed.

(** A relocated constructor argument is read at the same value or set
    in the selected method and in the native constructor assignment. *)
Local Lemma selected_method_argument_declaration_value g v u actual native
    (allowed : kername -> bool) positions depth varying_width uniform_width extra
    (source target : context_decl) :
  genv_ok g ->
  let width := (#|positions| + varying_width + uniform_width)%nat in
  wfm allowed width source.(decl_type) ->
  (forall value, source.(decl_body) = Some value -> wfm allowed width value) ->
  (forall j, j < width ->
    actual (field_renaming positions depth (lift_renaming extra (#|positions| + varying_width) j)) ≡
      native j) ->
  let relocate t := relocate_fields positions depth
    (lift extra (#|positions| + varying_width) (subst_instance u t)) in
  SortView.decl_model_view v target = SortView.decl_model_view v (map_decl relocate source) ->
  match target.(decl_body), source.(decl_body) with
  | None, None =>
      interp g v actual target.(decl_type) ≡
      interp g (subst_instance_valuation u v) native source.(decl_type)
  | Some x, Some y =>
      interp g v actual x ≡ interp g (subst_instance_valuation u v) native y
  | _, _ => FalseS
  end.
Proof.
  intros coherent width domain_scoped value_scoped lookups relocate same.
  destruct source as [name [value|] ty sort], target as [name' [value'|] ty' sort'];
    cbn [SortView.decl_model_view decl_body map_decl option_map decl_type] in same |- *;
    try discriminate same.
  - injection same as same.
    refine (trans (SortView.interp_model_view_ext _ _ _ _ _ _ same (fun _ => eqS_refl _)) _).
    unfold relocate. eapply interp_relocated_method_index;
      [exact coherent|exact (value_scoped value eq_refl)|exact lookups].
  - injection same as same.
    refine (trans (SortView.interp_model_view_ext _ _ _ _ _ _ same (fun _ => eqS_refl _)) _).
    unfold relocate. eapply interp_relocated_method_index;
      [exact coherent|exact domain_scoped|exact lookups].
Qed.

(** The value of a local definition is read at the preceding declarations,
    independently of the arguments that follow it. *)
Local Lemma tenv_definition_value g v T M args q d value :
  nth_error T q = Some d ->
  d.(decl_body) = Some value ->
  tenv g v T M args (#|T| - S q) ≡
  interp g v (fun j => tenv g v T M args (#|T| - q + j)) value.
Proof.
  induction T as [|d0 tail IH] in M, args, q |- *; [now destruct q|].
  destruct q as [|q]; cbn [nth_error]; intros found body.
  - injection found as <-. cbn [tenv length]. rw body.
    replace (S #|tail| - 1)%nat with (#|tail| + 0)%nat by lia.
    refine (trans (tenv_shift _ _ _ _ _ 0) _).
    cbn [scons]. apply interp_ext. intro j.
    replace (S #|tail| - 0 + j)%nat with (#|tail| + S j)%nat by lia.
    exact (sym (tenv_shift _ _ _ _ _ (S j))).
  - have in_tail := nth_error_Some_length found.
    cbn [tenv length].
    replace (S #|tail| - S (S q))%nat with (#|tail| - S q)%nat by lia.
    replace (S #|tail| - S q)%nat with (#|tail| - q)%nat by lia.
    destruct d0.(decl_body); apply IH; assumption.
Qed.

Local Lemma native_constructor_let_value g w mib ctor params fields q d value :
  nth_error ctor.(cstr_args) q = Some d ->
  d.(decl_body) = Some value ->
  let native := tenv g w (ctel ctor) (penv g w mib params) fields in
  native q ≡ interp g w (fun j => native (S q + j)) value.
Proof.
  intros found body. cbn zeta.
  have q_bound := nth_error_Some_length found.
  have at_rev : nth_error (ctel ctor) (#|ctor.(cstr_args)| - S q) = Some d.
  { unfold ctel. now rw -nth_error_rev. }
  pose proof (tenv_definition_value g w (ctel ctor) (penv g w mib params) fields
    _ d value at_rev body) as eq.
  unfold ctel in eq |- *. rw List.length_rev in eq.
  replace (#|ctor.(cstr_args)| - S (#|ctor.(cstr_args)| - S q))%nat with q in eq by lia.
  replace (#|ctor.(cstr_args)| - (#|ctor.(cstr_args)| - S q))%nat with (S q) in eq by lia.
  exact eq.
Qed.

(** A fitting constructor witness supplies the same index values as the
    relocated constructor declaration in the method result. *)
Local Lemma method_result_constructor_indices g v u mib idecl ctor k params indices fields actual
    (allowed : kername -> bool) positions depth varying_width uniform_width extra :
  genv_ok g ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  ctor_fits g (subst_instance_valuation u v) mib idecl params indices k fields ->
  let width := #|ctor.(cstr_args)| in
  let w := subst_instance_valuation u v in
  let native := tenv g w (ctel ctor) (penv g w mib params) fields in
  (forall arg, In arg ctor.(cstr_indices) ->
    wfm allowed (width + varying_width + uniform_width) arg) ->
  (forall j, j < width + varying_width + uniform_width ->
    actual (field_renaming positions depth (lift_renaming extra (width + varying_width) j)) ≡
      native j) ->
  map (interp g v actual)
    (map (fun arg => relocate_fields positions depth
      (lift extra (width + varying_width) arg)) (get_args u ctor).2) ≡ indices.
Proof.
  cbn zeta.
  intros coherent chosen fits scoped variables.
  unfold ctor_fits in fits. rewrite chosen in fits.
  refine (trans _ (sndS (sndS fits))).
  unfold cindices.
  change ((get_args u ctor).2) with (map (subst_instance u) ctor.(cstr_indices)).
  rewrite !map_map.
  apply map_eqS, Forall_All, Forall_forall.
  intros arg appears. constructor.
  eapply interp_relocated_method_index; [exact coherent|exact (scoped arg appears)|exact variables].
Qed.

(** The parent's motive reads the varying coordinates of its declared
    structural domain. Its scrutinee is that domain's supplied value. *)
Local Lemma parent_result_arguments_are_decoded_coordinates g v ty E tuple
    (uniform nonuniform indices : context) extra component nparams nuniform :
  context_assumptions uniform = nuniform ->
  context_assumptions nonuniform = (nparams - nuniform)%nat ->
  let env := denv g v ty E tuple in
  let domain_args := context_arguments uniform (extra + #|nonuniform| + #|indices|) ++
    context_arguments nonuniform #|indices| ++ context_arguments indices 0 in
  let decoded := Raw.Constructor.elim_decode_input g v ty E tuple component nparams nuniform domain_args in
  map (interp g v env) (context_arguments nonuniform (S #|indices|)) ≡
      Raw.Constructor.elim_parameters decoded ∧
  map (interp g v env) (context_arguments indices 1) ≡
      Raw.Constructor.elim_indices decoded ∧
  interp g v env (tRel 0) ≡ Raw.Constructor.elim_scrutinee decoded.
Proof.
  intros uniform_count varying_count. cbn zeta.
  set (env := denv g v ty E tuple).
  set (shifted := fun j => env (S j)).
  assert (lifted_arguments : forall ctx offset,
    map (interp g v env) (context_arguments ctx (S offset)) ≡
    map (interp g v shifted) (context_arguments ctx offset)).
  { intros ctx offset.
    rewrite -(lift_context_arguments_above ctx offset 1 0 (Nat.le_0_l _)) map_map.
    apply map_eqS, Forall_All, Forall_forall. intros term _. constructor.
    exact (interp_lift0 _ _ _ _ _). }
  cbn [Raw.Constructor.elim_decode_input Raw.Constructor.elim_parameters
    Raw.Constructor.elim_indices Raw.Constructor.elim_scrutinee].
  fold env shifted.
  rewrite !map_app.
  assert (uniform_size : #|map (interp g v shifted)
      (context_arguments uniform (extra + #|nonuniform| + #|indices|))| = nuniform).
  { now rewrite length_map context_arguments_length. }
  assert (varying_size : #|map (interp g v shifted)
      (context_arguments nonuniform #|indices|)| = (nparams - nuniform)%nat).
  { now rewrite length_map context_arguments_length. }
  rewrite (skipn_all_app_eq _ _ _ (eq_sym uniform_size))
    (firstn_app_left _ _ _ (eq_sym varying_size))
    (skipn_all_app_eq _ _ _ (eq_sym varying_size)).
  split; [apply lifted_arguments|].
  split; [apply (lifted_arguments indices 0)|reflexivity].
Qed.

(** Non-uniform parameters are the oldest declarations of the selected
    method. Recover their retained syntax from its generated type. *)
Local Lemma retained_method_parameter_prefix actual fields extra nonuniform :
  nlctx (recursive_skeleton_context actual) =
    nlctx (recursive_skeleton_context
      (fields ++ lift_context extra 0 (recursive_skeleton_context nonuniform))) ->
  nlctx (recursive_skeleton_context (skipn (#|actual| - #|nonuniform|) actual)) =
    nlctx (recursive_skeleton_context (lift_context extra 0 nonuniform)).
Proof.
  intro retained.
  have sizes := f_equal (@length context_decl) retained.
  unfold nlctx, recursive_skeleton_context, map_context_su in sizes.
  rewrite !length_map length_app lift_context_length length_map in sizes.
  replace (#|actual| - #|nonuniform|)%nat with #|fields| by lia.
  have suffix := f_equal (skipn #|fields|) retained.
  unfold nlctx, recursive_skeleton_context, map_context_su in suffix.
  rw !skipn_map (skipn_all_app_eq _ _ _ eq_refl) in suffix.
  change (nlctx (recursive_skeleton_context (skipn #|fields| actual)) =
    nlctx (recursive_skeleton_context
      (lift_context extra 0 (recursive_skeleton_context nonuniform)))) in suffix.
  rewrite suffix !PCUICFixElimGuardEliminators.Regeneration.skeleton_lift_context
    PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_idempotent.
  reflexivity.
Qed.

Section MethodHypothesisLeaf.
Context (g : genv) (v : valuation) (u : Instance.t) (s : sort).
Let w := subst_instance_valuation u v.

(** Binder comparison for the *type* of a hypothesis. The final motive
    application is compared separately at a complete native tuple. *)
Local Fixpoint method_hypothesis_binders (ty hyp : term)
    (native actual : nat -> ZFSet) : SProp :=
  match ty with
  | tProd _ _ _ dom codom =>
      match hyp with
      | tProd _ _ sB dom' codom' =>
          if Bool.eqb (Sort.is_propositional s) (Sort.is_propositional sB) then
            interp g w native dom ≡ interp g v actual dom' ∧
            (∀ a ∈ interp g v actual dom',
              method_hypothesis_binders codom codom' (scons a native) (scons a actual))
          else FalseS
      | _ => FalseS
      end
  | tLetIn _ _ value _ body _ =>
      match hyp with
      | tLetIn _ _ value' _ body' _ =>
          interp g w native value ≡ interp g v actual value' ∧
          method_hypothesis_binders body body'
            (scons (interp g w native value) native)
            (scons (interp g v actual value') actual)
      | _ => FalseS
      end
  | _ =>
      match hyp with tProd _ _ _ _ _ | tLetIn _ _ _ _ _ _ => FalseS | _ => TrueS end
  end.

End MethodHypothesisLeaf.

(** These are exactly the annotations the model reads in the local
    declarations of an induction hypothesis. Its terminal motive
    application is compared separately. *)
Local Fixpoint method_hypothesis_binder_views v (t : term) : list (term + term) :=
  match t with
  | tProd _ _ _ dom body => inr (SortView.model_view v dom) ::
      method_hypothesis_binder_views v body
  | tLetIn _ _ value _ body _ => inl (SortView.model_view v value) ::
      method_hypothesis_binder_views v body
  | _ => []
  end.

Local Lemma method_hypothesis_binder_views_decompose v ty sd :
  method_hypothesis_binder_views v ty =
  map (SortView.decl_model_view v)
    (List.rev (decompose_prod_decls ty sd).1.1).
Proof.
  induction ty in sd |- *; cbn [method_hypothesis_binder_views decompose_prod_decls];
    try reflexivity.
  - specialize (IHty2 sB).
    destruct (decompose_prod_decls ty2 sB) as [[ctx head] rs].
    cbn [fst] in IHty2 |- *.
    rw List.rev_app_distr. cbn [List.rev app map SortView.decl_model_view decl_body decl_type].
    now rw IHty2.
  - specialize (IHty3 sd).
    destruct (decompose_prod_decls ty3 sd) as [[ctx head] rs].
    cbn [fst] in IHty3 |- *.
    rw List.rev_app_distr. cbn [List.rev app map SortView.decl_model_view decl_body decl_type].
    now rw IHty3.
Qed.

Local Lemma selected_hypothesis_transport_binders g v u s ty hyp generated
    (native actual expected : nat -> ZFSet) :
  method_hypothesis_binder_views v hyp = method_hypothesis_binder_views v generated ->
  field_telescope_application_flags hyp = field_telescope_application_flags generated ->
  (forall j, actual j ≡ expected j) ->
  method_hypothesis_binders g v u s ty generated native expected ->
  method_hypothesis_binders g v u s ty hyp native actual.
Proof.
  induction ty in hyp, generated, native, actual, expected |- *;
    destruct hyp; destruct generated;
    cbn [method_hypothesis_binder_views field_telescope_application_flags method_hypothesis_binders];
    try solve [intros _ _ _ []];
    try solve [intros _ _ _ _; exact ttS];
    try discriminate 1.
  - intros [= domain body] [= flag flags] env.
    rw flag.
    destruct (Bool.eqb _ _); [|intros []].
    intros [same tail].
    have domain_values := SortView.interp_model_view_ext g v actual expected _ _ domain env.
    split; [exact (trans same (sym domain_values))|].
    intros a member.
    eapply IHty2.
    + exact body.
    + exact flags.
    + apply scons_ext; [reflexivity|exact env].
    + exact (tail a (transpS (fun X => a ∈ X) domain_values member)).
  - intros [= value body] flags env [same tail].
    have let_values := SortView.interp_model_view_ext g v actual expected _ _ value env.
    split; [exact (trans same (sym let_values))|].
    eapply IHty3.
    + exact body.
    + exact flags.
    + apply scons_ext; [exact let_values|exact env].
    + exact tail.
Qed.


(** A motive below the varying binders is read from the initial fixed
    tuple entries. Later arguments cannot affect the fixed assignment. *)
Local Lemma declared_fixed_tuple_value g v ty sd E tuple varying fixed result rs
    fixed_count (fixed_values : list ZFSet) j :
  decompose_prod_decls ty sd = (varying ++ fixed, result, rs) ->
  tuple ∈ dsetp_spine g v ty E ->
  context_assumptions fixed = fixed_count ->
  #|fixed_values| = fixed_count ->
  firstn fixed_count (Constructor.elim_tuple_arguments ty tuple) ≡ fixed_values ->
  denv g v ty E tuple (#|varying| + j) ≡
  tenv g v (List.rev fixed) E fixed_values j.
Proof.
  intros shape fitted arity count prefix_values.
  destruct (Constructor.elim_tuple_arguments_fit _ _ _ _ _ _ _ _ _ shape fitted)
    as [_ [_ assignment]].
  set (values := Constructor.elim_tuple_arguments ty tuple) in *.
  refine (trans (sym (assignment _)) _).
  rw List.rev_app_distr -(List.length_rev varying).
  refine (trans (tenv_app _ _ _ _ _ _ _) _).
  refine (trans (tenv_shift _ _ _ _ _ _) _).
  set (prefix := firstn fixed_count values).
  set (suffix := skipn fixed_count values).
  apply (Raw.Constructor.Contract.eqS_nat_elim _ _ _
    (fequal (@List.length ZFSet) prefix_values)).
  intros prefix_count.
  have enough : context_assumptions (List.rev fixed) <= #|prefix|
    by (rewrite context_assumptions_rev arity prefix_count count; lia).
  have reads := tenv_args_app g v (List.rev fixed) E prefix suffix enough j.
  unfold prefix, suffix in reads. rw firstn_skipn in reads.
  exact (trans reads (fequal (fun xs => tenv g v (List.rev fixed) E xs j) prefix_values)).
Qed.

(** The actual recursive call and its parent share one fixed motive value.
    The two definitions may have different varying telescope widths. *)
Local Lemma recursive_method_shared_motive g v E parent_ty child_ty parent_sd child_sd
    parent_varying parent_fixed child_varying child_fixed parent_result child_result
    parent_sort child_sort parent_tuple child_tuple fixed_count fixed_values motive :
  decompose_prod_decls parent_ty parent_sd =
    (parent_varying ++ parent_fixed, parent_result, parent_sort) ->
  decompose_prod_decls child_ty child_sd =
    (child_varying ++ child_fixed, child_result, child_sort) ->
  parent_tuple ∈ dsetp_spine g v parent_ty E ->
  child_tuple ∈ dsetp_spine g v child_ty E ->
  context_assumptions parent_fixed = fixed_count ->
  context_assumptions child_fixed = fixed_count ->
  #|fixed_values| = fixed_count ->
  firstn fixed_count (Constructor.elim_tuple_arguments parent_ty parent_tuple) ≡ fixed_values ->
  firstn fixed_count (Constructor.elim_tuple_arguments child_ty child_tuple) ≡ fixed_values ->
  map (SortView.decl_model_view v) (List.rev parent_fixed) =
    map (SortView.decl_model_view v) (List.rev child_fixed) ->
  tsat g v (List.rev parent_fixed) E fixed_values ->
  denv g v parent_ty E parent_tuple (#|parent_varying| + motive) ≡
  denv g v child_ty E child_tuple (#|child_varying| + motive).
Proof.
  intros parent child parent_fit child_fit parent_width child_width count
    parent_values child_values views fixed_fit.
  have pa := declared_fixed_tuple_value g v _ _ E _ _ _ _ _ _ _ motive
    parent parent_fit parent_width count parent_values.
  have ch := declared_fixed_tuple_value g v _ _ E _ _ _ _ _ _ _ motive
    child child_fit child_width count child_values.
  refine (trans pa (trans _ (sym ch))).
  exact (sndS (SortView.telescope_model_view _ _ _ _ _ _ _ views
    (fun _ => eqS_refl _) fixed_fit) motive).
Qed.

(** In the generated hypothesis, the same motive sits below the field's
    local arguments, the field itself, the earlier field/IH declarations,
    and the non-uniform parameters and preceding methods. *)
Local Lemma generated_hypothesis_fixed_motive_value g v hyp hyp_sort locals result rs
    (earlier_env parent_env : nat -> ZFSet) a local_tuple
    field_depth nonuniform_width q before after methods return_width components component :
  decompose_prod_decls hyp hyp_sort = (locals, result, rs) ->
  q = (return_width + after)%nat ->
  methods = (after + S before)%nat ->
  earlier_env (field_depth + nonuniform_width + before + (components - S component))%nat ≡
    parent_env (S q + (before + (components - S component)))%nat ->
  denv g v hyp (scons a earlier_env) local_tuple
    (#|locals| + S field_depth + nonuniform_width + before + (components - S component))%nat ≡
  parent_env (return_width + methods + (components - S component))%nat.
Proof.
  intros shape -> -> older_value.
  have local_index :
    (#|locals| + S field_depth + nonuniform_width + before + (components - S component))%nat =
    (#|locals| + S (field_depth + nonuniform_width + before + (components - S component)))%nat
    by lia.
  rw local_index.
  change (Entry.denv g v hyp (scons a earlier_env) local_tuple
    (#|locals| + S (field_depth + nonuniform_width + before + (components - S component)))%nat ≡
    parent_env (return_width + (after + S before) + (components - S component))%nat).
  rw (Entry.denv_after_opening _ _ _ _ _ _ _ _ _ _ shape).
  cbn [scons].
  replace (return_width + (after + S before) + (components - S component))%nat
    with (S (return_width + after) + (before + (components - S component)))%nat by lia.
  exact older_value.
Qed.

(** In the interleaved telescope, constructor fields are read at their
    recorded positions. Non-uniform and uniform parameters are read in
    the older assumptions and lets, with the method prefix in between. *)
Local Lemma method_index_relocation_from_parts (actual native : nat -> ZFSet)
    positions depth raw_width varying_width uniform_width extra :
  #|positions| = raw_width ->
  (forall j position, nth_error positions j = Some position ->
    actual position ≡ native j) ->
  (forall j, j < varying_width ->
    actual (depth + j)%nat ≡ native (raw_width + j)%nat) ->
  (forall j, j < uniform_width ->
    actual (depth + varying_width + extra + j)%nat ≡ native (raw_width + varying_width + j)%nat) ->
  forall j, j < raw_width + varying_width + uniform_width ->
    actual (field_renaming positions depth (lift_renaming extra (raw_width + varying_width) j)) ≡
      native j.
Proof.
  intros position_count fields varying uniform j bounded.
  unfold lift_renaming, field_renaming.
  destruct (Nat.leb_spec (raw_width + varying_width) j) as [older|inside].
  - assert (at_tail : #|positions| <= (extra + j)%nat) by lia.
    rewrite (subst_consn_ge (l:=positions) (σ:=Nat.add depth) at_tail).
    rewrite position_count.
    replace (depth + (extra + j - raw_width))%nat with
      (depth + varying_width + extra + (j - (raw_width + varying_width)))%nat by lia.
    have value := uniform (j - (raw_width + varying_width))%nat ltac:(lia).
    replace (raw_width + varying_width + (j - (raw_width + varying_width)))%nat
      with j in value by lia.
    exact value.
  - destruct (Nat.ltb_spec j raw_width) as [field|parameter].
    + unfold subst_consn. destruct (nth_error positions j) as [position|] eqn:at_position.
      * exact (fields j position at_position).
      * apply nth_error_None in at_position. lia.
    + assert (at_tail : #|positions| <= j) by lia.
      rewrite (subst_consn_ge (l:=positions) (σ:=Nat.add depth) at_tail).
      rewrite position_count.
      have value := varying (j - raw_width)%nat ltac:(lia).
      replace (raw_width + (j - raw_width))%nat with j in value by lia.
      exact value.
Qed.

(** Compare the annotated arguments with the generated list, keeping the
    model view needed for interpreting terms inside constructor indices. *)
Local Lemma interp_motive_argument_views g v env spine terms :
  map (fun a => SortView.model_view v a.(aa_arg)) spine =
    map (SortView.model_view v) terms ->
  map (fun a => interp g v env a.(aa_arg)) spine ≡ map (interp g v env) terms.
Proof.
  intro view.
  assert (lift_view :
    map (fun a => interp g v env a.(aa_arg)) spine ≡
    map (fun a => interp g v env (SortView.model_view v a.(aa_arg))) spine).
  { apply map_eqS, Forall_All, Forall_forall. intros a _. constructor.
    exact (sym (SortView.interp_model_view g v env a.(aa_arg))). }
  refine (trans lift_view _).
  rewrite -(map_map (fun a => SortView.model_view v a.(aa_arg)) (interp g v env)).
  rewrite view map_map.
  apply map_eqS, Forall_All, Forall_forall. intros t _. constructor.
  apply SortView.interp_model_view.
Qed.

(** Every explicit parent motive argument is a variable. Its retained
    syntax determines the actual argument without an annotation premise. *)
Local Lemma retained_motive_variable_arguments actual expected :
  Forall (fun t => exists j, t = tRel j) expected ->
  map (fun t => nl (annotation_skeleton t)) actual =
    map (fun t => nl (annotation_skeleton t)) expected ->
  actual = expected.
Proof.
  intro rel. induction rel as [|t ts [j ->] rel IH] in actual |- *;
    destruct actual as [|t actual]; try discriminate; [reflexivity|].
  cbn [map]. intros [= same tail].
  destruct t; try discriminate same. cbn in same. injection same as ->.
  f_equal. exact (IH _ tail).
Qed.

Local Lemma method_result_native_indices_retained u ctor positions depth extra varying_width :
  let shifted arg := relocate_fields positions depth
    (lift extra (#|ctor.(cstr_args)| + varying_width) (subst_instance u arg)) in
  map (fun t => nl (annotation_skeleton t)) (map shifted ctor.(cstr_indices)) =
  map (fun t => nl (annotation_skeleton t))
    (map shifted (guard_constructor_skeleton ctor).(cstr_indices)).
Proof.
  intro shifted. cbn [guard_constructor_skeleton cstr_indices].
  rewrite !map_map. apply map_ext. intro t.
  unfold shifted. rewrite !relocate_fields_rename !annotation_skeleton_rename
    !PCUICFixElimGuardEliminators.Regeneration.skeleton_lift
    !annotation_skeleton_subst_instance annotation_skeleton_idempotent.
  reflexivity.
Qed.

(** Compute the result sets of the actual, annotated parent and method
    types using their generated motive layouts. The remaining lookup
    premises describe the assignment made by the interleaved telescope. *)
Local Lemma accepted_method_result_sets_agree {cf : checker_flags} operations Σ g
    (environment : Raw.Constructor.Pos.inductive_environment operations Σ g)
    kn mib idecl ctor i k u v
    (def : BasicAst.def sort term) (decl : context_decl)
    (E : nat -> ZFSet) tuple arguments q
    (uniform nonuniform indices_ctx : context)
    methods before after components
    params indices fields value
    parent_canonical_ty parent_canonical_sort
    method_canonical_ty method_canonical_sort
    (return_ctx parent_ctx method_fields : context) positions parent_spine method_spine s :
  let parent_env := denv g v def.(dtype) E tuple in
  let method_env := denv g v decl.(decl_type) (fun j => parent_env (S q + j)%nat) (enc arguments) in
  let parent_head := (#|return_ctx| + methods + (components - S i))%nat in
  let extra := (components + before)%nat in
  let method_ctx := method_fields ++ lift_context extra 0 nonuniform in
  let method_head := (#|method_ctx| + before + (components - S i))%nat in
  let width := #|ctor.(cstr_args)| in
  let method_nonuniform := context_arguments nonuniform #|method_fields| in
  let method_parameters := context_arguments uniform (#|method_fields| + #|nonuniform| + extra) ++
    method_nonuniform in
  let constructor_fields := List.rev (flat_map (fun di =>
    if isSome di.1.(decl_body) then [] else [tRel di.2])
    (combine (get_args u (guard_constructor_skeleton ctor)).1 positions)) in
  let node := tConstruct (mkInd kn i) k u (method_parameters ++ constructor_fields) in
  let shifted arg := relocate_fields positions #|method_fields|
    (lift extra (width + #|nonuniform|) (subst_instance u arg)) in
  let native_indices := map shifted ctor.(cstr_indices) in
  let canonical_indices := map shifted (guard_constructor_skeleton ctor).(cstr_indices) in
  let method_native := method_nonuniform ++ native_indices ++ [node] in
  let parent_arguments := context_arguments nonuniform (S #|indices_ctx|) ++
    context_arguments indices_ctx 1 ++ [tRel 0] in
  let parent_domain_arguments := context_arguments uniform
      (components + methods + #|nonuniform| + #|indices_ctx|) ++
    context_arguments nonuniform #|indices_ctx| ++ context_arguments indices_ctx 0 in
  let decoded := Raw.Constructor.elim_decode_input g v def.(dtype) E tuple i mib.(ind_npars)
    (count_uniform_parameters kn mib) parent_domain_arguments in
  genv_ok g ->
  declared_inductive Σ (mkInd kn i) mib idecl ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  ctor_fits g (subst_instance_valuation u v) mib idecl params indices k fields ->
  length params = mib.(ind_npars) ->
  value ≡ ctor_val idecl k fields ->
  Raw.Constructor.elim_indices decoded ≡ indices ->
  Raw.Constructor.elim_scrutinee decoded ≡ value ->
  params ≡ firstn (count_uniform_parameters kn mib) params ++ Raw.Constructor.elim_parameters decoded ->
  context_assumptions uniform = count_uniform_parameters kn mib ->
  context_assumptions nonuniform = (mib.(ind_npars) - count_uniform_parameters kn mib)%nat ->
  q = (#|return_ctx| + after)%nat ->
  methods = (after + S before)%nat ->
  decompose_prod_decls parent_canonical_ty parent_canonical_sort =
    (parent_ctx, mkApps (tRel parent_head) parent_spine, s) ->
  decompose_prod_decls method_canonical_ty method_canonical_sort =
    (method_ctx, mkApps (tRel method_head) method_spine, s) ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton parent_canonical_ty) ->
  nl (annotation_skeleton decl.(decl_type)) = nl (annotation_skeleton method_canonical_ty) ->
  map aa_arg parent_spine = parent_arguments ->
  map aa_arg method_spine = method_nonuniform ++ canonical_indices ++ [node] ->
  (forall spine,
    dconcl decl.(decl_type) = mkApps (tRel method_head) spine ->
    map (fun a => nl (annotation_skeleton a.(aa_arg))) spine =
      map (fun t => nl (annotation_skeleton t)) method_native ->
    forallb (fun a => negb (Sort.is_propositional a.(aa_scod))) spine = true /\
    map (fun a => SortView.model_view v a.(aa_arg)) spine =
      map (SortView.model_view v) method_native) ->
  (forall spine,
    dconcl def.(dtype) = mkApps (tRel parent_head) spine ->
    forallb (fun a => negb (Sort.is_propositional a.(aa_scod))) spine = true) ->
  map (interp g v method_env) method_nonuniform ≡ skipn (count_uniform_parameters kn mib) params ->
  map (interp g v method_env) (method_parameters ++ constructor_fields) ≡ params ++ fields ->
  #|mib.(ind_params)| = (#|nonuniform| + #|uniform|)%nat ->
  (forall j, j < width + #|nonuniform| + #|uniform| ->
    method_env (field_renaming positions #|method_fields| (lift_renaming extra (width + #|nonuniform|) j)) ≡
    tenv g (subst_instance_valuation u v) (ctel ctor)
      (penv g (subst_instance_valuation u v) mib params) fields j) ->
  interp g v method_env (dconcl decl.(decl_type)) ≡ interp g v parent_env (dconcl def.(dtype)).
Proof.
  intros parent_env method_env parent_head extra method_ctx method_head width method_nonuniform
    method_parameters constructor_fields node shifted native_indices canonical_indices
    method_native parent_arguments parent_domain_arguments decoded
    coherent declared chosen fits parameter_count encoded decoded_indices decoded_value decoded_params
    uniform_count nonuniform_count slot methods_width canonical_parent canonical_method
    retained_parent retained_method parent_args method_args method_annotations parent_annotations
    method_varying node_arguments parameter_width field_environment.
  destruct (decompose_prod_decls def.(dtype) def.(dsort))
    as [[P parent_result] parent_sort] eqn:parent_shape.
  destruct (decompose_prod_decls decl.(decl_type) decl.(decl_sort))
    as [[M method_result] method_sort] eqn:method_shape.
  destruct (StructuralTelescope.retained_method_telescope
    _ _ _ _ _ _ _ _ _ _ retained_parent parent_shape canonical_parent) as [_ parent_result_retained].
  destruct (StructuralTelescope.retained_method_telescope
    _ _ _ _ _ _ _ _ _ _ retained_method method_shape canonical_method) as [method_ctx_retained method_result_retained].
  destruct (BranchLayout.elim_method_application_retained_equal _ _ _ _
    parent_result_retained eq_refl) as (parent_actual & parent_body & parent_view).
  destruct (BranchLayout.elim_method_application_retained_equal _ _ _ _
    method_result_retained eq_refl) as (method_actual & method_body & method_view).
  rewrite -(map_map aa_arg (fun t => nl (annotation_skeleton t)) parent_spine) parent_args in parent_view.
  rewrite -(map_map aa_arg (fun t => nl (annotation_skeleton t)) method_spine) method_args in method_view.
  assert (indices_retained : map (fun t => nl (annotation_skeleton t)) canonical_indices =
    map (fun t => nl (annotation_skeleton t)) native_indices).
  { unfold canonical_indices, native_indices, shifted, width.
    symmetry. apply method_result_native_indices_retained. }
  assert (method_native_view : map (fun a => nl (annotation_skeleton a.(aa_arg))) method_actual =
    map (fun t => nl (annotation_skeleton t)) method_native).
  { unfold method_native. rewrite method_view !map_app indices_retained. reflexivity. }
  have parent_body_at := eq_trans (dconcl_of_decompose_prod _ _ _ _ _ parent_shape) parent_body.
  have method_body_at := eq_trans (dconcl_of_decompose_prod _ _ _ _ _ method_shape) method_body.
  have parent_flags := parent_annotations parent_actual parent_body_at.
  destruct (method_annotations method_actual method_body_at method_native_view)
    as [method_flags method_model_view].
  pose proof (interp_motive_argument_views g v method_env _ _ method_model_view) as method_values.
  assert (parent_relative : Forall (fun t => exists j, t = tRel j) parent_arguments).
  { unfold parent_arguments. apply List.Forall_app. split.
    - eapply Forall_impl; [eapply HypothesisTransport.context_arguments_rel_below|].
      intros t [j [-> _]]. now exists j.
    - apply List.Forall_app. split.
      + eapply Forall_impl; [eapply HypothesisTransport.context_arguments_rel_below|].
        intros t [j [-> _]]. now exists j.
      + constructor; [now exists 0|constructor]. }
  have parent_explicit : map aa_arg parent_actual = parent_arguments.
  { apply retained_motive_variable_arguments; [exact parent_relative|].
    rewrite map_map. exact parent_view. }
  assert (parent_values :
    map (fun a => interp g v parent_env a.(aa_arg)) parent_actual ≡
    map (interp g v parent_env) parent_arguments).
  { rewrite -(map_map aa_arg (interp g v parent_env)) parent_explicit. reflexivity. }
  assert (same_ctx_width : #|M| = #|method_ctx|).
  { pose proof (f_equal (@length context_decl) method_ctx_retained) as lengths.
    unfold nlctx, recursive_skeleton_context, map_context_su in lengths.
    now rw !length_map in lengths. }
  assert (motive_eq : method_env method_head ≡ parent_env parent_head).
  { unfold method_env, method_head, parent_head.
    rewrite -same_ctx_width. eapply method_result_motive_value; eassumption. }
  pose proof (parent_result_arguments_are_decoded_coordinates g v def.(dtype) E tuple
    uniform nonuniform indices_ctx (components + methods) i mib.(ind_npars)
    (count_uniform_parameters kn mib) uniform_count nonuniform_count) as parent_coords.
  cbn zeta in parent_coords.
  change (map (interp g v parent_env) (context_arguments nonuniform (S #|indices_ctx|)) ≡
    Raw.Constructor.elim_parameters decoded ∧
    map (interp g v parent_env) (context_arguments indices_ctx 1) ≡
    Raw.Constructor.elim_indices decoded ∧
    interp g v parent_env (tRel 0) ≡ Raw.Constructor.elim_scrutinee decoded)
    in parent_coords.
  destruct parent_coords as [parent_varying [parent_indices parent_value]].
  have nuniform_bound : count_uniform_parameters kn mib <= #|params|.
  { rewrite parameter_count. apply count_uniform_parameters_bound. }
  pose proof (fequal (skipn (count_uniform_parameters kn mib)) decoded_params) as decoded_nonuniform.
  rewrite (skipn_all_app_eq _ _ _ (eq_sym (List.firstn_length_le _ nuniform_bound))) in decoded_nonuniform.
  pose proof (trans method_varying (trans decoded_nonuniform (sym parent_varying))) as nonuniform_eq.
  assert (method_index_values : map (interp g v method_env) native_indices ≡ indices).
  { unfold native_indices, shifted.
    pose proof (Raw.Constructor.Pos.ind_env_closed operations Σ g environment
      (mkInd kn i) mib idecl declared) as closed.
    pose proof (proj1 (Forall_forall _ _) (ic_ctors _ _ _ closed)
      ctor (nth_error_In _ _ chosen)) as [_ [scoped _]].
    assert (index_scoped : forall arg, In arg ctor.(cstr_indices) ->
      wfm (declared_name Σ) (width + #|nonuniform| + #|uniform|) arg).
    { intros arg member. apply forallb_forall with (x := arg) in scoped; [|exact member].
      rewrite parameter_width in scoped.
      replace (width + #|nonuniform| + #|uniform|)%nat with
        (width + (#|nonuniform| + #|uniform|))%nat by lia.
      exact scoped. }
    pose proof (method_result_constructor_indices g v u mib idecl ctor k params indices fields
      method_env _ positions #|method_fields| #|nonuniform| #|uniform| extra
      coherent chosen fits index_scoped field_environment) as result_values.
    change ((get_args u ctor).2) with (map (subst_instance u) ctor.(cstr_indices)) in result_values.
    now rw (map_map (subst_instance u)
      (fun arg => relocate_fields positions #|method_fields|
        (lift extra (width + #|nonuniform|) arg))) in result_values. }
  pose proof (@method_result_constructor_value cf operations Σ g environment kn i
    mib idecl k u v method_env (method_parameters ++ constructor_fields) params fields value
    declared parameter_count node_arguments encoded) as method_value.
  pose proof (trans method_index_values (sym (trans parent_indices decoded_indices))) as indices_eq.
  pose proof (trans method_value (sym (trans parent_value decoded_value))) as value_eq.
  rewrite (dconcl_of_decompose_prod _ _ _ _ _ method_shape) method_body
    (dconcl_of_decompose_prod _ _ _ _ _ parent_shape) parent_body.
  refine (trans (interp_informative_spine _ _ _ _ _ method_flags)
    (trans _ (sym (interp_informative_spine _ _ _ _ _ parent_flags)))).
  cbn [interp].
  apply (fequal2 apps motive_eq).
  refine (trans method_values (trans _ (sym parent_values))).
  unfold method_native, parent_arguments.
  rewrite !map_app. cbn [map].
  exact (fequal2 (@List.app ZFSet) nonuniform_eq
    (fequal2 (@List.app ZFSet) indices_eq (fequal (fun x => [x]) value_eq))).
Qed.

(** The parent uses the same fixed motive and method lists as the selected
    constructor. Keep the final application in its full declared type. *)
Local Lemma generated_parent_result_for_method_lists kn mib u s defs i def
    component uniform nonuniform methods :
  gen_elim_block mib kn u s = Some defs ->
  nth_error defs i = Some def ->
  nth_error mib.(ind_bodies) i = Some component ->
  get_params_sep (count_uniform_parameters kn mib) mib u = (uniform, nonuniform) ->
  make_ctor_context kn u mib s uniform nonuniform
    (make_pred_context kn u mib s uniform nonuniform) (constructors mib) 0 [] = Some methods ->
  let indices := get_indices u component in
  let return_ctx := make_return_context kn u i component uniform nonuniform
    (#|mib.(ind_bodies)| + #|methods|) in
  let head := (#|return_ctx| + #|methods| + (#|mib.(ind_bodies)| - S i))%nat in
  ∑ spine, decompose_prod_decls def.(dtype) def.(dsort) =
    (return_ctx ++ GenerationLayout.body_outer kn u mib s uniform nonuniform methods,
      mkApps (tRel head) spine, s) ×
    map aa_arg spine = context_arguments nonuniform (S #|indices|) ++
      context_arguments indices 1 ++ [tRel 0].
Proof.
  intros generated chosen selected split methods_made. cbn zeta.
  destruct (StructuralTelescope.generated_eliminator_structural_entry
    _ _ _ _ _ _ _ generated chosen)
    as (component' & uniform' & nonuniform' & methods' & result &
      at_component & split' & _ & _ & decl_shape & _ & methods_made' & parent_result).
  rewrite selected in at_component. injection at_component as <-.
  rewrite split in split'. injection split' as <- <-.
  rewrite methods_made in methods_made'. injection methods_made' as <-.
  destruct parent_result as [value [made [-> _]]].
  unfold make_pred in made.
  destruct (BranchLayout.elim_apply_rel_spine _ _ _ _ made) as [spine [body [args _]]].
  exists spine. split; [|exact args].
  rewrite decl_shape body make_return_context_length.
  replace (S (#|get_indices u component| + #|nonuniform|))%nat with
    (#|nonuniform| + #|get_indices u component| + 1)%nat by lia.
  reflexivity.
Qed.

(** The denotation of a fully supplied telescope reads the arguments
    in the same assignment as the declaration telescope. *)
Local Lemma encoded_method_environment g v ty sd ctx result rs E args :
  decompose_prod_decls ty sd = (ctx, result, rs) ->
  #|args| = context_assumptions ctx ->
  enc args ∈ dsetp_spine g v ty E ->
  forall j, denv g v ty E (enc args) j ≡ tenv g v (List.rev ctx) E args j.
Proof.
  intros shape arity fit j.
  destruct (Constructor.elim_tuple_arguments_fit _ _ _ _ _ _ _ _ _ shape fit)
    as [_ [_ opened]].
  refine (trans (sym (opened j)) _).
  apply (fequal (fun xs => tenv g v (List.rev ctx) E xs j)).
  exact (Raw.elim_tuple_arguments_enc _ _ _ _ _ _ shape arity).
Qed.

(** The field traversal starts after the non-uniform parameter prefix.
    Its final assignment is precisely the one interpreting the whole
    method's declared result. *)
(** Combine the non-uniform parameters and the constructor arguments in
    application order. The resulting tuple opens the declared method in the
    same environment as walking its declaration telescope. *)
Local Lemma method_complete_telescope g v ty sd method_ctx result rs E args
    field_ctx prefix :
  let base := tenv g v (List.rev prefix) E args in
  let suffix := skipn (context_assumptions prefix) args in
  decompose_prod_decls ty sd = (method_ctx, result, rs) ->
  method_ctx = field_ctx ++ prefix ->
  #|args| = context_assumptions method_ctx ->
  tsat g v (List.rev prefix) E args ->
  tsat g v (List.rev field_ctx) base suffix ->
  enc args ∈ dsetp_spine g v ty E ∧
  (forall j, denv g v ty E (enc args) j ≡ tenv g v (List.rev field_ctx) base suffix j).
Proof.
  intros base suffix method_shape partition arity prefix_fit suffix_fit.
  assert (whole_fit : tsat g v (List.rev method_ctx) E args).
  { rw partition List.rev_app_distr. apply tsat_app.
    split; [exact prefix_fit|].
    now rw context_assumptions_rev. }
  have method_fit := Raw.Constructor.Graph.elim_tuple_arguments_intro
    _ _ _ _ _ _ _ _ _ method_shape arity whole_fit.
  split; [exact method_fit|].
  intro j.
  refine (trans (encoded_method_environment _ _ _ _ _ _ _ _ _
    method_shape arity method_fit j) _).
  rw partition List.rev_app_distr.
  refine (trans (tenv_app _ _ _ _ _ _ _) _).
  now rw context_assumptions_rev.
Qed.


(** Compare displayed assumption variables at two offsets. Definitions
    take positions in the context but are not passed as arguments. *)
Local Lemma method_context_arguments_values_at g v w
    (actual native : nat -> ZFSet) (ctx : context) actual_offset native_offset :
  (forall j, j < #|ctx| -> actual (actual_offset + j)%nat ≡ native (native_offset + j)%nat) ->
  map (interp g v actual) (context_arguments ctx actual_offset) ≡
  map (interp g w native) (context_arguments ctx native_offset).
Proof.
  induction ctx as [|decl ctx IH] in actual_offset, native_offset |- *.
  - intros _. reflexivity.
  - intro agree.
    rw !BodyTyping.BranchResults.context_arguments_cons_offset !map_app.
    apply (fequal2 (@List.app ZFSet)).
    + apply IH. intros j lt.
      replace (S actual_offset + j)%nat with (actual_offset + S j)%nat by lia.
      replace (S native_offset + j)%nat with (native_offset + S j)%nat by lia.
      apply agree. cbn. lia.
    + destruct decl.(decl_body); cbn [map interp]; [reflexivity|].
      apply (fequal (fun x => [x])).
      specialize (agree 0%nat ltac:(cbn; lia)).
      now rw !Nat.add_0_r in agree.
Qed.

(** The generated constructor argument list uses the recorded slots of
    the raw constructor assumptions in their original order. *)
Local Lemma method_result_constructor_field_arguments g v u mib ctor params fields actual
    (source : context) positions (depth : nat) :
  context_arguments source 0 = context_arguments ctor.(cstr_args) 0 ->
  #|positions| = #|source| ->
  #|source| = #|ctor.(cstr_args)| ->
  #|fields| = context_assumptions ctor.(cstr_args) ->
  (forall j position, nth_error positions j = Some position ->
    actual position ≡ tenv g (subst_instance_valuation u v) (ctel ctor)
      (penv g (subst_instance_valuation u v) mib params) fields j) ->
  let generated := List.rev (flat_map (fun di =>
    match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end)
    (combine source positions)) in
  map (interp g v actual) generated ≡ fields.
Proof.
  intros ref_args widths field_width arity reads generated.
  unfold generated.
  rewrite -(ConstructorMethodTyping.relocate_context_arguments_fields source positions depth widths).
  rewrite ref_args map_map.
  set (w := subst_instance_valuation u v).
  set (native := tenv g w (ctel ctor) (penv g w mib params) fields).
  assert (same : map (fun t => interp g v actual (relocate_fields positions depth t))
      (context_arguments ctor.(cstr_args) 0) ≡
    map (interp g w native) (context_arguments ctor.(cstr_args) 0)).
  { apply map_eqS, Forall_All, Forall_forall. intros term member. constructor.
    destruct (Entry.context_arguments_assumption _ _ _ member) as [j [decl [-> [found _]]]].
    rewrite relocate_fields_rename. cbn [rename interp Nat.add].
    have bound : j < #|positions| by
      (rewrite widths field_width; exact (nth_error_Some_length found)).
    destruct (nth_error positions j) as [position|] eqn:recorded.
    - unfold field_renaming, subst_consn. rewrite recorded. exact (reads j position recorded).
    - apply nth_error_None in recorded. lia. }
  refine (trans same _).
  have count : #|fields| = context_assumptions (ctel ctor)
    by (unfold ctel; now rewrite context_assumptions_rev).
  pose proof (ArgumentValues.interp_telescope_arguments g w (ctel ctor)
    (penv g w mib params) fields count) as read_native.
  unfold ctel in read_native. now rewrite List.rev_involutive in read_native.
Qed.

(** The generated constructor literal reads uniform parameters from the
    old fixed prefix and non-uniform parameters from this method's prefix. *)
Local Lemma method_result_constructor_parameters g v u mib params actual
    (uniform nonuniform : context) depth extra :
  mib.(ind_params) = nonuniform ++ uniform ->
  #|params| = context_assumptions mib.(ind_params) ->
  (forall j, j < #|nonuniform| ->
    actual (depth + j)%nat ≡ penv g (subst_instance_valuation u v) mib params j) ->
  (forall j, j < #|uniform| ->
    actual (depth + #|nonuniform| + extra + j)%nat ≡
      penv g (subst_instance_valuation u v) mib params (#|nonuniform| + j)%nat) ->
  let node_params := context_arguments uniform (depth + #|nonuniform| + extra) ++
    context_arguments nonuniform depth in
  map (interp g v actual) node_params ≡ params.
Proof.
  intros partition arity varying uniform_values node_params.
  set (w := subst_instance_valuation u v).
  set (native := penv g w mib params).
  unfold node_params. rewrite map_app.
  refine (trans (fequal2 (@List.app ZFSet)
    (method_context_arguments_values_at g v w actual native uniform _ _ uniform_values)
    (method_context_arguments_values_at g v w actual native nonuniform depth 0 varying)) _).
  rewrite -map_app.
  assert (same_syntax :
    context_arguments uniform #|nonuniform| ++ context_arguments nonuniform 0 =
      context_arguments mib.(ind_params) 0).
  { rewrite partition ConstructorMethodTyping.context_arguments_app Nat.add_0_l. reflexivity. }
  rewrite same_syntax.
  unfold native, penv.
  assert (count : #|params| = context_assumptions (ptel mib)).
  { unfold ptel. now rewrite context_assumptions_rev. }
  pose proof (ArgumentValues.interp_telescope_arguments g w (ptel mib) junk params count) as native_reads.
  unfold ptel in native_reads. now rewrite List.rev_involutive in native_reads.
Qed.

(** In the constructor literal, dropping the leading uniform arguments
    recovers exactly the arguments supplied to the motive. *)
Local Lemma method_result_constructor_nonuniform_arguments g v actual
    (uniform nonuniform : context) depth extra count params :
  context_assumptions uniform = count ->
  map (interp g v actual)
    (context_arguments uniform (depth + #|nonuniform| + extra) ++
      context_arguments nonuniform depth) ≡ params ->
  map (interp g v actual) (context_arguments nonuniform depth) ≡ skipn count params.
Proof.
  intros uniform_count values.
  pose proof (fequal (skipn count) values) as parts.
  rewrite map_app in parts.
  assert (width : #|map (interp g v actual)
    (context_arguments uniform (depth + #|nonuniform| + extra))| = count).
  { now rewrite length_map context_arguments_length. }
  now rewrite (skipn_all_app_eq _ _ _ (eq_sym width)) in parts.
Qed.

(** A projected ordinary slot is exactly the variable read in the branch. *)
Local Lemma ordinary_method_slot argument q :
  method_descriptor_field_slot argument = Some (q, false) ->
  argument = MethodArgument (tRel q).
Proof.
  destruct argument as [term|source_position locals component varying indices structural].
  - destruct term; cbn [method_descriptor_field_slot]; try discriminate.
    now intros [= ->].
  - cbn [method_descriptor_field_slot].
    destruct (fst (decompose_app structural)); discriminate.
Qed.

(** The recursive slot identifies the same raw declaration used to
    evaluate the hypothesis. *)


Local Lemma method_hypothesis_type_fit_from_typed_leaf g v u s ty hyp
    (native actual : nat -> ZFSet) leaf :
  let w := subst_instance_valuation u v in
  method_hypothesis_binders g v u s ty hyp native actual ->
  (∀ tuple ∈ dsetp_spine g w ty native,
    leaf tuple ∈ interp g v (denv g v hyp actual tuple) (dconcl hyp)) ->
  hypothesis_type_fit g v w s ty hyp native actual leaf.
Proof.
  cbn zeta.
  induction ty in hyp, native, actual, leaf |- *;
    destruct hyp;
    cbn [method_hypothesis_binders hypothesis_type_fit];
    try solve [intros []];
    try solve [intros _ at_leaf; exact (at_leaf ∅ empty_in_oneS)].
  - destruct (Bool.eqb _ _); [|intros []].
    intros [same tail] at_leaf. split; [exact same|].
    intros a member. eapply IHty2; [exact (tail a member)|].
    intros tuple fits.
    have native_member := transpS (fun X => a ∈ X) (sym same) member.
    have typed := at_leaf _ (Graph.pair_in_dsetp_spine g (subst_instance_valuation u v)
      na sA sB ty1 ty2 native a tuple native_member fits).
    refine (transpS (fun X => _ ∈ X) _ typed).
    apply interp_ext. intro j. cbn [denv].
    exact (fequal2 (fun x e => denv g v hyp2 (scons x actual) e j)
      (pfst_pair _ _) (psnd_pair _ _)).
  - cbn [dsetp_spine denv dconcl]. intros [_ tail]. exact (IHty3 _ _ _ _ tail).
Qed.

(** Compare the actual IH conclusion and the actual child conclusion.
    Their motive applications read the same fixed value and the same
    decoded coordinates of this one recursive input. *)
Local Lemma selected_hypothesis_actual_motive_endpoint g v
    (hyp_env child_env : nat -> ZFSet) (hyp child_ty : term)
    hyp_motive child_motive hyp_spine child_spine
    (input : Raw.Constructor.eliminator_input) :
  dconcl hyp = mkApps (tRel hyp_motive) hyp_spine ->
  dconcl child_ty = mkApps (tRel child_motive) child_spine ->
  forallb (fun a => negb (Sort.is_propositional a.(aa_scod))) hyp_spine = true ->
  forallb (fun a => negb (Sort.is_propositional a.(aa_scod))) child_spine = true ->
  hyp_env hyp_motive ≡ child_env child_motive ->
  let coordinates := Raw.Constructor.elim_parameters input ++
    Raw.Constructor.elim_indices input ++ [Raw.Constructor.elim_scrutinee input] in
  map (fun a => interp g v hyp_env a.(aa_arg)) hyp_spine ≡ coordinates ->
  map (fun a => interp g v child_env a.(aa_arg)) child_spine ≡ coordinates ->
  interp g v hyp_env (dconcl hyp) ≡ interp g v child_env (dconcl child_ty).
Proof.
  intros hyp_shape child_shape hyp_flags child_flags motive. cbn zeta.
  intros hyp_coordinates child_coordinates. rw hyp_shape child_shape.
  refine (trans (interp_informative_spine g v hyp_env _ _ hyp_flags) _).
  refine (trans _ (sym (interp_informative_spine g v child_env _ _ child_flags))).
  exact (fequal2 apps motive (trans hyp_coordinates (sym child_coordinates))).
Qed.

(** Recover the raw constructor declaration behind the next source entry
    of the method generator. The unprocessed suffix counts older fields. *)
Local Lemma generated_method_source_declaration u ctor varying extra
    (source_prefix : context) (source : context_decl) (remaining_source : context) :
  List.rev (lift_context extra varying (get_args u (guard_constructor_skeleton ctor)).1) =
    source_prefix ++ source :: remaining_source ->
  (#|ctor.(cstr_args)| - S #|remaining_source| = #|source_prefix|)%nat ×
  ∑ raw,
    nth_error ctor.(cstr_args) #|remaining_source| = Some raw ×
    source =
      map_decl_su (fun _ : sort => Sort.type0) annotation_skeleton
        (map_decl (lift extra (varying + #|source_prefix|)) (subst_instance u raw)) ×
    isSome source.(decl_body) = isSome raw.(decl_body).
Proof.
  intro partition.
  rw PCUICFixElimGuardEliminators.Regeneration.get_args_skeleton /= in partition.
  set (erased := recursive_skeleton_context (get_args u ctor).1) in partition.
  have raw_width : #|erased| = #|ctor.(cstr_args)|.
  { unfold erased, get_args. cbn [fst].
    now rw PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_length
      subst_instance_length. }
  pose proof (f_equal (@length context_decl) partition) as count.
  rw List.length_rev lift_context_length raw_width length_app /= in count.
  split; [lia|].
  destruct (BodyTyping.FieldSubstitutions.paired_constructor_field_lookup
    erased varying extra extra 0 source_prefix source remaining_source partition)
    as [_ [erased_decl [_ [at_erased [source_shape _]]]]].
  replace (#|erased| - S #|source_prefix|)%nat with #|remaining_source| in at_erased
    by (rw raw_width; lia).
  change (nth_error
    (map (map_decl_su (fun _ : sort => Sort.type0) annotation_skeleton)
      (map (subst_instance u) ctor.(cstr_args))) #|remaining_source| = Some erased_decl)
    in at_erased.
  rw !nth_error_map in at_erased.
  destruct (nth_error ctor.(cstr_args) #|remaining_source|) as [raw|] eqn:at_raw;
    [|discriminate].
  injection at_erased as <-.
  exists raw. split; [reflexivity|].
  assert (source_eq : source =
    map_decl_su (fun _ : sort => Sort.type0) annotation_skeleton
      (map_decl (lift extra (varying + #|source_prefix|)) (subst_instance u raw))).
  { rw source_shape.
    destruct (subst_instance u raw) as [na [value|] A sd];
      unfold map_decl, map_decl_su;
      cbn [decl_type decl_body decl_sort decl_name option_map];
      now rw !PCUICFixElimGuardEliminators.Regeneration.skeleton_lift. }
  split; [exact source_eq|].
  rw source_eq. destruct raw as [na [value|] A sd]; reflexivity.
Qed.

Local Lemma field_hypothesis_binder_value g v u P k sigma native actual t :
  genv_ok g ->
  wfm P k t ->
  (forall j, j < k -> interp g v actual (sigma j) ≡ native j) ->
  interp g v actual (inst sigma (subst_instance u t)) ≡
  interp g (subst_instance_valuation u v) native t.
Proof.
  intros coherent scoped values.
  refine (trans (interp_inst _ _ _ _ _) (trans _ (interp_subst_instance _ _ _ _ _ coherent))).
  eapply interp_closed; [now apply wfm_subst_instance|exact values].
Qed.

Local Lemma field_hypothesis_lifted_coordinates g v k sigma native actual a a' :
  (forall j, j < k -> interp g v actual (sigma j) ≡ native j) ->
  a ≡ a' ->
  forall j, j < S k ->
    interp g v (scons a actual) (up 1 sigma j) ≡ scons a' native j.
Proof.
  intros values same [|j] bound.
  - exact same.
  - refine (trans (interp_up1 _ _ _ _ _ _) _). exact (values _ (proj2 (Nat.succ_lt_mono _ _) bound)).
Qed.

(** The generated IH reuses the instantiated native field telescope.
    Under a product, its argument extends both assignments. A let instead
    evaluates the relocated native definition before descending. *)
Local Lemma generated_field_hypothesis_local_binders g v u s ty sd T head rs leaf
    (P : kername -> bool) k sigma native actual :
  decompose_prod_decls ty sd = (T, head, rs) ->
  isApp leaf ->
  genv_ok g ->
  wfm P k ty ->
  (forall j, j < k -> interp g v actual (sigma j) ≡ native j) ->
  method_hypothesis_binders g v u s ty
    (close_prods (inst_context sigma (subst_instance u T)) s leaf).1 native actual.
Proof.
  induction ty in sd, T, head, rs, k, sigma, native, actual |- *;
    cbn [decompose_prod_decls];
    try solve [intros [= <- <- <-] is_application _ _ _;
      destruct leaf; cbn in is_application; try discriminate; exact ttS].
  - destruct (decompose_prod_decls ty2 sB) as [[ctx terminal] end_sort] eqn:body.
    intros [= <- <- <-] leaf_app coherent scoped values.
    cbn [wfm] in scoped. apply andb_prop in scoped as [domain_ok tail_ok].
    rw (subst_instance_app_ctx u [vass na sA ty1] ctx) inst_app_context.
    change (subst_instance u [vass na sA ty1]) with
      [vass na (subst_instance_sort u sA) (subst_instance u ty1)].
    rw BodyTyping.FieldSubstitutions.inst_context_singleton.
    cbn [close_prods fst length].
    rw it_mkProd_or_LetIn_app.
    change (method_hypothesis_binders g v u s (tProd na sA sB ty1 ty2)
      (tProd na (subst_instance_sort u sA)
        (it_sort_of_prod (inst_context (up 1 sigma) (subst_instance u ctx)) s)
        (inst sigma (subst_instance u ty1))
        (it_mkProd_or_LetIn (inst_context (up 1 sigma) (subst_instance u ctx)) s leaf))
      native actual).
    cbn [method_hypothesis_binders].
    rw BranchLayout.elim_it_sort_propositional Bool.eqb_reflx.
    have same := field_hypothesis_binder_value g v u P k sigma native actual ty1
      coherent domain_ok values.
    split; [exact (sym same)|].
    intros a member.
    eapply IHty2; [exact body|exact leaf_app|exact coherent|exact tail_ok|].
    exact (field_hypothesis_lifted_coordinates _ _ _ _ _ _ _ _ values (eqS_refl a)).
  - destruct (decompose_prod_decls ty3 sd) as [[ctx terminal] end_sort] eqn:body.
    intros [= <- <- <-] leaf_app coherent scoped values.
    change ((wfm P k ty1 && wfm P k ty2 && wfm P (S k) ty3 && wfm P (S k) ty4) = true) in scoped.
    have value_and_body (a b c d : bool) : (a && b && c && d) = true -> a = true /\ c = true.
    { destruct a, b, c, d; cbn; intros valid; try discriminate valid; split; reflexivity. }
    destruct (value_and_body _ _ _ _ scoped) as [value_ok tail_ok].
    rw (subst_instance_app_ctx u [vdef na sB ty1 ty2] ctx) inst_app_context.
    change (subst_instance u [vdef na sB ty1 ty2]) with
      [vdef na (subst_instance_sort u sB) (subst_instance u ty1) (subst_instance u ty2)].
    rw BodyTyping.FieldSubstitutions.inst_context_singleton.
    cbn [close_prods fst length].
    rw it_mkProd_or_LetIn_app.
    change (method_hypothesis_binders g v u s (tLetIn na sB ty1 ty2 ty3 ty4)
      (tLetIn na (subst_instance_sort u sB)
        (inst sigma (subst_instance u ty1)) (inst sigma (subst_instance u ty2))
        (it_mkProd_or_LetIn (inst_context (up 1 sigma) (subst_instance u ctx)) s leaf)
        (tSort (it_sort_of_prod (inst_context (up 1 sigma) (subst_instance u ctx)) s)))
      native actual).
    cbn [method_hypothesis_binders].
    have same := field_hypothesis_binder_value g v u P k sigma native actual ty1
      coherent value_ok values.
    split; [exact (sym same)|].
    eapply IHty3; [exact body|exact leaf_app|exact coherent|exact tail_ok|].
    exact (field_hypothesis_lifted_coordinates _ _ _ _ _ _ _ _ values same).
Qed.


(** Every generated IH product has the result's propositional flag.
    A let introduces no application annotation. *)
Local Lemma closed_hypothesis_telescope_flags (ctx : context) s leaf :
  field_telescope_application_flags (it_mkProd_or_LetIn ctx s leaf) =
  repeat (Sort.is_propositional s) (context_assumptions ctx) ++
    field_telescope_application_flags leaf.
Proof.
  induction ctx as [|d ctx IH] using List.rev_ind; [reflexivity|].
  rw it_mkProd_or_LetIn_app context_assumptions_app.
  destruct d as [na [value|] A ds].
  - change (field_telescope_application_flags (it_mkProd_or_LetIn ctx s leaf) =
      repeat (Sort.is_propositional s) (context_assumptions ctx + 0) ++
        field_telescope_application_flags leaf).
    now rw Nat.add_0_r IH.
  - change (Sort.is_propositional (it_sort_of_prod ctx s) ::
      field_telescope_application_flags (it_mkProd_or_LetIn ctx s leaf) =
      repeat (Sort.is_propositional s) (context_assumptions ctx + 1) ++
        field_telescope_application_flags leaf).
    rw BranchLayout.elim_it_sort_propositional IH Nat.add_1_r. reflexivity.
Qed.

Local Lemma method_hypothesis_inst_assumptions sigma (ctx : context) :
  context_assumptions (inst_context sigma ctx) = context_assumptions ctx.
Proof.
  induction ctx as [|[na [value|] ty ds] ctx IH]; [reflexivity| |].
  all: rw inst_context_snoc0; cbn [snoc map_decl decl_body context_assumptions]; now rw IH.
Qed.


(** Recover the agreement of the chosen IH type's binders with the native
    field's telescope. Its conclusion does not depend on the terminal motive. *)
Local Lemma selected_hypothesis_binders_from_annotations g v u s field_type field_sort
    actual_hyp actual_sort native_locals native_head native_head_sort
    (native_env method_env : nat -> ZFSet) sigma (P : kername -> bool) scope_depth :
  decompose_prod_decls field_type field_sort = (native_locals, native_head, native_head_sort) ->
  isApp (dconcl actual_hyp) ->
  genv_ok g ->
  wfm P scope_depth field_type ->
  (forall j, j < scope_depth -> interp g v method_env (sigma j) ≡ native_env j) ->
  map (SortView.decl_model_view v)
    (List.rev (decompose_prod_decls actual_hyp actual_sort).1.1) =
  map (SortView.decl_model_view v) (List.rev (inst_context sigma (subst_instance u native_locals))) ->
  field_telescope_application_flags actual_hyp =
    repeat (Sort.is_propositional s) (context_assumptions native_locals) ->
  method_hypothesis_binders g v u s field_type actual_hyp native_env method_env.
Proof.
  intros native_type leaf_app coherent scoped old binder_views binder_flags.
  pose (native_binders := inst_context sigma (subst_instance u native_locals)).
  pose (with_native_binders := (close_prods native_binders s (dconcl actual_hyp)).1).
  eapply selected_hypothesis_transport_binders with (generated := with_native_binders).
  - rw (method_hypothesis_binder_views_decompose _ _ actual_sort).
    rw (method_hypothesis_binder_views_decompose _ _ (it_sort_of_prod native_binders s)).
    unfold with_native_binders. cbn [close_prods fst].
    rw (BodyTyping.Instantiation.decompose_closed_spine _ _ _ leaf_app) /=.
    exact binder_views.
  - unfold with_native_binders. cbn [close_prods fst].
    rw closed_hypothesis_telescope_flags binder_flags.
    unfold native_binders. rw method_hypothesis_inst_assumptions context_assumptions_subst_instance.
    destruct (dconcl actual_hyp); cbn in leaf_app; try discriminate; now rw app_nil_r.
  - reflexivity.
  - unfold with_native_binders, native_binders.
    eapply generated_field_hypothesis_local_binders; eassumption.
Qed.

(** Paired binders give the same values to all local declarations,
    including lets, when opened at one fitted constructor tuple. *)
Local Lemma selected_hypothesis_local_denv g v u s ty sd T head rs hyp
    (native actual : nat -> ZFSet) scope tuple :
  let w := subst_instance_valuation u v in
  decompose_prod_decls ty sd = (T, head, rs) ->
  method_hypothesis_binders g v u s ty hyp native actual ->
  tuple ∈ dsetp_spine g w ty native ->
  (forall j, j < scope -> actual j ≡ native j) ->
  forall j, j < #|T| + scope ->
    denv g v hyp actual tuple j ≡ denv g w ty native tuple j.
Proof.
  cbn zeta.
  induction ty in sd, T, head, rs, hyp, native, actual, scope, tuple |- *;
    destruct hyp;
    cbn [decompose_prod_decls method_hypothesis_binders];
    try solve [intros _ []];
    try solve [intros [= <- <- <-] _ _ old j bounded;
      exact (old j bounded)].
  - destruct (decompose_prod_decls ty2 sB) as [[ctx terminal] end_sort] eqn:body.
    intros [= <- <- <-].
    destruct (Bool.eqb _ _); [|intros []].
    intros [same tail] fitted old j bounded.
    apply in_dsetp_spine_prod in fitted.
    destruct fitted as [a [in_domain [rest [in_tail pair]]]].
    destruct (sym pair).
    have in_actual := transpS (fun X => a ∈ X) same in_domain.
    cbn [denv].
    refine (transp2S (fun value suffix =>
      denv g v hyp2 (scons value actual) suffix j ≡
      denv g (subst_instance_valuation u v) ty2 (scons value native) suffix j)
      (sym (pfst_pair a rest)) (sym (psnd_pair a rest)) _).
    eapply IHty2 with (scope := S scope); [exact body|exact (tail a in_actual)|exact in_tail| |].
    + intros [|k] below; [reflexivity|]. apply old. lia.
    + rewrite length_app /= in bounded. lia.
  - destruct (decompose_prod_decls ty3 sd) as [[ctx terminal] end_sort] eqn:body.
    intros [= <- <- <-] [value tail] fitted old j bounded.
    cbn [dsetp_spine] in fitted. cbn [denv].
    eapply IHty3 with (scope := S scope); [exact body|exact tail|exact fitted| |].
    + intros [|k] below; [exact (sym value)|]. apply old. lia.
    + rewrite length_app /= in bounded. lia.
Qed.

(** A selected method IH receives the raw recursive field's curried
    result. Each leaf is compared with the declaration of that one child. *)
Local Lemma selected_recursive_method_hypothesis_member g v u kn mib ctor params fields s
    (E branch method_env : nat -> ZFSet) (mfix : mfixpoint) (fixed : list ZFSet)
    (descriptor : eliminator_branch) position slot native_field component head_args
    locals varying indices scrutinee
    (actual_hyp : term) native_sort
    native_locals native_head native_head_sort
    hyp_motive child_motive hyp_spine child_spine
    (child_def : BasicAst.def sort term) (recur : nat * ZFSet -> ZFSet) :
  let w := subst_instance_valuation u v in
  let native_env := fun j => tenv g w (ctel ctor) (penv g w mib params) fields (S position + j) in
  let hypothesis := MethodHypothesis position locals component varying indices scrutinee in
  let read tuple := Raw.raw_field_input g v u kn mib ctor params fields
    position native_field component head_args tuple in
  let target child := interp g v (denv g v (fdty mfix child.1) E child.2)
    (dconcl (fdty mfix child.1)) in
  nth_error descriptor.(elim_method_arguments) slot = Some hypothesis ->
  raw_hypothesis_source ctor position = Some (native_field, head_args) ->
  nth_error mfix component = Some child_def ->
  decompose_prod_decls native_field.(decl_type) native_sort =
    (native_locals, native_head, native_head_sort) ->
  method_hypothesis_binders g v u s native_field.(decl_type) actual_hyp native_env method_env ->
  headok g v method_env actual_hyp ->
  dconcl actual_hyp = mkApps (tRel hyp_motive) hyp_spine ->
  dconcl child_def.(dtype) = mkApps (tRel child_motive) child_spine ->
  forallb (fun a => negb (Sort.is_propositional a.(aa_scod))) hyp_spine = true ->
  forallb (fun a => negb (Sort.is_propositional a.(aa_scod))) child_spine = true ->
  (∀ tuple ∈ dsetp_spine g w native_field.(decl_type) native_env,
    let input := read tuple in
    let leaf_env := denv g v actual_hyp method_env tuple in
    let child_env := denv g v child_def.(dtype) E (raw_recursive_call_tuple fixed input).2 in
    let coordinates := Raw.Constructor.elim_parameters input ++
      Raw.Constructor.elim_indices input ++ [Raw.Constructor.elim_scrutinee input] in
    leaf_env hyp_motive ≡ child_env child_motive ∧
    map (fun a => interp g v leaf_env a.(aa_arg)) hyp_spine ≡ coordinates ∧
    map (fun a => interp g v child_env a.(aa_arg)) child_spine ≡ coordinates) ->
  (forall input, raw_constructor_reads g v u kn mib ctor params fields descriptor input ->
    recur (raw_recursive_call_tuple fixed input) ∈ target (raw_recursive_call_tuple fixed input)) ->
  raw_method_argument g v u kn mib ctor params fields s branch
    (fun input => recur (raw_recursive_call_tuple fixed input)) hypothesis ∈
  interp g v method_env actual_hyp.
Proof.
  cbn zeta.
  intros at_slot source chosen native_type paired headok hyp_shape child_shape
    hyp_flags child_flags coordinates reads_typed.
  cbn [raw_method_argument]. rw source. unfold Raw.raw_field_hypothesis.
  apply raw_hypothesis_curry_member; [exact headok|].
  apply method_hypothesis_type_fit_from_typed_leaf.
  - exact paired.
  - intros tuple fitted.
    set (input := Raw.raw_field_input g v u kn mib ctor params fields position
      native_field component head_args tuple).
    pose proof (selected_hypothesis_tuple_is_read g v u kn mib ctor params fields
      descriptor slot locals component varying indices scrutinee position native_field
      head_args tuple at_slot source fitted) as reads.
    have member := reads_typed input reads.
    have child_type : fdty mfix (raw_recursive_call_tuple fixed input).1 = child_def.(dtype).
    { change (fdty mfix component = child_def.(dtype)). unfold fdty. now rw chosen. }
    rw child_type in member.
    destruct (coordinates tuple fitted) as [head [hyp_values child_values]].
    have endpoint := selected_hypothesis_actual_motive_endpoint g v
      (denv g v actual_hyp method_env tuple)
      (denv g v child_def.(dtype) E (raw_recursive_call_tuple fixed input).2)
      actual_hyp child_def.(dtype) hyp_motive child_motive hyp_spine child_spine input
      hyp_shape child_shape hyp_flags child_flags head hyp_values child_values.
    exact (transpS (fun X => recur (raw_recursive_call_tuple fixed input) ∈ X) (sym endpoint) member).
Qed.

(** The oldest declaration of the cursor occupies the slot after all
    pending declarations. Its scope consists of the consumed arguments
    and the non-uniform parameter prefix. *)
Local Lemma method_cursor_declaration_lookup
    (method_ctx cursor_tail processed_actual actual_nonuniform : context)
    (argument : context_decl) :
  method_ctx = (cursor_tail ++ [argument]) ++ processed_actual ++ actual_nonuniform ->
  nth_error method_ctx #|cursor_tail| = Some argument ×
  #|skipn (S #|cursor_tail|) method_ctx| =
    (#|processed_actual| + #|actual_nonuniform|)%nat.
Proof.
  intros ->. split.
  - apply nth_error_app_left.
    rw (nth_error_app_ge cursor_tail [argument] #|cursor_tail| (Nat.le_refl _))
      Nat.sub_diag. reflexivity.
  - rw length_skipn !length_app. cbn [length]. lia.
Qed.

(** The second slot of a recursive field identifies the same declared
    field as the constructor traversal. It also supplies that field's
    native recursive instance and head arguments. *)
Local Lemma selected_method_hypothesis_native_field kn mib u i def idecl k ctor descriptor
    slot position field locals child varying indices scrutinee :
  describes_constructor_branch kn mib u i def idecl k ctor descriptor ->
  nth_error descriptor.(elim_method_arguments) slot =
    Some (MethodHypothesis position locals child varying indices scrutinee) ->
  nth_error ctor.(cstr_args) position = Some field ->
  ∑ native_locals native_u head_args result_sort,
    raw_hypothesis_source ctor position = Some (field, head_args) ×
    child < #|mib.(ind_bodies)| ×
    field.(decl_body) = None ×
    decompose_prod_decls field.(decl_type) field.(decl_sort) =
      (native_locals, tInd (mkInd kn child) native_u head_args, result_sort).
Proof.
  intros described selected selected_field.
  destruct described as (depth & actual & spine & outer & local_depth &
    _ & _ & _ & _ & _ & arguments & _).
  destruct (All2_nth_error_Some_r _ _ arguments selected) as [argument [_ shape]].
  destruct (described_raw_hypothesis_source _ _ _ _ _ _ _ _ _ _ _ _ _ _ shape)
    as (d & telescope & instance & args & rs & source & child_bound & found & assumption & view).
  rw selected_field in found. injection found as <-.
  exists telescope, instance, args, rs. exact (source, (child_bound, (assumption, view))).
Qed.

(** The guarded generator erases annotations but keeps the native local
    declarations and the head's explicit arguments. *)
Local Lemma recursive_field_type_skeleton ty sd locals ind instance args rs :
  decompose_prod_decls ty sd = (locals, tInd ind instance args, rs) ->
  decompose_prod_decls (annotation_skeleton ty) Sort.type0 =
    (recursive_skeleton_context locals, tInd ind instance (map annotation_skeleton args), Sort.type0).
Proof.
  induction ty in sd, locals, ind, instance, args, rs |- *;
    cbn [decompose_prod_decls annotation_skeleton]; try discriminate.
  - destruct (decompose_prod_decls ty2 sB) as [[ctx head] sort] eqn:body.
    intro shape.
    have at_head : head = tInd ind instance args by congruence.
    have at_locals : locals = ctx ++ [vass na sA ty1] by congruence.
    subst head locals. rw (IHty2 _ _ _ _ _ _ body).
    unfold recursive_skeleton_context, map_context_su. now rw map_app.
  - destruct (decompose_prod_decls ty3 sd) as [[ctx head] sort] eqn:body.
    intro shape.
    have at_head : head = tInd ind instance args by congruence.
    have at_locals : locals = ctx ++ [vdef na sB ty1 ty2] by congruence.
    subst head locals. rw (IHty3 _ _ _ _ _ _ body).
    unfold recursive_skeleton_context, map_context_su. now rw map_app.
  - intro shape. inversion shape; subst. reflexivity.
Qed.

(** The explicit arguments of the canonical recursive field have the
    same retained syntax as the relocated raw arguments to this IH. *)
Local Lemma canonical_hypothesis_relocated_arguments u (locals : context) args positions depth extra cutoff :
  let relocation j := S (field_renaming positions depth (lift_renaming extra cutoff j)) in
  let relocate t := rename (shiftn #|locals| relocation) (subst_instance u t) in
  map (fun t => nl (annotation_skeleton t)) (map relocate (map annotation_skeleton args)) =
  map (fun t => nl (annotation_skeleton t)) (map relocate args).
Proof.
  cbn zeta. rw !map_map.
  apply map_ext. intro t. cbn [ssrfun.comp].
  now rw !annotation_skeleton_rename !annotation_skeleton_subst_instance
    annotation_skeleton_idempotent.
Qed.

(** The generated IH first instantiates the field, then places it below
    preceding methods, gives older fields their interleaved positions,
    and accounts for the current field declaration itself. *)
Local Lemma selected_hypothesis_instantiated_field_head
    u ty sd locals ind instance head_args rs positions depth extra cutoff :
  decompose_prod_decls ty sd = (locals, tInd ind instance head_args, rs) ->
  let reopen j := S (field_renaming positions depth (lift_renaming extra cutoff j)) in
  let generated_type := lift0 1 (relocate_fields positions depth
    (lift extra cutoff (subst_instance u ty))) in
  let '(moved, head, result_sort) :=
    decompose_prod_decls generated_type (subst_instance_sort u sd) in
  moved = inst_context (ren reopen) (subst_instance u locals) /\
  head = tInd ind (subst_instance_instance u instance)
    (map (fun arg => rename (shiftn #|locals| reopen) (subst_instance u arg)) head_args) /\
  result_sort = subst_instance_sort u rs.
Proof.
  intros raw reopen generated_type.
  have renamed : generated_type = rename reopen (subst_instance u ty).
  { unfold generated_type. rewrite !lift_rename relocate_fields_rename.
    rewrite (rename_compose _ _ _) (rename_compose _ _ _).
    apply rename_ext. intros j. reflexivity. }
  rewrite renamed.
  have instance_shape := HypothesisTransport.raw_decompose_prod_decls_instance ty sd u.
  rewrite raw in instance_shape.
  cbn [subst_instance subst_instance_constr] in instance_shape.
  rewrite (rename_inst reopen).
  rewrite (BodyTyping.FieldSubstitutions.decompose_prod_decls_inst_at_ind
    _ _ _ _ _ _ _ _ instance_shape).
  cbn zeta. split.
  - reflexivity.
  - split; [|reflexivity].
    f_equal.
    rewrite subst_instance_length map_map.
    apply map_ext. intro t.
    rewrite (rename_inst (shiftn #|locals| reopen)).
    apply inst_ext, Upn_ren.
Qed.


(** Evaluate the head arguments of a generated induction hypothesis after
    moving its field type under the inserted declarations. The annotation
    premise compares the generated syntax with the relocated native terms. *)
Local Lemma generated_hypothesis_head_values g v u
    (actual native : nat -> ZFSet) (allowed : kername -> bool)
    relocation scope generated_args raw_args :
  genv_ok g ->
  (forall arg, In arg raw_args -> wfm allowed scope arg) ->
  (forall j, j < scope -> actual (relocation j) ≡ native j) ->
  map (SortView.model_view v) generated_args =
    map (fun arg => SortView.model_view v (rename relocation (subst_instance u arg))) raw_args ->
  map (interp g v actual) generated_args ≡
    map (interp g (subst_instance_valuation u v) native) raw_args.
Proof.
  intros coherent scoped variables views.
  assert (view_interp : map (interp g v actual) generated_args ≡
    map (fun arg => interp g v actual (SortView.model_view v arg)) generated_args).
  { apply map_eqS, Forall_All, Forall_forall. intros arg _. constructor.
    exact (sym (SortView.interp_model_view g v actual arg)). }
  refine (trans view_interp _).
  rewrite -(map_map (SortView.model_view v) (interp g v actual) generated_args) views map_map.
  apply map_eqS, Forall_All, Forall_forall. intros arg occurs. constructor.
  refine (trans (SortView.interp_model_view g v actual _) _).
  refine (trans (interp_rename g v relocation _ actual) _).
  refine (trans _ (interp_subst_instance g v u arg native coherent)).
  eapply interp_closed; [eapply wfm_subst_instance; now apply scoped|exact variables].
Qed.

(** Compare only the head arguments that occur explicitly in the actual
    hypothesis type. The uniform prefix need not be reconstructed there. *)
Local Lemma generated_hypothesis_explicit_coordinate_values g v u kn mib ctor params fields q
    (field : context_decl) component raw_args tuple
    (actual : nat -> ZFSet) (allowed : kername -> bool) relocation scope varying indices :
  let w := subst_instance_valuation u v in
  let native_fields := tenv g w (ctel ctor) (penv g w mib params) fields in
  let native := denv g w field.(decl_type) (fun j => native_fields (S q + j)%nat) tuple in
  let count := count_uniform_parameters kn mib in
  let input := Raw.raw_field_input g v u kn mib ctor params fields q field component raw_args tuple in
  let view arg := SortView.model_view v (rename relocation (subst_instance u arg)) in
  genv_ok g ->
  (forall arg, In arg raw_args -> wfm allowed scope arg) ->
  (forall j, j < scope -> actual (relocation j) ≡ native j) ->
  map (SortView.model_view v) varying = map view (skipn count (firstn mib.(ind_npars) raw_args)) ->
  map (SortView.model_view v) indices = map view (skipn mib.(ind_npars) raw_args) ->
  map (interp g v actual) varying ≡ Raw.Constructor.elim_parameters input ∧
  map (interp g v actual) indices ≡ Raw.Constructor.elim_indices input.
Proof.
  intros w native_fields native count input view coherent closed values varying_view index_view.
  assert (after_skip : forall n (terms : list term) t, In t (skipn n terms) -> In t terms).
  { intros n terms t found. rewrite -(firstn_skipn n terms). apply in_app_iff. now right. }
  assert (within_prefix : forall n (terms : list term) t, In t (firstn n terms) -> In t terms).
  { intros n terms t found. rewrite -(firstn_skipn n terms). apply in_app_iff. now left. }
  assert (varying_scoped : forall t,
    In t (skipn count (firstn mib.(ind_npars) raw_args)) -> wfm allowed scope t).
  { intros t member. apply closed. eapply within_prefix, after_skip. exact member. }
  assert (indices_scoped : forall t,
    In t (skipn mib.(ind_npars) raw_args) -> wfm allowed scope t).
  { intros t member. apply closed. now eapply after_skip. }
  pose proof (generated_hypothesis_head_values g v u actual native allowed relocation scope
    varying _ coherent varying_scoped values varying_view) as varying_read.
  pose proof (generated_hypothesis_head_values g v u actual native allowed relocation scope
    indices _ coherent indices_scoped values index_view) as indices_read.
  unfold input.
  cbn [Raw.raw_field_input Raw.Constructor.elim_parameters Raw.Constructor.elim_indices].
  fold w native_fields native count.
  split.
  - rewrite -skipn_map -firstn_map skipn_firstn_comm in varying_read. exact varying_read.
  - rewrite -skipn_map in indices_read. rewrite skipn_skipn.
    have enough := count_uniform_parameters_bound kn mib.
    replace (count + (mib.(ind_npars) - count))%nat with mib.(ind_npars) by (unfold count; lia).
    exact indices_read.
Qed.
(** The actual IH type may carry different application caches from the
    generated type. Once its flags and variable arguments have been
    recovered, evaluating the field gives the raw recursive scrutinee. *)
Local Lemma actual_hypothesis_field_spine_value g v u kn mib ctor params fields q
    (field : context_decl) component head_args tuple actual position
    raw_locals raw_head raw_sort spine :
  let w := subst_instance_valuation u v in
  let native_fields := tenv g w (ctel ctor) (penv g w mib params) fields in
  let native := fun j => native_fields (S q + j)%nat in
  nth_error ctor.(cstr_args) q = Some field ->
  field.(decl_body) = None ->
  tsat g w (ctel ctor) (penv g w mib params) fields ->
  tuple ∈ dsetp_spine g w field.(decl_type) native ->
  decompose_prod_decls field.(decl_type) field.(decl_sort) = (raw_locals, raw_head, raw_sort) ->
  actual position ≡ native_fields q ->
  (forall j, j < #|raw_locals| -> actual j ≡ denv g w field.(decl_type) native tuple j) ->
  map aa_arg spine = context_arguments raw_locals 0 ->
  map (fun annot => Sort.is_propositional annot.(aa_scod)) spine =
    field_telescope_application_flags field.(decl_type) ->
  interp g v actual (mkApps (tRel position) spine) ≡
    Raw.Constructor.elim_scrutinee
      (Raw.raw_field_input g v u kn mib ctor params fields q field component head_args tuple).
Proof.
  cbn zeta.
  intros at_field assumption fields_fit fit shape head_read local_values arguments flags.
  pose proof (Constructor.elim_ctor_field_member g (subst_instance_valuation u v)
    mib ctor params fields q field at_field assumption fields_fit) as field_member.
  assert (actual_member : interp g v actual (tRel position) ∈
    interp g (subst_instance_valuation u v)
      (fun j => tenv g (subst_instance_valuation u v) (ctel ctor)
        (penv g (subst_instance_valuation u v) mib params) fields (S q + j)) field.(decl_type)).
  { exact (transpS (fun x => x ∈ _) (sym head_read) field_member). }
  pose proof (field_spine_argument_values g v (subst_instance_valuation u v) actual
    _ _ _ _ _ _ _ _ shape fit arguments local_values) as argument_values.
  refine (trans (interp_field_spine_at_tuple _ _ _ _ _ _ _ _ _ actual_member fit flags argument_values) _).
  cbn [interp Raw.raw_field_input Raw.Constructor.elim_scrutinee].
  exact (fequal (fun f => unc field.(decl_type) f tuple) head_read).
Qed.

(** A generated method hypothesis reuses the recursive field's local
    declarations and concludes in the selected motive at the field's
    non-uniform parameters, indices, and fully applied field value. *)


(** A generated source application copies each actual codomain flag of
    the field. Its list of flags follows the product assumptions, with
    no entry for intermediate lets. *)


Local Lemma split_retained_hypothesis_arguments args prefix suffix :
  map (fun t => nl (annotation_skeleton t)) args = prefix ++ suffix ->
  ∑ leading trailing,
    args = leading ++ trailing ×
    map (fun t => nl (annotation_skeleton t)) leading = prefix ×
    map (fun t => nl (annotation_skeleton t)) trailing = suffix.
Proof.
  induction prefix as [|p prefix IH] in args |- *.
  - intros retained. exact (existT _ [] (existT _ args (eq_refl, (eq_refl, retained)))).
  - destruct args as [|a args]; [discriminate|].
    cbn [map app]. intros [= same tail].
    destruct (IH _ tail) as [leading [trailing [split [lead rest]]]].
    exists (a :: leading), trailing. cbn. now rw split same lead.
Qed.

(** The selected actual IH retains the generated motive and field head.
    Its explicit varying/index arguments keep their actual annotations. *)
Local Lemma retained_selected_hypothesis_spines actual (actual_sort : sort) canonical canonical_sort
    locals motive field_position varying indices canonical_motive_spine canonical_field_spine :
  nl (annotation_skeleton actual) = nl (annotation_skeleton canonical) ->
  (decompose_prod_decls canonical canonical_sort).1.2 =
    mkApps (tRel motive) canonical_motive_spine ->
  map aa_arg canonical_motive_spine =
    varying ++ indices ++ [mkApps (tRel field_position) canonical_field_spine] ->
  map aa_arg canonical_field_spine = context_arguments locals 0 ->
  ∑ motive_spine actual_varying actual_indices field_spine,
    dconcl actual = mkApps (tRel motive) motive_spine ×
    map aa_arg motive_spine =
      actual_varying ++ actual_indices ++ [mkApps (tRel field_position) field_spine] ×
    map (fun t => nl (annotation_skeleton t)) actual_varying =
      map (fun t => nl (annotation_skeleton t)) varying ×
    map (fun t => nl (annotation_skeleton t)) actual_indices =
      map (fun t => nl (annotation_skeleton t)) indices ×
    map aa_arg field_spine = context_arguments locals 0.
Proof.
  intros retained canonical_result canonical_args field_args.
  destruct (decompose_prod_decls actual actual_sort) as [[ctx actual_result] rs] eqn:actual_type.
  destruct (decompose_prod_decls canonical canonical_sort)
    as [[canonical_ctx result] canonical_rs] eqn:canonical_type.
  cbn [fst snd] in canonical_result.
  destruct (StructuralTelescope.retained_method_telescope
    _ _ _ _ _ _ _ _ _ _ retained actual_type canonical_type) as [_ result_retained].
  destruct (BranchLayout.elim_method_application_retained_equal _ _ _ _
    result_retained canonical_result) as [actual_spine [actual_shape same_args]].
  rw -(map_map aa_arg (fun t => nl (annotation_skeleton t)) canonical_motive_spine)
    canonical_args !map_app in same_args.
  rw -(map_map aa_arg (fun t => nl (annotation_skeleton t)) actual_spine) in same_args.
  destruct (split_retained_hypothesis_arguments _ _ _ same_args)
    as [actual_vary [rest [args_split [vary_eq rest_eq]]]].
  destruct (split_retained_hypothesis_arguments _ _ _ rest_eq)
    as [actual_idx [field_only [rest_split [idx_eq only_eq]]]].
  destruct field_only as [|field [|extra tail]]; try discriminate only_eq.
  cbn [map] in only_eq. injection only_eq as field_retained.
  destruct (BranchLayout.elim_method_application_retained_equal _ _ _ _
    field_retained eq_refl) as [actual_field_spine [actual_field field_retained_args]].
  exists actual_spine, actual_vary, actual_idx, actual_field_spine.
  split.
  { now rw (dconcl_of_decompose_prod _ _ _ _ _ actual_type). }
  split; [now rw args_split rest_split actual_field|].
  split; [exact vary_eq|]. split; [exact idx_eq|].
  apply retained_motive_variable_arguments.
  - eapply Forall_impl; [eapply HypothesisTransport.context_arguments_rel_below|].
    intros t [j [-> _]]. now exists j.
  - rw !map_map.
    now rw -(map_map aa_arg (fun t => nl (annotation_skeleton t)) canonical_field_spine)
      field_args in field_retained_args.
Qed.

(** The selected motive includes the structural argument. *)
Local Lemma selected_hypothesis_result_is_application hyp motive spine varying indices field :
  dconcl hyp = mkApps (tRel motive) spine ->
  map aa_arg spine = varying ++ indices ++ [field] ->
  isApp (dconcl hyp).
Proof.
  intros shape arguments.
  destruct (isApp (dconcl hyp)) eqn:application; [reflexivity|].
  have no_application : ~~ isApp (dconcl hyp) by rw application.
  destruct (mkApps_nisApp (eq_sym shape) no_application) as [_ ->].
  apply (f_equal (@length term)) in arguments.
  rw !length_app /= in arguments. lia.
Qed.

(** Recover the applications in a selected actual IH from the successful
    canonical generation for its source field. *)
Local Lemma selected_hypothesis_retained_terminal kn mib u s nuniform Γ offset
    actual (actual_sort : sort) canonical generated ty sd native_locals native_instance
    native_head_args native_sort child recorded depth extra cutoff :
  decompose_prod_decls ty sd =
    (native_locals, tInd (mkInd kn child) native_instance native_head_args, native_sort) ->
  make_rec_call_hyp kn (guard_block_skeleton mib) s nuniform Γ offset 0
    (lift0 1 (relocate_fields recorded depth
      (lift extra cutoff (subst_instance u (annotation_skeleton ty)))))
    (subst_instance_sort u Sort.type0) = Some (Some generated) ->
  canonical = generated.1 ->
  nl (annotation_skeleton actual) = nl (annotation_skeleton canonical) ->
  let relocation j := S (field_renaming recorded depth (lift_renaming extra cutoff j)) in
  let relocate t := rename (shiftn #|native_locals| relocation) (subst_instance u t) in
  let expected_varying := skipn nuniform (firstn mib.(ind_npars) (map relocate native_head_args)) in
  let expected_indices := skipn mib.(ind_npars) (map relocate native_head_args) in
  let motive := (offset + (#|mib.(ind_bodies)| - S child) + #|native_locals|)%nat in
  ∑ (motive_spine : list app_annot) (actual_varying actual_indices : list term) (field_spine : list app_annot),
    dconcl actual = mkApps (tRel motive) motive_spine ×
    map aa_arg motive_spine =
      actual_varying ++ actual_indices ++ [mkApps (tRel #|native_locals|) field_spine] ×
    map (fun t => nl (annotation_skeleton t)) actual_varying =
      map (fun t => nl (annotation_skeleton t)) expected_varying ×
    map (fun t => nl (annotation_skeleton t)) actual_indices =
      map (fun t => nl (annotation_skeleton t)) expected_indices ×
    map aa_arg field_spine = context_arguments native_locals 0.
Proof.
  intros raw generated_eq canonical_eq retained relocation relocate expected_varying expected_indices motive.
  pose (skeleton := guard_block_skeleton mib).
  pose (erased_locals := recursive_skeleton_context native_locals).
  pose (moved := inst_context (ren relocation) (subst_instance u erased_locals)).
  have width : #|moved| = #|native_locals|.
  { unfold moved, erased_locals. rw inst_context_length subst_instance_length.
    apply PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_length. }
  have skel_width : #|skeleton.(ind_bodies)| = #|mib.(ind_bodies)|.
  { unfold skeleton. cbn [guard_block_skeleton ind_bodies]. apply length_map. }
  have skel_parameters : skeleton.(ind_npars) = mib.(ind_npars) by reflexivity.
  have canonical_args :
    context_arguments moved 0 = context_arguments native_locals 0.
  { unfold moved, erased_locals.
    rw BodyTyping.RecursiveHypotheses.context_arguments_inst_context
      PCUICFixElimGuardUniverses.context_arguments_subst_instance.
    apply PCUICFixElimGuardEliminators.Regeneration.context_arguments_skeleton. }
  have erased_shape := recursive_field_type_skeleton _ _ _ _ _ _ _ raw.
  have moved_shape := selected_hypothesis_instantiated_field_head u _ _
    _ _ _ _ _ recorded depth extra cutoff erased_shape.
  destruct (decompose_prod_decls
    (lift0 1 (relocate_fields recorded depth (lift extra cutoff (subst_instance u (annotation_skeleton ty)))))
    (subst_instance_sort u Sort.type0)) as [[moved' head] hsort] eqn:decomposed.
  cbn zeta in moved_shape. rw decomposed in moved_shape.
  destruct moved_shape as [moved_eq [head_eq sort_eq]].
  fold erased_locals relocation moved in moved_eq.
  have erased_width : #|erased_locals| = #|native_locals|
    by (unfold erased_locals; apply PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_length).
  fold erased_locals in head_eq. rw erased_width in head_eq. fold relocation relocate in head_eq.
  pose (canonical_head_args := map relocate (map annotation_skeleton native_head_args)).
  fold canonical_head_args in head_eq. subst moved' head hsort.
  fold skeleton in generated_eq.
  destruct (BodyTyping.RecursiveHypotheses.recognized_recursive_hypothesis_data
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ decomposed generated_eq)
    as (component & field & motive_value & own & selected & field_applied & motive_applied & generated_shape).
  cbn [inductive_ind] in motive_applied.
  rw Nat.add_0_l in field_applied.
  destruct (BranchLayout.elim_apply_source_rel_spine _ _ _ _ field_applied)
    as [canonical_field_spine [field_shape field_arguments]].
  unfold make_pred in motive_applied.
  destruct (BranchLayout.elim_apply_rel_spine _ _ _ _ motive_applied)
    as [canonical_motive_spine [motive_shape [motive_arguments _]]].
  rw skel_width width in motive_shape.
  fold motive in motive_shape.
  rw skel_parameters field_shape width in motive_arguments.
  rw canonical_args in field_arguments.
  pose (canonical_varying := skipn nuniform (firstn mib.(ind_npars) canonical_head_args)).
  pose (canonical_indices := skipn mib.(ind_npars) canonical_head_args).
  fold canonical_varying canonical_indices in motive_arguments.
  have result_app : isApp motive_value.(generated_value).
  { rw motive_shape.
    destruct (isApp (mkApps (tRel motive) canonical_motive_spine)) eqn:application;
      [reflexivity|].
    have not_application : ~~ isApp (mkApps (tRel motive) canonical_motive_spine)
      by rw application.
    destruct (mkApps_nisApp eq_refl not_application) as [_ empty].
    rw empty in motive_arguments. apply (f_equal (@length term)) in motive_arguments.
    rw !length_app /= in motive_arguments. lia. }
  have canonical_result :
    (decompose_prod_decls canonical generated.2).1.2 =
      mkApps (tRel motive) canonical_motive_spine.
  { rw canonical_eq generated_shape. unfold close_prods. cbn [fst snd].
    now rw (BodyTyping.Instantiation.decompose_closed_spine _ _ _ result_app). }
  destruct (retained_selected_hypothesis_spines _ actual_sort _ generated.2
    native_locals motive #|native_locals| canonical_varying canonical_indices
    canonical_motive_spine canonical_field_spine retained canonical_result motive_arguments field_arguments)
    as (spine & varying & indices & field_spine & shape & args & varying_eq & indices_eq & field_args).
  have retained_head :
    map (fun t => nl (annotation_skeleton t)) canonical_head_args =
    map (fun t => nl (annotation_skeleton t)) (map relocate native_head_args).
  { unfold canonical_head_args, relocate, relocation.
    apply canonical_hypothesis_relocated_arguments. }
  exists spine, varying, indices, field_spine.
  split; [exact shape|]. split; [exact args|]. split; [|split; [|exact field_args]].
  - unfold canonical_varying, expected_varying in *. now rw varying_eq map_skipn -firstn_map retained_head firstn_map -map_skipn.
  - unfold canonical_indices, expected_indices in *. now rw indices_eq map_skipn retained_head -map_skipn.
Qed.

(** Compare the actual IH's displayed arguments with the raw recursive
    input at a fitted native tuple. The local declarations are already
    aligned at that tuple. Older declarations are read under relocation. *)
(** The annotated generator closes the motive application with the
    relocated native field telescope. Each added product has the result's
    propositional flag. *)
Local Lemma raw_generated_hypothesis_binders kn mib u s nuniform Γ offset
    ty sd native_locals native_instance native_head_args native_sort child
    recorded depth extra cutoff generated :
  decompose_prod_decls ty sd =
    (native_locals, tInd (mkInd kn child) native_instance native_head_args, native_sort) ->
  make_rec_call_hyp kn mib s nuniform Γ offset 0
    (lift0 1 (relocate_fields recorded depth
      (lift extra cutoff (subst_instance u ty)))) (subst_instance_sort u sd) =
    Some (Some generated) ->
  let relocation j := S (field_renaming recorded depth (lift_renaming extra cutoff j)) in
  let moved := inst_context (ren relocation) (subst_instance u native_locals) in
  (decompose_prod_decls generated.1 generated.2).1.1 = moved ×
  field_telescope_application_flags generated.1 =
    repeat (Sort.is_propositional s) (context_assumptions native_locals).
Proof.
  intros raw generated_eq relocation moved.
  have moved_shape := selected_hypothesis_instantiated_field_head
    u ty sd native_locals (mkInd kn child) native_instance native_head_args native_sort
    recorded depth extra cutoff raw.
  destruct (decompose_prod_decls
    (lift0 1 (relocate_fields recorded depth (lift extra cutoff (subst_instance u ty))))
    (subst_instance_sort u sd)) as [[moved' head] hsort] eqn:decomposed.
  cbn zeta in moved_shape. rw decomposed in moved_shape.
  destruct moved_shape as [moved_eq [head_eq sort_eq]].
  fold relocation moved in moved_eq. subst moved' head hsort.
  destruct (BodyTyping.RecursiveHypotheses.recognized_recursive_hypothesis_data
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ decomposed generated_eq)
    as (component & field & motive & own & selected & field_applied & motive_applied & generated_shape).
  have result_app := make_pred_isApp _ _ _ _ _ _ motive_applied.
  rw generated_shape. unfold close_prods. cbn [fst snd].
  split.
  - now rw (BodyTyping.Instantiation.decompose_closed_spine _ _ _ result_app).
  - rw closed_hypothesis_telescope_flags.
    unfold moved. rw method_hypothesis_inst_assumptions context_assumptions_subst_instance.
    destruct motive.(generated_value); cbn in result_app; try discriminate; now rw app_nil_r.
Qed.

Local Lemma projected_field_telescope_flags ty :
  field_telescope_application_flags (model_sort_view ty) =
  field_telescope_application_flags ty.
Proof.
  induction ty; cbn [model_sort_view field_telescope_application_flags]; try reflexivity.
  - rw IHty2. now destruct sA, sB.
  - exact IHty3.
Qed.

Local Lemma field_telescope_application_flags_rename ty f :
  field_telescope_application_flags (rename f ty) = field_telescope_application_flags ty.
Proof.
  induction ty in f |- *; cbn [rename field_telescope_application_flags]; try reflexivity.
  - now rw IHty2.
  - exact (IHty3 _).
Qed.

(** Relocating the native field into the method preserves its application flags. *)
Local Lemma relocated_field_telescope_flags u positions depth extra cutoff field :
  field_telescope_application_flags
      (relocate_fields positions depth (lift extra cutoff (subst_instance u field))) =
    field_telescope_application_flags field.
Proof.
  now rw relocate_fields_rename field_telescope_application_flags_rename
    field_telescope_application_flags_lift field_telescope_application_flags_instance.
Qed.

(** The guard compares each generated method type through its model view.
    For one IH this transfers both the local declaration views and the
    application flags from its annotated generation. *)
Local Lemma selected_hypothesis_binders_from_generation v kn mib u s nuniform Γ offset
    ty sd native_locals native_instance native_head_args native_sort child
    recorded depth extra cutoff generated actual actual_sort :
  decompose_prod_decls ty sd =
    (native_locals, tInd (mkInd kn child) native_instance native_head_args, native_sort) ->
  make_rec_call_hyp kn mib s nuniform Γ offset 0
    (lift0 1 (relocate_fields recorded depth
      (lift extra cutoff (subst_instance u ty)))) (subst_instance_sort u sd) =
    Some (Some generated) ->
  model_sort_view actual = model_sort_view generated.1 ->
  let relocation j := S (field_renaming recorded depth (lift_renaming extra cutoff j)) in
  let moved := inst_context (ren relocation) (subst_instance u native_locals) in
  map (SortView.decl_model_view v)
      (List.rev (decompose_prod_decls actual actual_sort).1.1) =
    map (SortView.decl_model_view v) (List.rev moved) /\
  field_telescope_application_flags actual =
    repeat (Sort.is_propositional s) (context_assumptions native_locals).
Proof.
  intros native generation projection.
  destruct (raw_generated_hypothesis_binders kn mib u s nuniform Γ offset
    ty sd native_locals native_instance native_head_args native_sort child
    recorded depth extra cutoff generated native generation) as [locals flags].
  destruct (decompose_prod_decls actual actual_sort)
    as [[actual_locals actual_head] actual_result] eqn:actual_opened.
  destruct (decompose_prod_decls generated.1 generated.2)
    as [[generated_locals generated_head] generated_result] eqn:generated_opened.
  destruct (SortView.equal_model_sort_view_telescope v _ _ _ _ _ _ _ _ _ _
    projection actual_opened generated_opened) as [declarations _].
  cbn zeta in locals. cbn [fst] in locals |- *.
  split.
  - rw -locals !map_rev. now rw declarations.
  - rw -(projected_field_telescope_flags actual) projection
      projected_field_telescope_flags flags. reflexivity.
Qed.

(** Recover the applications in the annotated IH, with the original field
    flags and the motive's informative application flags. *)
Local Lemma raw_generated_hypothesis_spines kn mib u s nuniform Γ offset
    ty sd native_locals native_instance native_head_args native_sort child
    recorded depth extra cutoff generated argument :
  decompose_prod_decls ty sd =
    (native_locals, tInd (mkInd kn child) native_instance native_head_args, native_sort) ->
  make_rec_call_hyp kn mib s nuniform Γ offset 0
    (lift0 1 (relocate_fields recorded depth
      (lift extra cutoff (subst_instance u ty)))) (subst_instance_sort u sd) =
    Some (Some generated) ->
  nth_error Γ 0 = Some argument ->
  field_telescope_application_flags argument.(decl_type) =
    field_telescope_application_flags ty ->
  (forall motive,
    nth_error Γ (offset + (#|mib.(ind_bodies)| - S child)) = Some motive ->
    Sort.is_propositional (decompose_prod_decls motive.(decl_type) motive.(decl_sort)).2 = false) ->
  let relocation j := S (field_renaming recorded depth (lift_renaming extra cutoff j)) in
  let args := map (fun arg =>
    rename (shiftn #|native_locals| relocation) (subst_instance u arg)) native_head_args in
  let varying := skipn nuniform (firstn mib.(ind_npars) args) in
  let indices := skipn mib.(ind_npars) args in
  let motive_position := (offset + (#|mib.(ind_bodies)| - S child) + #|native_locals|)%nat in
  ∑ (motive_spine field_spine : list app_annot),
    dconcl generated.1 = mkApps (tRel motive_position) motive_spine ×
    map aa_arg motive_spine = varying ++ indices ++ [mkApps (tRel #|native_locals|) field_spine] ×
    map aa_arg field_spine = context_arguments native_locals 0 ×
    forallb (fun a => negb (Sort.is_propositional a.(aa_scod))) motive_spine = true ×
    map (fun a => Sort.is_propositional a.(aa_scod)) field_spine =
      field_telescope_application_flags ty.
Proof.
  intros native generation field_at field_flags motive_sort
    relocation args varying indices motive_position.
  pose (moved := inst_context (ren relocation) (subst_instance u native_locals)).
  have width : #|moved| = #|native_locals|.
  { unfold moved. now rw inst_context_length subst_instance_length. }
  have moved_args : context_arguments moved 0 = context_arguments native_locals 0.
  { unfold moved. rw BodyTyping.RecursiveHypotheses.context_arguments_inst_context.
    apply PCUICFixElimGuardUniverses.context_arguments_subst_instance. }
  have moved_shape := selected_hypothesis_instantiated_field_head
    u ty sd native_locals (mkInd kn child) native_instance native_head_args native_sort
    recorded depth extra cutoff native.
  destruct (decompose_prod_decls
    (lift0 1 (relocate_fields recorded depth (lift extra cutoff (subst_instance u ty))))
    (subst_instance_sort u sd)) as [[moved' head] hsort] eqn:decomposed.
  cbn zeta in moved_shape. rw decomposed in moved_shape.
  destruct moved_shape as [moved_eq [head_eq sort_eq]].
  fold relocation moved in moved_eq. fold relocation args in head_eq.
  subst moved' head hsort.
  destruct (BodyTyping.RecursiveHypotheses.recognized_recursive_hypothesis_data
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ decomposed generation)
    as (component & field & motive & own & selected & field_applied & motive_applied & shape).
  have result_app := make_pred_isApp _ _ _ _ _ _ motive_applied.
  cbn [inductive_ind] in motive_applied.
  rw width in motive_applied. fold motive_position in motive_applied.
  unfold make_pred in motive_applied.
  destruct (BranchLayout.elim_apply_rel_spine _ _ _ _ motive_applied)
    as (motive_spine & motive_shape & motive_args & motive_flags).
  have informative : Sort.is_propositional motive.(generated_sort) = false.
  { unfold apply_rel in motive_applied.
    have at_head : nth_error (moved ++ Γ) motive_position =
      nth_error Γ (offset + (#|mib.(ind_bodies)| - S child)).
    { have minimum : #|moved| <= motive_position by (unfold motive_position; rw width; lia).
      rw (nth_error_app_ge moved Γ _ minimum). unfold motive_position.
      rw width.
      now replace (offset + (#|mib.(ind_bodies)| - S child) + #|native_locals| -
        #|native_locals|)%nat with (offset + (#|mib.(ind_bodies)| - S child))%nat by lia. }
    rw at_head in motive_applied.
    destruct (nth_error Γ (offset + (#|mib.(ind_bodies)| - S child)))
      as [decl|] eqn:declared; [|discriminate].
    cbn beta iota zeta in motive_applied.
    have declared_sort := motive_sort decl ltac:(first [reflexivity|exact declared]).
    pose proof (decompose_prod_decls_lift decl.(decl_type) decl.(decl_sort) (S motive_position) 0)
      as lifted.
    destruct (decompose_prod_decls decl.(decl_type) decl.(decl_sort))
      as [[ctx result] result_sort].
    rw lifted in motive_applied. cbn beta iota zeta in motive_applied.
    rw (BranchLayout.elim_apply_telescope_sort _ _ _ _ _ _ _ motive_applied).
    exact declared_sort. }
  rw Nat.add_0_l moved_args in field_applied.
  unfold apply_source_rel in field_applied.
  rw (nth_error_app_ge moved _ #|moved| (Nat.le_refl _)) Nat.sub_diag field_at in field_applied.
  cbn beta iota zeta in field_applied.
  destruct (apply_source_type_codomain_flags _ _ _ _ _ _ field_applied)
    as (field_spine & field_shape & copied_flags).
  pose proof (BranchLayout.elim_apply_source_type_spine _ _ _ _ _ _ field_applied)
    as (spine & same_shape & field_args).
  rw field_shape in same_shape.
  pose proof (f_equal decompose_app same_shape) as spines.
  rw !decompose_app_mkApps //= in spines. injection spines as <-.
  rw width in field_shape. rw field_shape in motive_args.
  exists motive_spine, field_spine.
  split.
  - rw shape. cbn [close_prods fst snd].
    pose proof (BodyTyping.Instantiation.decompose_closed_spine moved s _ result_app) as body.
    rw (dconcl_of_decompose_prod _ _ _ _ _ body).
    exact motive_shape.
  - split; [exact motive_args|]. split; [exact field_args|]. split.
    + apply forallb_forall. intros app inside.
      rewrite Forall_forall in motive_flags.
      now rw (motive_flags app inside) informative.
    + now rw copied_flags field_telescope_application_flags_lift field_flags.
Qed.

Local Lemma selected_hypothesis_actual_coordinates g v u kn mib ctor params field_values
    field_position (raw_field : context_decl) child_component native_head_args
    native_locals native_head native_sort
    ih_type ih_domain_sort ih_locals ih_head ih_sort
    (ih_env : nat -> ZFSet) (allowed : kername -> bool) scope relocation local_tuple
    actual_varying actual_indices actual_field_spine actual_motive_spine :
  let w := subst_instance_valuation u v in
  let raw_values := tenv g w (ctel ctor) (penv g w mib params) field_values in
  let native_older := fun j => raw_values (S field_position + j)%nat in
  let ih_leaf_env := denv g v ih_type ih_env local_tuple in
  let native_leaf_env := denv g w raw_field.(decl_type) native_older local_tuple in
  let terminal_renaming := shiftn #|native_locals| relocation in
  let relocated_head_args := map (fun arg =>
    rename terminal_renaming (subst_instance u arg)) native_head_args in
  let input := Raw.raw_field_input g v u kn mib ctor params field_values field_position
    raw_field child_component native_head_args local_tuple in
  genv_ok g ->
  nth_error ctor.(cstr_args) field_position = Some raw_field ->
  raw_field.(decl_body) = None ->
  tsat g w (ctel ctor) (penv g w mib params) field_values ->
  decompose_prod_decls raw_field.(decl_type) raw_field.(decl_sort) =
    (native_locals, tInd (mkInd kn child_component) native_head native_head_args, native_sort) ->
  decompose_prod_decls ih_type ih_domain_sort = (ih_locals, ih_head, ih_sort) ->
  #|ih_locals| = #|native_locals| ->
  wfm allowed scope raw_field.(decl_type) ->
  (forall j, j < scope -> ih_env (relocation j) ≡ native_older j) ->
   local_tuple ∈ dsetp_spine g w raw_field.(decl_type) native_older ->
  (forall j, j < #|native_locals| -> ih_leaf_env j ≡ native_leaf_env j) ->
  ih_env 0%nat ≡ raw_values field_position ->
  map (SortView.model_view v) actual_varying =
    map (SortView.model_view v) (skipn (count_uniform_parameters kn mib)
      (firstn mib.(ind_npars) relocated_head_args)) ->
  map (SortView.model_view v) actual_indices =
    map (SortView.model_view v) (skipn mib.(ind_npars) relocated_head_args) ->
  map aa_arg actual_field_spine = context_arguments native_locals 0 ->
  map (fun a => Sort.is_propositional a.(aa_scod)) actual_field_spine =
    field_telescope_application_flags raw_field.(decl_type) ->
  map aa_arg actual_motive_spine =
    actual_varying ++ actual_indices ++ [mkApps (tRel #|native_locals|) actual_field_spine] ->
  map (fun a => interp g v ih_leaf_env a.(aa_arg)) actual_motive_spine ≡
    Raw.Constructor.elim_parameters input ++ Raw.Constructor.elim_indices input ++
      [Raw.Constructor.elim_scrutinee input].
Proof.
  intros w raw_values native_older ih_leaf_env native_leaf_env terminal_renaming relocated_head_args input
    coherent at_raw_field native_assumption native_fields_fit native_type ih_shape_full ih_locals_width
    raw_domain_scope ih_source_variables fitted leaf_local_values value_agrees
    varying_views index_views field_args field_flags ih_args.
  assert (leaf_older_values : forall j,
    ih_leaf_env (#|native_locals| + j)%nat = ih_env j).
  { intro j. rw -ih_locals_width.
    exact (Entry.denv_after_opening g v ih_type ih_domain_sort ih_locals
      _ _ ih_env local_tuple j ih_shape_full). }
  assert (native_older_values : forall j,
    native_leaf_env (#|native_locals| + j)%nat = native_older j).
  { intro j. exact (Entry.denv_after_opening g w raw_field.(decl_type)
      raw_field.(decl_sort) native_locals _ _ native_older local_tuple j native_type). }
  assert (leaf_coordinates : forall j, j < #|native_locals| + scope ->
    ih_leaf_env (terminal_renaming j) ≡ native_leaf_env j).
  { intros j bounded. unfold terminal_renaming, shiftn.
    destruct (Nat.ltb_spec j #|native_locals|) as [inside|outside].
    - exact (leaf_local_values j inside).
    - pose (outside_index := (j - #|native_locals|)%nat).
      change (ih_leaf_env (#|native_locals| + relocation outside_index)%nat ≡ native_leaf_env j).
      rw leaf_older_values.
      replace j with (#|native_locals| + outside_index)%nat by (unfold outside_index; lia).
      rw native_older_values.
      exact (ih_source_variables outside_index ltac:(unfold outside_index; lia)). }
  destruct (inductive_field_decomposition_scope allowed scope raw_field.(decl_type)
    raw_field.(decl_sort) native_locals (mkInd kn child_component) native_head
    native_head_args native_sort raw_domain_scope native_type) as [_ head_args_scoped].
  assert (head_coordinate_scoped : forall arg, In arg native_head_args ->
    wfm allowed (#|native_locals| + scope) arg).
  { intros arg member. now apply forallb_forall with (x := arg) in head_args_scoped. }
  unfold relocated_head_args in varying_views, index_views.
  rewrite firstn_map skipn_map map_map in varying_views.
  rewrite skipn_map map_map in index_views.
  destruct (generated_hypothesis_explicit_coordinate_values g v u kn mib ctor params field_values
    field_position raw_field child_component native_head_args local_tuple ih_leaf_env
    allowed terminal_renaming (#|native_locals| + scope)
    actual_varying actual_indices coherent head_coordinate_scoped leaf_coordinates
    varying_views index_views) as [ih_varying_values ih_index_values].
  assert (field_head_value : ih_leaf_env #|native_locals| ≡ raw_values field_position).
  { replace #|native_locals| with (#|native_locals| + 0)%nat by lia.
    rw leaf_older_values. exact value_agrees. }
  pose proof (actual_hypothesis_field_spine_value g v u kn mib ctor params field_values
    field_position raw_field child_component native_head_args local_tuple ih_leaf_env
    #|native_locals| native_locals (tInd (mkInd kn child_component) native_head native_head_args)
    native_sort actual_field_spine at_raw_field native_assumption native_fields_fit
    fitted native_type field_head_value leaf_local_values field_args field_flags) as ih_structural_value.
  rewrite -(map_map aa_arg (interp g v ih_leaf_env) actual_motive_spine) ih_args !map_app.
  cbn [map].
  exact (fequal2 (@List.app ZFSet) ih_varying_values
    (fequal2 (@List.app ZFSet) ih_index_values (fequal (fun x => [x]) ih_structural_value))).
Qed.

(** The raw constructor arguments and recursive values must instantiate
    the actual method telescope. Its resulting set is the parent motive. *)
(** The child conclusion applies its fixed motive to the displayed
    non-uniform parameters, indices, and structural argument. *)
Local Lemma child_result_motive_spine kn mib u s component canonical
    (canonical_def child : BasicAst.def sort term) idecl (uniform nonuniform methods : context) :
  gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical component = Some canonical_def ->
  nth_error (guard_block_skeleton mib).(ind_bodies) component = Some idecl ->
  get_params_sep (count_uniform_parameters kn (guard_block_skeleton mib))
    (guard_block_skeleton mib) u = (uniform, nonuniform) ->
  #|methods| = #|constructors (guard_block_skeleton mib)| ->
  nl (annotation_skeleton child.(dtype)) = nl (annotation_skeleton canonical_def.(dtype)) ->
  let inds := get_indices u idecl in
  let width := (#|nonuniform| + #|inds| + 1)%nat in
  let motive := (width + #|methods| + (#|mib.(ind_bodies)| - S component))%nat in
  ∑ spine, dconcl child.(dtype) = mkApps (tRel motive) spine ×
    map aa_arg spine =
      context_arguments nonuniform (S #|inds|) ++ context_arguments inds 1 ++ [tRel 0].
Proof.
  intros generated chosen at_idecl parameters method_count retained.
  cbn zeta.
  pose (skeleton := guard_block_skeleton mib).
  destruct (StructuralTelescope.generated_eliminator_structural_entry
    _ _ _ _ _ _ _ generated chosen)
    as (ind' & uniform' & nonuniform' & methods' & result &
      at_idecl' & parameters' & _ & method_count' & canonical_type & _ & _ &
      motive_result & applied & result_eq & _).
  fold skeleton in at_idecl', parameters', method_count', canonical_type, applied.
  fold skeleton in at_idecl, parameters, method_count.
  rw at_idecl in at_idecl'. injection at_idecl' as <-.
  rw parameters in parameters'. injection parameters' as <- <-.
  have methods_eq : #|methods'| = #|methods| by (rw method_count' method_count; reflexivity).
  have components_eq : #|skeleton.(ind_bodies)| = #|mib.(ind_bodies)|.
  { unfold skeleton. cbn [guard_block_skeleton ind_bodies]. apply length_map. }
  unfold make_pred in applied.
  destruct (BranchLayout.elim_apply_rel_spine _ _ _ _ applied)
    as [spine [body [arguments _]]].
  rw result_eq body in canonical_type.
  destruct (decompose_prod_decls child.(dtype) child.(dsort))
    as [[child_ctx child_result] child_sort] eqn:child_shape.
  destruct (StructuralTelescope.retained_method_telescope
    _ _ _ _ _ _ _ _ _ _ retained child_shape canonical_type) as [_ result_retained].
  destruct (BranchLayout.elim_method_application_retained_equal _ _ _ _
    result_retained eq_refl) as (actual & exposed & same_args).
  rw (dconcl_of_decompose_prod _ _ _ _ _ child_shape) exposed methods_eq components_eq.
  exists actual. split; [reflexivity|].
  assert (relative : Forall (fun t => exists j, t = tRel j)
    (context_arguments nonuniform (S #|get_indices u idecl|) ++
      context_arguments (get_indices u idecl) 1 ++ [tRel 0])).
  { apply List.Forall_app. split.
    - eapply Forall_impl; [eapply HypothesisTransport.context_arguments_rel_below|].
      intros t [j [-> _]]. now exists j.
    - apply List.Forall_app. split.
      + eapply Forall_impl; [eapply HypothesisTransport.context_arguments_rel_below|].
        intros t [j [-> _]]. now exists j.
      + constructor; [now exists 0|constructor]. }
  rw -(map_map aa_arg (fun t => nl (annotation_skeleton t)) spine) arguments in same_args.
  rw -(map_map aa_arg (fun t => nl (annotation_skeleton t)) actual) in same_args.
  exact (retained_motive_variable_arguments _ _ relative same_args).
Qed.

(** Read the child motive's arguments using the already decoded native
    input. Its explicit arguments are the very variables that the
    structural-domain decoder reads. *)
Local Lemma child_motive_arguments_from_decoded_input g v ty E tuple
    (uniform nonuniform indices : context) extra component nparams nuniform
    (input : Raw.Constructor.eliminator_input) spine :
  context_assumptions uniform = nuniform ->
  context_assumptions nonuniform = (nparams - nuniform)%nat ->
  map aa_arg spine =
    context_arguments nonuniform (S #|indices|) ++ context_arguments indices 1 ++ [tRel 0] ->
  let domain_args := context_arguments uniform (extra + #|nonuniform| + #|indices|) ++
    context_arguments nonuniform #|indices| ++ context_arguments indices 0 in
  Raw.Constructor.elim_decode_input g v ty E tuple component nparams nuniform domain_args ≡ input ->
  map (fun a => interp g v (denv g v ty E tuple) a.(aa_arg)) spine ≡
    (Raw.Constructor.elim_parameters input ++ Raw.Constructor.elim_indices input ++
      [Raw.Constructor.elim_scrutinee input]).
Proof.
  intros uniform_count varying_count arguments. cbn zeta.
  intros decoded.
  destruct (parent_result_arguments_are_decoded_coordinates g v ty E tuple uniform nonuniform
    indices extra component nparams nuniform uniform_count varying_count)
    as [parameters [index_values structure]].
  rw -(map_map aa_arg (interp g v (denv g v ty E tuple)) spine) arguments !map_app.
  refine (fequal2 (@List.app ZFSet) (trans parameters (fequal Raw.Constructor.elim_parameters decoded)) _).
  refine (fequal2 (@List.app ZFSet) (trans index_values (fequal Raw.Constructor.elim_indices decoded)) _).
  exact (fequal (fun value => [value]) (trans structure (fequal Raw.Constructor.elim_scrutinee decoded))).
Qed.

(** Rebuilding a child tuple keeps its fixed arguments and recovers
    exactly its non-uniform parameters, indices, and scrutinee. *)
Local Lemma rebuilt_component_coordinates {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) g v E kn mib u s canonical def entry component
    (input : Raw.Constructor.eliminator_input) fixed :
  let nuniform := count_uniform_parameters kn mib in
  let fixed_count := (nuniform + #|mib.(ind_bodies)| + #|constructors mib|)%nat in
  let tuple := (raw_recursive_call_tuple fixed input).2 in
  wf (gc := elim_guard_checker) Σ.1 ->
  lookup_env Σ.1 kn = Some (InductiveDecl mib) ->
  context_assumptions mib.(ind_params) = mib.(ind_npars) ->
  describes_eliminator_component kn mib u s canonical component def entry ->
  Raw.Constructor.elim_component input = component ->
  #|fixed| = fixed_count ->
  #|Raw.Constructor.elim_parameters input| ≡
    Nat.min (mib.(ind_npars) - nuniform)
      (#|Raw.Constructor.elim_parameters input| + #|Raw.Constructor.elim_indices input|) ->
  tuple ∈ dsetp_spine g v def.(dtype) E ->
  firstn fixed_count (Constructor.elim_tuple_arguments def.(dtype) tuple) ≡ fixed ∧
  Raw.Constructor.elim_decode_input g v def.(dtype) E tuple component mib.(ind_npars)
    nuniform entry.(component_arguments) ≡ input.
Proof.
  cbn zeta.
  intros wf_env block parameter_count described same_component fixed_length split fitted.
  pose (skeleton := guard_block_skeleton mib).
  pose (nuniform := count_uniform_parameters kn mib).
  pose (fixed_count := (nuniform + #|mib.(ind_bodies)| + #|constructors mib|)%nat).
  destruct described as (uniform & nonuniform & methods & prefix & na & sA & result &
    result_sort & _ & split_params & method_count & _ & _ & prefix_arguments &
    args_layout & telescope & _).
  have skel_components : #|skeleton.(ind_bodies)| = #|mib.(ind_bodies)|
    by (unfold skeleton; cbn [guard_block_skeleton ind_bodies]; apply length_map).
  have uniform_width := fst (Raw.Alignment.uniform_context_counts kn mib u uniform nonuniform
    parameter_count split_params).
  have projected : entry.(component_arguments) =
    firstn nuniform (context_arguments prefix 0) ++ skipn fixed_count (context_arguments prefix 0).
  { unfold fixed_count. rw -skel_components.
    eapply (StructuralTelescope.structural_arguments_drop_motives_and_methods kn u skeleton s);
      [exact uniform_width|exact method_count| |].
    - intro shift. specialize (prefix_arguments shift). now rw skel_components.
    - now rw skel_components. }
  destruct (Raw.Alignment.eliminator_input_from_telescope g v E Σ kn mib u s component
    entry.(component_idecl) def uniform nonuniform methods prefix na sA result result_sort
    entry.(component_arguments) wf_env block split_params method_count prefix_arguments
    args_layout telescope) as [prefix_arity _].
  destruct (Raw.decode_rebuilt_child_with_parameter_split g v def.(dtype) def.(dsort)
    E na sA (mkInd kn component) u entry.(component_arguments) prefix result result_sort
    nuniform fixed_count mib.(ind_npars) (context_assumptions entry.(component_idecl).(ind_indices))
    fixed (Raw.Constructor.elim_parameters input) (Raw.Constructor.elim_indices input)
    (Raw.Constructor.elim_scrutinee input) telescope projected prefix_arity
    ltac:(unfold fixed_count; lia) fixed_length split fitted) as [fixed_prefix decoded].
  split; [exact fixed_prefix|].
  refine (trans decoded _). destruct input; cbn in same_component |- *.
  now subst component.
Qed.

(** Read the actual motive arguments from the decoded child tuple. *)
Local Lemma selected_child_motive_coordinates {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) g v E kn mib u s canonical child entry component :
  let nuniform := count_uniform_parameters kn mib in
  let fixed_count := (nuniform + #|mib.(ind_bodies)| + #|constructors mib|)%nat in
  let width := S (#|(get_params_sep nuniform mib u).2| + #|get_indices u entry.(component_idecl)|) in
  wf (gc := elim_guard_checker) Σ.1 ->
  lookup_env Σ.1 kn = Some (InductiveDecl mib) ->
  context_assumptions mib.(ind_params) = mib.(ind_npars) ->
  gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  describes_eliminator_component kn mib u s canonical component child entry ->
  ∑ spine,
    dconcl child.(dtype) =
      mkApps (tRel (width + #|constructors mib| + (#|mib.(ind_bodies)| - S component))) spine ×
    Box (forall (input : Raw.Constructor.eliminator_input) fixed,
      Raw.Constructor.elim_component input = component ->
      let child_tuple := (raw_recursive_call_tuple fixed input).2 in
      #|fixed| = fixed_count ->
      #|Raw.Constructor.elim_parameters input| ≡
        Nat.min (mib.(ind_npars) - nuniform)
          (#|Raw.Constructor.elim_parameters input| + #|Raw.Constructor.elim_indices input|) ->
      child_tuple ∈ dsetp_spine g v child.(dtype) E ->
      let env := denv g v child.(dtype) E child_tuple in
      firstn fixed_count (Constructor.elim_tuple_arguments child.(dtype) child_tuple) ≡ fixed ∧
      map (fun a => interp g v env a.(aa_arg)) spine ≡
        (Raw.Constructor.elim_parameters input ++ Raw.Constructor.elim_indices input ++
          [Raw.Constructor.elim_scrutinee input])).
Proof.
  cbn zeta.
  intros wf_env block parameter_count generated described.
  pose (skeleton := guard_block_skeleton mib).
  rename component into j.
  pose (idecl := entry.(component_idecl)).
  pose (nuniform := count_uniform_parameters kn mib).
  pose (extra := (#|mib.(ind_bodies)| + #|constructors mib|)%nat).
  pose (fixed_count := (nuniform + #|mib.(ind_bodies)| + #|constructors mib|)%nat).
  fold nuniform fixed_count.
  pose proof described as child_layout.
  destruct described as (uniform & nonuniform & methods & prefix & na & sA & result &
    result_sort & component_at & split_params & method_count & method_length & prefix_length &
    prefix_arguments & args_layout & telescope & _ & _ & _ & canonical_def & canonical_at &
    retained_type & _).
  fold idecl in component_at, prefix_length, prefix_arguments, args_layout.
  fold skeleton in split_params, prefix_arguments, args_layout.
  pose (args := entry.(component_arguments)).
  fold args in args_layout, telescope.
  have skel_components : #|skeleton.(ind_bodies)| = #|mib.(ind_bodies)|
    by (unfold skeleton; cbn [guard_block_skeleton ind_bodies]; apply length_map).
  have skel_methods : #|constructors skeleton| = #|constructors mib|
    by (unfold skeleton; apply StructuralTelescope.constructors_skeleton_count).
  have uniform_count := Raw.Alignment.uniform_context_counts kn mib u uniform nonuniform
    parameter_count split_params.
  destruct uniform_count as [uniform_width parameters_width].
  have varying_width : context_assumptions nonuniform = mib.(ind_npars) - nuniform.
  { unfold nuniform. lia. }
  have skel_component_at : nth_error skeleton.(ind_bodies) j = Some (guard_inductive_skeleton idecl).
  { unfold skeleton. cbn [guard_block_skeleton ind_bodies].
    now rw nth_error_map component_at. }
  destruct (child_result_motive_spine kn mib u s j canonical canonical_def child
    (guard_inductive_skeleton idecl) uniform nonuniform methods
    generated canonical_at skel_component_at split_params ltac:(now rw skel_methods) retained_type)
    as [spine [result_shape result_arguments]].
  have nonuniform_width : #|nonuniform| = #|(get_params_sep nuniform mib u).2|.
  { destruct (get_params_sep nuniform mib u) as [U N] eqn:raw_split.
    unfold nuniform in raw_split. unfold skeleton in split_params.
    rw count_uniform_parameters_skeleton
      PCUICFixElimGuardEliminators.Regeneration.get_params_sep_skeleton raw_split in split_params.
    injection split_params as _ <-.
    apply PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_length. }
  have indices_width : #|get_indices u (guard_inductive_skeleton idecl)| = #|get_indices u idecl|.
  { rw PCUICFixElimGuardEliminators.Regeneration.get_indices_skeleton.
    apply PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_length. }
  exists spine. split.
  { unfold idecl in indices_width. rw -nonuniform_width -indices_width -method_length.
    replace (S (#|nonuniform| + #|get_indices u (guard_inductive_skeleton entry.(component_idecl))|))%nat
      with (#|nonuniform| + #|get_indices u (guard_inductive_skeleton idecl)| + 1)%nat by (unfold idecl; lia).
    exact result_shape. }
  constructor. intros input fixed same_component. cbn zeta.
  intros fixed_length split fitted.
  pose (child_tuple := (raw_recursive_call_tuple fixed input).2).
  fold child_tuple in fitted |- *.
  destruct (rebuilt_component_coordinates Σ g v E kn mib u s canonical child entry j
    input fixed wf_env block parameter_count child_layout same_component fixed_length split fitted)
    as [fixed_prefix decoded].
  split; [exact fixed_prefix|].
  apply (child_motive_arguments_from_decoded_input g v child.(dtype) E child_tuple
    uniform nonuniform (get_indices u (guard_inductive_skeleton idecl)) extra j
    mib.(ind_npars) nuniform input spine uniform_width varying_width result_arguments).
  change (Raw.Constructor.elim_decode_input g v child.(dtype) E child_tuple j mib.(ind_npars)
    nuniform (context_arguments uniform (extra + #|nonuniform| +
      #|get_indices u (guard_inductive_skeleton idecl)|) ++
      context_arguments nonuniform #|get_indices u (guard_inductive_skeleton idecl)| ++
      context_arguments (get_indices u (guard_inductive_skeleton idecl)) 0) ≡ input).
  unfold extra. rewrite -method_length -args_layout.
  exact decoded.
Qed.

(** Compare the first binder in application order and the declarations
    that remain after supplying that binder. *)
Local Lemma retained_method_telescope_binder
    (actual remaining : context) (actual_decl canonical : context_decl) :
  nlctx (recursive_skeleton_context (actual ++ [actual_decl])) =
    nlctx (recursive_skeleton_context (remaining ++ [canonical])) ->
  nlctx (recursive_skeleton_context [actual_decl]) =
    nlctx (recursive_skeleton_context [canonical]) ×
  nlctx (recursive_skeleton_context actual) =
    nlctx (recursive_skeleton_context remaining).
Proof.
  unfold nlctx, recursive_skeleton_context, map_context_su.
  rewrite !map_app.
  intro retained.
  apply app_inj_tail in retained as [rest binder].
  exact (f_equal (fun declaration => [declaration]) binder, rest).
Qed.


(** Each assumption domain is ready for interpretation when the earlier
    declarations have been supplied. The telescope is in application order. *)
Local Fixpoint method_telescope_headok g v (T : context) (E : nat -> ZFSet) : SProp :=
  match T with
  | [] => TrueS
  | d :: rest =>
    match d.(decl_body) with
    | Some value => method_telescope_headok g v rest (scons (interp g v E value) E)
    | None =>
      headok g v E d.(decl_type) ∧
      forall value, value ∈ interp g v E d.(decl_type) ->
        method_telescope_headok g v rest (scons value E)
    end
  end.

Local Lemma method_telescope_headok_of_type g v ty sd T result rs E :
  decompose_prod_decls ty sd = (T, result, rs) ->
  headok g v E ty -> method_telescope_headok g v (List.rev T) E.
Proof.
  induction ty in sd, T, result, rs, E |- *; cbn [decompose_prod_decls];
    try solve [intros [= <- <- <-] _; exact ttS].
  - destruct (decompose_prod_decls ty2 sB) as [[ctx out] sort] eqn:body.
    intros [= <- <- <-] [domain ready].
    rewrite List.rev_app_distr. cbn [List.rev app method_telescope_headok decl_body decl_type].
    split; [exact domain|]. intros value fits.
    exact (IHty2 _ _ _ _ _ body (sndS (ready value fits))).
  - destruct (decompose_prod_decls ty3 sd) as [[ctx out] sort] eqn:body.
    intros [= <- <- <-] ready.
    rewrite List.rev_app_distr. cbn [List.rev app method_telescope_headok decl_body decl_type].
    exact (IHty3 _ _ _ _ _ body ready).
Qed.


(** Drop the supplied declarations, using their values in the remaining
    telescope. Let declarations extend the environment without consuming
    an argument. *)
Local Lemma method_telescope_headok_suffix g v prefix suffix E args :
  method_telescope_headok g v (prefix ++ suffix) E ->
  tsat g v prefix E args ->
  method_telescope_headok g v suffix (tenv g v prefix E args).
Proof.
  induction prefix as [|decl prefix ih] in E, args |- *; [easy|].
  cbn [List.app method_telescope_headok tsat tenv].
  destruct decl.(decl_body) as [value|].
  - exact (ih _ args).
  - intros [_ ready] [fits rest].
    exact (ih _ (tl args) (ready _ fits) rest).
Qed.


Local Lemma method_telescope_unsnoc (actual : context) :
  (actual = []) + (∑ decl rest, actual = rest ++ [decl]).
Proof.
  destruct (snocP actual) as [|rest decl].
  - now left.
  - right. now exists decl, rest.
Qed.

(** The result of each generated method is a motive application. Every
    application in that spine produces a type, hence is informative. *)
Local Lemma generated_method_result_flags kn u mib s i k idecl ctor uniform nonuniform before
    ty :
  nth_error mib.(ind_bodies) i = Some idecl ->
  make_type_ctor kn u mib s i k ctor uniform nonuniform #|before|
    (before ++ make_pred_context kn u mib s uniform nonuniform ++ uniform) = Some ty ->
  forallb (fun a => negb (Sort.is_propositional a.(aa_scod)))
    (snd (decompose_app (dconcl ty.1))) = true.
Proof.
  intros component_at generated.
  destruct (BodyTyping.MethodApplications.make_type_ctor_data
    _ _ _ _ _ _ _ _ _ _ _ _ generated)
    as (fields & positions & _ & result & made & shape).
  cbn zeta in *.
  pose (nonuniform' := lift_context (#|mib.(ind_bodies)| + #|before|) 0 nonuniform).
  pose (prefix := fields ++ nonuniform' ++ before).
  assert (prefix_size : #|prefix| = (#|fields| + #|nonuniform| + #|before|)%nat).
  { unfold prefix, nonuniform'. rw !length_app lift_context_length. lia. }
  fold nonuniform' in made, shape.
  have context_eq :
    fields ++ nonuniform' ++ (before ++ make_pred_context kn u mib s uniform nonuniform ++ uniform) =
    prefix ++ make_pred_context kn u mib s uniform nonuniform ++ uniform.
  { unfold prefix. now rw -!app_assoc. }
  rw context_eq in made.
  rw -prefix_size in made.
  pose proof (BodyTyping.Instantiation.make_pred_spine _ _ _ _ _ _ _ _ _ _ _ _ _ component_at made)
    as applied.
  have result_is_app := make_pred_isApp _ _ _ _ _ _ made.
  rewrite shape. cbn [close_prods fst].
  pose proof (BodyTyping.Instantiation.decompose_closed_spine (fields ++ nonuniform') s _ result_is_app) as decomposed.
  rw (dconcl_of_decompose_prod _ _ _ _ _ decomposed) applied decompose_app_mkApps //.
  cbn [snd]. unfold app_spine. apply informative_app_spine_tel.
  destruct s; reflexivity.
Qed.

(** Compare the projected arguments and application flags of a method's
    actual result with those of the generated annotated method. *)
Local Lemma projected_method_result_views v head raw_head head_position raw_position spine raw_spine :
  model_sort_view head = model_sort_view raw_head ->
  head = mkApps (tRel head_position) spine ->
  raw_head = mkApps (tRel raw_position) raw_spine ->
  forallb (fun a => negb (Sort.is_propositional a.(aa_scod))) raw_spine = true ->
  forallb (fun a => negb (Sort.is_propositional a.(aa_scod))) spine = true /\
  map (fun a => SortView.model_view v a.(aa_arg)) spine =
  map (fun a => SortView.model_view v a.(aa_arg)) raw_spine.
Proof.
  intros projected -> -> raw_flags.
  split.
  - have actual := projected_motive_application_flags (mkApps (tRel head_position) spine).
    rw projected projected_motive_application_flags !decompose_app_mkApps //= raw_flags in actual.
    exact (eq_sym actual).
  - have args := equal_application_argument_sort_views _ _ _ _ projected.
    change (map (fun a => model_sort_view a.(aa_arg)) spine =
      map (fun a => model_sort_view a.(aa_arg)) raw_spine) in args.
    pose proof (f_equal (map (SortView.model_view v)) args) as evaluated.
    rw !map_map in evaluated.
    have evaluate annot : SortView.model_view v (model_sort_view annot.(aa_arg)) =
      SortView.model_view v annot.(aa_arg).
    { apply SortView.model_view_of_sort_view. }
    now rw (map_ext _ _ spine evaluate) (map_ext _ _ raw_spine evaluate) in evaluated.
Qed.

Local Lemma checked_raw_method_operands kn mib u i k ctor
    raw_uniform raw_nonuniform skel_uniform skel_nonuniform
    (annotated_fields method_fields : context) annotated_positions positions
    previous rank (annotated_spine : list app_annot) :
  recursive_skeleton_context (subst_instance u raw_uniform) = recursive_skeleton_context skel_uniform ->
  recursive_skeleton_context (subst_instance u raw_nonuniform) = recursive_skeleton_context skel_nonuniform ->
  #|annotated_fields| = #|method_fields| ->
  #|skel_nonuniform| = #|raw_nonuniform| ->
  previous = rank ->
  annotated_positions = positions ->
  let extra := (#|mib.(ind_bodies)| + previous)%nat in
  let params := context_arguments (subst_instance u raw_uniform)
      (#|annotated_fields| + #|subst_instance u raw_nonuniform| + extra) ++
    context_arguments (subst_instance u raw_nonuniform) #|annotated_fields| in
  let values := List.rev (flat_map (fun di =>
    match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end)
    (combine (get_args u ctor).1 annotated_positions)) in
  let node := tConstruct (mkInd kn i) k u (params ++ values) in
  let indices' := map (fun t => relocate_fields annotated_positions #|annotated_fields|
    (lift extra (#|(get_args u ctor).1| + #|subst_instance u raw_nonuniform|) t)) (get_args u ctor).2 in
  map aa_arg annotated_spine =
    context_arguments (subst_instance u raw_nonuniform) #|annotated_fields| ++ indices' ++ [node] ->
  let extra := (#|mib.(ind_bodies)| + rank)%nat in
  let fields := List.rev (flat_map (fun di =>
    match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end)
    (combine (get_args u (guard_constructor_skeleton ctor)).1 positions)) in
  let nonuniform_terms := context_arguments skel_nonuniform #|method_fields| in
  let params := context_arguments skel_uniform
    (#|method_fields| + #|skel_nonuniform| + extra) ++ nonuniform_terms in
  let native_indices := map (fun arg => relocate_fields positions #|method_fields|
    (lift extra (#|ctor.(cstr_args)| + #|skel_nonuniform|) (subst_instance u arg))) ctor.(cstr_indices) in
  map aa_arg annotated_spine =
    nonuniform_terms ++ native_indices ++ [tConstruct (mkInd kn i) k u (params ++ fields)].
Proof.
  intros annotated_uniform_eq annotated_nonuniform_eq fields_width skel_varying_width rank_eq positions_eq.
  cbn zeta. intros operands.
  have uniform_terms n := PCUICFixElimGuardEliminators.Regeneration.same_skeleton_context_arguments
    _ _ n annotated_uniform_eq.
  have nonuniform_terms n := PCUICFixElimGuardEliminators.Regeneration.same_skeleton_context_arguments
    _ _ n annotated_nonuniform_eq.
  have field_arguments := PCUICFixElimGuardEliminators.Regeneration.constructor_argument_values_skeleton
    (get_args u ctor).1 (get_args u (guard_constructor_skeleton ctor)).1 positions
    ltac:(now rw PCUICFixElimGuardEliminators.Regeneration.get_args_skeleton /=
          PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_idempotent).
  change (get_args u ctor).2 with (map (subst_instance u) ctor.(cstr_indices)) in operands.
  rewrite positions_eq fields_width subst_instance_length in operands.
  rewrite !uniform_terms !nonuniform_terms field_arguments in operands.
  rewrite rank_eq in operands.
  have raw_width : #|(get_args u ctor).1| = #|ctor.(cstr_args)|.
  { unfold get_args. cbn [fst]. apply subst_instance_length. }
  rw map_map in operands.
  now rw skel_varying_width -raw_width.
Qed.

Local Lemma accepted_method_application_telescope_fit {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) (Γ : context) (g : genv) (v : valuation)
    (E : nat -> ZFSet) (mfix : mfixpoint) (i : nat)
    (def : BasicAst.def sort term)
    (kn : kername) (mib : mutual_inductive_body)
    (idecl : one_inductive_body) (u : Instance.t) (s : sort)
    (canonical : mfixpoint) (canonical_def : BasicAst.def sort term)
    (Δ : context) (ci : case_info) (p : predicate term) (scrutinee : term)
    (branches : list (branch term))
     (tuple : ZFSet) (ctor : constructor_body) (k : nat) (actual : branch term)
    (descriptor : eliminator_branch) (params indices field_values : list ZFSet)
    (decoded_scrutinee : ZFSet) :
  wf (gc := elim_guard_checker) Σ.1 ->
  Graph.fix_prems (gc := elim_guard_checker) Σ g Γ mfix ->
  genv_ok g ->
  Raw.Constructor.Pos.inductive_environment Raw.Constructor.Pure.current_inductive_operations Σ.1 g ->
  satisfies v (global_ext_constraints Σ) ->
  sat_ctx g v E Γ ->
  nth_error mfix i = Some def ->
  declared_inductive Σ.1 (mkInd kn i) mib idecl ->
  PCUICEliminators.gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton canonical_def.(dtype)) ->
  nl (annotation_skeleton def.(dbody)) = nl (annotation_skeleton canonical_def.(dbody)) ->
  elim_body_prefix def.(dbody) Δ (tCase ci p scrutinee branches) ->
  ci.(ci_ind) = mkInd kn i ->
  p.(puinst) = u ->
  tuple ∈ dsetp_spine g v def.(dtype) E ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  parent_constructor_coordinates g v E kn mib def i tuple params indices decoded_scrutinee ->
  ctor_fits g (subst_instance_valuation u v) mib idecl params indices k field_values ->
  decoded_scrutinee ≡ ctor_val idecl k field_values ->
  tsat g (subst_instance_valuation u v) (ptel mib) junk params ->
  nth_error branches k = Some actual ->
  describes_constructor_branch kn mib u i def idecl k ctor descriptor ->
  let fixed_count := (count_uniform_parameters kn mib + #|mib.(ind_bodies)| +
    #|PCUICEliminators.constructors mib|)%nat in
  let fixed := firstn fixed_count (Constructor.elim_tuple_arguments def.(dtype) tuple) in
  let call_tuple := raw_recursive_call_tuple fixed in
  let raw_fields := field_values in
  let graph_opened := Entry.elim_entry_environment g v def.(dbody)
    (ctx_env #|mfix| [] E) tuple in
  let target j args := interp g v (denv g v (fdty mfix j) E args) (dconcl (fdty mfix j)) in
  let reads := raw_constructor_reads g v u kn mib ctor params raw_fields descriptor in
  (forall input, reads input ->
      let child := call_tuple input in
      if child.1 <? #|mfix| then child.2 ∈ dsetp_spine g v (fdty mfix child.1) E else FalseS) ->
  forall recur : nat * ZFSet -> ZFSet,
      (forall input, reads input -> recur (call_tuple input) ∈ target (call_tuple input).1 (call_tuple input).2) ->
      forall q decl,
        descriptor.(elim_method_position) = (#|actual.(bcontext)| + q)%nat ->
        nth_error (fst (fst (decompose_prod_decls def.(dtype) def.(dsort)))) q = Some decl ->
        decl.(decl_body) = None ->
        let method_env := fun j => denv g v def.(dtype) E tuple (S q + j) in
        let method_args := native_method_arguments g v u kn mib ctor params raw_fields s
          graph_opened descriptor (fun input => recur (call_tuple input)) in
        let '(telescope, _, _) := decompose_prod_decls decl.(decl_type) decl.(decl_sort) in
        #|method_args| = context_assumptions telescope ×
        Box (enc method_args ∈ dsetp_spine g v decl.(decl_type) method_env ∧
          interp g v (denv g v decl.(decl_type) method_env (enc method_args))
            (dconcl decl.(decl_type)) ≡ target i tuple).
Proof.
  intros wf_env premises coherent environment valuation local chosen declared
    generated canonical_at retained_type retained_body opened same_ind same_instance
    tuple_fit at_ctor coordinates fits encoded parameter_fit at_branch described.
  cbn zeta.
  intros valid recur typed_reads q decl position found assumption.
  destruct (accepted_method_declaration_layout kn mib u s i def idecl k ctor descriptor
    canonical canonical_def Δ ci p scrutinee branches actual q decl (proj2 declared) at_ctor
    generated canonical_at retained_type retained_body opened at_branch described position found)
    as (skel_uniform & skel_nonuniform & methods & canonical_decl & skel_split & methods_made &
      canonical_method_at & method_position & retained_method & method_arity).
  pose (skeleton := guard_block_skeleton mib).
  pose (previous := (constructor_offset skeleton i + k)%nat).
  pose (slot := (#|constructors skeleton| - S previous)%nat).
  have constructor_at :
    nth_error (constructors skeleton) previous =
      Some (i, k, guard_constructor_skeleton ctor).
  { unfold previous. apply (constructors_nth _ _ (guard_inductive_skeleton idecl)).
    - unfold skeleton. cbn [guard_block_skeleton ind_bodies].
      now rw nth_error_map (proj2 declared).
    - cbn [guard_inductive_skeleton ind_ctors]. now rw nth_error_map at_ctor. }
  destruct (BodyTyping.Contexts.make_ctor_context_lookup kn u skeleton s skel_uniform skel_nonuniform
    (make_pred_context kn u skeleton s skel_uniform skel_nonuniform)
    (constructors skeleton) 0 [] methods previous i k _ eq_refl methods_made constructor_at)
    as (before & after & canonical_type & methods_split & before_count & after_count & method_made).
  change (nth_error methods slot = Some canonical_decl) in canonical_method_at.
  change (#|after| = slot) in after_count.
  rewrite -after_count methods_split
    (nth_error_app_ge after _ #|after| (Nat.le_refl _)) Nat.sub_diag /= in canonical_method_at.
  injection canonical_method_at as <-.
  destruct (generated_method_result_coordinates _ _ _ _ _ _ _ _ _ _ _ _ method_made)
    as (method_fields & positions & canonical_spine & field_walk & method_shape & method_arguments).
  destruct (decompose_prod_decls decl.(decl_type) decl.(decl_sort))
    as [[method_ctx method_result] method_sort] eqn:actual_method_shape.
  destruct (StructuralTelescope.retained_method_telescope
    _ _ _ _ _ _ _ _ _ _ retained_method actual_method_shape method_shape)
    as [retained_method_ctx retained_method_result].
  have block_at := declared_minductive_to_gen (wfΣ := wf_env) (proj1 declared).
  have parameter_count : context_assumptions mib.(ind_params) = mib.(ind_npars).
  { destruct (lookup_on_global_env wf_env block_at) as [earlier [_ [_ formed]]].
    exact (onNpars formed). }
  destruct (get_params_sep_from_raw_partition kn mib u parameter_count)
    as (raw_uniform & raw_nonuniform & raw_partition & raw_uniform_count & raw_split).
  have skel_nonuniform_eq : skel_nonuniform = recursive_skeleton_context (subst_instance u raw_nonuniform).
  { unfold skeleton in skel_split.
    rw count_uniform_parameters_skeleton
      PCUICFixElimGuardEliminators.Regeneration.get_params_sep_skeleton raw_split in skel_split.
    now injection skel_split. }
  have skel_components : #|skeleton.(ind_bodies)| = #|mib.(ind_bodies)|.
  { unfold skeleton. cbn [guard_block_skeleton ind_bodies]. apply length_map. }
  have rank_eq : previous = (constructor_offset mib i + k)%nat.
  { unfold previous, constructor_offset, skeleton.
    cbn [guard_block_skeleton ind_bodies]. rewrite firstn_map.
    have ranks bodies n :
      fold_left (fun rank body => (rank + #|body.(ind_ctors)|)%nat)
        (map guard_inductive_skeleton bodies) n =
      fold_left (fun rank body => (rank + #|body.(ind_ctors)|)%nat) bodies n.
    { induction bodies as [|body bodies IH] in n |- *; [reflexivity|].
      cbn [map fold_left guard_inductive_skeleton ind_ctors].
      now rewrite length_map IH. }
    now rewrite ranks. }
  pose (extra := (#|mib.(ind_bodies)| + (constructor_offset mib i + k))%nat).
  pose (actual_nonuniform := skipn (#|method_ctx| - #|raw_nonuniform|) method_ctx).
  have prefix_retained :
    nlctx (recursive_skeleton_context actual_nonuniform) =
    nlctx (recursive_skeleton_context (lift_context extra 0 (subst_instance u raw_nonuniform))).
  { unfold actual_nonuniform. rewrite -(subst_instance_length u raw_nonuniform).
    apply (retained_method_parameter_prefix _ method_fields).
    cbn zeta in retained_method_ctx.
    rewrite skel_components rank_eq skel_nonuniform_eq in retained_method_ctx.
    exact retained_method_ctx. }
  destruct (Graph.fix_prems_component_typing _ _ _ _ _ _ premises chosen) as [typed_decl typed_body].
  pose proof (accepted_eliminator_sort_agreement Σ Γ mfix i def kn mib idecl u s
    canonical canonical_def Δ ci p scrutinee branches wf_env premises.2.1 typed_decl typed_body
    chosen declared generated canonical_at retained_type retained_body opened same_ind same_instance)
    as annotation_views.
  destruct (decompose_prod_decls def.(dtype) def.(dsort))
    as [[parent_ctx parent_result] parent_sort] eqn:parent_shape.
  destruct annotation_views as (_ & _ & _ & entry_views & fixed_views & callee_views & motive_flags & _ & _).
  pose proof (fun pos spine => motive_flags i def pos spine chosen) as parent_flags.
  have found_annotation : nth_error (decompose_prod_decls def.(dtype) def.(dsort)).1.1 q = Some decl.
  { rewrite parent_shape. exact found. }
  have native_varying_count :
    context_assumptions raw_nonuniform = (mib.(ind_npars) - count_uniform_parameters kn mib)%nat.
  { rw raw_partition context_assumptions_app raw_uniform_count in parameter_count. lia. }
  have skel_varying_width : #|skel_nonuniform| = #|raw_nonuniform|.
  { now rw skel_nonuniform_eq PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_length
      subst_instance_length. }
  have skel_index_width :
    #|get_indices u (guard_inductive_skeleton idecl)| = #|idecl.(ind_indices)|.
  { rw PCUICFixElimGuardEliminators.Regeneration.get_indices_skeleton
      PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_length.
    unfold get_indices. apply subst_instance_length. }
  have skel_methods : #|constructors skeleton| = #|constructors mib|.
  { unfold skeleton. apply StructuralTelescope.constructors_skeleton_count. }
  have previous_bound : previous < #|constructors mib|
    by (rw -skel_methods; exact (nth_error_Some_length constructor_at)).
  have method_q : q = (S (#|idecl.(ind_indices)| + #|raw_nonuniform|) +
    (#|constructors mib| - S previous))%nat.
  { rw make_return_context_length skel_index_width skel_varying_width in method_position.
    change (q = (S (#|idecl.(ind_indices)| + #|raw_nonuniform|) + slot)%nat) in method_position.
    unfold slot in method_position. now rw skel_methods in method_position. }
  have [argument_views [prefix_views [method_result_views selected_ih_views]]] :
    (forall field_position method_slot (raw_field actual_arg : context_decl),
      nth_error ctor.(cstr_args) field_position = Some raw_field ->
      nth_error method_ctx method_slot = Some actual_arg ->
      nth_error positions field_position = Some method_slot ->
      let recorded := map (fun p => (p - S method_slot)%nat) (skipn (S field_position) positions) in
      let processed := (#|method_fields| - S method_slot)%nat in
      SortView.decl_model_view v actual_arg =
      SortView.decl_model_view v
        (map_decl (relocate_fields recorded processed)
          (map_decl (lift extra ((#|ctor.(cstr_args)| - S field_position) + #|raw_nonuniform|))
            (subst_instance u raw_field)))) ×
    (map (SortView.decl_model_view v)
      (List.rev (lift_context extra 0 (subst_instance u raw_nonuniform))) =
     map (SortView.decl_model_view v) (List.rev actual_nonuniform)) ×
    (forall result_position result_spine,
      dconcl decl.(decl_type) = mkApps (tRel result_position) result_spine ->
      let fields := List.rev (flat_map (fun di =>
        match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end)
        (combine (get_args u (guard_constructor_skeleton ctor)).1 positions)) in
      let nonuniform_terms := context_arguments skel_nonuniform #|method_fields| in
      let params := context_arguments skel_uniform
        (#|method_fields| + #|skel_nonuniform| + extra) ++ nonuniform_terms in
      let native_indices := map (fun arg => relocate_fields positions #|method_fields|
        (lift extra (#|ctor.(cstr_args)| + #|skel_nonuniform|) (subst_instance u arg))) ctor.(cstr_indices) in
      forallb (fun a => negb (Sort.is_propositional a.(aa_scod))) result_spine = true /\
      map (fun a => SortView.model_view v a.(aa_arg)) result_spine =
      map (SortView.model_view v)
        (nonuniform_terms ++ native_indices ++ [tConstruct (mkInd kn i) k u (params ++ fields)])) ×
    (forall field_position method_slot (raw_field actual_ih : context_decl),
      nth_error ctor.(cstr_args) field_position = Some raw_field ->
      nth_error method_ctx (Nat.pred method_slot) = Some actual_ih ->
      nth_error positions field_position = Some method_slot ->
      raw_field.(decl_body) = None ->
      recursive_field kn raw_field = 1 ->
      let recorded := map (fun p => (p - S method_slot)%nat) (skipn (S field_position) positions) in
      let processed := (#|method_fields| - S method_slot)%nat in
      let raw_argument := map_decl (relocate_fields recorded processed)
        (map_decl (lift extra ((#|ctor.(cstr_args)| - S field_position) + #|raw_nonuniform|))
          (subst_instance u raw_field)) in
      ∑ older annotated_before raw_ih,
        #|older| = processed ×
        #|annotated_before| = previous ×
        make_rec_call_hyp kn mib s (count_uniform_parameters kn mib)
          (raw_argument :: older ++ lift_context extra 0 (subst_instance u raw_nonuniform) ++
            annotated_before ++ make_pred_context kn u mib s
              (subst_instance u raw_uniform) (subst_instance u raw_nonuniform) ++
            subst_instance u raw_uniform)
          (#|raw_nonuniform| + previous + S processed) 0
          (lift0 1 raw_argument.(decl_type)) raw_argument.(decl_sort) = Some (Some raw_ih) ×
        model_sort_view actual_ih.(decl_type) = model_sort_view raw_ih.1).
  {
    destruct (accepted_component_annotations_at_generated_sort Σ Γ mfix i def kn mib idecl u s
      canonical canonical_def wf_env premises.2.1 chosen declared generated canonical_at
      retained_type retained_body)
      as (_ & annotated_block & annotated_def & annotated_generation & _ & annotated_at &
        [annotated_projection _] & _).
    destruct (StructuralTelescope.generated_eliminator_structural_entry _ _ _ _ _ _ _
      annotated_generation annotated_at)
      as (annotated_component & annotated_uniform & annotated_nonuniform & annotated_methods &
        annotated_result & annotated_component_at & annotated_split & _ & annotated_count &
        annotated_dtype & _ & annotated_methods_made & _).
    rw (proj2 declared) in annotated_component_at. injection annotated_component_at as <-.
    rw raw_split in annotated_split. injection annotated_split as <- <-.
    have annotated_ctor_at :
      nth_error (constructors mib) previous = Some (i, k, ctor).
    { rw rank_eq. exact (constructors_nth mib i idecl k ctor (proj2 declared) at_ctor). }
    destruct (BodyTyping.Contexts.make_ctor_context_lookup kn u mib s
      (subst_instance u raw_uniform) (subst_instance u raw_nonuniform)
      (make_pred_context kn u mib s (subst_instance u raw_uniform) (subst_instance u raw_nonuniform))
      (constructors mib) 0 [] annotated_methods previous i k ctor eq_refl
      annotated_methods_made annotated_ctor_at)
      as (annotated_before & annotated_after & annotated_method_type & annotated_methods_split &
        annotated_before_count & annotated_after_count & annotated_method_made).
    cbn [Nat.add] in annotated_method_made.
    have annotated_uniform_eq :
      recursive_skeleton_context (subst_instance u raw_uniform) =
      recursive_skeleton_context skel_uniform.
    { unfold skeleton in skel_split.
      rw count_uniform_parameters_skeleton
        PCUICFixElimGuardEliminators.Regeneration.get_params_sep_skeleton raw_split in skel_split.
      injection skel_split as uniform_match _.
      now rw -uniform_match
        PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_idempotent. }
    have annotated_nonuniform_eq :
      recursive_skeleton_context (subst_instance u raw_nonuniform) =
      recursive_skeleton_context skel_nonuniform
      by rw skel_nonuniform_eq PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_idempotent.
    pose proof (PCUICFixElimGuardEliminators.Regeneration.make_pred_context_skeleton
      kn u mib s _ _ _ _ annotated_uniform_eq annotated_nonuniform_eq) as annotated_preds_eq.
    have annotated_methods_eq :
      recursive_skeleton_context annotated_methods = recursive_skeleton_context methods.
    { destruct (PCUICFixElimGuardEliminators.Regeneration.make_ctor_context_skeleton
        kn u mib s _ _ _ _ _ _ _ 0 [] [] annotated_methods annotated_uniform_eq annotated_nonuniform_eq
        annotated_preds_eq eq_refl annotated_methods_made)
        as [erased_methods [erased_methods_made annotated_methods_eq]].
      rw -PCUICFixElimGuardEliminators.Regeneration.constructors_skeleton in erased_methods_made.
      fold skeleton in erased_methods_made.
      rw methods_made in erased_methods_made.
      now injection erased_methods_made as <-. }
    have equal_after : #|annotated_after| = #|after|.
    { rw annotated_after_count after_count. unfold slot. now rw skel_methods. }
    have annotated_before_eq :
      recursive_skeleton_context annotated_before = recursive_skeleton_context before.
    { pose proof (f_equal (skipn (S #|after|)) annotated_methods_eq) as suffix.
      rw annotated_methods_split methods_split
        !PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_app
        !PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_cons in suffix.
      rw !skipn_app !PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_length
        equal_after in suffix.
      rw (skipn_all2 (n := S #|after|) (recursive_skeleton_context annotated_after)
        ltac:(rewrite PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_length equal_after; lia))
        (skipn_all2 (n := S #|after|) (recursive_skeleton_context after)
        ltac:(rewrite PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_length; lia)) in suffix.
      replace (S #|after| - #|after|)%nat with 1%nat in suffix by lia.
      exact suffix. }
    have annotated_outer_eq :
      recursive_skeleton_context
        (annotated_before ++ make_pred_context kn u mib s (subst_instance u raw_uniform)
          (subst_instance u raw_nonuniform) ++ subst_instance u raw_uniform) =
      recursive_skeleton_context
        (before ++ make_pred_context kn u skeleton s skel_uniform skel_nonuniform ++ skel_uniform).
    { now rw !PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_app
        annotated_before_eq annotated_preds_eq annotated_uniform_eq. }
    pose (annotated_method := vass (mkBindAnn (nNamed ctor.(cstr_name)) (relevance_of_sort s))
      annotated_method_type.2 annotated_method_type.1).
    have annotated_method_at :
      nth_error (decompose_prod_decls annotated_def.(dtype) annotated_def.(dsort)).1.1 q =
        Some annotated_method.
    { rw annotated_dtype. cbn [fst snd].
      set (return_ctx := make_return_context kn u i idecl
        (subst_instance u raw_uniform) (subst_instance u raw_nonuniform)
        (#|mib.(ind_bodies)| + #|annotated_methods|)).
      have size : q = (#|return_ctx| + #|annotated_after|)%nat.
      { unfold return_ctx. rw make_return_context_length subst_instance_length /get_indices
          subst_instance_length annotated_after_count. exact method_q. }
      rw size (nth_error_app_ge return_ctx _ _ (Nat.le_add_r _ _)).
      replace (#|return_ctx| + #|annotated_after| - #|return_ctx|)%nat with #|annotated_after| by lia.
      unfold GenerationLayout.body_outer.
      rw annotated_methods_split -!app_assoc.
      rw (nth_error_app_ge annotated_after _ #|annotated_after| (Nat.le_refl _)) Nat.sub_diag.
      reflexivity. }
    have projected_method :
      model_sort_view decl.(decl_type) = model_sort_view annotated_method.(decl_type).
    { eapply SortView.selected_method_model_sort_view;
        [exact annotated_projection|exact parent_shape|exact annotated_dtype|exact found| |reflexivity].
      now rw annotated_dtype in annotated_method_at. }
    destruct (generated_method_result_coordinates _ _ _ _ _ _ _ _ _ _ _ _ annotated_method_made)
      as (annotated_fields & annotated_positions & annotated_spine &
        annotated_walk & annotated_method_shape & annotated_operands).
    have matched_fields := matched_method_cursor_positions kn u mib s previous ctor
      _ _ _ _ _ _ _ _ _ _ annotated_uniform_eq annotated_nonuniform_eq annotated_outer_eq annotated_walk.
    rw -skel_components in matched_fields.
    destruct (matched_fields method_fields positions field_walk) as [fields_skeleton positions_eq].
    have fields_width := PCUICFixElimGuardEliminators.Regeneration.same_skeleton_context_length
      _ _ fields_skeleton.
    destruct (SortView.equal_model_sort_view_telescope v _ _ _ _ _ _ _ _ _ _
      projected_method actual_method_shape annotated_method_shape)
      as [projected_arguments [projected_result projected_binders]].
    split; [|split; [|split]].
    - intros field_position method_slot raw_field actual_arg field_at arg_at slot_at.
      have raw_slot := slot_at. rw -positions_eq in raw_slot.
      destruct (generated_raw_method_argument _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        annotated_walk field_at raw_slot) as [bound raw_argument].
      cbn zeta in raw_argument |- *. rw positions_eq fields_width subst_instance_length in raw_argument.
      have raw_argument_at : nth_error
        (annotated_fields ++ lift_context ((#|mib.(ind_bodies)| + previous)%nat) 0
          (subst_instance u raw_nonuniform)) method_slot =
          Some (map_decl (relocate_fields
            (map (fun p => (p - S method_slot)%nat) (skipn (S field_position) positions))
            (#|method_fields| - S method_slot))
            (map_decl (lift extra ((#|ctor.(cstr_args)| - S field_position) + #|raw_nonuniform|))
              (subst_instance u raw_field))).
      { rw (List.nth_error_app1 (n := method_slot) annotated_fields _ bound) raw_argument.
        unfold extra. now rw rank_eq. }
      pose proof (f_equal (fun ctx => nth_error ctx method_slot) projected_arguments) as selected_argument.
      rw !nth_error_map arg_at raw_argument_at in selected_argument. now injection selected_argument.
    - have telescope_width := f_equal (@length (term + term)) projected_arguments.
      rw !length_map length_app lift_context_length subst_instance_length in telescope_width.
      have cut : (#|method_ctx| - #|raw_nonuniform|)%nat = #|annotated_fields| by lia.
      unfold actual_nonuniform.
      rw cut (map_rev (SortView.decl_model_view v)
        (lift_context extra 0 (subst_instance u raw_nonuniform)))
        (map_rev (SortView.decl_model_view v) (skipn #|annotated_fields| method_ctx))
        -skipn_map projected_arguments skipn_map skipn_all_app.
      unfold extra. now rw rank_eq.
    - intros result_position result_spine result_body.
      cbn [Nat.add] in annotated_before_count.
      have raw_at_depth := annotated_method_made.
      rw -annotated_before_count in raw_at_depth.
      have raw_flags := generated_method_result_flags kn u mib s i k idecl ctor
        (subst_instance u raw_uniform) (subst_instance u raw_nonuniform)
        annotated_before annotated_method_type (proj2 declared) raw_at_depth.
      pose proof (dconcl_of_decompose_prod _ _ _ _ _ annotated_method_shape)
        as annotated_result_shape.
      rw annotated_result_shape decompose_app_mkApps //= in raw_flags.
      pose proof (dconcl_of_decompose_prod _ _ _ _ _ actual_method_shape) as actual_result_shape.
      rw -actual_result_shape -annotated_result_shape in projected_result.
      destruct (projected_method_result_views v _ _ _ _ _ _
        projected_result result_body annotated_result_shape raw_flags) as [flags views].
      split; [exact flags|].
      have operands := checked_raw_method_operands kn mib u i k ctor _ _ _ _ _ _ _ _ _ _
        annotated_spine annotated_uniform_eq annotated_nonuniform_eq fields_width skel_varying_width
        rank_eq positions_eq annotated_operands.
      now rw -(map_map aa_arg (SortView.model_view v) annotated_spine) operands in views.
    - intros field_position method_slot raw_field actual_ih field_at ih_at slot_at native_assumption recursive.
      have raw_slot := slot_at. rw -positions_eq in raw_slot.
      destruct (generated_raw_method_hypothesis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        annotated_walk field_at raw_slot native_assumption recursive)
        as [bound raw_annotations].
      cbn zeta in raw_annotations |- *.
      destruct raw_annotations as (raw_ih & raw_made & rank_positive & at_raw_ih).
      pose (older := skipn (S method_slot) annotated_fields).
      have older_width : #|older| = (#|method_fields| - S method_slot)%nat.
      { unfold older. now rw length_skipn fields_width. }
      exists older, annotated_before, raw_ih.
      split; [exact older_width|].
      split; [exact annotated_before_count|].
      split.
      + fold older in raw_made. rw positions_eq older_width !subst_instance_length
          context_arguments_length context_assumptions_subst_instance raw_uniform_count in raw_made.
        unfold extra. rw rank_eq in raw_made |- *. cbn [app] in raw_made |- *.
        exact raw_made.
      + eapply SortView.selected_assumption_model_sort_view with
          (raw_decl := vass (mkBindAnn nAnon (relevance_of_sort s)) raw_ih.2 raw_ih.1).
        * exact projected_binders.
        * exact ih_at.
        * rw (List.nth_error_app1 (n := Nat.pred method_slot)
              annotated_fields _ ltac:(lia)).
          exact at_raw_ih.
        * reflexivity.
  }
  destruct (accepted_case_block_layout Σ Γ mfix i def kn mib idecl u Δ ci p scrutinee branches
    wf_env premises.2.1 chosen declared opened same_ind same_instance)
    as (checked_sort & checked_canonical & checked_generated & block_size & components).
  destruct (components i def chosen) as [parent_entry entry_layout].
  have entry_component : parent_entry.(component_idecl) = idecl.
  { pose proof entry_layout as layout_at.
    destruct layout_at as (_ & _ & _ & _ & _ & _ & _ & _ & at_component & _).
    rw (proj2 declared) in at_component. now injection at_component. }
  have canonical_size : #|canonical| = #|mfix|.
  { rw (generated_block_component_count _ _ _ _ _ generated) block_size. exact skel_components. }
  have retained_entry :
    retained_entry_definitions (List.rev Δ) =
    retained_entry_definitions (List.rev (lift_context #|mfix| 0 parent_ctx)).
  { unfold retained_entry_definitions. rw -canonical_size.
    eapply CanonicalEntryOpening.accepted_entry_retained_let_values; eassumption. }
  have model_entry := entry_views v _ _ _ valuation eq_refl retained_entry.
  have entry_sorts : forall T result rs,
    decompose_prod_decls def.(dtype) def.(dsort) = (T, result, rs) ->
    entry_definition_views v (List.rev Δ) =
      entry_definition_views v (List.rev (lift_context #|mfix| 0 T)).
  { intros T result rs type_view. rw parent_shape in type_view.
    injection type_view as <- <- <-. exact model_entry. }
  have relocated_sorts U N T result rs split type_view :=
    (callee_views v i def idecl U N T result rs valuation chosen (proj2 declared) split type_view).1.
  destruct (accepted_parent_parameter_values Σ g v E kn mib u s i idecl def canonical
    canonical_def checked_sort checked_canonical parent_entry Δ (tCase ci p scrutinee branches)
    #|mfix| [] tuple params indices decoded_scrutinee wf_env coherent environment
    declared entry_component generated canonical_at retained_type entry_layout opened
    tuple_fit coordinates parameter_fit relocated_sorts entry_sorts)
    as ([opened_parameters] & uniform_size & varying_size & [parameter_values]).
  pose (graph_opened := Entry.elim_entry_environment g v def.(dbody)
    (ctx_env #|mfix| [] E) tuple).
  pose (native_parameters := penv g (subst_instance_valuation u v) mib params).
  pose (method_env := fun j => denv g v def.(dtype) E tuple (S q + j)%nat).
  pose (all_methods := (#|mib.(ind_bodies)| + #|constructors mib|)%nat).
  pose (uniform_vals := firstn (count_uniform_parameters kn mib)
    (Constructor.elim_tuple_arguments def.(dtype) tuple)).
  pose (varying_vals := firstn (context_assumptions raw_nonuniform)
    (skipn (count_uniform_parameters kn mib + #|mib.(ind_bodies)| + #|constructors mib|)
      (Constructor.elim_tuple_arguments def.(dtype) tuple))).
  have uniform_size_raw := eq_trans uniform_size (eq_sym raw_uniform_count).
  rewrite -native_varying_count in varying_size, parameter_values.
  fold uniform_vals varying_vals in uniform_size_raw, varying_size, parameter_values.
  fold graph_opened native_parameters skeleton all_methods in opened_parameters.
  rewrite skel_split /= skel_varying_width skel_index_width in opened_parameters.
  assert (ordinary_parameter_values : forall j, j < #|raw_nonuniform| ->
    graph_opened (S (#|idecl.(ind_indices)| + j)) ≡ native_parameters j).
  { intros j bound.
    pose proof (opened_parameters j ltac:(rw raw_partition length_app; lia)) as param.
    now rw (proj2 (Nat.ltb_lt _ _) bound) in param. }
  assert (older_parameter_values : forall j, j < #|raw_uniform| ->
    graph_opened (S (#|idecl.(ind_indices)| + all_methods + (#|raw_nonuniform| + j))) ≡
      native_parameters (#|raw_nonuniform| + j)%nat).
  { intros j bound.
    pose proof (opened_parameters (#|raw_nonuniform| + j)%nat
      ltac:(rw raw_partition length_app; lia)) as param.
    rw (proj2 (Nat.ltb_ge _ _) (Nat.le_add_r _ _)) in param.
    now rw Nat.add_assoc in param. }
  have aligned := accepted_eliminator_entry_aligned _ _ _ _ _ premises.2.1 chosen.
  assert (opened_declared : forall j, j < #|parent_ctx| ->
    graph_opened j ≡ denv g v def.(dtype) E tuple j).
  { apply (opened_entry_declared_values g v def.(dbody) Δ _ def.(dtype) def.(dsort)
      parent_ctx parent_result parent_sort (ctx_env #|mfix| [] E) E tuple #|mfix|
      opened aligned parent_shape tuple_fit model_entry).
    intro j. unfold ctx_env.
    rw (proj2 (Nat.ltb_ge _ _) (Nat.le_add_r _ _)).
    replace (#|mfix| + j - #|mfix|)%nat with j by lia. reflexivity. }
  have parent_width : (S (#|idecl.(ind_indices)| + all_methods +
    (#|raw_nonuniform| + #|raw_uniform|))) <= #|parent_ctx|.
  { destruct (varying_argument_telescope_shape kn mib u s i idecl def canonical canonical_def
      _ _ parent_ctx parent_result parent_sort raw_split (proj2 declared) generated canonical_at
      retained_type parent_shape) as (_ & uniform_shape & extra_width & _).
    have suffix_width := f_equal (@length context_decl) uniform_shape.
    unfold nlctx, recursive_skeleton_context, map_context_su in suffix_width.
    rw !length_map !length_skipn in suffix_width.
    rw length_firstn length_skipn in extra_width.
    unfold get_indices in suffix_width, extra_width.
    repeat progress rewrite subst_instance_length in suffix_width, extra_width.
    unfold all_methods. lia. }
  assert (method_uniform_parameters : forall j, j < #|raw_uniform| ->
    method_env (extra + j) ≡ native_parameters (#|raw_nonuniform| + j)%nat).
  { unfold method_env, extra. rewrite <- rank_eq.
    apply (selected_method_uniform_environment g v def.(dtype) E tuple graph_opened native_parameters
      q #|idecl.(ind_indices)| #|raw_nonuniform| #|constructors mib| #|mib.(ind_bodies)|
      previous #|raw_uniform| previous_bound method_q).
    - intros j bound. apply opened_declared. unfold all_methods in parent_width. lia.
    - exact older_parameter_values. }
  have prefix_arity : context_assumptions actual_nonuniform = context_assumptions raw_nonuniform.
  { rw -(retained_context_assumption_count actual_nonuniform) prefix_retained
      retained_context_assumption_count context_assumptions_lift_context
      context_assumptions_subst_instance. reflexivity. }
  have prefix_width : #|actual_nonuniform| = #|raw_nonuniform|.
  { have same_length := f_equal (@length context_decl) prefix_retained.
    unfold nlctx, recursive_skeleton_context, map_context_su in same_length.
    now rw !length_map lift_context_length subst_instance_length in same_length. }
  pose (call_tuple := raw_recursive_call_tuple
    (firstn (count_uniform_parameters kn mib + #|mib.(ind_bodies)| + #|constructors mib|)
      (Constructor.elim_tuple_arguments def.(dtype) tuple))).
  pose (read_result := fun input => recur (call_tuple input)).
  pose (method_args := native_method_arguments g v u kn mib ctor params field_values s
    graph_opened descriptor read_result).
  pose (remaining_args := skipn (context_assumptions raw_nonuniform) method_args).
  have slot_layout := described_method_slot_layout kn mib u s i def idecl k ctor descriptor
    canonical canonical_def raw_uniform raw_nonuniform (#|skeleton.(ind_bodies)| + previous)
    (proj2 declared) at_ctor generated canonical_at retained_body raw_split described.
  cbn zeta in slot_layout. fold skeleton in slot_layout.
  rw skel_split /= in slot_layout.
  destruct slot_layout as [prefix_arguments [constructor_depth branch_field_slots]].
  pose proof (native_method_arguments_nonuniform_prefix g v u kn mib ctor
    params field_values s graph_opened descriptor read_result raw_uniform raw_nonuniform
    uniform_vals varying_vals #|idecl.(ind_indices)| raw_partition uniform_size_raw varying_size
    parameter_values prefix_arguments ordinary_parameter_values) as native_prefix_values.
  assert (method_args_split : method_args ≡ varying_vals ++ remaining_args).
  { pose proof (fequal (fun xs => xs ++ remaining_args) native_prefix_values) as split_values.
    unfold remaining_args in split_values. now rw firstn_skipn in split_values. }
  have param_scope := ic_params _ _ _
    (Raw.Constructor.Pos.ind_env_closed _ _ _ environment _ _ _ declared).
  rw raw_partition List.rev_app_distr tclosed_app List.length_rev Nat.add_0_r in param_scope.
  apply andb_prop in param_scope as [_ nonuniform_scope].
  pose proof (native_method_parameter_prefix_initializes g v u (declared_name Σ.1) mib
    raw_uniform raw_nonuniform extra actual_nonuniform method_env params uniform_vals varying_vals
    remaining_args coherent raw_partition nonuniform_scope uniform_size_raw varying_size
    parameter_values parameter_fit method_uniform_parameters prefix_views) as prefix_initialized.
  pose proof (fstS prefix_initialized) as prefix_fits_split.
  pose proof (sndS prefix_initialized) as nonuniform_field_base.
  pose (field_base := tenv g v (List.rev actual_nonuniform) method_env method_args).
  assert (method_prefix_fit : tsat g v (List.rev actual_nonuniform) method_env method_args).
  { exact (transpS (fun xs => tsat g v (List.rev actual_nonuniform) method_env xs)
      (sym method_args_split) prefix_fits_split). }
  assert (field_base_parameters : forall j, j < #|raw_nonuniform| + #|raw_uniform| ->
    field_base (lift_renaming extra #|raw_nonuniform| j) ≡ native_parameters j).
  { intros j within. unfold field_base, lift_renaming.
    destruct (Nat.leb_spec #|raw_nonuniform| j) as [uniform_position|nonuniform_position].
    - pose (offset := j - #|raw_nonuniform|).
      have under_prefix : (extra + j)%nat = (#|List.rev actual_nonuniform| + (extra + offset))%nat.
      { rw List.length_rev prefix_width. unfold offset. lia. }
      rw under_prefix.
      refine (trans (tenv_shift _ _ _ _ _ _) _).
      refine (trans (method_uniform_parameters offset ltac:(unfold offset; lia)) _).
      replace (#|raw_nonuniform| + offset)%nat with j by (unfold offset; lia). reflexivity.
    - refine (trans (fequal (fun xs => tenv g v (List.rev actual_nonuniform) method_env xs j)
        method_args_split) _).
      exact (nonuniform_field_base j nonuniform_position). }
  rw ?actual_method_shape /= in method_arity.
  have method_arg_count : #|method_args| = context_assumptions method_ctx.
  { unfold method_args, native_method_arguments. now rw length_map. }
  rw ?actual_method_shape /=.
  split; [exact method_arg_count|]. constructor.
  have parent_bound := nth_error_Some_length chosen.
  pose proof (Graph.fix_prems_headok Σ g Γ mfix premises v E valuation local i parent_bound)
    as parent_headok.
  have parent_dtype : fdty mfix i = def.(dtype) by (unfold fdty; now rw chosen).
  rw parent_dtype in parent_headok.
  destruct (tuple_assumption_headok g v def.(dtype) def.(dsort) parent_ctx parent_result
    parent_sort E tuple q decl parent_shape parent_headok tuple_fit found assumption)
    as [previous_method_env [found_headok same_method_env]].
  assert (method_headok : headok g v method_env decl.(decl_type)).
  { exact (method_headok_env_ext _ _ _ _ _ same_method_env found_headok). }
  pose (method_field_ctx := firstn (#|method_ctx| - #|raw_nonuniform|) method_ctx).
  have actual_method_partition : method_field_ctx ++ actual_nonuniform = method_ctx.
  { unfold method_field_ctx, actual_nonuniform. apply firstn_skipn. }
  pose proof (method_telescope_headok_of_type g v decl.(decl_type) decl.(decl_sort)
    method_ctx method_result method_sort method_env actual_method_shape method_headok) as telescope_ready.
  rw -actual_method_partition List.rev_app_distr in telescope_ready.
  pose proof (method_telescope_headok_suffix g v (List.rev actual_nonuniform)
    (List.rev method_field_ctx) method_env method_args telescope_ready method_prefix_fit)
    as field_headok.
  have fields_retained :
    nlctx (recursive_skeleton_context method_field_ctx) =
    nlctx (recursive_skeleton_context method_fields).
  { unfold method_field_ctx.
    have field_width : (#|method_ctx| - #|raw_nonuniform|)%nat = #|method_fields|.
    { have length_agrees := f_equal (@length context_decl) retained_method_ctx.
      cbn zeta in length_agrees.
      unfold nlctx, recursive_skeleton_context, map_context_su in length_agrees.
      rw !length_map length_app lift_context_length skel_nonuniform_eq
        PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_length
        subst_instance_length in length_agrees. lia. }
    rw field_width.
    move: retained_method_ctx.
    unfold nlctx, recursive_skeleton_context, map_context_su.
    rewrite !map_map.
    intro retained. rewrite -!firstn_map retained map_app firstn_app_left //.
    now rw length_map. }
  set (raw_values := tenv g (subst_instance_valuation u v) (ctel ctor)
    (penv g (subst_instance_valuation u v) mib params) field_values).
  pose (native_branch := ctx_env descriptor.(elim_branch_depth)
    (map raw_values (seq 0 #|ctor.(cstr_args)|)) graph_opened).
  pose (eval_slot := raw_method_argument g v u kn mib ctor params field_values s
    native_branch read_result).
  have remaining_slots :
    remaining_args = map eval_slot
      (skipn (context_assumptions raw_nonuniform) descriptor.(elim_method_arguments)).
  { unfold remaining_args, method_args, native_method_arguments, eval_slot, native_branch, raw_values.
    apply skipn_map. }
  assert (native_ordinary_value : forall field_position, field_position < #|ctor.(cstr_args)| ->
    eval_slot (MethodArgument (tRel field_position)) ≡ raw_values field_position).
  { intros field_position reads_field. unfold eval_slot, native_branch.
    cbn [raw_method_argument interp]. rewrite constructor_depth.
    exact (native_constructor_argument_value g v u mib ctor params field_values graph_opened
      #|ctor.(cstr_args)| field_position reads_field reads_field). }
  pose proof fits as fitted_constructor.
  unfold ctor_fits in fitted_constructor. rw at_ctor in fitted_constructor.
  pose proof (fstS (sndS fitted_constructor)) as native_fields_fit.
  (* Induct on the successful walk of this constructor. Keep the two
     assignments in sync as the actual method consumes its binders. *)
  pose (source_fields := List.rev (lift_context (#|skeleton.(ind_bodies)| + previous)
    #|skel_nonuniform| (get_args u (guard_constructor_skeleton ctor)).1)).
  pose (method_base := lift_context (#|skeleton.(ind_bodies)| + previous) 0 skel_nonuniform ++
    before ++ make_pred_context kn u skeleton s skel_uniform skel_nonuniform ++ skel_uniform).
  pose (slots := skipn (context_assumptions raw_nonuniform) descriptor.(elim_method_arguments)).
  pose (field_position_values := fun (pending depth : nat)
      (assignment : nat -> ZFSet) (positions : list nat) =>
    (forall p j, nth_error positions p = Some j ->
      assignment j ≡ raw_values (pending + p)) ∧
    (forall j, assignment (depth + j) ≡ field_base j)).
  assert (record_field_value : forall pending depth assignment recorded a,
    field_position_values (S pending) depth assignment recorded ->
    a ≡ raw_values pending ->
    field_position_values pending (S depth) (scons a assignment) (0 :: map S recorded)).
  { intros pending depth assignment recorded a [values fixed_env] a_value. split.
    - intros field_index j at_position. destruct field_index as [|field_index]; cbn [nth_error] in at_position.
      + injection at_position as <-. cbn [scons]. now rw Nat.add_0_r.
      + rewrite nth_error_map in at_position.
        destruct (nth_error recorded field_index) as [old|] eqn:old_position; [|discriminate].
        injection at_position as <-. cbn [scons].
        replace (pending + S field_index)%nat with (S pending + field_index)%nat by lia.
        exact (values field_index old old_position).
    - intros j. exact (fixed_env j). }
  assert (record_hypothesis_value : forall pending depth assignment recorded a,
    field_position_values pending depth assignment recorded ->
    field_position_values pending (S depth) (scons a assignment) (map S recorded)).
  { intros pending depth assignment recorded a [values fixed_env]. split.
    - intros field_index j at_position. rewrite nth_error_map in at_position.
      destruct (nth_error recorded field_index) as [old|] eqn:old_position; [|discriminate].
      injection at_position as <-. exact (values field_index old old_position).
    - intros j. exact (fixed_env j). }
  assert (fit_method_cursor :
    forall source_prefix remaining_source processed canonical_remaining
      (recorded : list nat) processed_actual actual_cursor_ctx
      offset (cursor_slots : list eliminator_argument)
      (assignment : nat -> ZFSet),
      source_fields = source_prefix ++ remaining_source ->
      #|recorded| = #|source_prefix| ->
      #|processed| = #|processed_actual| ->
      method_fields = canonical_remaining ++ processed ->
      method_ctx = actual_cursor_ctx ++ processed_actual ++ actual_nonuniform ->
      nlctx (recursive_skeleton_context actual_cursor_ctx) =
        nlctx (recursive_skeleton_context canonical_remaining) ->
      generated_method_suffix kn skeleton s #|context_arguments skel_uniform 0|
        (#|skel_nonuniform| + previous) method_base remaining_source processed recorded
        canonical_remaining positions ->
      skipn offset descriptor.(elim_method_arguments) = cursor_slots ->
      map method_descriptor_field_slot cursor_slots =
        ordered_method_field_slots kn remaining_source ->
      method_telescope_headok g v (List.rev actual_cursor_ctx) assignment ->
      field_position_values #|remaining_source| #|processed| assignment recorded ->
      let args := map eval_slot cursor_slots in
      tsat g v (List.rev actual_cursor_ctx) assignment args ∧
      field_position_values 0 #|method_fields|
        (tenv g v (List.rev actual_cursor_ctx) assignment args) positions).
  2: {
    assert (initial_assignment : field_position_values #|source_fields| 0 field_base []).
    { split; [intros empty_field_index empty_field_slot impossible_slot; destruct empty_field_index; discriminate|intros; reflexivity]. }
    destruct (generated_method_suffix_of_success _ _ _ _ _ _ _ _ _ _ _ field_walk)
      as [suffix [initial_layout initial_walk]].
    cbn [app] in initial_layout.
    rewrite app_nil_r in initial_layout. subst suffix.
    assert (initial_generated : method_fields = method_fields ++ [])
      by now rw app_nil_r.
    assert (initial_actual : method_ctx = method_field_ctx ++ [] ++ actual_nonuniform).
    { exact (eq_sym actual_method_partition). }
    pose proof (fit_method_cursor [] source_fields [] method_fields [] [] method_field_ctx
      (context_assumptions raw_nonuniform) slots field_base
      eq_refl eq_refl eq_refl initial_generated initial_actual fields_retained
      initial_walk eq_refl branch_field_slots field_headok initial_assignment) as result_fit.
    change (tsat g v (List.rev method_field_ctx) field_base (map eval_slot slots) ∧
      field_position_values 0 #|method_fields|
        (tenv g v (List.rev method_field_ctx) field_base (map eval_slot slots)) positions) in result_fit.
    change (remaining_args = map eval_slot slots) in remaining_slots.
    rewrite <- remaining_slots in result_fit.
    destruct result_fit as [suffix_fit [final_field_reads final_parameter_reads]].

    (* The traversal supplies suffix_fit, final_field_reads and
       final_parameter_reads in the suffix denotation, with final depth
       and positions from field_walk. *)
    assert (actual_suffix_fit :
      tsat g v (List.rev method_field_ctx) field_base
        (skipn (context_assumptions actual_nonuniform) method_args)).
    { rw prefix_arity. exact suffix_fit. }
    pose proof (method_complete_telescope g v decl.(decl_type) decl.(decl_sort)
      method_ctx method_result method_sort method_env method_args
      method_field_ctx actual_nonuniform actual_method_shape
      (eq_sym actual_method_partition) method_arg_count method_prefix_fit actual_suffix_fit)
      as complete_method.
    destruct complete_method as [complete_fit full_assignment].
    cbn zeta in full_assignment. rw prefix_arity in full_assignment.
    split; [exact complete_fit|].
    pose (result_env := denv g v decl.(decl_type) method_env (enc method_args)).
    assert (read_field : forall j pos, nth_error positions j = Some pos ->
      result_env pos ≡ raw_values j).
    { intros j pos found_pos.
      refine (trans (full_assignment pos) _).
      exact (final_field_reads j pos found_pos). }
    assert (read_base : forall j, result_env (#|method_fields| + j)%nat ≡ field_base j).
    { intros j. exact (trans (full_assignment _) (final_parameter_reads j)). }
    assert (result_nonuniform_reads : forall j, j < #|raw_nonuniform| ->
      result_env (#|method_fields| + j)%nat ≡ native_parameters j).
    { intros j bound.
      pose proof (field_base_parameters j ltac:(lia)) as value.
      unfold lift_renaming in value.
      rw (proj2 (Nat.leb_gt _ _) bound) in value.
      exact (trans (read_base j) value). }
    assert (result_uniform_reads : forall j, j < #|raw_uniform| ->
      result_env (#|method_fields| + #|raw_nonuniform| + extra + j)%nat ≡
        native_parameters (#|raw_nonuniform| + j)%nat).
    { intros j bound.
      pose proof (field_base_parameters (#|raw_nonuniform| + j)%nat ltac:(lia)) as value.
      unfold lift_renaming in value.
      rw (proj2 (Nat.leb_le _ _) (Nat.le_add_r _ _)) in value.
      replace (#|method_fields| + #|raw_nonuniform| + extra + j)%nat with
        (#|method_fields| + (extra + (#|raw_nonuniform| + j)))%nat by lia.
      exact (trans (read_base _) value). }

    (* Recover the raw sizes and the assumption variables used in the
       constructor literal. The generator also records each position. *)
    pose (erased_fields := (get_args u (guard_constructor_skeleton ctor)).1).
    have erased_width : #|erased_fields| = #|ctor.(cstr_args)|.
    { unfold erased_fields, get_args. cbn [fst guard_constructor_skeleton cstr_args].
      now rw subst_instance_length
        PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_length. }
    have erased_field_arguments : context_arguments erased_fields 0 =
      context_arguments ctor.(cstr_args) 0.
    { unfold erased_fields, get_args. cbn [fst guard_constructor_skeleton cstr_args].
      now rw PCUICFixElimGuardUniverses.context_arguments_subst_instance
        PCUICFixElimGuardEliminators.Regeneration.context_arguments_skeleton. }
    destruct (make_args_and_rec_calls_positions kn skeleton s #|context_arguments skel_uniform 0|
      (#|skel_nonuniform| + previous) method_base source_fields [] [] method_fields positions
      (Forall_nil _) field_walk) as [positions_width _].
    unfold source_fields in positions_width.
    rw List.length_rev lift_context_length Nat.add_0_r in positions_width.
    change (#|positions| = #|erased_fields|) in positions_width.
    apply (Raw.Constructor.Contract.eqS_nat_elim _ _ _ (fstS fitted_constructor)).
    intros field_count.
    pose proof (method_result_constructor_field_arguments g v u mib ctor params field_values
      result_env erased_fields positions #|method_fields| erased_field_arguments
      positions_width erased_width field_count read_field) as actual_fields_values.
    have skel_uniform_eq : skel_uniform = recursive_skeleton_context (subst_instance u raw_uniform).
    { unfold skeleton in skel_split.
      rw count_uniform_parameters_skeleton
        PCUICFixElimGuardEliminators.Regeneration.get_params_sep_skeleton raw_split in skel_split.
      now injection skel_split. }
    assert (uniform_arg_syntax : forall offset,
      context_arguments skel_uniform offset = context_arguments raw_uniform offset).
    { intros offset. now rw skel_uniform_eq
        PCUICFixElimGuardEliminators.Regeneration.context_arguments_skeleton
        PCUICFixElimGuardUniverses.context_arguments_subst_instance. }
    assert (nonuniform_arg_syntax : forall offset,
      context_arguments skel_nonuniform offset = context_arguments raw_nonuniform offset).
    { intros offset. now rw skel_nonuniform_eq
        PCUICFixElimGuardEliminators.Regeneration.context_arguments_skeleton
        PCUICFixElimGuardUniverses.context_arguments_subst_instance. }
    pose proof (fequal (@List.length ZFSet) parameter_values) as params_count.
    rw length_app uniform_size varying_size native_varying_count in params_count.
    replace (count_uniform_parameters kn mib +
      (mib.(ind_npars) - count_uniform_parameters kn mib))%nat with mib.(ind_npars) in params_count
      by (pose proof (count_uniform_parameters_bound kn mib); lia).
    apply (Raw.Constructor.Contract.eqS_nat_elim _ _ _ params_count). intros exact_param_count.
    assert (actual_params_values :
      map (interp g v result_env)
        (context_arguments skel_uniform (#|method_fields| + #|skel_nonuniform| + extra) ++
         context_arguments skel_nonuniform #|method_fields|) ≡ params).
    { rw uniform_arg_syntax nonuniform_arg_syntax skel_varying_width.
      exact (method_result_constructor_parameters g v u mib params result_env
        raw_uniform raw_nonuniform #|method_fields| extra raw_partition
        (eq_trans exact_param_count (eq_sym parameter_count))
        result_nonuniform_reads result_uniform_reads). }
    have skel_uniform_count : context_assumptions skel_uniform = count_uniform_parameters kn mib.
    { rw skel_uniform_eq PCUICFixElimGuardEliminators.Regeneration.context_assumptions_skeleton
        context_assumptions_subst_instance. exact raw_uniform_count. }
    pose proof (method_result_constructor_nonuniform_arguments g v result_env skel_uniform
      skel_nonuniform #|method_fields| extra (count_uniform_parameters kn mib) params
      skel_uniform_count actual_params_values) as actual_nonuniform_values.
    assert (raw_nonuniform_indices : forall j, j < #|raw_nonuniform| ->
      result_env (#|method_fields| + j)%nat ≡ raw_values (#|ctor.(cstr_args)| + j)%nat).
    { intros j bound. refine (trans (result_nonuniform_reads j bound) _).
      unfold raw_values.
      replace #|ctor.(cstr_args)| with #|ctel ctor| by (unfold ctel; now rw List.length_rev).
      exact (sym (tenv_shift _ _ _ _ _ _)). }
    assert (raw_uniform_indices : forall j, j < #|raw_uniform| ->
      result_env (#|method_fields| + #|raw_nonuniform| + extra + j)%nat ≡
        raw_values (#|ctor.(cstr_args)| + #|raw_nonuniform| + j)%nat).
    { intros j bound. refine (trans (result_uniform_reads j bound) _).
      unfold raw_values.
      replace (#|ctor.(cstr_args)| + #|raw_nonuniform| + j)%nat with
        (#|ctel ctor| + (#|raw_nonuniform| + j))%nat by (unfold ctel; rw List.length_rev; lia).
      exact (sym (tenv_shift _ _ _ _ _ _)). }
    pose proof (method_index_relocation_from_parts result_env raw_values positions #|method_fields|
      #|ctor.(cstr_args)| #|raw_nonuniform| #|raw_uniform| extra
      (eq_trans positions_width erased_width) read_field raw_nonuniform_indices raw_uniform_indices)
      as actual_index_environment.

    (* Actual constructor arguments identify the same scrutinee as the
       decoder. Combine the two already fitted argument lists. *)
    assert (actual_node_arguments :
      map (interp g v result_env)
        ((context_arguments skel_uniform (#|method_fields| + #|skel_nonuniform| + extra) ++
           context_arguments skel_nonuniform #|method_fields|) ++
         List.rev (flat_map (fun di =>
           match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end)
           (combine erased_fields positions))) ≡ params ++ field_values).
    { rw map_app. exact (fequal2 (@List.app ZFSet) actual_params_values actual_fields_values). }
    have skel_uniform_width : #|skel_uniform| = #|raw_uniform|.
    { now rw skel_uniform_eq
        PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_length
        subst_instance_length. }
    assert (params_width : #|mib.(ind_params)| = (#|skel_nonuniform| + #|skel_uniform|)%nat).
    { now rw raw_partition length_app skel_varying_width skel_uniform_width. }
    assert (skeleton_selected :
      nth_error skeleton.(ind_bodies) i = Some (guard_inductive_skeleton idecl)).
    { unfold skeleton. cbn [guard_block_skeleton ind_bodies].
      now rw nth_error_map (proj2 declared). }
    pose (indices_ctx := get_indices u (guard_inductive_skeleton idecl)).
    pose (return_ctx := make_return_context kn u i (guard_inductive_skeleton idecl)
      skel_uniform skel_nonuniform (#|skeleton.(ind_bodies)| + #|methods|)).
    pose (canonical_ctx := return_ctx ++ GenerationLayout.body_outer kn u skeleton s
      skel_uniform skel_nonuniform methods).
    destruct (generated_parent_result_for_method_lists kn skeleton u s canonical i canonical_def
      (guard_inductive_skeleton idecl) skel_uniform skel_nonuniform methods generated canonical_at
      skeleton_selected skel_split methods_made) as [parent_spine [canonical_parent parent_arguments]].
    have q_after : q = (#|return_ctx| + #|after|)%nat.
    { unfold return_ctx. now rw after_count. }
    have method_count : #|methods| = (#|after| + S previous)%nat.
    { rw methods_split length_app /= before_count. lia. }
    have skel_varying_count :
      context_assumptions skel_nonuniform = (mib.(ind_npars) - count_uniform_parameters kn mib)%nat.
    { rw skel_nonuniform_eq PCUICFixElimGuardEliminators.Regeneration.context_assumptions_skeleton
        context_assumptions_subst_instance. exact native_varying_count. }
    pose proof entry_layout as parent_details.
    destruct parent_details as
      (U & N & MC & prefix & na & sa & res & sr & _ & UN & _ & MC_count & _ & _ &
        parent_domain_args & parent_telescope & _).
    rw skel_split in UN. injection UN as <- <-.
    rw entry_component in parent_domain_args.
    have methods_count_raw : #|methods| = #|constructors mib|.
    { rw method_count after_count. unfold slot. rw skel_methods. lia. }
    rw MC_count -methods_count_raw -skel_components in parent_domain_args.
    pose proof coordinates as actual_parent_coordinates.
    unfold parent_constructor_coordinates in actual_parent_coordinates.
    rw parent_telescope in actual_parent_coordinates.
    cbn [decl_body decl_type vass] in actual_parent_coordinates.
    rw parent_domain_args in actual_parent_coordinates.
    destruct actual_parent_coordinates as [params_split [decoded_index_values decoded_struct]].
    pose proof (sym decoded_index_values) as indices_from_decoder.
    pose proof (sym decoded_struct) as scrutinee_from_decoder.
    pose proof (fequal (firstn (count_uniform_parameters kn mib)) params_split) as first_params.
    rw (firstn_app_left _ _ _ (eq_sym uniform_size)) in first_params.
    lazymatch type of params_split with
    | _ ≡ _ ++ ?decoded_parameters =>
      pose proof (trans params_split
        (fequal (fun xs => xs ++ decoded_parameters) (sym first_params))) as params_split_at_firstn
    end.
    assert (extra_shape : (#|skeleton.(ind_bodies)| + previous)%nat = extra).
    { unfold extra. now rw skel_components rank_eq. }
    assert (constructor_list_shape :
      List.rev (flat_map (fun di =>
        if isSome di.1.(decl_body) then [] else [tRel di.2]) (combine erased_fields positions)) =
      List.rev (flat_map (fun di =>
        match di.1.(decl_body) with None => [tRel di.2] | Some _ => [] end)
        (combine erased_fields positions))).
    { f_equal. apply flat_map_ext. intros [d pos]. cbn.
      now destruct d.(decl_body). }
    try unfold target. rw parent_dtype.
    eapply (@accepted_method_result_sets_agree cf _ Σ.1 g environment kn mib idecl ctor i k u v
      def decl E tuple method_args q skel_uniform skel_nonuniform indices_ctx #|methods| previous
      #|after| #|skeleton.(ind_bodies)| params indices field_values decoded_scrutinee
      canonical_def.(dtype) canonical_def.(dsort) canonical_type.1 canonical_type.2
      return_ctx canonical_ctx method_fields positions parent_spine canonical_spine s);
      try eassumption.
    all: cbn zeta.
    all: try solve [rw ?constructor_list_shape ?extra_shape ?skel_varying_width
      ?skel_uniform_width ?erased_width; assumption].
    + rewrite method_arguments. cbn zeta.
      fold erased_fields.
      rw constructor_list_shape erased_width.
      change (get_args u (guard_constructor_skeleton ctor)).2 with
        (map (subst_instance u) (guard_constructor_skeleton ctor).(cstr_indices)).
      now rw map_map.
    + intros result_spine result_body _.
      fold erased_fields.
      rw constructor_list_shape ?erased_width ?extra_shape.
      exact (method_result_views _ _ result_body).
    + intros result_spine result_body. exact (parent_flags _ result_spine result_body).
    + fold method_env result_env erased_fields.
      rw extra_shape constructor_list_shape.
      exact actual_node_arguments.
  }
  { intros source_prefix remaining_source.
    revert source_prefix.
    induction remaining_source as [|source remaining_source ih]; intros source_prefix processed canonical_remaining
      recorded processed_actual actual_cursor_ctx offset cursor_slots assignment
      source_split recorded_width processed_width generated_fields actual_fields cursor_retained
      walked selected_slots ordered_slots sorted assignment_fits.
    - destruct walked as [-> <-].
      cbn [app] in generated_fields.
      assert (actual_empty : actual_cursor_ctx = []).
      { destruct actual_cursor_ctx; [reflexivity|discriminate cursor_retained]. }
      subst actual_cursor_ctx.
      assert (slots_empty : cursor_slots = []).
      { destruct cursor_slots; [reflexivity|discriminate ordered_slots]. }
      cbn zeta.
      rewrite slots_empty generated_fields.
      exact (mkAndS ttS assignment_fits).
    - destruct (generated_method_source_declaration u ctor #|skel_nonuniform|
        (#|skeleton.(ind_bodies)| + previous) source_prefix source remaining_source source_split)
        as (native_older_width & raw_field & at_raw_field & source_shape & same_kind).
      pose (field_position := #|remaining_source|).
      fold field_position in at_raw_field, native_older_width.
      pose (generated_arg := map_decl (relocate_fields recorded #|processed|) source).
      destruct (generated_method_argument_position _ _ _ _ _ _ _ _ _ _ _ _ walked)
        as [argument_slot [slot_at [cursor_positions [canonical_width _]]]].
      have actual_width : S argument_slot = #|actual_cursor_ctx|.
      { pose proof (f_equal (@length context_decl) cursor_retained) as width.
        unfold nlctx, recursive_skeleton_context, map_context_su in width.
        rw !length_map in width. now rw width -canonical_width. }
      have cursor_depth : (#|method_fields| - S argument_slot)%nat = #|processed|.
      { rw generated_fields length_app canonical_width. lia. }
      destruct walked as (hypothesis & extension & next_hypothesis & suffix_layout & walked_tail).
      cbn zeta in next_hypothesis, suffix_layout, walked_tail.
      fold generated_arg in next_hypothesis, suffix_layout, walked_tail.
      set (added := match hypothesis with
        | None => [generated_arg]
        | Some hyp => [vass (mkBindAnn nAnon (relevance_of_sort s)) hyp.2 hyp.1; generated_arg]
        end) in suffix_layout.
      rw suffix_layout in cursor_retained, generated_fields.
      rewrite -app_assoc in generated_fields.
      have raw_preceding_width : (#|ctor.(cstr_args)| - S field_position)%nat = #|recorded|
        by now rw native_older_width recorded_width.
      have raw_field_position : field_position < #|ctor.(cstr_args)|
        by exact (nth_error_Some_length at_raw_field).
      have native_scope := Raw.Constructor.Pos.ind_env_closed _ _ _ environment _ _ _ declared.
      destruct (constructor_field_scope (declared_name Σ.1) mib idecl ctor raw_field
        k field_position native_scope at_ctor at_raw_field) as [raw_domain_scope raw_value_scope].
      cbn zeta in raw_domain_scope, raw_value_scope.
      rw raw_preceding_width raw_partition length_app Nat.add_assoc in raw_domain_scope, raw_value_scope.
      pose (expected_arg := map_decl (relocate_fields recorded #|processed|)
        (map_decl (lift extra (#|recorded| + #|raw_nonuniform|)) (subst_instance u raw_field))).
      have generated_expected :
        generated_arg = map_decl_su (fun _ : sort => Sort.type0) annotation_skeleton expected_arg.
      { unfold generated_arg, expected_arg.
        rw source_shape skel_components rank_eq skel_varying_width recorded_width.
        replace (#|raw_nonuniform| + #|source_prefix|)%nat with
          (#|source_prefix| + #|raw_nonuniform|)%nat by lia.
        destruct (subst_instance u raw_field) as [name [value|] ty sd];
          unfold map_decl, map_decl_su; cbn [decl_type decl_body decl_sort decl_name option_map];
          now rw !PCUICFixElimGuardEliminators.Regeneration.relocate_fields_skeleton. }
      have expected_direct : SortView.decl_model_view v expected_arg =
        SortView.decl_model_view v (map_decl (fun t => relocate_fields recorded
          #|processed| (lift extra (#|recorded| + #|raw_nonuniform|) (subst_instance u t))) raw_field).
      { unfold expected_arg. destruct raw_field as [name [value|] ty sd]; reflexivity. }
      assert (remaining_partition :
        source_fields = (source_prefix ++ [source]) ++ remaining_source).
      { now rw -app_assoc. }
      pose (native_older := fun j => raw_values (S field_position + j)%nat).
      assert (native_older_parameter : forall j,
        native_older (#|recorded| + j)%nat ≡ native_parameters j).
      { intros j. unfold native_older, raw_values, ctel.
        replace (S field_position + (#|recorded| + j))%nat with
          (#|List.rev ctor.(cstr_args)| + j)%nat by (rw List.length_rev; lia).
        exact (tenv_shift _ _ _ _ _ _). }
      assert (older_native_values : forall j, j < #|recorded| + #|raw_nonuniform| + #|raw_uniform| ->
        assignment (field_renaming recorded #|processed|
          (lift_renaming extra (#|recorded| + #|raw_nonuniform|) j)) ≡ native_older j).
      { destruct assignment_fits as [older_values fixed_assignment].
        apply (method_index_relocation_from_parts assignment native_older recorded #|processed|
          #|recorded| #|raw_nonuniform| #|raw_uniform| extra eq_refl older_values).
        - intros j bound. refine (trans (fixed_assignment j) _).
          refine (trans _ (sym (native_older_parameter j))).
          pose proof (field_base_parameters j ltac:(lia)) as value.
          unfold lift_renaming in value.
          now rw (proj2 (Nat.leb_gt _ _) bound) in value.
        - intros j bound.
          replace (#|processed| + #|raw_nonuniform| + extra + j)%nat with
            (#|processed| + (extra + (#|raw_nonuniform| + j)))%nat by lia.
          refine (trans (fixed_assignment _) _).
          replace (#|recorded| + #|raw_nonuniform| + j)%nat with
            (#|recorded| + (#|raw_nonuniform| + j))%nat by lia.
          refine (trans _ (sym (native_older_parameter (#|raw_nonuniform| + j)))).
          pose proof (field_base_parameters (#|raw_nonuniform| + j)%nat ltac:(lia)) as value.
          unfold lift_renaming in value.
          now rw (proj2 (Nat.leb_le _ _) (Nat.le_add_r _ _)) in value. }
      destruct raw_field.(decl_body) as [raw_value|] eqn:raw_body.
      + destruct source.(decl_body) as [source_value|] eqn:source_body; [|discriminate same_kind].
        have generated_body :
          generated_arg.(decl_body) = Some (relocate_fields recorded #|processed| source_value).
        { unfold generated_arg, map_decl. cbn [decl_body]. now rw source_body. }
        rewrite generated_body in next_hypothesis.
        injection next_hypothesis as <-.
        cbn in generated_fields, cursor_retained.
        destruct (method_telescope_unsnoc actual_cursor_ctx)
          as [cursor_split|[[let_name [actual_value|] let_ty let_sort] [remaining_actual cursor_split]]];
          subst actual_cursor_ctx; [destruct extension; discriminate cursor_retained| |].
        * pose (actual_let := vdef let_name let_sort actual_value let_ty).
          fold actual_let in cursor_retained, actual_fields, sorted |- *.
          destruct (retained_method_telescope_binder _ _ _ _ cursor_retained)
            as [let_retained remaining_retained].
          rewrite List.rev_app_distr in sorted |- *.
          cbn [List.rev app method_telescope_headok tsat tenv decl_body] in sorted |- *.
          destruct (method_cursor_declaration_lookup method_ctx remaining_actual processed_actual
            actual_nonuniform actual_let actual_fields) as [actual_at actual_preceding_width].
          rw -processed_width prefix_width in actual_preceding_width.
          have actual_slot : #|remaining_actual| = argument_slot.
          { rw length_app /= in actual_width. lia. }
          rw actual_slot in actual_at.
          have actual_view := argument_views field_position argument_slot raw_field actual_let
            at_raw_field actual_at slot_at.
          cbn zeta in actual_view.
          rw -cursor_positions cursor_depth raw_preceding_width in actual_view.
          change (SortView.decl_model_view v actual_let = SortView.decl_model_view v expected_arg)
            in actual_view.
          rw expected_direct in actual_view.
          pose proof (selected_method_argument_declaration_value g v u assignment native_older
            (declared_name Σ.1) recorded #|processed| #|raw_nonuniform| #|raw_uniform| extra
            raw_field actual_let coherent raw_domain_scope
            ltac:(rewrite raw_body; exact raw_value_scope) older_native_values
            actual_view) as let_value.
          unfold actual_let in let_value. cbn [decl_body] in let_value.
          rw raw_body in let_value.
          pose proof (native_constructor_let_value g (subst_instance_valuation u v) mib ctor
            params field_values field_position raw_field raw_value at_raw_field raw_body) as native_let.
          assert (let_value_agrees : interp g v assignment actual_value ≡ raw_values field_position).
          { exact (trans let_value (sym native_let)). }
          pose (next_assignment := scons (interp g v assignment actual_value) assignment).
          cbn [ordered_method_field_slots] in ordered_slots. rw source_body in ordered_slots.
          assert (remaining_actual_fields :
            method_ctx = remaining_actual ++ (actual_let :: processed_actual) ++ actual_nonuniform).
          { now rw actual_fields -app_assoc. }
          apply (ih (source_prefix ++ [source]) (generated_arg :: processed) extension
            (0 :: map S recorded) (actual_let :: processed_actual) remaining_actual
            offset cursor_slots next_assignment remaining_partition).
          -- cbn [length]. rw length_map length_app /= recorded_width. lia.
          -- cbn [length]. now rw processed_width.
          -- exact generated_fields.
          -- exact remaining_actual_fields.
          -- exact remaining_retained.
          -- exact walked_tail.
          -- exact selected_slots.
          -- exact ordered_slots.
          -- exact sorted.
          -- exact (record_field_value field_position #|processed| assignment recorded _
              assignment_fits let_value_agrees).
        * destruct (retained_method_telescope_binder _ _ _ _ cursor_retained) as [wrong _].
          pose proof (f_equal (map (fun d => isSome d.(decl_body))) wrong) as kinds.
          cbn [nlctx recursive_skeleton_context map_context_su map_decl_su map_decl_anon
            decl_body option_map map isSome] in kinds.
          now rw generated_body in kinds.
      + assert (arg_assumption : generated_arg.(decl_body) = None).
        { unfold generated_arg, map_decl. cbn [decl_body].
          destruct source.(decl_body); [discriminate same_kind|reflexivity]. }
        assert (source_assumption : source.(decl_body) = None).
        { destruct source.(decl_body); [discriminate same_kind|reflexivity]. }
        rw arg_assumption in next_hypothesis.
        have added_tail : added = removelast added ++ [generated_arg].
        { unfold added. destruct hypothesis; reflexivity. }
        rw added_tail app_assoc in cursor_retained.
        destruct (method_telescope_unsnoc actual_cursor_ctx)
          as [cursor_split|[[na [actual_value|] dom sA] [body_ctx cursor_split]]];
          subst actual_cursor_ctx.
        { destruct (extension ++ removelast added); discriminate cursor_retained. }
        { destruct (retained_method_telescope_binder _ _ _ _ cursor_retained) as [wrong _].
          pose proof (f_equal (map (fun d => isSome d.(decl_body))) wrong) as kinds.
          cbn [nlctx recursive_skeleton_context map_context_su map_decl_su map_decl_anon
            decl_body option_map map isSome] in kinds.
          now rw arg_assumption in kinds. }
        pose (actual_arg := vass na sA dom).
        fold actual_arg in cursor_retained, actual_fields, sorted |- *.
        destruct (retained_method_telescope_binder _ _ _ _ cursor_retained)
          as [actual_arg_retained body_retained].
        rewrite List.rev_app_distr in sorted |- *.
        cbn [List.rev app method_telescope_headok decl_body decl_type] in sorted.
        destruct sorted as [_ argument_sorting].
        destruct (method_cursor_declaration_lookup method_ctx body_ctx processed_actual
          actual_nonuniform actual_arg actual_fields) as [actual_arg_at actual_arg_width].
        rw -processed_width prefix_width in actual_arg_width.
        have actual_slot : #|body_ctx| = argument_slot.
        { rw length_app /= in actual_width. lia. }
        rw actual_slot in actual_arg_at.
        have binder_views := argument_views field_position argument_slot raw_field actual_arg
          at_raw_field actual_arg_at slot_at.
        cbn zeta in binder_views.
        rw -cursor_positions cursor_depth raw_preceding_width in binder_views.
        change (SortView.decl_model_view v actual_arg = SortView.decl_model_view v expected_arg)
          in binder_views.
        rw expected_direct in binder_views.
        pose proof (selected_method_argument_declaration_value g v u assignment native_older
          (declared_name Σ.1) recorded #|processed| #|raw_nonuniform| #|raw_uniform| extra
          raw_field actual_arg coherent raw_domain_scope
          ltac:(rewrite raw_body; exact raw_value_scope) older_native_values
          binder_views) as arg_domain_eq.
        cbn [actual_arg vass decl_body decl_type] in arg_domain_eq.
        rw raw_body in arg_domain_eq.
        pose (value := eval_slot (MethodArgument (tRel field_position))).
        pose proof (native_ordinary_value field_position raw_field_position) as value_agrees.
        pose proof (Constructor.elim_ctor_field_member g (subst_instance_valuation u v) mib
          ctor params field_values field_position raw_field at_raw_field raw_body native_fields_fit)
          as native_arg_member.
        assert (method_arg_member : value ∈ interp g v assignment dom).
        { refine (transpS (fun a => a ∈ interp g v assignment dom) (sym value_agrees) _).
          exact (transpS (fun X => raw_values field_position ∈ X)
            (sym arg_domain_eq) native_arg_member). }
        pose (extended_assignment := scons value assignment).
        assert (extended_fits : field_position_values field_position (S #|processed|)
          extended_assignment (0 :: map S recorded)).
        { exact (record_field_value field_position #|processed| assignment recorded _
            assignment_fits value_agrees). }
        pose proof (BodyTyping.FieldSubstitutions.relocated_rec_call_hyp_presence
          kn skeleton s #|context_arguments skel_uniform 0|
          (generated_arg :: processed ++ method_base) (#|skel_nonuniform| + previous + S #|processed|)
          0 source recorded #|processed| hypothesis source_assumption) as ih_presence.
        cbn zeta in ih_presence.
        have presence := ih_presence next_hypothesis.
        cbn [ordered_method_field_slots] in ordered_slots.
        rw source_assumption -presence in ordered_slots.
        destruct cursor_slots as [|selected_slot tail_slots]; [discriminate ordered_slots|].
        cbn [map] in ordered_slots.
        injection ordered_slots as selected_slot_shape ordered_slots.
        apply ordinary_method_slot in selected_slot_shape. subst selected_slot.
        have argument_selection := skipn_n_Sn _ _ _ _ selected_slots.
        destruct hypothesis as [generated_IH|] eqn:generated_hypothesis.
        2: {
          assert (tail_actual_fields :
            method_ctx = body_ctx ++ (actual_arg :: processed_actual) ++ actual_nonuniform).
          { now rw actual_fields -app_assoc. }
          have body_retained' :
            nlctx (recursive_skeleton_context body_ctx) =
            nlctx (recursive_skeleton_context extension).
          { unfold added in body_retained. cbn [removelast] in body_retained.
            now rw app_nil_r in body_retained. }
          pose proof (argument_sorting value method_arg_member) as sorted_body.
          destruct (ih (source_prefix ++ [source]) (generated_arg :: processed) extension
            (0 :: map S recorded) (actual_arg :: processed_actual) body_ctx
            (S offset) tail_slots extended_assignment remaining_partition
            ltac:(cbn [length]; rw length_map length_app /= recorded_width; lia)
            ltac:(cbn [length]; now rw processed_width)
            generated_fields tail_actual_fields body_retained' walked_tail
            argument_selection ordered_slots sorted_body extended_fits) as [tail_fits tail_assignment].
          cbn [List.rev app tsat tenv map decl_body decl_type]. fold value.
          exact (mkAndS (mkAndS method_arg_member tail_fits) tail_assignment).
        }
        (* The recursive slot follows the argument consumed above. *)
        destruct tail_slots as [|recursive_slot tail_slots]; [discriminate ordered_slots|].
        cbn [map] in ordered_slots.
        injection ordered_slots as recursive_slot_shape tail_slots_order.
        have tail_selection := skipn_n_Sn _ _ _ _ argument_selection.
        destruct recursive_slot as [ordinary|source_position hyp_locals child_component hyp_varying hyp_indices hyp_structural].
        { destruct ordinary; cbn [method_descriptor_field_slot] in recursive_slot_shape;
          discriminate recursive_slot_shape. }
        injection recursive_slot_shape as position_agrees. subst source_position.
        have hyp_at : nth_error descriptor.(elim_method_arguments) (S offset) =
          Some (MethodHypothesis field_position hyp_locals child_component hyp_varying hyp_indices hyp_structural).
        { have at_slot := f_equal (fun xs => nth_error xs 0) argument_selection.
          now rw nth_error_skipn Nat.add_0_r in at_slot. }
        destruct (selected_method_hypothesis_native_field kn mib u i def idecl k ctor descriptor
          (S offset) field_position raw_field hyp_locals child_component hyp_varying hyp_indices
          hyp_structural described hyp_at at_raw_field)
          as (native_locals & native_instance & native_head_args & native_sort &
            raw_source & child_bound & native_assumption & native_type).
        have child_bound_in_fix : child_component < #|mfix|.
        { now rewrite block_size. }
        destruct (nth_error mfix child_component) as [child_def|] eqn:child_at.
        2: { apply nth_error_None in child_at. lia. }
        destruct (components child_component child_def child_at) as [child_entry child_layout].
        pose (canonical_ih_decl := vass (mkBindAnn nAnon (relevance_of_sort s))
          generated_IH.2 generated_IH.1).
        change (nlctx (recursive_skeleton_context body_ctx) =
          nlctx (recursive_skeleton_context (extension ++ [canonical_ih_decl]))) in body_retained.
        pose proof (argument_sorting value method_arg_member) as sorted_body.
        destruct (method_telescope_unsnoc body_ctx)
          as [cursor_split|[[ih_name [actual_value|] ih_type ih_domain_sort] [remaining_actual cursor_split]]];
          subst body_ctx.
        { destruct extension; discriminate body_retained. }
        { destruct (retained_method_telescope_binder _ _ _ _ body_retained) as [wrong _].
          pose proof (f_equal (map (fun d => isSome d.(decl_body))) wrong) as kinds.
          discriminate kinds. }
        pose (actual_ih_decl := vass ih_name ih_domain_sort ih_type).
        fold actual_ih_decl in body_retained, actual_fields, sorted_body |- *.
        destruct (retained_method_telescope_binder _ _ _ _ body_retained)
          as [ih_retained remaining_retained].
        rewrite List.rev_app_distr in sorted_body |- *.
        cbn [List.rev app method_telescope_headok decl_body decl_type] in sorted_body.
        destruct sorted_body as [actual_ih_headok ih_sorting].
        have retained_ih_type :
          nl (annotation_skeleton actual_ih_decl.(decl_type)) =
          nl (annotation_skeleton canonical_ih_decl.(decl_type)).
        { unfold nlctx, recursive_skeleton_context, map_context_su in ih_retained.
          cbn [map map_decl_su map_decl_anon decl_type] in ih_retained.
          now injection ih_retained. }
        have ih_lookup_equation : method_ctx =
          (remaining_actual ++ [actual_ih_decl]) ++ (actual_arg :: processed_actual) ++ actual_nonuniform.
        { rewrite actual_fields. now rw -!app_assoc. }
        destruct (method_cursor_declaration_lookup method_ctx remaining_actual
          (actual_arg :: processed_actual) actual_nonuniform actual_ih_decl ih_lookup_equation)
          as [actual_ih_at actual_ih_width].
        have ih_slot : #|remaining_actual| = Nat.pred argument_slot.
        { rw length_app /= in actual_slot. lia. }
        have recursive_field_at : recursive_field kn raw_field = 1.
        { pose proof (recursive_signature_decompose raw_field.(decl_type) raw_field.(decl_sort))
            as signature.
          rw native_type in signature. cbn [recursive_signature inductive_mind] in signature.
          unfold recursive_field. now rw native_assumption -signature /= eqb_refl. }
        pose proof actual_ih_at as at_recorded_ih.
        rw ih_slot in at_recorded_ih.
        destruct (selected_ih_views field_position argument_slot raw_field actual_ih_decl
          at_raw_field at_recorded_ih slot_at native_assumption recursive_field_at)
          as (raw_older & raw_before & raw_ih & raw_older_width & raw_before_width & raw_ih_made & raw_ih_projection).
        cbn zeta in raw_older_width, raw_ih_made.
        rw cursor_depth in raw_older_width.
        rw -cursor_positions cursor_depth raw_preceding_width in raw_ih_made.
        have same_tail_width : #|remaining_actual| = #|extension|.
        { have width := f_equal (@length context_decl) remaining_retained.
          unfold nlctx, recursive_skeleton_context, map_context_su in width.
          now rw !length_map in width. }
        pose (canonical_nonuniform := lift_context (#|skeleton.(ind_bodies)| + previous) 0 skel_nonuniform).
        pose (canonical_method_ctx := method_fields ++ canonical_nonuniform).
        pose (canonical_method_outer := before ++ make_pred_context kn u skeleton s
          skel_uniform skel_nonuniform ++ skel_uniform).
        have canonical_ih_lookup_equation : canonical_method_ctx =
          (extension ++ [canonical_ih_decl]) ++ (generated_arg :: processed) ++ canonical_nonuniform.
        { unfold canonical_method_ctx. rw generated_fields. now rw -!app_assoc. }
        destruct (method_cursor_declaration_lookup canonical_method_ctx extension
          (generated_arg :: processed) canonical_nonuniform canonical_ih_decl canonical_ih_lookup_equation)
          as [canonical_ih_at canonical_ih_width].
        rw -same_tail_width in canonical_ih_at, canonical_ih_width.
        cbn [length] in canonical_ih_width.
        unfold canonical_nonuniform in canonical_ih_width.
        rw lift_context_length skel_varying_width in canonical_ih_width.
        have canonical_ih_context :
          skipn (S #|remaining_actual|) canonical_method_ctx ++ canonical_method_outer =
          generated_arg :: processed ++ method_base.
        { rw canonical_ih_lookup_equation.
          have width : S #|remaining_actual| = #|extension ++ [canonical_ih_decl]|.
          { rw same_tail_width length_app /=. lia. }
          rw (skipn_all_app_eq _ _ _ width).
          unfold method_base, canonical_method_outer, canonical_nonuniform.
          cbn [app]. now rw -app_assoc. }
        have canonical_ih_field_type :
          lift0 1 generated_arg.(decl_type) =
          lift0 1 (relocate_fields recorded #|processed|
            (lift extra (#|recorded| + #|raw_nonuniform|)
              (subst_instance u (annotation_skeleton raw_field.(decl_type))))).
        { rw generated_expected. unfold expected_arg.
          cbn [map_decl_su map_decl decl_type].
          rw PCUICFixElimGuardEliminators.Regeneration.relocate_fields_skeleton
            PCUICFixElimGuardEliminators.Regeneration.skeleton_lift
            annotation_skeleton_subst_instance. reflexivity. }
        have canonical_ih_field_sort :
          generated_arg.(decl_sort) = subst_instance_sort u Sort.type0.
        { rw generated_expected. cbn [map_decl_su decl_sort].
          now rw subst_instance_sort_type0. }
        have canonical_ih_made :
          make_rec_call_hyp kn skeleton s (count_uniform_parameters kn mib)
            (skipn (S #|remaining_actual|) canonical_method_ctx ++ canonical_method_outer)
            (#|raw_nonuniform| + (constructor_offset mib i + k) + S #|processed|) 0
            (lift0 1 (relocate_fields recorded #|processed|
              (lift extra (#|recorded| + #|raw_nonuniform|)
                (subst_instance u (annotation_skeleton raw_field.(decl_type))))))
            (subst_instance_sort u Sort.type0) = Some (Some generated_IH).
        { rw canonical_ih_context -canonical_ih_field_type -canonical_ih_field_sort
            -skel_varying_width -rank_eq.
          have uniform_arity := fst (Raw.Alignment.uniform_context_counts kn mib u skel_uniform
            skel_nonuniform parameter_count skel_split).
          rw -uniform_arity.
          now rw context_arguments_length in next_hypothesis. }
        have canonical_ih_type : canonical_ih_decl.(decl_type) = generated_IH.1 by reflexivity.
        pose (relocation := fun j => S (field_renaming recorded #|processed|
          (lift_renaming extra (#|recorded| + #|raw_nonuniform|) j))).
        pose (ih_env := scons value assignment).
        pose (raw_ih_context := expected_arg :: raw_older ++
          lift_context extra 0 (subst_instance u raw_nonuniform) ++ raw_before ++
          make_pred_context kn u mib s (subst_instance u raw_uniform)
            (subst_instance u raw_nonuniform) ++ subst_instance u raw_uniform).
        pose (raw_offset := (#|raw_nonuniform| + previous + S #|processed|)%nat).
        have raw_generation :
          make_rec_call_hyp kn mib s (count_uniform_parameters kn mib) raw_ih_context raw_offset 0
            (lift0 1 (relocate_fields recorded #|processed|
              (lift extra (#|recorded| + #|raw_nonuniform|) (subst_instance u raw_field.(decl_type)))))
            (subst_instance_sort u raw_field.(decl_sort)) = Some (Some raw_ih).
        { exact raw_ih_made. }
        destruct (selected_hypothesis_binders_from_generation v kn mib u s
          (count_uniform_parameters kn mib) raw_ih_context raw_offset raw_field.(decl_type)
          raw_field.(decl_sort) native_locals native_instance native_head_args native_sort
          child_component recorded #|processed| extra (#|recorded| + #|raw_nonuniform|)%nat
          raw_ih actual_ih_decl.(decl_type) actual_ih_decl.(decl_sort)
          native_type raw_generation raw_ih_projection) as [ih_views ih_flags].
        have raw_argument_flags :
          field_telescope_application_flags expected_arg.(decl_type) =
          field_telescope_application_flags raw_field.(decl_type).
        { unfold expected_arg. cbn [map_decl map_decl_su decl_type].
          exact (relocated_field_telescope_flags u recorded #|processed| extra
            (#|recorded| + #|raw_nonuniform|)%nat raw_field.(decl_type)). }
        have raw_motive_sort : forall motive,
          nth_error raw_ih_context (raw_offset + (#|mib.(ind_bodies)| - S child_component)) = Some motive ->
          Sort.is_propositional (decompose_prod_decls motive.(decl_type) motive.(decl_sort)).2 = false.
        { intros motive lookup.
          pose (prefix := (expected_arg :: raw_older) ++
            lift_context extra 0 (subst_instance u raw_nonuniform) ++ raw_before).
          pose (predicates := make_pred_context kn u mib s (subst_instance u raw_uniform)
            (subst_instance u raw_nonuniform)).
          have motive_prefix_width : #|prefix| = raw_offset.
          { unfold prefix, raw_offset. rw !length_app lift_context_length subst_instance_length
              raw_before_width. cbn [length]. rw raw_older_width. lia. }
          have ordered_context :
            raw_ih_context = prefix ++ predicates ++ subst_instance u raw_uniform.
          { unfold raw_ih_context, prefix, predicates. cbn [app]. now rw -!app_assoc. }
          rw ordered_context -motive_prefix_width
            (nth_error_app_ge prefix _ _ (Nat.le_add_r _ _)) in lookup.
          replace (#|prefix| + (#|mib.(ind_bodies)| - S child_component) - #|prefix|)%nat
            with (#|mib.(ind_bodies)| - S child_component)%nat in lookup by lia.
          have in_predicates : (#|mib.(ind_bodies)| - S child_component)%nat < #|predicates|.
          { unfold predicates. rw make_pred_context_length. lia. }
          destruct (nth_error mib.(ind_bodies) child_component)
            as [child_inductive|] eqn:child_inductive_at.
          2: { apply nth_error_None in child_inductive_at. lia. }
          rw (List.nth_error_app1 _ _ in_predicates) in lookup.
          unfold predicates in lookup.
          rw (make_pred_context_nth _ _ _ _ _ _ _ _ child_inductive_at) in lookup.
          injection lookup as <-. cbn [decl_type decl_sort].
          pose proof (MotiveTyping.make_type_pred_lift_decompose kn u child_component child_inductive s
            (subst_instance u raw_uniform) (subst_instance u raw_nonuniform)
            child_component 0) as decomposition.
          rw lift0_id in decomposition. rw decomposition. destruct s; reflexivity. }
        destruct (raw_generated_hypothesis_spines kn mib u s (count_uniform_parameters kn mib)
          raw_ih_context raw_offset raw_field.(decl_type) raw_field.(decl_sort)
          native_locals native_instance native_head_args native_sort child_component
          recorded #|processed| extra (#|recorded| + #|raw_nonuniform|)%nat raw_ih expected_arg
          native_type raw_generation eq_refl raw_argument_flags raw_motive_sort)
          as (raw_ih_spine & raw_ih_field_spine & raw_ih_shape & raw_ih_args & _ &
            raw_ih_motive_flags & raw_ih_field_flags).
        assert (ih_source_variables : forall j,
          j < #|recorded| + #|raw_nonuniform| + #|raw_uniform| ->
          interp g v ih_env (ren relocation j) ≡ native_older j).
        { intros j bounded. unfold ih_env, relocation. cbn [ren interp scons].
          exact (older_native_values j bounded). }
        destruct (selected_hypothesis_retained_terminal kn mib u s
          (count_uniform_parameters kn mib)
          (skipn (S #|remaining_actual|) canonical_method_ctx ++ canonical_method_outer)
          (#|raw_nonuniform| + (constructor_offset mib i + k) + S #|processed|)%nat
          actual_ih_decl.(decl_type) actual_ih_decl.(decl_sort)
          canonical_ih_decl.(decl_type) generated_IH raw_field.(decl_type) raw_field.(decl_sort)
          native_locals native_instance native_head_args native_sort child_component
          recorded #|processed| extra (#|recorded| + #|raw_nonuniform|)%nat
          native_type canonical_ih_made canonical_ih_type retained_ih_type)
          as (ih_spine & ih_varying & ih_indices & ih_field_spine & ih_shape &
            ih_args & ih_varying_retained & ih_indices_retained & ih_field_args).
        pose (ih_relocated_args := map (fun arg =>
          rename (shiftn #|native_locals| relocation) (subst_instance u arg)) native_head_args).
        pose (ih_raw_varying := skipn (count_uniform_parameters kn mib)
          (firstn mib.(ind_npars) ih_relocated_args)).
        pose (ih_raw_indices := skipn mib.(ind_npars) ih_relocated_args).
        have ih_varying_width : #|ih_varying| = #|ih_raw_varying|.
        { pose proof (f_equal (@length term) ih_varying_retained) as widths.
          now rw !length_map in widths. }
        have ih_head_projection :
          model_sort_view (dconcl ih_type) = model_sort_view (dconcl raw_ih.1).
        { destruct (decompose_prod_decls ih_type ih_domain_sort)
            as [[actual_locals actual_head] actual_sort] eqn:actual_opened.
          destruct (decompose_prod_decls raw_ih.1 raw_ih.2)
            as [[annotated_locals annotated_head] annotated_sort] eqn:annotated_opened.
          destruct (SortView.equal_model_sort_view_telescope v _ _ _ _ _ _ _ _ _ _
            raw_ih_projection actual_opened annotated_opened) as [_ projection].
          now rw (dconcl_of_decompose_prod _ _ _ _ _ actual_opened)
            (dconcl_of_decompose_prod _ _ _ _ _ annotated_opened). }
        unfold actual_ih_decl in ih_shape. cbn [decl_type] in ih_shape.
        rw ih_shape raw_ih_shape in ih_head_projection.
        destruct (checked_hypothesis_terminal_annotations v _ _ _ _ ih_spine raw_ih_spine
          ih_field_spine raw_ih_field_spine ih_varying ih_indices ih_raw_varying ih_raw_indices
          ih_head_projection ih_args raw_ih_args ih_varying_width raw_ih_motive_flags)
          as [ih_motive_flags [ih_varying_views [ih_index_views ih_field_flags]]].
        rw raw_ih_field_flags in ih_field_flags.
        have ih_leaf_app := selected_hypothesis_result_is_application _ _ _ _ _ _
          ih_shape ih_args.
        (* Once, after obtaining the exact selected IH terminal syntax. *)
        pose (ih_scope := (#|recorded| + #|raw_nonuniform| + #|raw_uniform|)%nat).
        pose proof (selected_hypothesis_binders_from_annotations g v u s
          raw_field.(decl_type) raw_field.(decl_sort) ih_type ih_domain_sort native_locals
          (tInd (mkInd kn child_component) native_instance native_head_args) native_sort
          native_older ih_env (ren relocation) (declared_name Σ.1) ih_scope
          native_type ih_leaf_app coherent raw_domain_scope ih_source_variables ih_views ih_flags)
          as paired_ih_binders.
        destruct (decompose_prod_decls ih_type ih_domain_sort)
          as [[actual_ih_locals actual_ih_head] actual_ih_sort] eqn:ih_shape_full.
        have ih_locals_width : #|actual_ih_locals| = #|native_locals|.
        { pose proof (f_equal (@length _) ih_views) as widths.
          rw ?ih_shape_full /= !length_map !List.length_rev ?mapi_length
            ?List.length_rev ?inst_context_length ?subst_instance_length in widths.
          exact widths. }

        assert (ih_explicit_coordinates : forall local_tuple,
          local_tuple ∈ dsetp_spine g (subst_instance_valuation u v) raw_field.(decl_type) native_older ->
          let input := Raw.raw_field_input g v u kn mib ctor params field_values
            field_position raw_field child_component native_head_args local_tuple in
          map (fun a => interp g v (denv g v ih_type ih_env local_tuple) a.(aa_arg)) ih_spine ≡
          Raw.Constructor.elim_parameters input ++ Raw.Constructor.elim_indices input ++
            [Raw.Constructor.elim_scrutinee input]).
        { intros local_tuple fitted.
          assert (local_ih_values : forall j, j < #|native_locals| ->
            denv g v ih_type ih_env local_tuple j ≡
            denv g (subst_instance_valuation u v) raw_field.(decl_type) native_older local_tuple j).
          { intros j bound.
            exact (selected_hypothesis_local_denv g v u s raw_field.(decl_type)
              raw_field.(decl_sort) native_locals
              (tInd (mkInd kn child_component) native_instance native_head_args) native_sort
              ih_type native_older ih_env 0 local_tuple native_type paired_ih_binders fitted
              ltac:(intros n impossible; lia) j ltac:(lia)). }
          pose proof (selected_hypothesis_actual_coordinates g v u kn mib ctor params field_values
            field_position raw_field child_component native_head_args native_locals native_instance
            native_sort ih_type ih_domain_sort actual_ih_locals actual_ih_head actual_ih_sort
            ih_env (declared_name Σ.1) ih_scope relocation local_tuple
            ih_varying ih_indices ih_field_spine ih_spine coherent at_raw_field native_assumption
            native_fields_fit native_type ih_shape_full ih_locals_width raw_domain_scope
            ih_source_variables fitted local_ih_values value_agrees
            ih_varying_views ih_index_views ih_field_args ih_field_flags ih_args)
            as ih_explicit_values.
          exact ih_explicit_values. }
        pose (fixed_count := (count_uniform_parameters kn mib + #|mib.(ind_bodies)| +
          #|constructors mib|)%nat).
        pose (fixed_values := firstn fixed_count
          (Constructor.elim_tuple_arguments def.(dtype) tuple)).
        pose (parent_cut := S (#|subst_instance u raw_nonuniform| + #|get_indices u idecl|)).
        pose (child_cut := S (#|subst_instance u raw_nonuniform| +
          #|get_indices u child_entry.(component_idecl)|)).
        pose proof child_layout as child_generated_layout.
        destruct child_generated_layout as (_ & _ & _ & _ & _ & _ & _ & _ &
          child_in_mib & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
          child_canonical & child_canonical_at & child_retained & _).
        have parent_fixed_arity := fixed_argument_telescope_arity kn mib u s i
          idecl def canonical canonical_def parameter_count (proj2 declared)
          generated canonical_at retained_type.
        have child_fixed_arity := fixed_argument_telescope_arity kn mib u checked_sort child_component
          child_entry.(component_idecl) child_def checked_canonical child_canonical parameter_count
          child_in_mib checked_generated child_canonical_at child_retained.
        fold fixed_count in parent_fixed_arity, child_fixed_arity.
        have parent_fixed_layout : fixed_argument_telescope kn mib u idecl def =
          skipn parent_cut parent_ctx.
        { unfold fixed_argument_telescope, parent_cut. now rw raw_split parent_shape. }
        destruct (decompose_prod_decls child_def.(dtype) child_def.(dsort))
          as [[child_ctx child_result] child_sort] eqn:child_shape_full.
        have child_fixed_layout :
          fixed_argument_telescope kn mib u child_entry.(component_idecl) child_def =
          skipn child_cut child_ctx.
        { unfold fixed_argument_telescope, child_cut. now rw raw_split child_shape_full. }
        have count_positive : 0 < fixed_count.
        { pose proof (nth_error_Some_length (proj2 declared)). unfold fixed_count. lia. }
        have fixed_cut_width cut (T : context) :
          context_assumptions (skipn cut T) = fixed_count -> #|firstn cut T| = cut.
        { intros arity. apply List.firstn_length_le.
          destruct (le_lt_dec cut #|T|) as [bound|short]; [exact bound|].
          rw (skipn_all2 T (n := cut) (Nat.lt_le_incl _ _ short)) in arity.
          change (0 = fixed_count) in arity.
          exfalso. exact (Nat.lt_irrefl 0 (eq_rect_r (Nat.lt 0) count_positive arity)). }
        have parent_cut_width : #|firstn parent_cut parent_ctx| = parent_cut.
        { apply fixed_cut_width. now rw -parent_fixed_layout. }
        have child_cut_width : #|firstn child_cut child_ctx| = child_cut.
        { apply fixed_cut_width. now rw -child_fixed_layout. }
        have parent_fixed_shape : decompose_prod_decls def.(dtype) def.(dsort) =
          (firstn parent_cut parent_ctx ++ fixed_argument_telescope kn mib u idecl def,
          parent_result, parent_sort).
        { now rw parent_shape parent_fixed_layout firstn_skipn. }
        have child_fixed_shape : decompose_prod_decls child_def.(dtype) child_def.(dsort) =
          (firstn child_cut child_ctx ++
            fixed_argument_telescope kn mib u child_entry.(component_idecl) child_def,
          child_result, child_sort).
        { now rw child_shape_full child_fixed_layout firstn_skipn. }
        have fixed_values_count : #|fixed_values| = fixed_count.
        { unfold fixed_values. apply List.firstn_length_le.
          rw (Constructor.elim_tuple_arguments_length _ _ _ _ _ _ parent_shape).
          have count := f_equal context_assumptions (firstn_skipn parent_cut parent_ctx).
          rw context_assumptions_app -parent_fixed_layout parent_fixed_arity in count. lia. }
        pose proof (fixed_argument_telescope_fit g v E kn mib u idecl def tuple
          fixed_count tuple_fit parent_fixed_arity) as parent_fixed_fit.
        have parent_cut_eq :
          parent_cut = S (#|idecl.(ind_indices)| + #|raw_nonuniform|).
        { unfold parent_cut, get_indices. now rw !subst_instance_length Nat.add_comm. }
        have method_q_split : q = (parent_cut + #|after|)%nat.
        { rw parent_cut_eq after_count. unfold slot. now rw skel_methods. }
        have methods_split_exact : #|constructors mib| = (#|after| + S #|before|)%nat.
        { rw after_count before_count. unfold slot. rw skel_methods. lia. }
        pose (motive_position := (#|mib.(ind_bodies)| - S child_component)%nat).
        assert (older_motive :
          assignment (#|processed| + #|raw_nonuniform| + #|before| + motive_position)%nat ≡
          method_env (#|before| + motive_position)%nat).
        { replace (#|processed| + #|raw_nonuniform| + #|before| + motive_position)%nat
            with (#|processed| + (#|raw_nonuniform| + (#|before| + motive_position)))%nat by lia.
          refine (trans (sndS assignment_fits _) _).
          unfold field_base. rw -prefix_width -(List.length_rev actual_nonuniform).
          exact (tenv_shift _ _ _ _ _ _). }
        pose (hyp_motive := (#|raw_nonuniform| + (constructor_offset mib i + k) +
          S #|processed| + motive_position + #|native_locals|)%nat).
        pose (child_motive := (child_cut + #|constructors mib| + motive_position)%nat).
        assert (child_motive_agreement : forall local_tuple child_tuple,
          child_tuple ∈ dsetp_spine g v child_def.(dtype) E ->
          firstn fixed_count (Constructor.elim_tuple_arguments child_def.(dtype) child_tuple) ≡
            fixed_values ->
          denv g v ih_type ih_env local_tuple hyp_motive ≡
          denv g v child_def.(dtype) E child_tuple child_motive).
        { intros local_tuple child_tuple child_fit child_prefix_values.
          have ih_motive_index : hyp_motive =
            (#|actual_ih_locals| + S #|processed| + #|raw_nonuniform| + #|before| + motive_position)%nat.
          { unfold hyp_motive, motive_position.
            rw ih_locals_width before_count rank_eq. lia. }
          rw ih_motive_index.
          refine (trans (generated_hypothesis_fixed_motive_value g v
            ih_type ih_domain_sort actual_ih_locals actual_ih_head actual_ih_sort assignment
            (fun j => denv g v def.(dtype) E tuple j) value local_tuple
            #|processed| #|raw_nonuniform| q #|before| #|after| #|constructors mib|
            parent_cut #|mib.(ind_bodies)| child_component
            ih_shape_full method_q_split methods_split_exact older_motive) _).
          pose proof (recursive_method_shared_motive g v E def.(dtype) child_def.(dtype)
            def.(dsort) child_def.(dsort) (firstn parent_cut parent_ctx)
            (fixed_argument_telescope kn mib u idecl def) (firstn child_cut child_ctx)
            (fixed_argument_telescope kn mib u child_entry.(component_idecl) child_def)
            parent_result child_result parent_sort child_sort tuple child_tuple
            fixed_count fixed_values (#|constructors mib| + motive_position)%nat
            parent_fixed_shape child_fixed_shape tuple_fit child_fit parent_fixed_arity
            child_fixed_arity fixed_values_count (eqS_refl _)
            child_prefix_values (fixed_views v _ _ _ valuation child_at child_in_mib)
            parent_fixed_fit) as shared.
          rw parent_cut_width child_cut_width in shared.
          change (denv g v def.(dtype) E tuple
            (parent_cut + #|constructors mib| + motive_position)%nat ≡
            denv g v child_def.(dtype) E child_tuple
              (child_cut + #|constructors mib| + motive_position)%nat).
          replace (parent_cut + #|constructors mib| + motive_position)%nat with
            (parent_cut + (#|constructors mib| + motive_position))%nat by lia.
          replace (child_cut + #|constructors mib| + motive_position)%nat with
            (child_cut + (#|constructors mib| + motive_position))%nat by lia.
          exact shared. }
        destruct (selected_child_motive_coordinates Σ g v E kn mib u checked_sort
          checked_canonical child_def child_entry child_component wf_env block_at
          parameter_count checked_generated child_layout)
          as [child_spine [child_result_shape [child_coordinates_at]]].
        cbn zeta in child_result_shape, child_coordinates_at.
        rw raw_split /= in child_result_shape.
        pose proof (motive_flags child_component child_def _ child_spine
          child_at child_result_shape) as child_spine_flags.
        assert (child_coordinates : forall local_tuple,
          local_tuple ∈ dsetp_spine g (subst_instance_valuation u v) raw_field.(decl_type) native_older ->
          let input := Raw.raw_field_input g v u kn mib ctor params field_values
            field_position raw_field child_component native_head_args local_tuple in
          let child_tuple := (raw_recursive_call_tuple fixed_values input).2 in
          child_tuple ∈ dsetp_spine g v child_def.(dtype) E ∧
          firstn fixed_count (Constructor.elim_tuple_arguments child_def.(dtype) child_tuple) ≡ fixed_values ∧
          map (fun a => interp g v (denv g v child_def.(dtype) E child_tuple) a.(aa_arg)) child_spine ≡
          Raw.Constructor.elim_parameters input ++ Raw.Constructor.elim_indices input ++
            [Raw.Constructor.elim_scrutinee input]).
        { intros local_tuple fitted.
          pose (input := Raw.raw_field_input g v u kn mib ctor params field_values
            field_position raw_field child_component native_head_args local_tuple).
          pose proof (selected_hypothesis_tuple_is_read g v u kn mib ctor params field_values
            descriptor (S offset) hyp_locals child_component hyp_varying hyp_indices hyp_structural
            field_position raw_field native_head_args local_tuple hyp_at raw_source fitted)
            as read.
          have input_component :
            Raw.Constructor.elim_component input = child_component by reflexivity.
          have child_fitted := valid input read.
          change ((if child_component <? #|mfix| then
            (raw_recursive_call_tuple fixed_values input).2 ∈
              dsetp_spine g v (fdty mfix child_component) E else FalseS)) in child_fitted.
          rw (proj2 (Nat.ltb_lt _ _) child_bound_in_fix) in child_fitted.
          have child_dtype : fdty mfix child_component = child_def.(dtype)
            by (unfold fdty; now rw child_at).
          rw child_dtype in child_fitted.
          have parameter_index_split := raw_constructor_read_parameter_count g v u kn mib
            ctor params field_values descriptor input read.
          destruct (child_coordinates_at input fixed_values input_component
            fixed_values_count parameter_index_split child_fitted)
            as [child_prefix_values child_explicit_values].
          exact (mkAndS child_fitted (mkAndS child_prefix_values child_explicit_values)). }
        (* Both motive applications read the fixed motive at the same
           non-uniform parameters, indices, and recursive argument. *)
        have ih_terminal_shape : dconcl ih_type = mkApps (tRel hyp_motive) ih_spine := ih_shape.
        assert (ih_coordinate_agreement :
          ∀ local_tuple ∈ dsetp_spine g (subst_instance_valuation u v) raw_field.(decl_type) native_older,
            let input := Raw.raw_field_input g v u kn mib ctor params field_values
              field_position raw_field child_component native_head_args local_tuple in
            let ih_leaf_env := denv g v ih_type ih_env local_tuple in
            let child_tuple := (raw_recursive_call_tuple fixed_values input).2 in
            let child_env := denv g v child_def.(dtype) E child_tuple in
            let arguments := Raw.Constructor.elim_parameters input ++
              Raw.Constructor.elim_indices input ++ [Raw.Constructor.elim_scrutinee input] in
            ih_leaf_env hyp_motive ≡ child_env child_motive ∧
            map (fun a => interp g v ih_leaf_env a.(aa_arg)) ih_spine ≡ arguments ∧
            map (fun a => interp g v child_env a.(aa_arg)) child_spine ≡ arguments).
        { intros local_tuple fitted. cbn zeta.
          destruct (child_coordinates local_tuple fitted) as [child_fitted [child_prefix_values child_explicit_values]].
          split.
          - exact (child_motive_agreement local_tuple _ child_fitted child_prefix_values).
          - exact (mkAndS (ih_explicit_coordinates local_tuple fitted) child_explicit_values). }
        pose proof (selected_recursive_method_hypothesis_member
          g v u kn mib ctor params field_values s E native_branch ih_env mfix fixed_values descriptor
          field_position (S offset) raw_field child_component native_head_args
          hyp_locals hyp_varying hyp_indices hyp_structural
          ih_type raw_field.(decl_sort)
          native_locals (tInd (mkInd kn child_component) native_instance native_head_args) native_sort
          hyp_motive child_motive ih_spine child_spine child_def recur
          hyp_at raw_source child_at native_type paired_ih_binders actual_ih_headok ih_terminal_shape child_result_shape
          ih_motive_flags child_spine_flags ih_coordinate_agreement typed_reads) as ih_member.
        (* The constructor field and its hypothesis occupy consecutive
           products. Advance the field map past both before fitting the tail. *)
        pose (ih_value := eval_slot (MethodHypothesis field_position hyp_locals child_component
          hyp_varying hyp_indices hyp_structural)).
        assert (ih_value_member : ih_value ∈ interp g v extended_assignment ih_type).
        { exact ih_member. }
        pose (tail_env := scons ih_value extended_assignment).
        pose proof (ih_sorting ih_value ih_value_member) as sorted_tail.
        pose proof (record_hypothesis_value field_position (S #|processed|)
          extended_assignment (0 :: map S recorded) ih_value extended_fits) as tail_values.
        assert (tail_actual_fields :
          method_ctx = remaining_actual ++
            (actual_ih_decl :: actual_arg :: processed_actual) ++ actual_nonuniform).
        { rewrite ih_lookup_equation. now rw -app_assoc. }
        destruct (ih (source_prefix ++ [source])
          (canonical_ih_decl :: generated_arg :: processed) extension
          (map S (0 :: map S recorded)) (actual_ih_decl :: actual_arg :: processed_actual)
          remaining_actual (S (S offset)) tail_slots tail_env
          remaining_partition
          ltac:(rw length_map; cbn [length]; rw length_map length_app; cbn [length]; lia)
          ltac:(cbn [length]; now rw processed_width)
          generated_fields tail_actual_fields remaining_retained walked_tail
          tail_selection tail_slots_order sorted_tail tail_values) as [tail_fits tail_assignment].
        cbn [List.rev app tsat tenv map decl_body decl_type]. fold value ih_value.
        exact (mkAndS (mkAndS method_arg_member (mkAndS ih_value_member tail_fits))
          tail_assignment).
  }
Qed.

Local Lemma accepted_method_result_member {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) (Γ : context) (g : genv) (v : valuation)
    (E : nat -> ZFSet) (mfix : mfixpoint) (i : nat)
    (def : BasicAst.def sort term)
    (kn : kername) (mib : mutual_inductive_body)
    (idecl : one_inductive_body) (u : Instance.t) (s : sort)
    (canonical : mfixpoint) (canonical_def : BasicAst.def sort term)
    (Δ : context) (ci : case_info) (p : predicate term) (scrutinee : term)
    (branches : list (branch term))
     (tuple : ZFSet) (ctor : constructor_body) (k : nat) (actual : branch term)
    (descriptor : eliminator_branch) (params indices field_values : list ZFSet)
    (decoded_scrutinee : ZFSet) :
  wf (gc := elim_guard_checker) Σ.1 ->
  Graph.fix_prems (gc := elim_guard_checker) Σ g Γ mfix ->
  genv_ok g ->
  Raw.Constructor.Pos.inductive_environment Raw.Constructor.Pure.current_inductive_operations Σ.1 g ->
  satisfies v (global_ext_constraints Σ) ->
  sat_ctx g v E Γ ->
  nth_error mfix i = Some def ->
  declared_inductive Σ.1 (mkInd kn i) mib idecl ->
  PCUICEliminators.gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton canonical_def.(dtype)) ->
  nl (annotation_skeleton def.(dbody)) = nl (annotation_skeleton canonical_def.(dbody)) ->
  elim_body_prefix def.(dbody) Δ (tCase ci p scrutinee branches) ->
  ci.(ci_ind) = mkInd kn i ->
  p.(puinst) = u ->
  tuple ∈ dsetp_spine g v def.(dtype) E ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  parent_constructor_coordinates g v E kn mib def i tuple params indices decoded_scrutinee ->
  ctor_fits g (subst_instance_valuation u v) mib idecl params indices k field_values ->
  decoded_scrutinee ≡ ctor_val idecl k field_values ->
  tsat g (subst_instance_valuation u v) (ptel mib) junk params ->
  (Sort.is_propositional s = false ->
    constructor_branch_assignment_agrees g v u kn mib i k ctor params field_values decoded_scrutinee) ->
  nth_error branches k = Some actual ->
  describes_constructor_branch kn mib u i def idecl k ctor descriptor ->
  let fixed_count := (count_uniform_parameters kn mib + #|mib.(ind_bodies)| +
    #|PCUICEliminators.constructors mib|)%nat in
  let fixed := firstn fixed_count (Constructor.elim_tuple_arguments def.(dtype) tuple) in
  let call_tuple := raw_recursive_call_tuple fixed in
  let field_assignments := g.(g_branch) (mkInd kn i) k u v params decoded_scrutinee in
  let raw_fields := field_values in
  let graph_opened := Entry.elim_entry_environment g v def.(dbody)
    (ctx_env #|mfix| [] E) tuple in
  let graph_branch := ctx_env descriptor.(elim_branch_depth) field_assignments graph_opened in
  let target j args := interp g v (denv g v (fdty mfix j) E args) (dconcl (fdty mfix j)) in
  let reads := raw_constructor_reads g v u kn mib ctor params raw_fields descriptor in
  let step recur := raw_constructor_step g v u kn mib ctor params raw_fields s graph_branch descriptor
    (fun input => recur (call_tuple input)) in
  (forall input, reads input ->
      let child := call_tuple input in
      if child.1 <? #|mfix| then child.2 ∈ dsetp_spine g v (fdty mfix child.1) E else FalseS) ->
  forall recur : nat * ZFSet -> ZFSet,
      (forall input, reads input -> recur (call_tuple input) ∈ target (call_tuple input).1 (call_tuple input).2) ->
      step recur ∈ target i tuple.
Proof.
  intros wf_env premises coherent environment valuation local chosen declared
    generated canonical_at retained_type retained_body opened same_ind same_instance
    tuple_fit at_ctor coordinates fits encoded parameter_fit decoded_fields at_branch described.
  cbn zeta. intros valid recur typed_reads.
  assert (case_at_result : case_at_declared_result def.(dtype) def.(dbody)).
  { eapply accepted_case_at_declared_result; eassumption. }
  destruct (accepted_method_head_member g v E (ctx_env #|mfix| [] E) tuple kn mib u s i
    def idecl k ctor descriptor canonical canonical_def Δ ci p scrutinee branches actual
    (g.(g_branch) (mkInd kn i) k u v params decoded_scrutinee)
    (proj2 declared) at_ctor generated canonical_at retained_type retained_body opened
    case_at_result at_branch described tuple_fit) as (q & decl & position & found & assumption & [method_member]).
  pose proof (accepted_method_application_telescope_fit Σ Γ g v E mfix i def kn mib idecl u s
    canonical canonical_def Δ ci p scrutinee branches tuple ctor k actual descriptor params indices
    field_values decoded_scrutinee wf_env premises coherent environment valuation local
    chosen declared generated canonical_at retained_type retained_body opened same_ind same_instance
    tuple_fit at_ctor coordinates fits encoded parameter_fit at_branch described
    valid recur typed_reads q decl position found assumption) as aligned.
  cbn zeta in aligned.
  destruct (decompose_prod_decls decl.(decl_type) decl.(decl_sort))
    as [[telescope method_result] method_sort] eqn:method_shape.
  rw ?method_shape /= in aligned.
  destruct aligned as [arity [[method_tuple result_eq]]].
  pose (fixed := firstn (count_uniform_parameters kn mib + #|mib.(ind_bodies)| +
    #|constructors mib|) (Constructor.elim_tuple_arguments def.(dtype) tuple)).
  pose (read_result := fun input => recur (raw_recursive_call_tuple fixed input)).
  pose (opened_parent := Entry.elim_entry_environment g v def.(dbody)
    (ctx_env #|mfix| [] E) tuple).
  pose (method_value := ctx_env descriptor.(elim_branch_depth)
    (g.(g_branch) (mkInd kn i) k u v params decoded_scrutinee) opened_parent
    descriptor.(elim_method_position)).
  pose (args := native_method_arguments g v u kn mib ctor params field_values s
    opened_parent descriptor read_result).
  have value := unc_in_spine _ _ _ _ _ _ method_member method_tuple.
  have application := apps_eq_unc_encoded _ _ _ _ _ method_value args method_shape arity.
  have member := transpS (fun X => _ ∈ X) result_eq
    (transpS (fun x => x ∈ _) (sym application) value).
  unfold raw_constructor_step.
  destruct (Sort.is_propositional s) eqn:proof_sort.
  2: { have decoded_args := native_method_arguments_decode g v u kn mib i k ctor params
         field_values decoded_scrutinee s opened_parent descriptor read_result (decoded_fields eq_refl).
       exact (transpS (fun x => x ∈ _) (sym (fequal (apps method_value) decoded_args)) member). }
  pose proof (accepted_case_sort_agreement _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    wf_env premises coherent environment valuation local chosen declared generated
    canonical_at retained_type retained_body opened same_ind same_instance) as sort_agreement.
  destruct (decompose_prod_decls def.(dtype) def.(dsort))
    as [[parent_ctx parent_result] parent_sort] eqn:parent_shape.
  destruct sort_agreement as [_ [leaf_sort _]].
  have parent_ty : fdty mfix i = def.(dtype) by (unfold fdty; now rw chosen).
  assert (result_subset : interp g v (denv g v (fdty mfix i) E tuple)
    (dconcl (fdty mfix i)) ⊂ oneS).
  { rw parent_ty. eapply Constructor.elim_tuple_result_subset_oneS.
    - exact parent_shape.
    - exact (Graph.fix_prems_declared_type_mem _ _ _ _ _ _ premises chosen v E valuation local).
    - have ok := Graph.fix_prems_headok _ _ _ _ premises v E valuation local i
        (nth_error_Some_length chosen).
      now rw parent_ty in ok.
    - exact tuple_fit.
    - now rw -leaf_sort. }
  exact (transpS (fun x => x ∈ _) (fstS (in_oneS _) (result_subset _ member)) member).
Qed.

Local Lemma accepted_actual_recursive_hypotheses_at_candidate {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) (Γ : context) (g : genv) (v : valuation)
    (E : nat -> ZFSet) (mfix : mfixpoint) (i : nat)
    (def : BasicAst.def sort term)
    (kn : kername) (mib : mutual_inductive_body)
    (idecl : one_inductive_body) (u : Instance.t) (s : sort)
    (canonical : mfixpoint) (canonical_def : BasicAst.def sort term)
    (Δ : context) (ci : case_info) (p : predicate term) (scrutinee : term)
    (branches : list (branch term))
     (tuple : ZFSet) (ctor : constructor_body) (k : nat) (actual : branch term)
    (descriptor : eliminator_branch) (params indices field_values : list ZFSet)
    (decoded_scrutinee : ZFSet) (spine : list app_annot) :
  wf (gc := elim_guard_checker) Σ.1 ->
  Graph.fix_prems (gc := elim_guard_checker) Σ g Γ mfix ->
  genv_ok g ->
  Raw.Constructor.Pos.inductive_environment Raw.Constructor.Pure.current_inductive_operations Σ.1 g ->
  satisfies v (global_ext_constraints Σ) ->
  sat_ctx g v E Γ ->
  nth_error mfix i = Some def ->
  declared_inductive Σ.1 (mkInd kn i) mib idecl ->
  PCUICEliminators.gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton canonical_def.(dtype)) ->
  nl (annotation_skeleton def.(dbody)) = nl (annotation_skeleton canonical_def.(dbody)) ->
  elim_body_prefix def.(dbody) Δ (tCase ci p scrutinee branches) ->
  ci.(ci_ind) = mkInd kn i ->
  p.(puinst) = u ->
  tuple ∈ dsetp_spine g v def.(dtype) E ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  parent_constructor_coordinates g v E kn mib def i tuple params indices decoded_scrutinee ->
  ctor_fits g (subst_instance_valuation u v) mib idecl params indices k field_values ->
  decoded_scrutinee ≡ ctor_val idecl k field_values ->
  tsat g (subst_instance_valuation u v) (ptel mib) junk params ->
  (Sort.is_propositional s = false ->
    constructor_branch_assignment_agrees g v u kn mib i k ctor params field_values decoded_scrutinee) ->
  nth_error branches k = Some actual ->
  describes_constructor_branch kn mib u i def idecl k ctor descriptor ->
  actual.(bbody) = mkApps (tRel descriptor.(elim_method_position)) spine ->
  recursive_hypothesis_sort_constraints spine descriptor ->
  let fixed_count := (count_uniform_parameters kn mib + #|mib.(ind_bodies)| +
    #|PCUICEliminators.constructors mib|)%nat in
  let fixed := firstn fixed_count (Constructor.elim_tuple_arguments def.(dtype) tuple) in
  let call_tuple := raw_recursive_call_tuple fixed in
  let field_assignments := g.(g_branch) (mkInd kn i) k u v params decoded_scrutinee in
  let raw_fields := field_values in
  let graph_opened := Entry.elim_entry_environment g v def.(dbody)
    (ctx_env #|mfix| [] E) tuple in
  let graph_branch := ctx_env descriptor.(elim_branch_depth) field_assignments graph_opened in
  let target j args := interp g v (denv g v (fdty mfix j) E args) (dconcl (fdty mfix j)) in
  let reads := raw_constructor_reads g v u kn mib ctor params raw_fields descriptor in
  let step recur := raw_constructor_step g v u kn mib ctor params raw_fields s graph_branch descriptor
    (fun input => recur (call_tuple input)) in
  (forall input, reads input ->
      let child := call_tuple input in
      if child.1 <? #|mfix| then child.2 ∈ dsetp_spine g v (fdty mfix child.1) E else FalseS) ->
  forall candidate : nat * ZFSet -> ZFSet,
    (forall input, reads input -> candidate (call_tuple input) ∈ target (call_tuple input).1 (call_tuple input).2) ->
    Sort.is_propositional s = false ->
        let recursive_values := Graph.eliminator_values g v E mfix (fun j args => candidate (j, args)) in
        let actual_opened := Entry.elim_entry_environment g v def.(dbody)
          (ctx_env #|mfix| (List.rev recursive_values) E) tuple in
        let actual_branch := ctx_env #|actual.(bcontext)| field_assignments actual_opened in
          (forall component, component < #|mfix| ->
            actual_branch (#|actual.(bcontext)| + (#|Δ| + (#|mfix| - S component))) ≡
              cur g v (fdty mfix component) E (fun args => candidate (component, args))) ->
          Box (forall position argument source_position locals component varying indices scrutinee,
            nth_error (map aa_arg spine) position = Some argument ->
            nth_error descriptor.(elim_method_arguments) position =
              Some (MethodHypothesis source_position locals component varying indices scrutinee) ->
            raw_method_hypothesis_agreement g v u kn mib ctor params raw_fields actual_branch
              (fun input => candidate (call_tuple input)) argument
              (MethodHypothesis source_position locals component varying indices scrutinee)).
Proof.
  intros wf_env premises coherent environment valuation local chosen declared
    generated canonical_at retained_type retained_body opened same_ind same_instance
    tuple_fit at_ctor coordinates fits encoded parameter_fit decoded_fields at_branch described body
    hypothesis_sorts.
  cbn zeta.
  intros valid candidate typed_reads informative recursive_head.
  destruct (selected_branch_argument_layout _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    described opened at_branch body) as (outer & local_depth & layout & outer_kinds & scope).
  destruct (accepted_case_block_layout Σ Γ mfix i def kn mib idecl u Δ ci p scrutinee branches
    wf_env premises.2.1 chosen declared opened same_ind same_instance)
    as (checked_sort & checked_canonical & checked_generated & block_size & components).
  have canonical_size : #|canonical| = #|mfix|.
  { rw (generated_block_component_count _ _ _ _ _ generated) block_size.
    cbn [guard_block_skeleton ind_bodies]. apply length_map. }
  destruct (Graph.fix_prems_component_typing _ _ _ _ _ _ premises chosen) as [typed_decl typed_body].
  pose proof (accepted_eliminator_sort_agreement Σ Γ mfix i def kn mib idecl u s
    canonical canonical_def Δ ci p scrutinee branches wf_env premises.2.1 typed_decl typed_body
    chosen declared generated canonical_at retained_type retained_body opened same_ind same_instance)
    as sorts.
  destruct (decompose_prod_decls def.(dtype) def.(dsort))
    as [[parent_ctx parent_result] parent_sort] eqn:parent_type.
  destruct sorts as (_ & _ & _ & entry_views & _ & callee_views & _ & _ & field_annotations).
  have retained_entry :
    retained_entry_definitions (List.rev Δ) =
    retained_entry_definitions (List.rev (lift_context #|mfix| 0 parent_ctx)).
  { unfold retained_entry_definitions. rw -canonical_size.
    eapply CanonicalEntryOpening.accepted_entry_retained_let_values; eassumption. }
  have model_entry := entry_views v _ _ _ valuation eq_refl retained_entry.
  have aligned := accepted_eliminator_entry_aligned _ _ _ _ _ premises.2.1 chosen.
  have case_result := accepted_case_at_declared_result Σ Γ g v E mfix i def kn mib idecl u s
    canonical canonical_def Δ ci p scrutinee branches wf_env premises coherent environment
    valuation local chosen declared generated canonical_at retained_type retained_body opened
    same_ind same_instance.
  have declared_width : #|parent_ctx| = #|Δ|.
  { have kinds := case_prefix_declaration_kinds _ _ _ _ _ _ _ _ opened case_result parent_type.
    have widths := f_equal (@length bool) kinds.
    rw !length_map in widths. exact (eq_sym widths). }
  have parameter_count : context_assumptions mib.(ind_params) = mib.(ind_npars).
  { have block_at := declared_minductive_to_gen (wfΣ := wf_env) (proj1 declared).
    destruct (lookup_on_global_env wf_env block_at) as [earlier [_ [_ formed]]].
    exact (onNpars formed). }
  destruct (fixed_argument_telescope_observations kn mib u s i idecl def canonical canonical_def
    parameter_count (proj2 declared) generated canonical_at retained_type)
    as [fixed_arity fixed_kinds].
  have fixed_argument_shape := fixed_argument_telescope_arguments kn mib u s i idecl def
    canonical canonical_def outer parameter_count (proj2 declared) generated canonical_at
    retained_type outer_kinds.
  pose (cut := S (#|(get_params_sep (count_uniform_parameters kn mib) mib u).2| +
    #|get_indices u idecl|)).
  pose (inner := firstn cut parent_ctx).
  pose (outer_type := fixed_argument_telescope kn mib u idecl def).
  have outer_type_eq : outer_type = skipn cut parent_ctx.
  { unfold outer_type, fixed_argument_telescope, cut.
    destruct (get_params_sep (count_uniform_parameters kn mib) mib u) as [ua na].
    now rw parent_type. }
  have context_split : parent_ctx = inner ++ outer_type.
  { unfold inner. rw outer_type_eq firstn_skipn. reflexivity. }
  have parent_layout : decompose_prod_decls def.(dtype) def.(dsort) =
    (inner ++ outer_type, parent_result, parent_sort).
  { now rw parent_type -context_split. }
  have outer_width : #|outer| = #|outer_type|.
  { have widths := f_equal (@length bool) (eq_trans outer_kinds (eq_sym fixed_kinds)).
    change (#|elim_binder_kinds outer| = #|elim_binder_kinds outer_type|) in widths.
    unfold elim_binder_kinds in widths. now rw !length_map in widths. }
  have inner_depth : local_depth = (#|actual.(bcontext)| + #|inner|)%nat.
  { have widths := f_equal (@length context_decl) context_split.
    cbn beta in widths. rw length_app in widths.
    lia. }
  constructor.
  intros slot argument source_position locals component varying child_indices child_value at_argument at_slot.
  destruct (All2_nth_error_Some_r slot _ layout at_slot) as (term & found & selected).
  rw at_argument in found. injection found as <-.
  destruct selected as [view slot_eq].
  have annotation_views := field_annotations v k actual ctor descriptor spine outer local_depth
    slot argument view valuation informative at_ctor at_branch described body outer_kinds at_argument
    (eq_trans at_slot (f_equal Some slot_eq)).
  have informative_hypothesis := hypothesis_sorts _ _ _ _ _ _ _ _ at_argument at_slot.
  destruct view as [q in_scope|
    argument parsed core callee fixed_args varying_args structural q open_locals open_args
      field_spine in_block in_scope raw_field peeled
      locals_count core_eq fixed_exact structural_eq field_exact
      locals_exact varying_exact];
      [discriminate|].
  cbn [describe_argument] in slot_eq.
  inversion slot_eq; subst source_position parsed callee child_value.
  destruct raw_field as (erased_field & erased_locals & instance & erased_args &
    erased_sort & erased_at & erased_assumption & erased_type & open_locals_shape & open_args_shape).
  destruct (StructuralTelescope.raw_skeleton_recursive_field _ _ _ _ _ _ _ _
    erased_at erased_assumption erased_type)
    as (field & native_locals & head_args & native_sort &
      at_field & assumption & native_type & erased_locals_shape & erased_args_shape).
  cbn [recursive_field_annotation_constraints] in annotation_views.
  specialize (annotation_views field native_locals instance head_args native_sort at_field native_type).
  destruct annotation_views as [field_flags [local_views varying_views]].
  have erased_width : #|(guard_constructor_skeleton ctor).(cstr_args)| = #|ctor.(cstr_args)|.
  { cbn [guard_constructor_skeleton cstr_args].
    apply PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_length. }
  rewrite erased_width in open_locals_shape, open_args_shape.
  have erased_local_width : #|erased_locals| = #|native_locals|.
  { rw erased_locals_shape.
    apply PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_length. }
  rewrite erased_local_width in open_args_shape.
  have open_width : #|open_locals| = #|native_locals|.
  { rw open_locals_shape /lift_raw_recursive_locals !lift_context_length
      subst_instance_length erased_local_width. reflexivity. }
  have native_width := eq_trans locals_count open_width.
  have model_locals := local_views ltac:(
    rw locals_exact open_locals_shape erased_locals_shape;
    symmetry; apply relocated_field_locals_skeleton).
  have model_varying := varying_views ltac:(
    rw varying_exact open_args_shape erased_args_shape;
    symmetry; apply relocated_field_arguments_skeleton).
  have field_arguments : map aa_arg field_spine = context_arguments native_locals 0.
  { rw field_exact open_locals_shape context_arguments_lift_raw_recursive_locals erased_locals_shape.
    apply PCUICFixElimGuardEliminators.Regeneration.context_arguments_skeleton. }
  have closed_inductive := Raw.Constructor.Pos.ind_env_closed _ _ _ environment _ _ _ declared.
  destruct (constructor_field_scope _ _ _ _ _ _ _ closed_inductive at_ctor at_field)
    as [scoped_field _].
  destruct (inductive_field_decomposition_scope _ _ _ _ _ _ _ _ _
    scoped_field native_type) as [scoped_locals scoped_head_args].
  have branch_width : #|actual.(bcontext)| = #|ctor.(cstr_args)|.
  { destruct (eliminator_method_arguments_from_layout kn mib u s canonical i canonical_def def
      generated canonical_at retained_body idecl k ctor (proj2 declared) at_ctor)
      as (d & selected_branch & selected_spine & selected_outer & selected_depth &
        at_selected & width & _).
    have lookup := BranchLayout.elim_branch_at_prefix _ _ _ _ _ _ _ _ opened at_branch.
    rw at_selected in lookup. injection lookup as _ <-. exact width. }
  destruct (get_params_sep_from_raw_partition kn mib u parameter_count)
    as (raw_uniform & raw_nonuniform & raw_partition & raw_uniform_count & raw_params).
  have skeleton_params :
    get_params_sep (count_uniform_parameters kn (guard_block_skeleton mib))
      (guard_block_skeleton mib) u =
      (recursive_skeleton_context (subst_instance u raw_uniform),
       recursive_skeleton_context (subst_instance u raw_nonuniform)).
  { now rw count_uniform_parameters_skeleton
      PCUICFixElimGuardEliminators.Regeneration.get_params_sep_skeleton raw_params. }
  set (field_layout := elim_field_lifting kn (guard_block_skeleton mib) u
    (guard_inductive_skeleton idecl)) in *.
  set (motive_method_width := (#|mib.(ind_bodies)| + #|constructors mib|)%nat).
  set (older := (#|ctor.(cstr_args)| - S q)%nat).
  have position_bound := nth_error_Some_length at_field.
  have inserted : field_layout.(field_inserted_binders) = motive_method_width.
  { unfold field_layout, elim_field_lifting, motive_method_width.
    rw skeleton_params constructors_skeleton_count.
    cbn [guard_block_skeleton ind_bodies]. rw length_map. reflexivity. }
  have outer_size : #|outer| = motive_method_width + #|raw_uniform|.
  { have widths := f_equal (@length bool) outer_kinds.
    cbn beta in widths.
    unfold elim_outer_kinds, elim_binder_kinds in widths.
    rw length_app repeat_length !length_map skeleton_params /= in widths.
    rw PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_length
      subst_instance_length constructors_skeleton_count in widths.
    cbn [guard_block_skeleton ind_bodies] in widths. rw ?length_map in widths.
    unfold motive_method_width. lia. }
  have varying_width : field_layout.(field_varying_parameters) = #|raw_nonuniform|.
  { unfold field_layout, elim_field_lifting. rw skeleton_params /=.
    now rw PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_length
      subst_instance_length. }
  have field_universe : field_layout.(field_universes) = u.
  { unfold field_layout, elim_field_lifting. now rw skeleton_params. }
  have field_uniform_count : field_layout.(field_uniform_arguments) =
      count_uniform_parameters kn mib.
  { unfold field_layout, elim_field_lifting. rw skeleton_params /= context_arguments_length
      PCUICFixElimGuardEliminators.Regeneration.context_assumptions_skeleton
      context_assumptions_subst_instance. exact raw_uniform_count. }
  have raw_args_scope := scoped_head_args.
  rw raw_partition length_app in scoped_field, raw_args_scope.
  have indices_width : field_layout.(field_indices) = #|get_indices u idecl|.
  { unfold field_layout, elim_field_lifting. rw skeleton_params /=.
    now rw PCUICFixElimGuardEliminators.Regeneration.get_indices_skeleton
      PCUICFixElimGuardEliminators.Regeneration.recursive_skeleton_context_length. }
  have cut_shape : cut = S (#|raw_nonuniform| + #|get_indices u idecl|).
  { unfold cut. now rw raw_params /= subst_instance_length. }
  have inner_width : #|inner| = cut.
  { have shape := (varying_argument_telescope_shape kn mib u s i idecl def canonical canonical_def
      _ _ _ _ _ raw_params (proj2 declared) generated canonical_at retained_type parent_type).1.
    have lengths := f_equal (@length context_decl) shape.
    cbn beta in lengths.
    unfold nlctx, recursive_skeleton_context, map_context_su in lengths.
    rewrite !length_map make_return_context_length in lengths.
    unfold inner, cut. rewrite raw_params /=.
    unfold get_indices in lengths |- *.
    rewrite ?subst_instance_length in lengths |- *.
    rewrite lengths. f_equal. lia. }
  have field_depth : local_depth = (#|ctor.(cstr_args)| +
      field_layout.(field_varying_parameters) + S field_layout.(field_indices))%nat.
  { rewrite inner_depth branch_width inner_width cut_shape varying_width indices_width. lia. }
  pose (w := subst_instance_valuation u v).
  pose (opened_parent := Entry.elim_entry_environment g v def.(dbody)
    (ctx_env #|mfix| (List.rev (Graph.eliminator_values g v E mfix
      (fun j args => candidate (j, args)))) E) tuple).
  pose (branch_env := ctx_env #|actual.(bcontext)|
    (g.(g_branch) (mkInd kn i) k u v params decoded_scrutinee) opened_parent).
  pose (native_params := penv g w mib params).
  pose (native_fields := tenv g w (ctel ctor) native_params field_values).
  pose (native_env := fun j => native_fields (S q + j)%nat).
  assert (decoded : forall j, j < #|ctor.(cstr_args)| -> branch_env j ≡ native_fields j).
  { intros j bound. unfold branch_env, native_fields, native_params, w.
    rewrite branch_width. apply branch_constructor_declaration_value.
    - exact (decoded_fields informative).
    - exact bound. }
  assert (skip_fields : forall j, branch_env (#|ctor.(cstr_args)| + j)%nat ≡ opened_parent j).
  { intro j. unfold branch_env, ctx_env. rw branch_width.
    rw (proj2 (Nat.ltb_ge _ _) (Nat.le_add_r _ _)).
    now replace (#|ctor.(cstr_args)| + j - #|ctor.(cstr_args)|)%nat with j by lia. }
  assert (skip_native_fields : forall j,
    native_fields (#|ctor.(cstr_args)| + j)%nat ≡ native_params j).
  { intro j. unfold native_fields.
    have shift := tenv_shift g w (ctel ctor) native_params field_values j.
    unfold ctel in shift. now rw List.length_rev in shift. }
  assert (opened_params : forall j, j < field_layout.(field_varying_parameters) + #|raw_uniform| ->
    opened_parent
      (S field_layout.(field_indices) +
        (if j <? field_layout.(field_varying_parameters) then j else motive_method_width + j))%nat ≡
    native_params j).
  { destruct (components i def chosen) as [entry entry_layout].
    have entry_component : entry.(component_idecl) = idecl.
    { pose proof entry_layout as layout_at.
      destruct layout_at as (_ & _ & _ & _ & _ & _ & _ & _ & at_component & _).
      rw (proj2 declared) in at_component. now injection at_component. }
    intros j bound. unfold opened_parent, native_params, w, motive_method_width.
    have field_position_widths :
      field_layout.(field_indices) = #|get_indices u (guard_inductive_skeleton idecl)| ×
      field_layout.(field_varying_parameters) =
        #|(get_params_sep (count_uniform_parameters kn (guard_block_skeleton mib))
          (guard_block_skeleton mib) u).2|.
    { unfold field_layout, elim_field_lifting. rewrite skeleton_params. split; reflexivity. }
    rewrite Nat.add_succ_l field_position_widths.1 field_position_widths.2.
    have relocated_sorts uniform nonuniform T result rs split type_view :=
      (callee_views v i def idecl uniform nonuniform T result rs valuation
        chosen (proj2 declared) split type_view).1.
    have entry_sorts : forall T result rs,
      decompose_prod_decls def.(dtype) def.(dsort) = (T, result, rs) ->
      entry_definition_views v (List.rev Δ) =
        entry_definition_views v (List.rev (lift_context #|mfix| 0 T)).
    { intros T result rs type_view. rw parent_type in type_view.
      injection type_view as <- <- <-. exact model_entry. }
    destruct (accepted_parent_parameter_values Σ g v E kn mib u s i idecl def canonical
      canonical_def checked_sort checked_canonical entry Δ (tCase ci p scrutinee branches)
      #|mfix| (List.rev (Graph.eliminator_values g v E mfix (fun j args => candidate (j, args))))
      tuple params indices decoded_scrutinee wf_env coherent environment
      declared entry_component generated canonical_at retained_type entry_layout opened
      tuple_fit coordinates parameter_fit relocated_sorts entry_sorts).1 as [parent_values].
    apply parent_values. rw raw_partition length_app. now rw varying_width in bound. }
  assert (initial_assignment :
    forall j, j < 0 + older + field_layout.(field_varying_parameters) + #|raw_uniform| ->
    branch_env (closed_field_reference 0 older field_layout.(field_varying_parameters)
      field_layout.(field_indices) motive_method_width q j) ≡ native_env j).
  { apply (closed_field_environment branch_env native_env branch_env opened_parent native_fields
      native_params 0 #|ctor.(cstr_args)| field_layout.(field_varying_parameters)
      field_layout.(field_indices) motive_method_width q #|raw_uniform| position_bound).
    - lia.
    - intros. reflexivity.
    - intros. reflexivity.
    - exact decoded.
    - exact skip_fields.
    - exact skip_native_fields.
    - exact opened_params. }
  assert (binders : hypothesis_local_binder_agreement g v w native_env branch_env
    field.(decl_type) argument).
  { apply (hypothesis_local_binders_from_model_view g v u (declared_name Σ.1) older
      field_layout.(field_varying_parameters) field_layout.(field_indices) motive_method_width
      q #|raw_uniform| field.(decl_type) field.(decl_sort) argument native_env branch_env 0
      native_locals (mkInd kn component) instance head_args native_sort locals core).
    - exact coherent.
    - cbn [Nat.add]. rewrite varying_width.
      rewrite -Nat.add_assoc. exact scoped_field.
    - exact informative_hypothesis.
    - exact native_type.
    - exact peeled.
    - rewrite -field_universe (close_field_telescope_at_branch _ _ _ _ _ position_bound inserted).
      exact model_locals.
    - exact initial_assignment. }
  have source : raw_hypothesis_source ctor q = Some (field, head_args).
  { unfold raw_hypothesis_source.
    now rw at_field native_type. }
  cbn [raw_method_hypothesis_agreement]. rw source.
  eapply hypothesis_telescope_agreement_from_leaf; [exact peeled| |].
  - exact binders.
  - intros field_tuple field_fit.
    have core_flags := informative_hypothesis_core_flags _ _ _ peeled informative_hypothesis.
    rw core_eq decompose_app_mkApps //= in core_flags.
    set (read := Raw.raw_field_input g v u kn mib ctor params field_values q field
      component head_args field_tuple).
    assert (read_occurs : raw_constructor_reads g v u kn mib ctor params field_values descriptor read).
    { exists slot. rw at_slot. cbn [raw_method_argument_reads]. rw source.
      exists field_tuple. split; [exact field_fit|reflexivity]. }
    have component_lt : component < #|mfix| by now rw block_size.
    destruct (nth_error mfix component) as [callee|] eqn:callee_at.
    2: { apply nth_error_None in callee_at. lia. }
    destruct (components _ _ callee_at) as [callee_entry callee_layout].
    pose proof callee_layout as child.
    destruct child as (_ & _ & _ & _ & _ & _ & _ & _ & child_at & _).
    have tuple_valid := valid read read_occurs.
    cbn [raw_recursive_call_tuple fst snd] in tuple_valid.
    change (if component <? #|mfix| then
      (raw_recursive_call_tuple
        (firstn (count_uniform_parameters kn mib + #|mib.(ind_bodies)| + #|constructors mib|)
          (Constructor.elim_tuple_arguments def.(dtype) tuple)) read).2 ∈
        dsetp_spine g v (fdty mfix component) E
      else FalseS) in tuple_valid.
    rw (proj2 (Nat.ltb_lt _ _) component_lt) in tuple_valid.
    unfold fdty in tuple_valid. rw callee_at in tuple_valid.
    destruct (get_params_sep (count_uniform_parameters kn mib) mib u)
      as [uniform nonuniform] eqn:params_split.
    destruct (decompose_prod_decls callee.(dtype) callee.(dsort))
      as [[callee_ctx callee_result] callee_sort] eqn:callee_shape.
    have path := (callee_views v component callee callee_entry.(component_idecl)
      uniform nonuniform _ _ _ valuation callee_at child_at eq_refl callee_shape).2 informative.
    rewrite core_eq. apply sym.
    eapply (recursive_spine_reads_fit_candidate g v E callee.(dtype) callee.(dsort)
      (fun args => candidate (component, args)));
      [exact path|exact tuple_valid|exact core_flags| |].
    + replace (#|locals| + local_depth + #|outer| + (#|mib.(ind_bodies)| - S component))%nat with
        (#|locals| + (#|actual.(bcontext)| + (#|Δ| + (#|mfix| - S component))))%nat by lia.
      rewrite (open_hypothesis_preserves_ambient _ _ _ _ _ _ _ _ peeled).
      have value := recursive_head component component_lt.
      rewrite /fdty callee_at in value. exact value.
    + rewrite !map_app.
      apply fequal2.
      * eapply (recursive_fixed_argument_values g v def.(dbody) Δ _ def.(dtype) def.(dsort)
          inner outer_type outer parent_result parent_sort
          (ctx_env #|mfix| (List.rev (Graph.eliminator_values g v E mfix
            (fun j args => candidate (j, args)))) E)
          E tuple #|actual.(bcontext)| (g.(g_branch) (mkInd kn i) k u v params decoded_scrutinee)
          local_depth #|locals| _ fixed_args).
        -- exact opened.
        -- exact aligned.
        -- exact parent_layout.
        -- now rw -context_split.
        -- exact fixed_argument_shape.
        -- exact fixed_arity.
        -- exact inner_depth.
        -- intro j. rewrite (open_hypothesis_preserves_ambient _ _ _ _ _ _ _ _ peeled).
           reflexivity.
        -- exact fixed_exact.
        -- exact tuple_fit.
      * (* The native field type supplies the varying arguments and the scrutinee. *)
        pose (actual_leaf := Entry.elim_entry_environment g v argument branch_env field_tuple).
        pose (native_leaf := denv g w field.(decl_type) native_env field_tuple).
        assert (local_values : forall j, j < #|locals| -> actual_leaf j ≡ native_leaf j).
        { intros j bound. unfold actual_leaf, native_leaf.
          exact (open_hypothesis_local_values g v w native_env branch_env
            field.(decl_type) argument locals core field_tuple 0 peeled binders field_fit
            (fun i impossible => match Nat.nlt_0_r i impossible with end)
            j (ltac:(now rw Nat.add_0_r))). }
        assert (leaf_assignment : forall j,
          j < #|locals| + older + field_layout.(field_varying_parameters) + #|raw_uniform| ->
          actual_leaf (closed_field_reference #|locals| older field_layout.(field_varying_parameters)
            field_layout.(field_indices) motive_method_width q j) ≡ native_leaf j).
        { apply (closed_field_environment actual_leaf native_leaf branch_env opened_parent
            native_fields native_params #|locals| #|ctor.(cstr_args)|
            field_layout.(field_varying_parameters) field_layout.(field_indices)
            motive_method_width q #|raw_uniform| position_bound local_values).
          - intro j. unfold actual_leaf.
            rw (open_hypothesis_preserves_ambient _ _ _ _ _ _ _ _ peeled).
            reflexivity.
          - intro j. unfold native_leaf.
            rw native_width.
            change (Entry.denv g w field.(decl_type) native_env field_tuple
              (#|native_locals| + j)%nat ≡ native_env j).
            rw (Entry.denv_after_opening g w field.(decl_type) field.(decl_sort)
              native_locals _ native_sort native_env field_tuple j native_type).
            reflexivity.
          - exact decoded.
          - exact skip_fields.
          - exact skip_native_fields.
          - exact opened_params. }
        assert (varying_values :
          map (fun annot => interp g v actual_leaf annot.(aa_arg)) varying_args ≡
            Raw.Constructor.elim_parameters read ++ Raw.Constructor.elim_indices read).
        { apply (recursive_varying_argument_values g v u kn mib ctor params field_values q field
            component head_args field_tuple actual_leaf (declared_name Σ.1) #|locals| older
            field_layout.(field_varying_parameters) field_layout.(field_indices)
            motive_method_width #|raw_uniform| varying_args).
          - exact coherent.
          - intros arg member. rewrite native_width varying_width.
            replace (#|native_locals| + older + #|raw_nonuniform| + #|raw_uniform|)%nat with
              (#|native_locals| + ((#|ctor.(cstr_args)| - S q) +
                (#|raw_nonuniform| + #|raw_uniform|)))%nat by (unfold older; lia).
            exact (proj1 (forallb_forall _ _) raw_args_scope arg member).
          - exact leaf_assignment.
          - have generated_view := model_varying.
            unfold lift_raw_recursive_args in generated_view.
            rewrite skipn_map !map_map in generated_view.
            rewrite native_width -field_uniform_count generated_view.
            apply map_ext. intro arg. apply f_equal.
            rewrite -field_universe. symmetry.
            exact (close_field_term_at_branch field_layout #|ctor.(cstr_args)| q motive_method_width
              #|native_locals| arg position_bound inserted). }
        assert (scrutinee_value : interp g v actual_leaf structural.(aa_arg) ≡
            Raw.Constructor.elim_scrutinee read).
        { rewrite structural_eq.
          apply (structural_field_reads_raw_input g kn mib i k ctor u v params field_values
            decoded_scrutinee opened_parent actual_leaf q field #|locals| field_spine
            component head_args field_tuple).
          - exact (decoded_fields informative).
          - unfold ctor_fits in fits. rw at_ctor in fits. exact (fstS (sndS fits)).
          - exact at_field.
          - exact assumption.
          - replace (q + #|locals|)%nat with (#|locals| + q)%nat by lia.
            unfold actual_leaf. rw (open_hypothesis_preserves_ambient _ _ _ _ _ _ _ _ peeled).
            now unfold branch_env; rw branch_width.
          - exact field_fit.
          - exact field_flags.
          - apply (field_spine_argument_values g v w actual_leaf native_env _ field.(decl_sort)
              native_locals _ _ field_spine field_tuple native_type field_fit field_arguments).
            intros j bound. apply (local_values j). now rw native_width. }
        change (map (fun annot => interp g v actual_leaf annot.(aa_arg)) varying_args ++
          [interp g v actual_leaf structural.(aa_arg)] ≡
          Raw.Constructor.elim_parameters read ++ Raw.Constructor.elim_indices read ++
          [Raw.Constructor.elim_scrutinee read]).
        rewrite (app_assoc (Raw.Constructor.elim_parameters read)
          (Raw.Constructor.elim_indices read) [Raw.Constructor.elim_scrutinee read]).
        exact (fequal2 (@List.app ZFSet) varying_values
          (fequal (fun value => [value]) scrutinee_value)).
Qed.

Local Lemma accepted_actual_recursive_hypotheses {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) (Γ : context) (g : genv) (v : valuation)
    (E : nat -> ZFSet) (mfix : mfixpoint) (i : nat)
    (def : BasicAst.def sort term)
    (kn : kername) (mib : mutual_inductive_body)
    (idecl : one_inductive_body) (u : Instance.t) (s : sort)
    (canonical : mfixpoint) (canonical_def : BasicAst.def sort term)
    (Δ : context) (ci : case_info) (p : predicate term) (scrutinee : term)
    (branches : list (branch term))
     (tuple : ZFSet) (ctor : constructor_body) (k : nat) (actual : branch term)
    (descriptor : eliminator_branch) (params indices field_values : list ZFSet)
    (decoded_scrutinee : ZFSet) (spine : list app_annot) :
  wf (gc := elim_guard_checker) Σ.1 ->
  Graph.fix_prems (gc := elim_guard_checker) Σ g Γ mfix ->
  genv_ok g ->
  Raw.Constructor.Pos.inductive_environment Raw.Constructor.Pure.current_inductive_operations Σ.1 g ->
  satisfies v (global_ext_constraints Σ) ->
  sat_ctx g v E Γ ->
  nth_error mfix i = Some def ->
  declared_inductive Σ.1 (mkInd kn i) mib idecl ->
  PCUICEliminators.gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton canonical_def.(dtype)) ->
  nl (annotation_skeleton def.(dbody)) = nl (annotation_skeleton canonical_def.(dbody)) ->
  elim_body_prefix def.(dbody) Δ (tCase ci p scrutinee branches) ->
  ci.(ci_ind) = mkInd kn i ->
  p.(puinst) = u ->
  tuple ∈ dsetp_spine g v def.(dtype) E ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  parent_constructor_coordinates g v E kn mib def i tuple params indices decoded_scrutinee ->
  ctor_fits g (subst_instance_valuation u v) mib idecl params indices k field_values ->
  decoded_scrutinee ≡ ctor_val idecl k field_values ->
  tsat g (subst_instance_valuation u v) (ptel mib) junk params ->
  (Sort.is_propositional s = false ->
    constructor_branch_assignment_agrees g v u kn mib i k ctor params field_values decoded_scrutinee) ->
  nth_error branches k = Some actual ->
  describes_constructor_branch kn mib u i def idecl k ctor descriptor ->
  actual.(bbody) = mkApps (tRel descriptor.(elim_method_position)) spine ->
  recursive_hypothesis_sort_constraints spine descriptor ->
  let fixed_count := (count_uniform_parameters kn mib + #|mib.(ind_bodies)| +
    #|PCUICEliminators.constructors mib|)%nat in
  let fixed := firstn fixed_count (Constructor.elim_tuple_arguments def.(dtype) tuple) in
  let call_tuple := raw_recursive_call_tuple fixed in
  let field_assignments := g.(g_branch) (mkInd kn i) k u v params decoded_scrutinee in
  let raw_fields := field_values in
  let graph_opened := Entry.elim_entry_environment g v def.(dbody)
    (ctx_env #|mfix| [] E) tuple in
  let graph_branch := ctx_env descriptor.(elim_branch_depth) field_assignments graph_opened in
  let target j args := interp g v (denv g v (fdty mfix j) E args) (dconcl (fdty mfix j)) in
  let reads := raw_constructor_reads g v u kn mib ctor params raw_fields descriptor in
  let step recur := raw_constructor_step g v u kn mib ctor params raw_fields s graph_branch descriptor
    (fun input => recur (call_tuple input)) in
  (forall input, reads input ->
      let child := call_tuple input in
      if child.1 <? #|mfix| then child.2 ∈ dsetp_spine g v (fdty mfix child.1) E else FalseS) ->
  forall recur : nat * ZFSet -> ZFSet,
      (forall input, reads input -> recur (call_tuple input) ∈ target (call_tuple input).1 (call_tuple input).2) ->
      Sort.is_propositional s = false ->
        forall candidate : nat * ZFSet -> ZFSet,
        (forall input, reads input -> candidate (call_tuple input) ≡ recur (call_tuple input)) ->
        let recursive_values := Graph.eliminator_values g v E mfix (fun j args => candidate (j, args)) in
        let actual_opened := Entry.elim_entry_environment g v def.(dbody)
          (ctx_env #|mfix| (List.rev recursive_values) E) tuple in
        let actual_branch := ctx_env #|actual.(bcontext)| field_assignments actual_opened in
          Box (forall position argument source_position locals component varying indices scrutinee,
            nth_error (map aa_arg spine) position = Some argument ->
            nth_error descriptor.(elim_method_arguments) position =
              Some (MethodHypothesis source_position locals component varying indices scrutinee) ->
            raw_method_hypothesis_agreement g v u kn mib ctor params raw_fields actual_branch
              (fun input => recur (call_tuple input)) argument
              (MethodHypothesis source_position locals component varying indices scrutinee)).
Proof.
  intros wf_env premises coherent environment valuation local chosen declared
    generated canonical_at retained_type retained_body opened same_ind same_instance
    tuple_fit at_ctor coordinates fits encoded parameter_fit decoded_fields at_branch described body hypothesis_sorts.
  cbn zeta. intros valid recur typed_reads informative candidate agree.
  unshelve epose proof (accepted_actual_recursive_hypotheses_at_candidate Σ Γ g v E mfix i
    def kn mib idecl u s canonical canonical_def Δ ci p scrutinee branches tuple ctor k actual
    descriptor params indices field_values decoded_scrutinee spine wf_env premises coherent
    environment valuation local chosen declared generated canonical_at retained_type
    retained_body opened same_ind same_instance tuple_fit at_ctor coordinates fits encoded
    parameter_fit decoded_fields at_branch described body hypothesis_sorts valid candidate _ informative _) as [same].
  { intros input reads.
    exact (transpS (fun result => result ∈ _) (sym (agree input reads)) (typed_reads input reads)). }
  { intros component bound. now apply candidate_at_recursive_variable with (core := tCase ci p scrutinee branches). }
  constructor. intros position argument source_position locals component varying child_indices child_scrutinee at_argument at_slot.
  eapply raw_method_hypothesis_agreement_ext.
  - intros input reads. apply sym, agree. now exists position; rw at_slot.
  - exact (same position argument source_position locals component varying child_indices child_scrutinee at_argument at_slot).
Qed.

Local Lemma accepted_actual_branch_spine_values {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) (Γ : context) (g : genv) (v : valuation)
    (E : nat -> ZFSet) (mfix : mfixpoint) (i : nat)
    (def : BasicAst.def sort term)
    (kn : kername) (mib : mutual_inductive_body)
    (idecl : one_inductive_body) (u : Instance.t) (s : sort)
    (canonical : mfixpoint) (canonical_def : BasicAst.def sort term)
    (Δ : context) (ci : case_info) (p : predicate term) (scrutinee : term)
    (branches : list (branch term))
     (tuple : ZFSet) (ctor : constructor_body) (k : nat) (actual : branch term)
    (descriptor : eliminator_branch) (params indices field_values : list ZFSet)
    (decoded_scrutinee : ZFSet) (spine : list app_annot) :
  wf (gc := elim_guard_checker) Σ.1 ->
  Graph.fix_prems (gc := elim_guard_checker) Σ g Γ mfix ->
  genv_ok g ->
  Raw.Constructor.Pos.inductive_environment Raw.Constructor.Pure.current_inductive_operations Σ.1 g ->
  satisfies v (global_ext_constraints Σ) ->
  sat_ctx g v E Γ ->
  nth_error mfix i = Some def ->
  declared_inductive Σ.1 (mkInd kn i) mib idecl ->
  PCUICEliminators.gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton canonical_def.(dtype)) ->
  nl (annotation_skeleton def.(dbody)) = nl (annotation_skeleton canonical_def.(dbody)) ->
  elim_body_prefix def.(dbody) Δ (tCase ci p scrutinee branches) ->
  ci.(ci_ind) = mkInd kn i ->
  p.(puinst) = u ->
  tuple ∈ dsetp_spine g v def.(dtype) E ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  parent_constructor_coordinates g v E kn mib def i tuple params indices decoded_scrutinee ->
  ctor_fits g (subst_instance_valuation u v) mib idecl params indices k field_values ->
  decoded_scrutinee ≡ ctor_val idecl k field_values ->
  tsat g (subst_instance_valuation u v) (ptel mib) junk params ->
  (Sort.is_propositional s = false ->
    constructor_branch_assignment_agrees g v u kn mib i k ctor params field_values decoded_scrutinee) ->
  nth_error branches k = Some actual ->
  describes_constructor_branch kn mib u i def idecl k ctor descriptor ->
  actual.(bbody) = mkApps (tRel descriptor.(elim_method_position)) spine ->
  let fixed_count := (count_uniform_parameters kn mib + #|mib.(ind_bodies)| +
    #|PCUICEliminators.constructors mib|)%nat in
  let fixed := firstn fixed_count (Constructor.elim_tuple_arguments def.(dtype) tuple) in
  let call_tuple := raw_recursive_call_tuple fixed in
  let field_assignments := g.(g_branch) (mkInd kn i) k u v params decoded_scrutinee in
  let raw_fields := field_values in
  let graph_opened := Entry.elim_entry_environment g v def.(dbody)
    (ctx_env #|mfix| [] E) tuple in
  let graph_branch := ctx_env descriptor.(elim_branch_depth) field_assignments graph_opened in
  let target j args := interp g v (denv g v (fdty mfix j) E args) (dconcl (fdty mfix j)) in
  let reads := raw_constructor_reads g v u kn mib ctor params raw_fields descriptor in
  let step recur := raw_constructor_step g v u kn mib ctor params raw_fields s graph_branch descriptor
    (fun input => recur (call_tuple input)) in
  (forall input, reads input ->
      let child := call_tuple input in
      if child.1 <? #|mfix| then child.2 ∈ dsetp_spine g v (fdty mfix child.1) E else FalseS) ->
  forall recur : nat * ZFSet -> ZFSet,
      (forall input, reads input -> recur (call_tuple input) ∈ target (call_tuple input).1 (call_tuple input).2) ->
      Sort.is_propositional s = false ->
        forall candidate : nat * ZFSet -> ZFSet,
        (forall input, reads input -> candidate (call_tuple input) ≡ recur (call_tuple input)) ->
        let recursive_values := Graph.eliminator_values g v E mfix (fun j args => candidate (j, args)) in
        let actual_opened := Entry.elim_entry_environment g v def.(dbody)
          (ctx_env #|mfix| (List.rev recursive_values) E) tuple in
        let actual_branch := ctx_env #|actual.(bcontext)| field_assignments actual_opened in
          forallb (fun annot => negb (Sort.is_propositional annot.(aa_scod))) spine = true ×
          Box (forall position argument source_position locals component varying indices scrutinee,
            nth_error (map aa_arg spine) position = Some argument ->
            nth_error descriptor.(elim_method_arguments) position =
              Some (MethodHypothesis source_position locals component varying indices scrutinee) ->
            raw_method_hypothesis_agreement g v u kn mib ctor params raw_fields actual_branch
              (fun input => recur (call_tuple input)) argument
              (MethodHypothesis source_position locals component varying indices scrutinee)).
Proof.
  intros wf_env premises coherent environment valuation local chosen declared
    generated canonical_at retained_type retained_body opened same_ind same_instance
    tuple_fit at_ctor parent_coordinates fits encoded parameter_fit decoded_fields at_branch described body.
  cbn zeta.
  intros valid recur typed_reads informative candidate agree.
  destruct (Graph.fix_prems_component_typing _ _ _ _ _ _ premises chosen) as [typed_decl typed_body].
  pose proof (accepted_eliminator_sort_agreement Σ Γ mfix i def kn mib idecl u s
    canonical canonical_def Δ ci p scrutinee branches wf_env premises.2.1 typed_decl typed_body
    chosen declared generated canonical_at retained_type retained_body opened same_ind same_instance)
    as sorts.
  destruct (decompose_prod_decls def.(dtype) def.(dsort)) as [[ctx result] rs].
  destruct sorts as (_ & _ & _ & _ & _ & _ & _ & branch_flags & _).
  destruct (branch_flags informative k actual ctor descriptor spine at_ctor at_branch described body)
    as [spine_sorts hypothesis_sorts].
  split; [exact spine_sorts|].
  eapply accepted_actual_recursive_hypotheses; eassumption.
Qed.

Local Lemma accepted_actual_branch_agrees {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) (Γ : context) (g : genv) (v : valuation)
    (E : nat -> ZFSet) (mfix : mfixpoint) (i : nat)
    (def : BasicAst.def sort term)
    (kn : kername) (mib : mutual_inductive_body)
    (idecl : one_inductive_body) (u : Instance.t) (s : sort)
    (canonical : mfixpoint) (canonical_def : BasicAst.def sort term)
    (Δ : context) (ci : case_info) (p : predicate term) (scrutinee : term)
    (branches : list (branch term))
     (tuple : ZFSet) (ctor : constructor_body) (k : nat) (actual : branch term)
    (descriptor : eliminator_branch) (params indices field_values : list ZFSet)
    (decoded_scrutinee : ZFSet) :
  wf (gc := elim_guard_checker) Σ.1 ->
  Graph.fix_prems (gc := elim_guard_checker) Σ g Γ mfix ->
  genv_ok g ->
  Raw.Constructor.Pos.inductive_environment Raw.Constructor.Pure.current_inductive_operations Σ.1 g ->
  satisfies v (global_ext_constraints Σ) ->
  sat_ctx g v E Γ ->
  nth_error mfix i = Some def ->
  declared_inductive Σ.1 (mkInd kn i) mib idecl ->
  PCUICEliminators.gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton canonical_def.(dtype)) ->
  nl (annotation_skeleton def.(dbody)) = nl (annotation_skeleton canonical_def.(dbody)) ->
  elim_body_prefix def.(dbody) Δ (tCase ci p scrutinee branches) ->
  ci.(ci_ind) = mkInd kn i ->
  p.(puinst) = u ->
  tuple ∈ dsetp_spine g v def.(dtype) E ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  parent_constructor_coordinates g v E kn mib def i tuple params indices decoded_scrutinee ->
  ctor_fits g (subst_instance_valuation u v) mib idecl params indices k field_values ->
  decoded_scrutinee ≡ ctor_val idecl k field_values ->
  tsat g (subst_instance_valuation u v) (ptel mib) junk params ->
  (Sort.is_propositional s = false ->
    constructor_branch_assignment_agrees g v u kn mib i k ctor params field_values decoded_scrutinee) ->
  nth_error branches k = Some actual ->
  describes_constructor_branch kn mib u i def idecl k ctor descriptor ->
  let fixed_count := (count_uniform_parameters kn mib + #|mib.(ind_bodies)| +
    #|PCUICEliminators.constructors mib|)%nat in
  let fixed := firstn fixed_count (Constructor.elim_tuple_arguments def.(dtype) tuple) in
  let call_tuple := raw_recursive_call_tuple fixed in
  let field_assignments := g.(g_branch) (mkInd kn i) k u v params decoded_scrutinee in
  let raw_fields := field_values in
  let graph_opened := Entry.elim_entry_environment g v def.(dbody)
    (ctx_env #|mfix| [] E) tuple in
  let graph_branch := ctx_env descriptor.(elim_branch_depth) field_assignments graph_opened in
  let target j args := interp g v (denv g v (fdty mfix j) E args) (dconcl (fdty mfix j)) in
  let reads := raw_constructor_reads g v u kn mib ctor params raw_fields descriptor in
  let step recur := raw_constructor_step g v u kn mib ctor params raw_fields s graph_branch descriptor
    (fun input => recur (call_tuple input)) in
  (forall input, reads input ->
      let child := call_tuple input in
      if child.1 <? #|mfix| then child.2 ∈ dsetp_spine g v (fdty mfix child.1) E else FalseS) ->
  forall recur : nat * ZFSet -> ZFSet,
      (forall input, reads input -> recur (call_tuple input) ∈ target (call_tuple input).1 (call_tuple input).2) ->
      Sort.is_propositional s = false ->
        forall candidate : nat * ZFSet -> ZFSet,
        (forall input, reads input -> candidate (call_tuple input) ≡ recur (call_tuple input)) ->
        let recursive_values := Graph.eliminator_values g v E mfix (fun j args => candidate (j, args)) in
        let actual_opened := Entry.elim_entry_environment g v def.(dbody)
          (ctx_env #|mfix| (List.rev recursive_values) E) tuple in
        step recur ≡ interp g v (ctx_env #|actual.(bcontext)| field_assignments actual_opened) actual.(bbody).
Proof.
  intros wf_env premises coherent environment valuation local chosen declared
    generated canonical_at retained_type retained_body opened same_ind same_instance
    tuple_fit at_ctor parent_coordinates fits encoded parameter_fit decoded_fields at_branch described.
  cbn zeta.
  intros valid recur typed_reads informative candidate agree.
  destruct (selected_branch_application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    described opened at_branch) as [spine body].
  destruct (accepted_actual_branch_spine_values Σ Γ g v E mfix i def kn mib idecl u s canonical
    canonical_def Δ ci p scrutinee branches tuple ctor k actual descriptor params indices
    field_values decoded_scrutinee spine wf_env premises coherent environment valuation local
    chosen declared generated canonical_at retained_type retained_body opened same_ind same_instance
    tuple_fit at_ctor parent_coordinates fits encoded parameter_fit decoded_fields
    at_branch described body valid recur typed_reads
    informative candidate agree) as [flags [recursive_slots]].
  destruct (accepted_actual_method_type_slot kn mib u s i def idecl k ctor descriptor
    canonical canonical_def Δ ci p scrutinee branches actual (proj2 declared) at_ctor
    generated canonical_at retained_type retained_body opened at_branch described)
    as (q & decl & position & found & assumption).
  destruct (described_selected_case_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _
    described opened) as [branch [selected width]].
  rw at_branch in selected. injection selected as <-.
  assert (case_at_result : case_at_declared_result def.(dtype) def.(dbody)).
  { eapply accepted_case_at_declared_result; eassumption. }
  destruct (decompose_prod_decls def.(dtype) def.(dsort))
    as [[type_prefix result] result_sort] eqn:telescope.
  cbn in found.
  have kinds := case_prefix_declaration_kinds _ _ _ _ _ _ _ _ opened case_at_result telescope.
  have slot := f_equal (fun ctx => nth_error ctx q) kinds.
  rewrite !nth_error_map found in slot.
  cbn [option_map] in slot. rewrite assumption in slot.
  destruct (nth_error Δ q) as [body_decl|] eqn:body_slot; [|discriminate slot].
  assert (body_assumption : body_decl.(decl_body) = None).
  { destruct body_decl as [na [value|] ty sort]; [discriminate slot|reflexivity]. }
  assert (head :
    ctx_env descriptor.(elim_branch_depth)
      (g.(g_branch) (mkInd kn i) k u v params decoded_scrutinee)
      (Entry.elim_entry_environment g v def.(dbody) (ctx_env #|mfix| [] E) tuple)
      descriptor.(elim_method_position) ≡
    ctx_env #|actual.(bcontext)| (g.(g_branch) (mkInd kn i) k u v params decoded_scrutinee)
      (Entry.elim_entry_environment g v def.(dbody)
        (ctx_env #|mfix| (List.rev (Graph.eliminator_values g v E mfix (fun j args => candidate (j, args)))) E)
        tuple) descriptor.(elim_method_position)).
  { rw width position. unfold ctx_env at 1 3.
    rewrite (proj2 (Nat.ltb_ge _ _) (ltac:(lia) : #|actual.(bcontext)| <= #|actual.(bcontext)| + q)).
    replace (#|actual.(bcontext)| + q - #|actual.(bcontext)|)%nat with q by lia.
    enough (same : Entry.elim_entry_environment g v def.(dbody) (ctx_env #|mfix| [] E) tuple q =
      Entry.elim_entry_environment g v def.(dbody)
        (ctx_env #|mfix| (List.rev (Graph.eliminator_values g v E mfix (fun j args => candidate (j, args)))) E) tuple q).
    - now rewrite same.
    - eapply opened_assumption_independent; eassumption. }
  destruct (selected_branch_argument_layout _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    described opened at_branch body) as [outer [local_depth [layout _]]].
  have ordinary : forall n, In (tRel n) (map aa_arg spine) ->
    ((n < #|actual.(bcontext)|) + (∑ j decl, n = (#|actual.(bcontext)| + j)%nat ×
      nth_error Δ j = Some decl × decl.(decl_body) = None))%type.
  { intros n member.
    eapply selected_ordinary_slot_from_layout; try eassumption.
    exact (proj2 declared). }
  pose proof (branch_slot_evidence_from_layout _ _ _ _ _ _ _ _ _ _ _ _
    layout ordinary recursive_slots) as slots.
  pose proof (branch_slot_values_agree g v def.(dbody) Δ _ (ctx_env #|mfix| [] E)
    (ctx_env #|mfix| (List.rev (Graph.eliminator_values g v E mfix (fun j args => candidate (j, args)))) E)
    tuple _ _ kn mib u ctor params field_values s _ _ _ informative opened slots) as args.
  rewrite map_map in args.
  unfold raw_constructor_step. rw informative body.
  rewrite width in head |- *.
  refine (trans (fequal2 apps head args) (sym _)).
  exact (interp_informative_spine _ _ _ _ spine flags).
Qed.

(** Relate the generated interleaved method to the actual annotated branch.
    This is local to one constructor. It also supplies typing of the rebuilt
    recursive-call tuple at the callee's actual type and agreement with the
    case's sort annotations. The carrier and strict decrease of a raw field
    read are established independently of this statement. *)
Lemma accepted_branch_with_induction_hypotheses {cf : checker_flags} {pc : PositivityCriterion}
    (Σ : global_env_ext) (Γ : context) (g : genv) (v : valuation)
    (E : nat -> ZFSet) (mfix : mfixpoint) (i : nat)
    (def : BasicAst.def sort term)
    (kn : kername) (mib : mutual_inductive_body)
    (idecl : one_inductive_body) (u : Instance.t) (s : sort)
    (canonical : mfixpoint) (canonical_def : BasicAst.def sort term)
    (Δ : context) (ci : case_info) (p : predicate term) (scrutinee : term)
    (branches : list (branch term)) :
  wf (gc := elim_guard_checker) Σ.1 ->
  Graph.fix_prems (gc := elim_guard_checker) Σ g Γ mfix ->
  genv_ok g ->
  Raw.Constructor.Pos.inductive_environment Raw.Constructor.Pure.current_inductive_operations Σ.1 g ->
  satisfies v (global_ext_constraints Σ) ->
  sat_ctx g v E Γ ->
  nth_error mfix i = Some def ->
  declared_inductive Σ.1 (mkInd kn i) mib idecl ->
  PCUICEliminators.gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error canonical i = Some canonical_def ->
  nl (annotation_skeleton def.(dtype)) = nl (annotation_skeleton canonical_def.(dtype)) ->
  nl (annotation_skeleton def.(dbody)) = nl (annotation_skeleton canonical_def.(dbody)) ->
  elim_body_prefix def.(dbody) Δ (tCase ci p scrutinee branches) ->
  ci.(ci_ind) = mkInd kn i ->
  p.(puinst) = u ->
  let '(_, _, result_sort) := PCUICEliminators.decompose_prod_decls def.(dtype) def.(dsort) in
  Sort.is_propositional s = Sort.is_propositional p.(psort) ×
  Sort.is_propositional s = Sort.is_propositional result_sort ×
  (Sort.is_propositional s = false -> Entry.exposes_informative_case def.(dtype) def.(dbody) = true) ×
  (forall (tuple : ZFSet) (ctor : constructor_body) (k : nat) (actual : branch term)
    (descriptor : eliminator_branch) (params indices field_values : list ZFSet)
    (decoded_scrutinee : ZFSet),
  tuple ∈ dsetp_spine g v def.(dtype) E ->
  nth_error idecl.(ind_ctors) k = Some ctor ->
  parent_constructor_coordinates g v E kn mib def i tuple params indices decoded_scrutinee ->
  ctor_fits g (subst_instance_valuation u v) mib idecl params indices k field_values ->
  decoded_scrutinee ≡ ctor_val idecl k field_values ->
  tsat g (subst_instance_valuation u v) (ptel mib) junk params ->
  (Sort.is_propositional s = false ->
    constructor_branch_assignment_agrees g v u kn mib i k ctor params field_values decoded_scrutinee) ->
  nth_error branches k = Some actual ->
  describes_constructor_branch kn mib u i def idecl k ctor descriptor ->
  let fixed_count := (count_uniform_parameters kn mib + #|mib.(ind_bodies)| +
    #|PCUICEliminators.constructors mib|)%nat in
  let fixed := firstn fixed_count (Constructor.elim_tuple_arguments def.(dtype) tuple) in
  (forall input callee child_idecl,
    raw_constructor_reads g v u kn mib ctor params field_values descriptor input ->
    nth_error mfix (Raw.Constructor.elim_component input) = Some callee ->
    nth_error mib.(ind_bodies) (Raw.Constructor.elim_component input) = Some child_idecl ->
    Box (#|fixed| ≡ fixed_count ∧ raw_recursive_input_fits g v u kn mib child_idecl
      (firstn (count_uniform_parameters kn mib) fixed) input)) ->
  constructor_step_evidence g v E mfix i def kn mib u s tuple ctor k actual descriptor
    params field_values decoded_scrutinee).

Proof.
  intros wf_env premises coherent environment valuation local chosen declared
    generated canonical_at retained_type retained_body opened same_ind same_instance.
  assert (sorts :
  let '(_, _, result_sort) := PCUICEliminators.decompose_prod_decls def.(dtype) def.(dsort) in
  Sort.is_propositional s = Sort.is_propositional p.(psort) ×
  Sort.is_propositional s = Sort.is_propositional result_sort ×
  (Sort.is_propositional s = false -> Entry.exposes_informative_case def.(dtype) def.(dbody) = true)).
  { eapply accepted_case_sort_agreement; eassumption. }
  destruct (PCUICEliminators.decompose_prod_decls def.(dtype) def.(dsort)) as [[prefix result] result_sort].
  destruct sorts as [case_sort [leaf_sort informative]].
  split; [exact case_sort|]. split; [exact leaf_sort|]. split; [exact informative|].
  intros tuple ctor k actual descriptor params indices fields value tuple_fit at_ctor parent_coordinates fits
    encoded parameter_fit decoded_fields at_branch described native_reads.
  constructor. cbn zeta. split.
  - eapply accepted_recursive_read_tuple_valid; eassumption.
  - intros recur typed_reads. split.
    + eapply accepted_method_result_member; try eassumption.
      eapply accepted_recursive_read_tuple_valid; eassumption.
    + intros informative_sort candidate agrees.
      eapply accepted_actual_branch_agrees; try eassumption.
      eapply accepted_recursive_read_tuple_valid; eassumption.
Qed.

Section GuardModelAssembly.
Context (g : genv) (v : valuation) (E : nat -> ZFSet) (mfix : mfixpoint).
Context (kn : kername) (mib : mutual_inductive_body) (u : Instance.t) (s : sort).
Context (canonical : mfixpoint) (metadata : list eliminator_component_metadata).

Let nuniform := count_uniform_parameters kn mib.
Let fixed_count := (nuniform + #|mib.(ind_bodies)| + #|PCUICEliminators.constructors mib|)%nat.

(** The node includes all supplied arguments. Its inductive input contains
    only the changing parameters, indices, and structural argument. *)
Definition graph_fixed_arguments (node : nat * ZFSet) :=
  firstn fixed_count (Raw.Constructor.elim_tuple_arguments (fdty mfix node.1) node.2).

Definition graph_inductive_input (node : nat * ZFSet) : Raw.Constructor.eliminator_input :=
  let args := match nth_error metadata node.1 with
    | Some entry => entry.(component_arguments)
    | None => []
    end in
  Raw.Constructor.elim_decode_input g v (fdty mfix node.1) E node.2 node.1
    mib.(ind_npars) nuniform args.

Context (entries : All2i (describes_eliminator_component kn mib u s canonical) 0 mfix metadata).

Lemma graph_metadata_at i def :
  nth_error mfix i = Some def ->
  ∑ entry, nth_error metadata i = Some entry ×
    describes_eliminator_component kn mib u s canonical i def entry.
Proof.
  intros chosen.
  exact (All2i_nth_error_l _ _ _ _ _ _ entries chosen).
Qed.

Context {cf : checker_flags} {pc : PositivityCriterion} (Σ : global_env_ext).
Context (wf_env : wf (gc := elim_guard_checker) Σ.1).
Context (declared : lookup_env Σ.1 kn = Some (InductiveDecl mib)).

Lemma graph_parameter_count :
  context_assumptions mib.(ind_params) = mib.(ind_npars).
Proof.
  destruct (lookup_on_global_env wf_env declared) as [earlier [_ [_ formed]]].
  exact (onNpars formed).
Qed.

Lemma graph_node_input_data i def entry tuple :
  nth_error mfix i = Some def ->
  nth_error metadata i = Some entry ->
  describes_eliminator_component kn mib u s canonical i def entry ->
  tuple ∈ dsetp_spine g v def.(dtype) E ->
  let node := (i, tuple) in
  let input := graph_inductive_input node in
  let fixed := graph_fixed_arguments node in
  let uniform := firstn nuniform fixed in
  let params := uniform ++ Raw.Constructor.elim_parameters input in
  #|fixed| ≡ fixed_count ∧
  #|params| ≡ mib.(ind_npars) ∧
  Raw.Constructor.elim_scrutinee input ∈ g.(g_ind) (mkInd kn i) u v
    (Raw.Constructor.elim_carrier_arguments uniform input) ∧
  firstn mib.(ind_npars)
    (map (interp g v (fun j => denv g v def.(dtype) E tuple (S j)))
      entry.(component_arguments)) ≡ params.
Proof.
  cbn zeta. intros chosen entry_at described tuple_fit.
  destruct described as (uniform & nonuniform & methods & prefix & na & sA & result & result_sort
    & at_component & split_params & method_count & methods_length & prefix_length &
    prefix_arguments & args_layout & telescope & _).
  destruct (Raw.Alignment.eliminator_input_from_telescope g v E Σ kn mib u s i
    entry.(component_idecl) def uniform nonuniform methods prefix na sA result result_sort
    entry.(component_arguments) wf_env declared split_params method_count
    prefix_arguments args_layout telescope) as [prefix_count [input_fits]].
  destruct (input_fits tuple tuple_fit) as [params_length [_ [parameter_values in_carrier]]].
  unfold graph_inductive_input, graph_fixed_arguments in *.
  cbn [fst snd]. rw entry_at.
  have ty_eq : fdty mfix i = def.(dtype) by (unfold fdty; now rw chosen).
  rw ty_eq.
  split.
  { rw length_firstn (Raw.Constructor.elim_tuple_arguments_length _ _ _ _ _ _ telescope).
    cbn [context_assumptions decl_body vass].
    have enough : fixed_count <= S (context_assumptions prefix).
    { unfold fixed_count, nuniform. lia. }
    now rw (Nat.min_l _ _ enough). }
  rw firstn_firstn Nat.min_l; [unfold fixed_count; lia|].
  split; [exact params_length|]. split; [exact in_carrier|exact parameter_values].
Qed.

(** The tuple typing supplied at a branch is enough to reconstruct the
    exact child in the whole mutual block. *)
Lemma graph_rebuilt_child fixed input :
  #|fixed| ≡ fixed_count ->
  #|Raw.Constructor.elim_parameters input| ≡ Nat.min (mib.(ind_npars) - nuniform)
    (#|Raw.Constructor.elim_parameters input| + #|Raw.Constructor.elim_indices input|) ->
  let node := raw_recursive_call_tuple fixed input in
  (if node.1 <? #|mfix| then node.2 ∈ dsetp_spine g v (fdty mfix node.1) E else FalseS) ->
  graph_fixed_arguments node ≡ fixed ∧ graph_inductive_input node ≡ input.
Proof.
  intros fixed_size params_split. cbn zeta.
  destruct input as [j changing indices child].
  cbn [raw_recursive_call_tuple Raw.Constructor.elim_component
    Raw.Constructor.elim_parameters Raw.Constructor.elim_indices Raw.Constructor.elim_scrutinee fst snd].
  destruct (Nat.ltb_spec j #|mfix|) as [bound|outside]; [|intros bad; destruct bad].
  intros fit.
  destruct (nth_error mfix j) as [def|] eqn:chosen; [|apply nth_error_None in chosen; lia].
  destruct (graph_metadata_at j def chosen) as [entry [entry_at described]].
  have ty_eq : fdty mfix j = def.(dtype) by (unfold fdty; now rw chosen).
  rw ty_eq in fit.
  apply (Raw.Constructor.Contract.eqS_nat_elim _ _ _ fixed_size). intros size.
  unfold graph_fixed_arguments, graph_inductive_input.
  cbn [fst snd]. rw entry_at ty_eq.
  exact (rebuilt_component_coordinates Σ g v E kn mib u s canonical def entry j
    {| Raw.Constructor.elim_component := j; Raw.Constructor.elim_parameters := changing;
       Raw.Constructor.elim_indices := indices; Raw.Constructor.elim_scrutinee := child |}
    fixed wf_env declared graph_parameter_count described eq_refl size params_split fit).
Qed.

Let graph_uniform_parameters (fixed : list ZFSet) := firstn nuniform fixed.
Let graph_valid_carrier (fixed : list ZFSet) (input : Raw.Constructor.eliminator_input) :=
  Raw.Constructor.elim_scrutinee input ∈
    g.(g_ind) (mkInd kn (Raw.Constructor.elim_component input)) u v
      (Raw.Constructor.elim_carrier_arguments (graph_uniform_parameters fixed) input).

Let graph_valid_node (node : nat * ZFSet) : SProp :=
  if node.1 <? #|mfix| then node.2 ∈ dsetp_spine g v (fdty mfix node.1) E else FalseS.

Let graph_child := Raw.Constructor.eliminator_tuple_child g v E mfix graph_valid_carrier
  graph_fixed_arguments graph_uniform_parameters graph_inductive_input kn mib u.

(** Reconstruct a child's full argument tuple and retain its exact raw
    field-read witness for the two constructor induction proofs. *)
Lemma graph_read_child i def entry tuple k ctor descriptor fields child :
  genv_ok g ->
  #|u| = #|abstract_instance mib.(ind_universes)| ->
  recursive_instances_are_abstract kn mib ->
  nth_error mfix i = Some def ->
  nth_error metadata i = Some entry ->
  describes_eliminator_component kn mib u s canonical i def entry ->
  tuple ∈ dsetp_spine g v def.(dtype) E ->
  nth_error entry.(component_idecl).(ind_ctors) k = Some ctor ->
  describes_constructor_branch kn mib u i def entry.(component_idecl) k ctor descriptor ->
  let node := (i, tuple) in
  let input := graph_inductive_input node in
  let fixed := graph_fixed_arguments node in
  let uniform := graph_uniform_parameters fixed in
  let params := uniform ++ Raw.Constructor.elim_parameters input in
  ctor_fits g (subst_instance_valuation u v) mib entry.(component_idecl) params
    (Raw.Constructor.elim_indices input) k fields ->
  raw_constructor_reads g v u kn mib ctor params fields descriptor child ->
  let call := raw_recursive_call_tuple fixed child in
  graph_valid_node call ->
  graph_fixed_arguments call ≡ fixed ∧ graph_inductive_input call ≡ child ∧
    graph_valid_carrier fixed child ∧
    Raw.Constructor.elim_raw_field_reads g kn mib u v uniform ctor params fields child.
Proof.
  intros coherent length_u instances chosen entry_at described tuple_fit at_ctor described_ctor.
  cbn zeta. intros fits reads typed_call.
  pose proof (graph_node_input_data i def entry tuple chosen entry_at described tuple_fit) as node_data.
  destruct node_data as [fixed_size [params_size _]].
  have params_split := raw_constructor_read_parameter_count _ _ _ _ _ _ _ _ _ _ reads.
  destruct (graph_rebuilt_child (graph_fixed_arguments (i, tuple)) child
    fixed_size params_split typed_call) as [same_fixed same_input].
  split; [exact same_fixed|]. split; [exact same_input|].
  destruct described as (uniform & nonuniform & methods & prefix & na & sA & result &
    result_sort & at_component & _).
  destruct (RawUniformArguments.raw_uniform_parameter_partition kn mib graph_parameter_count)
    as (raw_uniform & raw_nonuniform & partition & raw_count).
  apply (Raw.Constructor.Contract.eqS_nat_elim _ _ _ params_size). intros params_length.
  apply (Raw.Constructor.Contract.eqS_nat_elim _ _ _ fixed_size). intros count_fixed.
  pose (fixed := graph_fixed_arguments (i, tuple)).
  pose (uniform_values := graph_uniform_parameters fixed).
  pose (params := uniform_values ++ Raw.Constructor.elim_parameters (graph_inductive_input (i, tuple))).
  assert (uniform_length : #|uniform_values| = nuniform).
  { unfold uniform_values, graph_uniform_parameters. rw length_firstn count_fixed.
    apply Nat.min_l. unfold fixed_count. lia. }
  have exact_uniform : firstn nuniform params = uniform_values.
  { unfold params. rw -uniform_length firstn_app firstn_all Nat.sub_diag /= app_nil_r.
    reflexivity. }
  have count_exact : #|params| = context_assumptions mib.(ind_params)
    by rw graph_parameter_count params_length.
  have native := described_constructor_reads g v u kn mib i def entry.(component_idecl) ctor k
    raw_uniform raw_nonuniform params (Raw.Constructor.elim_indices (graph_inductive_input (i, tuple)))
    fields descriptor child coherent length_u instances at_component at_ctor partition raw_count
    count_exact fits described_ctor reads.
  fold nuniform in native. rw exact_uniform in native.
  exact native.
Qed.

Context (pst : @PositivityStable pc) (Γ : context).
Context (premises : Graph.fix_prems (gc := elim_guard_checker) Σ g Γ mfix).
Context (coherent : genv_ok g)
  (environment : Raw.Constructor.Pos.inductive_environment
    Raw.Constructor.Pure.current_inductive_operations Σ.1 g).
Context (universe_values : satisfies v (global_ext_constraints Σ))
  (local_values : sat_ctx g v E Γ).

Let graph_case_info i :=
  {| ci_ind := mkInd kn i; ci_npar := mib.(ind_npars); ci_relevance := relevance_of_sort s |}.

(** A read from a constructor field is typed in the raw parameter and
    index telescopes. The parent fixes the uniform values and the actual
    callee case certifies the permitted elimination for the child's carrier. *)
Local Lemma graph_native_read_telescope_fit i def entry tuple k ctor descriptor fields :
  recursive_instances_are_abstract kn mib ->
  #|u| = #|abstract_instance mib.(ind_universes)| ->
  satisfies (subst_instance_valuation u v) (global_ext_constraints (Σ.1, mib.(ind_universes))) ->
  nth_error mfix i = Some def ->
  nth_error metadata i = Some entry ->
  describes_eliminator_component kn mib u s canonical i def entry ->
  tuple ∈ dsetp_spine g v def.(dtype) E ->
  nth_error entry.(component_idecl).(ind_ctors) k = Some ctor ->
  describes_constructor_branch kn mib u i def entry.(component_idecl) k ctor descriptor ->
  let node := (i, tuple) in
  let input := graph_inductive_input node in
  let fixed := graph_fixed_arguments node in
  let uniform := graph_uniform_parameters fixed in
  let params := uniform ++ Raw.Constructor.elim_parameters input in
  ctor_fits g (subst_instance_valuation u v) mib entry.(component_idecl) params
    (Raw.Constructor.elim_indices input) k fields ->
  forall child callee child_idecl,
    raw_constructor_reads g v u kn mib ctor params fields descriptor child ->
    nth_error mfix (Raw.Constructor.elim_component child) = Some callee ->
    nth_error mib.(ind_bodies) (Raw.Constructor.elim_component child) = Some child_idecl ->
    Box (#|fixed| ≡ fixed_count ∧ raw_recursive_input_fits g v u kn mib child_idecl uniform child).
Proof.
  intros instances length_u constraints chosen entry_at described tuple_fit at_ctor described_ctor.
  cbn zeta. intros fits child callee child_idecl reads at_callee at_child.
  destruct (graph_metadata_at _ _ at_callee) as [child_entry [_ described_child]].
  destruct described_child as (_ & _ & _ & _ & _ & _ & _ & _ & at_child_entry &
    _ & _ & _ & _ & _ & _ & _ & focus & _).
  destruct (case_typing_from_fix_prems Σ g Γ mfix _ callee (graph_case_info _) u
    premises at_callee focus) as (Δc & child_predicate & scrutinee & branches & opened & instance_eq & case_evidence).
  assert (block_declared : declared_minductive Σ.1 kn mib)
    by now apply declared_minductive_from_gen.
  have child_declared : declared_inductive Σ.1
    (mkInd kn (Raw.Constructor.elim_component child)) mib child_idecl :=
    conj block_declared at_child.
  pose proof (Raw.Constructor.typed_case_constructor_restrictions (pst := pst) _ _ _ _ _ _
    case_evidence v wf_env universe_values) as restrictions.
  cbn zeta in restrictions.
  destruct (elim_case_declared _ _ _ _ _ _ case_evidence) as [case_declared case_component].
  pose proof (declared_minductive_to_gen (wfΣ := wf_env) case_declared) as case_lookup.
  change (lookup_env Σ.1 kn = Some (InductiveDecl (elim_case_block _ _ _ _ _ _ case_evidence)))
    in case_lookup.
  rw declared in case_lookup. injection case_lookup as block_eq.
  change (nth_error (elim_case_block _ _ _ _ _ _ case_evidence).(ind_bodies)
    (Raw.Constructor.elim_component child) =
    Some (elim_case_component _ _ _ _ _ _ case_evidence)) in case_component.
  rw -block_eq at_child in case_component. injection case_component as component_eq.
  rw -component_eq in restrictions.
  destruct restrictions as [allowed _].
  pose proof (graph_node_input_data i def entry tuple chosen entry_at described tuple_fit) as data.
  have fixed_size := fstS data.
  have params_size := fstS (sndS data).
  destruct described as (_ & _ & _ & _ & _ & _ & _ & _ & at_component & _).
  destruct (RawUniformArguments.raw_uniform_parameter_partition kn mib graph_parameter_count)
    as (raw_uniform & raw_nonuniform & partition & raw_count).
  constructor. split; [exact fixed_size|].
  apply (Raw.Constructor.Contract.eqS_nat_elim _ _ _ params_size). intros params_length.
  apply (Raw.Constructor.Contract.eqS_nat_elim _ _ _ fixed_size). intros count_fixed.
  pose (fixed := graph_fixed_arguments (i, tuple)).
  pose (uniform_values := graph_uniform_parameters fixed).
  pose (params := uniform_values ++ Raw.Constructor.elim_parameters (graph_inductive_input (i, tuple))).
  have uniform_length : #|uniform_values| = nuniform.
  { unfold uniform_values, graph_uniform_parameters. rw length_firstn count_fixed.
    apply Nat.min_l. unfold fixed_count. lia. }
  have exact_uniform : firstn nuniform params = uniform_values.
  { unfold params. rw -uniform_length firstn_app firstn_all Nat.sub_diag /= app_nil_r.
    reflexivity. }
  have count_exact : #|params| = context_assumptions mib.(ind_params)
    by rw graph_parameter_count params_length.
  have read := described_constructor_reads g v u kn mib i def entry.(component_idecl) ctor k
    raw_uniform raw_nonuniform params (Raw.Constructor.elim_indices (graph_inductive_input (i, tuple)))
    fields descriptor child coherent length_u instances at_component at_ctor partition raw_count
    count_exact fits described_ctor reads.
  have carrier := fstS read.
  fold nuniform in carrier. rw exact_uniform in carrier.
  have split := raw_constructor_read_parameter_count _ _ _ _ _ _ _ _ _ _ reads.
  fold nuniform in split.
  have uniform_bound : #|uniform_values| <= mib.(ind_npars)
    by rw uniform_length; apply count_uniform_parameters_bound.
  assert (exact_split : #|Raw.Constructor.elim_parameters child| ≡
      Nat.min (mib.(ind_npars) - #|uniform_values|)
        (#|Raw.Constructor.elim_parameters child| + #|Raw.Constructor.elim_indices child|)).
  { now rw uniform_length. }
  destruct (Raw.Constructor.constructor_input_telescope_fit _ _ _ environment
    (mkInd kn (Raw.Constructor.elim_component child)) mib child_idecl u v uniform_values
    (Raw.Constructor.elim_parameters child) (Raw.Constructor.elim_indices child)
    (Raw.Constructor.elim_scrutinee child) child_predicate.(psort)
    child_declared constraints allowed uniform_bound exact_split carrier) as [native].
  unfold raw_recursive_input_fits. fold nuniform uniform_values.
  rw -uniform_length.
  exact (mkAndS (fstS native) (mkAndS (fstS (sndS native))
    (mkAndS (fstS (sndS (sndS native))) (mkAndS (sndS (sndS (sndS native))) carrier)))).
Qed.

(** Original case typing gives the universe and elimination conditions.
    The retained shape identifies the case coordinates at each tuple. *)
Lemma graph_component_case i def entry :
  PCUICEliminators.gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  nth_error mfix i = Some def ->
  nth_error metadata i = Some entry ->
  describes_eliminator_component kn mib u s canonical i def entry ->
  let ci := graph_case_info i in
  let idecl := entry.(component_idecl) in
  let '(_, _, result_sort) := PCUICEliminators.decompose_prod_decls def.(dtype) def.(dsort) in
  ∑ Δ p scrutinee branches,
    elim_body_prefix def.(dbody) Δ (tCase ci p scrutinee branches) ×
    p.(puinst) = u ×
    is_allowed_ind_elimination idecl.(ind_kelim) p.(psort) ×
    (#|u| = #|abstract_instance mib.(ind_universes)|) ×
    satisfies (subst_instance_valuation u v) (global_ext_constraints (Σ.1, mib.(ind_universes))) ×
    Sort.is_propositional s = Sort.is_propositional p.(psort) ×
    Sort.is_propositional s = Sort.is_propositional result_sort ×
    (Sort.is_propositional s = false -> Entry.exposes_informative_case def.(dtype) def.(dbody) = true) ×
    Box (forall ambient tuple,
      let opened := Entry.elim_entry_environment g v def.(dbody) ambient tuple in
      map (interp g v opened) p.(pparams) ≡
        firstn mib.(ind_npars) (map (interp g v (fun j => denv g v def.(dtype) E tuple (S j)))
          entry.(component_arguments)) ∧
      interp g v opened scrutinee ≡ denv g v def.(dtype) E tuple 0) ×
    (recursive_instances_are_abstract kn mib ->
    forall tuple k ctor actual descriptor fields,
      let node := (i, tuple) in
      let input := graph_inductive_input node in
      let params := graph_uniform_parameters (graph_fixed_arguments node) ++
        Raw.Constructor.elim_parameters input in
      let indices := Raw.Constructor.elim_indices input in
      let value := Raw.Constructor.elim_scrutinee input in
      tuple ∈ dsetp_spine g v def.(dtype) E ->
      nth_error idecl.(ind_ctors) k = Some ctor ->
      ctor_fits g (subst_instance_valuation u v) mib idecl params indices k fields ->
      value ≡ ctor_val idecl k fields ->
      tsat g (subst_instance_valuation u v) (ptel mib) junk params ->
      (Sort.is_propositional s = false ->
        constructor_branch_assignment_agrees g v u kn mib i k ctor params fields value) ->
      nth_error branches k = Some actual ->
      describes_constructor_branch kn mib u i def idecl k ctor descriptor ->
      constructor_step_evidence g v E mfix i def kn mib u s tuple ctor k actual descriptor
        params fields value).
Proof.
  cbn zeta. intros generated chosen entry_at described.
  pose proof described as component_layout.
  destruct component_layout as (uniform & nonuniform & methods & prefix & na & sA & result & result_sort
    & at_component & split_params & method_count & methods_length & prefix_length &
    prefix_arguments & args_layout & telescope & focus & aligned & branch_layout &
    canonical_def & canonical_at & retained_type & retained_body).
  destruct (case_typing_from_fix_prems Σ g Γ mfix i def (graph_case_info i) u
    premises chosen focus) as (Δ & p & scrutinee & branches & opened & instance_eq & case_evidence).
  assert (block_declared : declared_minductive Σ.1 kn mib).
  { now apply declared_minductive_from_gen. }
  have component_declared : declared_inductive Σ.1 (mkInd kn i) mib entry.(component_idecl)
    := conj block_declared at_component.
  pose proof (Raw.Constructor.typed_case_constructor_restrictions (pst := pst) _ _ _ _ _ _
    case_evidence v wf_env universe_values) as restrictions.
  cbn zeta in restrictions.
  destruct (elim_case_declared _ _ _ _ _ _ case_evidence) as [case_declared case_component].
  pose proof (declared_minductive_to_gen (wfΣ := wf_env) case_declared) as case_lookup.
  change (lookup_env Σ.1 kn = Some (InductiveDecl (elim_case_block _ _ _ _ _ _ case_evidence)))
    in case_lookup.
  rw declared in case_lookup. injection case_lookup as block_eq.
  change (nth_error (elim_case_block _ _ _ _ _ _ case_evidence).(ind_bodies) i =
    Some (elim_case_component _ _ _ _ _ _ case_evidence)) in case_component.
  rw -block_eq at_component in case_component. injection case_component as component_eq.
  rw -block_eq -component_eq instance_eq in restrictions.
  destruct restrictions as [allowed [length_u constraints]].
  have branch_contract := accepted_branch_with_induction_hypotheses Σ Γ g v E mfix i def
    kn mib entry.(component_idecl) u s canonical canonical_def Δ (graph_case_info i) p scrutinee branches
    wf_env premises coherent environment universe_values local_values chosen component_declared
    generated canonical_at retained_type retained_body opened eq_refl instance_eq.
  rw telescope in branch_contract |- *.
  destruct branch_contract as [case_sort [leaf_sort [informative branch_contract]]].
  exists Δ, p, scrutinee, branches.
  split; [exact opened|]. split; [exact instance_eq|]. split; [exact allowed|].
  split; [exact length_u|]. split; [exact constraints|]. split; [exact case_sort|].
  split; [exact leaf_sort|]. split; [exact informative|]. split.
  - constructor. intros ambient tuple.
    pose proof (Raw.Alignment.uniform_context_counts kn mib u uniform nonuniform
      graph_parameter_count split_params) as counts.
    pose proof (fst counts) as uniform_count.
    pose proof (snd counts) as total_count.
    rewrite <- count_uniform_parameters_skeleton in uniform_count.
    have methods_size : #|methods| = #|PCUICEliminators.constructors (guard_block_skeleton mib)|
      by now rw constructors_skeleton_count.
    exact (CaseAlignment.accepted_case_coordinates_agree kn mib u s canonical i
      canonical_def def Δ (graph_case_info i) p scrutinee branches entry.(component_idecl)
      uniform nonuniform methods prefix na sA result result_sort entry.(component_arguments)
      g v ambient E tuple generated canonical_at retained_body opened aligned at_component
      split_params uniform_count total_count methods_size prefix_length prefix_arguments args_layout telescope).
  - intros instances. cbn zeta. intros tuple k ctor actual descriptor fields
      typed at_ctor fits same_value parameter_fit decoded_fields at_actual at_descriptor.
    have ty_eq : fdty mfix i = def.(dtype) by (unfold fdty; now rw chosen).
    eapply branch_contract; try eassumption.
    2: { intros child callee child_idecl reads at_callee at_child.
         have native := graph_native_read_telescope_fit i def entry tuple k ctor descriptor fields
           instances length_u constraints chosen entry_at described typed at_ctor at_descriptor fits
           child callee child_idecl reads at_callee at_child.
         unfold graph_fixed_arguments, graph_uniform_parameters in native.
         cbn [fst snd] in native. now rw ty_eq in native. }
    unfold parent_constructor_coordinates. rw telescope.
    unfold graph_inductive_input, graph_fixed_arguments, graph_uniform_parameters.
    cbn [fst snd].
    have uniform_bound : nuniform <= fixed_count by (unfold fixed_count; lia).
    rw entry_at ty_eq firstn_firstn (Nat.min_l _ _ uniform_bound).
    repeat split; reflexivity.
Qed.

(** In a proof-valued constructor step, recursive fields only have to
    supply the unique proof value at their actual child tuples. *)
Lemma graph_proof_valued_constructor_step :
  Gen.gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  recursive_instances_are_abstract kn mib ->
  Sort.is_propositional s = true ->
  forall fixed, Raw.Constructor.Pure.rec_step_spine g kn mib u v
    (Raw.Constructor.proof_valued_tuple_motive g kn mib v E mfix
      graph_fixed_arguments graph_inductive_input fixed).
Proof.
  intros generated recursive_instances proof_sort fixed.
  intros j idecl k ctor params indices fields component chosen params_length
    params_typed fits ihs i tuple bound tuple_fit fixed_eq
    [component_eq [arguments_eq value_eq]].
  have same_component : j ≡ i := component_eq.
  apply (Raw.Constructor.Contract.eqS_nat_elim _ _ _ same_component).
  intros <-.
  destruct (nth_error mfix j) as [def|] eqn:chosen_def;
    [|apply nth_error_None in chosen_def; lia].
  destruct (graph_metadata_at j def chosen_def) as [entry [entry_at described]].
  have ty_eq : fdty mfix j = def.(dtype) by (unfold fdty; now rw chosen_def).
  change (tuple ∈ dsetp_spine g v (fdty mfix j) E) in tuple_fit.
  have typed := tuple_fit. rw ty_eq in typed.
  destruct described as (uniform & nonuniform & methods & prefix & na & sA & result & result_sort
    & at_component & split_params & method_count & methods_length & prefix_length &
    prefix_arguments & args_layout & telescope & focus & aligned & branch_layout &
    canonical_def & canonical_at & retained_type & retained_body).
  have described : describes_eliminator_component kn mib u s canonical j def entry.
  { exists uniform, nonuniform, methods, prefix, na, sA, result, result_sort.
    repeat split; try assumption. now exists canonical_def. }
  have view := graph_component_case j def entry generated chosen_def entry_at described.
  rw telescope in view.
  destruct view as (Δ & p & scrutinee & branches & opened & instance_eq & allowed & length_u & constraints &
      case_sort & leaf_sort & informative & coordinates & branch_step).
  have same_idecl : idecl = entry.(component_idecl) by congruence.
  subst idecl.
  destruct (All2i_nth_error_l _ _ _ _ _ _ branch_layout chosen)
    as [descriptor [descriptor_at described_ctor]].
  destruct (described_selected_case_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _
    described_ctor opened) as [actual [at_actual _]].
  pose (input := graph_inductive_input (j, tuple)).
  pose (parent_fixed := graph_fixed_arguments (j, tuple)).
  pose (actual_params := graph_uniform_parameters parent_fixed ++ Raw.Constructor.elim_parameters input).
  pose (actual_indices := Raw.Constructor.elim_indices input).
  pose proof (fstS (sndS (graph_node_input_data j def entry tuple
    chosen_def entry_at described typed))) as params_size.
  assert (arguments_eq' : params ++ indices ≡ actual_params ++ actual_indices).
  { change (params ++ indices ≡
      (graph_uniform_parameters fixed ++ Raw.Constructor.elim_parameters input) ++ actual_indices)
      in arguments_eq.
    exact (trans arguments_eq (fequal (fun xs =>
      (graph_uniform_parameters xs ++ Raw.Constructor.elim_parameters input) ++ actual_indices)
      (sym fixed_eq))). }
  have same_params := fequal (firstn mib.(ind_npars)) arguments_eq'.
  have same_indices := fequal (skipn mib.(ind_npars)) arguments_eq'.
  apply (Raw.Constructor.Contract.eqS_nat_elim _ _ _ params_size). intros actual_params_size.
  rw (firstn_app_left _ _ _ (sym_eq params_length))
    (firstn_app_left _ _ _ (sym_eq actual_params_size)) in same_params.
  rw (skipn_all_app_eq _ _ _ (sym_eq params_length))
    (skipn_all_app_eq _ _ _ (sym_eq actual_params_size)) in same_indices.
  have actual_fits := transp2S (fun params indices =>
    ctor_fits g (subst_instance_valuation u v) mib entry.(component_idecl) params indices k fields)
    same_params same_indices fits.
  have actual_params_typed := transpS (tsat g (subst_instance_valuation u v) (ptel mib) junk)
    same_params params_typed.
  destruct (branch_step recursive_instances tuple k ctor actual descriptor fields
    typed chosen actual_fits (sym value_eq) actual_params_typed
    ltac:(intro informative_sort; rewrite proof_sort in informative_sort; discriminate)
    at_actual described_ctor) as [[child_typed step_typed]].
  have actual_fixed : parent_fixed =
      firstn fixed_count (Raw.Constructor.elim_tuple_arguments def.(dtype) tuple)
    by (unfold parent_fixed, graph_fixed_arguments; cbn [fst snd]; now rw ty_eq).
  change (forall child, raw_constructor_reads g v u kn mib ctor actual_params fields descriptor child ->
    graph_valid_node (raw_recursive_call_tuple
      (firstn fixed_count (Raw.Constructor.elim_tuple_arguments def.(dtype) tuple)) child))
    in child_typed.
  rw -actual_fixed in child_typed.
  assert (proof_child : forall child,
    raw_constructor_reads g v u kn mib ctor actual_params fields descriptor child ->
    let call := raw_recursive_call_tuple parent_fixed child in
    ∅ ∈ interp g v (denv g v (fdty mfix call.1) E call.2) (dconcl (fdty mfix call.1))).
  { intros child reads. cbn zeta.
    have call_fit := child_typed child reads.
    destruct (graph_read_child j def entry tuple k ctor descriptor fields child
      coherent length_u recursive_instances chosen_def entry_at described typed chosen described_ctor
      actual_fits reads call_fit) as [child_fixed [child_input [_ raw_read]]].
    pose (call := raw_recursive_call_tuple parent_fixed child).
    fold call in child_fixed, child_input, call_fit |- *.
    pose proof fits as child_fields.
    change (ctor_fits g (subst_instance_valuation u v) mib entry.(component_idecl)
      params indices k fields) in child_fields.
    unfold ctor_fits in child_fields. rw chosen in child_fields.
    destruct child_fields as [_ [fields_typed _]].
    have native_read := transpS (fun params =>
      Raw.Constructor.elim_raw_field_reads g kn mib u v (graph_uniform_parameters parent_fixed)
        ctor params fields child) (sym same_params) raw_read.
    have native_ih := Raw.Constructor.elim_raw_field_read_ih g kn mib u v
      (graph_uniform_parameters parent_fixed)
      (Raw.Constructor.proof_valued_tuple_motive g kn mib v E mfix
        graph_fixed_arguments graph_inductive_input fixed)
      j entry.(component_idecl) k ctor params fields child coherent length_u recursive_instances
      component chosen fields_typed ihs native_read.
    unfold graph_valid_node in call_fit.
    destruct (Nat.ltb_spec call.1 #|mfix|) as [call_bound|outside]; [|destruct call_fit].
    have same_prefix := trans child_fixed fixed_eq.
    assert (match_child : Raw.Constructor.elim_input_matches
        (graph_uniform_parameters fixed) child.(Raw.Constructor.elim_component)
        (Raw.Constructor.elim_carrier_arguments (graph_uniform_parameters parent_fixed) child)
        child.(Raw.Constructor.elim_scrutinee) (graph_inductive_input call)).
    { unfold Raw.Constructor.elim_input_matches.
      split; [exact (fequal Raw.Constructor.elim_component (sym child_input))|].
      split; [|exact (fequal Raw.Constructor.elim_scrutinee (sym child_input))].
      exact (trans (fequal (fun xs => Raw.Constructor.elim_carrier_arguments
        (graph_uniform_parameters xs) child) fixed_eq)
        (fequal (Raw.Constructor.elim_carrier_arguments (graph_uniform_parameters fixed))
          (sym child_input))). }
    exact (fstS (native_ih call.1 call.2 call_bound call_fit same_prefix match_child)). }
  assert (result_subset : interp g v (denv g v (fdty mfix j) E tuple)
    (dconcl (fdty mfix j)) ⊂ oneS).
  { rw ty_eq. eapply Raw.Constructor.elim_tuple_result_subset_oneS.
    - exact telescope.
    - exact (Graph.fix_prems_declared_type_mem _ _ _ _ _ _ premises chosen_def
        v E universe_values local_values).
    - have ok := Graph.fix_prems_headok _ _ _ _ premises v E universe_values local_values j bound.
      now rw ty_eq in ok.
    - exact typed.
    - now rw -leaf_sort. }
  split; [|exact result_subset].
  pose proof proof_child as proof_child_at.
  rewrite actual_fixed in proof_child_at.
  have member := fstS (step_typed (fun _ => ∅) proof_child_at).
  unfold raw_constructor_step in member. now rw proof_sort in member.
Qed.

(** Every valid application tuple decodes to an element of its inductive carrier. *)
Lemma graph_node_valid node : graph_valid_node node ->
  graph_valid_carrier (graph_fixed_arguments node) (graph_inductive_input node).
Proof.
  destruct node as [i tuple]. unfold graph_valid_node. cbn [fst snd].
  destruct (i <? #|mfix|) eqn:bound; [|intros absurd; destruct absurd].
  apply Nat.ltb_lt in bound.
  destruct (nth_error mfix i) as [def|] eqn:chosen; [|apply nth_error_None in chosen; lia].
  destruct (graph_metadata_at i def chosen) as [entry [at_entry described]].
  unfold fdty. rw chosen. intros tuple_fit.
  destruct (graph_node_input_data i def entry tuple chosen at_entry described tuple_fit)
    as [_ [_ [member _]]].
  exact member.
Qed.

(** The actual typed case supplies the universe instance and its constraints,
    even when its inductive component has no constructor. *)
Lemma graph_block_instance :
  Gen.gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  (#|u| = #|abstract_instance mib.(ind_universes)|) ×
  satisfies (subst_instance_valuation u v) (global_ext_constraints (Σ.1, mib.(ind_universes))).
Proof.
  intros generated.
  assert (first_component : ∑ def, nth_error mfix 0 = Some def).
  { destruct premises as (_ & guarded & _).
    destruct mfix as [|def defs]; [discriminate guarded|].
    now exists def. }
  destruct first_component as [def chosen].
  destruct (graph_metadata_at 0 def chosen) as [entry [entry_at described]].
  pose proof (graph_component_case 0 def entry generated chosen entry_at described) as cases.
  destruct (Gen.decompose_prod_decls def.(dtype) def.(dsort)) as [[case_ctx case_result] case_sort].
  destruct cases as (Δ & p & scrutinee & branches & opened & instance_eq & allowed & length_u & constraints & _).
  exact (length_u, constraints).
Qed.

(** In the informative case, each original case eliminates into Type.
    Only [IntoAny] allows that, independently of the universe level. *)
Lemma graph_block_allowed :
  Gen.gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  Sort.is_propositional s = false ->
  #|mfix| = #|mib.(ind_bodies)| ->
  forall i idecl, nth_error mib.(ind_bodies) i = Some idecl ->
  is_allowed_ind_elimination idecl.(ind_kelim) s.
Proof.
  intros generated informative count i idecl at_ind.
  destruct (nth_error mfix i) as [def|] eqn:chosen.
  2: { pose proof (nth_error_Some_length at_ind). apply nth_error_None in chosen.
       lia. }
  destruct (graph_metadata_at i def chosen) as [entry [entry_at described]].
  pose proof described as component_at.
  destruct component_at as (uniform & nonuniform & methods & prefix & na & sA & result & result_sort & component_at & _).
  rw at_ind in component_at. injection component_at as same_idecl. rw same_idecl.
  pose proof (graph_component_case i def entry generated chosen entry_at described) as cases.
  destruct (Gen.decompose_prod_decls def.(dtype) def.(dsort)) as [[case_ctx case_result] case_sort].
  destruct cases as (Δ & p & scrutinee & branches & opened & instance_eq & allowed & length_u & constraints & p_sort & _).
  rw informative in p_sort.
  destruct entry.(component_idecl).(ind_kelim) as [[| |]|];
    destruct p.(psort); cbn [is_allowed_ind_elimination is_allowed_elimination
      Sort.is_propositional Sort.is_sprop] in *; try discriminate; reflexivity.
Qed.

(** The two graph laws used when the result carries computational data. *)
Definition graph_informative_steps : SProp :=
  forall node, graph_valid_node node ->
  let target child := interp g v (denv g v (fdty mfix child.1) E child.2)
    (dconcl (fdty mfix child.1)) in
  (forall recur, (forall c, graph_child c node -> recur c ∈ target c) ->
    Graph.actual_eliminator_step g v E mfix node.1 node.2
      (fun k inputs => recur (k, inputs)) ∈ target node) ∧
  (forall left right, (forall c, graph_child c node -> left c ∈ target c) ->
    (forall c, graph_child c node -> left c ≡ right c) ->
    Graph.actual_eliminator_step g v E mfix node.1 node.2
      (fun k inputs => left (k, inputs)) ≡ Graph.actual_eliminator_step g v E mfix node.1 node.2
      (fun k inputs => right (k, inputs))).

(** For proof-valued results, each constructor establishes membership of
    the erased proof and the result's singleton bound. *)
Definition graph_proof_steps : SProp :=
  forall fixed, Raw.Constructor.Pure.rec_step_spine g kn mib u v
    (Raw.Constructor.proof_valued_tuple_motive g kn mib v E mfix
      graph_fixed_arguments graph_inductive_input fixed).

Lemma solve_eliminator_graph :
  Gen.gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  #|mfix| = #|mib.(ind_bodies)| ->
  recursive_instances_are_abstract kn mib ->
  (Sort.is_propositional s = false -> graph_informative_steps) ->
  (Sort.is_propositional s = true -> graph_proof_steps) ->
  exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v E mfix) (fix_bods g v E mfix))).
Proof.
  intros generated count recursive_instances informative_steps proof_steps.
  assert (block_declared : declared_minductive Σ.1 kn mib).
  { now apply declared_minductive_from_gen. }
  destruct (graph_block_instance generated) as [instance_count constraints].
  have type_headok := Graph.fix_prems_headok Σ g Γ mfix premises v E universe_values local_values.
  assert (bodies : forall vals, #|vals| = #|mfix| ->
    Graph.eliminator_values_typed g v E mfix vals ->
    forall k, k < #|mfix| ->
      nth k (fix_bods g v E mfix) (fun _ => ∅) (List.rev vals) ∈
      interp g v E (fdty mfix k)).
  { intros vals size typed i bound.
    have bod := Graph.fix_prems_bodies Σ g Γ mfix premises v E universe_values local_values
      vals size typed i bound.
    destruct (nth_error mfix i) as [def|] eqn:chosen; [|apply nth_error_None in chosen; lia].
    unfold fdbody in bod. rw chosen in bod.
    unfold fix_bods.
    have body_at := f_equal (option_map (fun def vals =>
      interp g v (ctx_env #|mfix| vals E) def.(dbody))) chosen.
    rw -nth_error_map in body_at.
    rw (nth_error_nth _ _ _ body_at). exact bod. }
  destruct (Sort.is_propositional s) eqn:prop.
  - apply (Raw.Constructor.fix_solution_from_proof_valued_tuples Σ.1 g environment kn mib u v E mfix
      graph_fixed_arguments graph_inductive_input block_declared instance_count
      (proof_steps eq_refl)); [|exact type_headok|exact bodies].
    intros k tuple bound fit. apply (graph_node_valid (k, tuple)).
    unfold graph_valid_node. cbn [fst snd]. now rw (proj2 (Nat.ltb_lt _ _) bound).
  - apply (Raw.Constructor.fix_solution_from_constructor_tuples g v s E mfix kn mib u
      graph_fixed_arguments graph_inductive_input Σ.1 environment
      type_headok bodies prop block_declared (graph_block_allowed generated prop count)
      coherent instance_count constraints recursive_instances graph_node_valid).
    + intros node recur valid. exact (fstS (informative_steps eq_refl node valid) recur).
    + intros node recur other valid. exact (sndS (informative_steps eq_refl node valid) recur other).
Qed.

(** Constructor selection turns the two graph obligations into local laws
    for the selected method. Raw field reads address strictly smaller tuples. *)
Lemma graph_informative_node_laws i def entry tuple :
  PCUICEliminators.gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  recursive_instances_are_abstract kn mib ->
  Sort.is_propositional s = false ->
  nth_error mfix i = Some def ->
  nth_error metadata i = Some entry ->
  describes_eliminator_component kn mib u s canonical i def entry ->
  tuple ∈ dsetp_spine g v def.(dtype) E ->
  let node := (i, tuple) in
  let target child := interp g v (denv g v (fdty mfix child.1) E child.2)
    (dconcl (fdty mfix child.1)) in
  (forall recur, (forall c, graph_child c node -> recur c ∈ target c) ->
    Graph.actual_eliminator_step g v E mfix i tuple
      (fun k inputs => recur (k, inputs)) ∈ target node) ∧
  (forall left right, (forall c, graph_child c node -> left c ∈ target c) ->
    (forall c, graph_child c node -> left c ≡ right c) ->
    Graph.actual_eliminator_step g v E mfix i tuple
      (fun k inputs => left (k, inputs)) ≡ Graph.actual_eliminator_step g v E mfix i tuple
      (fun k inputs => right (k, inputs))).
Proof.
  cbn zeta.
  intros generated instances informative chosen entry_at described tuple_fit.
  pose (node := (i, tuple)).
  pose (fixed := graph_fixed_arguments node).
  pose (input := graph_inductive_input node).
  pose (uniform := graph_uniform_parameters fixed).
  pose (params := uniform ++ Raw.Constructor.elim_parameters input).
  pose (indices := Raw.Constructor.elim_indices input).
  pose (value := Raw.Constructor.elim_scrutinee input).
  pose (idecl := entry.(component_idecl)).
  have def_type : fdty mfix i = def.(dtype) by (unfold fdty; now rw chosen).
  have def_body : fdbody mfix i = def.(dbody) by (unfold fdbody; now rw chosen).
  have fixed_eq : fixed = firstn fixed_count (Raw.Constructor.elim_tuple_arguments def.(dtype) tuple)
    by (unfold fixed, node, graph_fixed_arguments; cbn [fst snd]; now rw def_type).
  pose proof (graph_node_input_data i def entry tuple chosen entry_at described tuple_fit) as node_data.
  destruct node_data as [fixed_size [params_size [carrier param_values]]].
  fold node fixed input uniform params indices value in carrier, param_values, params_size.
  change (value ∈ g.(g_ind) (mkInd kn i) u v (params ++ indices)) in carrier.
  pose proof (graph_component_case i def entry generated chosen entry_at described) as case_data.
  pose proof described as component_data.
  destruct component_data as (uniform_ctx & nonuniform_ctx & methods & prefix & na & sA & result &
    result_sort & at_component & split_params & method_count & method_length & prefix_length &
    prefix_arguments & args_layout & telescope & focus & aligned & descriptors & _).
  cbn zeta in case_data. rw telescope in case_data.
  destruct case_data
    as (Δ & p & scrutinee & branches & opened & instance_eq & allowed & length_u & constraints &
      sort_case & leaf_sort & exposes & [coordinates] & branch_contract).
  have case_informative : Sort.is_propositional p.(psort) = false by now rw -sort_case.
  have declared_component : declared_inductive Σ.1 (mkInd kn i) mib idecl.
  { split; [now apply declared_minductive_from_gen|exact at_component]. }
  apply (Raw.Constructor.Contract.eqS_nat_elim _ _ _ params_size). intros params_length.
  destruct (Raw.Constructor.constructor_step_input_of_carrier _ _ _ environment
    (mkInd kn i) mib idecl u v params indices value p.(psort)
    declared_component constraints allowed params_length carrier) as [selected].
  destruct selected as [params_fit [_ [k [fields [encoded [fits ctor_selected]]]]]].
  destruct (nth_error idecl.(ind_ctors) k) as [ctor|] eqn:ctor_at; [|destruct ctor_selected].
  destruct ctor_selected as [field_count decode].
  pose proof (decode case_informative) as decoded_branch.
  destruct decoded_branch as [valid_ctor g_branch_eq].
  destruct (All2i_nth_error_l _ _ _ _ _ _ descriptors ctor_at)
    as [descriptor [descriptor_at describes_branch]].
  destruct (described_selected_case_branch kn mib u i def idecl k ctor descriptor
    Δ (graph_case_info i) p scrutinee branches describes_branch opened)
    as [actual [actual_at actual_width]].
  destruct (branch_contract instances tuple k ctor actual descriptor fields
    tuple_fit ctor_at fits encoded params_fit (fun _ => g_branch_eq) actual_at describes_branch) as [[typed_calls branch_eval]].
  cbn zeta in typed_calls, branch_eval.
  fold nuniform fixed_count in typed_calls, branch_eval.
  rw -fixed_eq in typed_calls.
  rw -fixed_eq in branch_eval.
  have params_split : firstn mib.(ind_npars) (params ++ indices) = params.
  { rw -params_length. now rw firstn_app firstn_all Nat.sub_diag /= app_nil_r. }
  have indices_split : skipn mib.(ind_npars) (params ++ indices) = indices.
  { now rw -params_length skipn_all_app. }
  assert (child_smaller : forall child : Raw.Constructor.eliminator_input,
    raw_constructor_reads g v u kn mib ctor params fields descriptor child ->
    graph_child (raw_recursive_call_tuple fixed child) node).
  { intros child reads.
    have call_fit := typed_calls child reads.
    pose proof (graph_read_child i def entry tuple k ctor descriptor fields child coherent length_u instances
        chosen entry_at described tuple_fit ctor_at describes_branch fits reads call_fit) as read_evidence.
    destruct read_evidence as [same_fixed [same_input [child_carrier raw]]].
    eapply (Raw.Constructor.eliminator_tuple_child_of_field g v E mfix graph_valid_carrier
      graph_fixed_arguments graph_uniform_parameters graph_inductive_input kn mib u node
      (raw_recursive_call_tuple fixed child) child idecl k ctor fields).
    - exact call_fit.
    - exact same_fixed.
    - exact same_input.
    - exact child_carrier.
    - exact at_component.
    - exact ctor_at.
    - exact (sym encoded).
    - change (ctor_fits g (subst_instance_valuation u v) mib idecl (firstn mib.(ind_npars) (params ++ indices))
        (skipn mib.(ind_npars) (params ++ indices)) k fields).
      now rw params_split indices_split.
    - change (Raw.Constructor.elim_raw_field_reads g kn mib u v uniform ctor
        (firstn mib.(ind_npars) (params ++ indices)) fields child).
      now rw params_split. }
  assert (selected_branch : forall candidate : nat * ZFSet -> ZFSet,
    let recursive_values := Graph.eliminator_values g v E mfix (fun j args => candidate (j, args)) in
    let ambient := ctx_env #|mfix| (List.rev recursive_values) E in
    let actual_opened := Entry.elim_entry_environment g v def.(dbody) ambient tuple in
    Graph.actual_eliminator_step g v E mfix i tuple (fun j args => candidate (j, args)) ≡
      interp g v (ctx_env #|actual.(bcontext)|
        (g.(g_branch) (mkInd kn i) k u v params value) actual_opened) actual.(bbody)).
  { intros candidate recursive_values ambient actual_opened.
    pose proof (coordinates ambient tuple) as coords.
    destruct coords as [case_params case_value].
    assert (case_scrutinee : interp g v actual_opened scrutinee ≡ value).
    { unfold actual_opened, value, input, graph_inductive_input, node. cbn [fst snd].
      rw entry_at def_type. exact case_value. }
    have case_params_eq := trans case_params param_values.
    unfold Graph.actual_eliminator_step. rw def_type def_body.
    fold recursive_values ambient.
    refine (trans (Entry.elim_body_at_open_case g v def.(dtype) def.(dbody) Δ
      (graph_case_info i) p scrutinee branches ambient tuple opened (exposes informative)) _).
    fold actual_opened.
    refine (trans (Entry.interp_actual_case_selected g v actual_opened (graph_case_info i)
      p scrutinee branches k value actual case_informative case_scrutinee valid_ctor actual_at) _).
    rw instance_eq.
    exact (fequal (fun values => interp g v (ctx_env #|actual.(bcontext)|
      (g.(g_branch) (mkInd kn i) k u v values value) actual_opened) actual.(bbody)) case_params_eq). }
  split.
  - intros recur typed_children.
    destruct (branch_eval recur (fun child reads => typed_children _ (child_smaller _ reads)))
      as [member agrees].
    have same := agrees informative recur ltac:(intros; reflexivity).
    exact (transpS (fun result => result ∈ interp g v (denv g v (fdty mfix i) E tuple)
      (dconcl (fdty mfix i))) (trans same (sym (selected_branch recur))) member).
  - intros left right typed_children agree.
    destruct (branch_eval left (fun child reads => typed_children _ (child_smaller _ reads)))
      as [_ agrees].
    have left_branch := agrees informative left ltac:(intros; reflexivity).
    have right_branch := agrees informative right
      (fun child reads => sym (agree _ (child_smaller _ reads))).
    exact (trans (selected_branch left)
      (trans (sym left_branch) (trans right_branch (sym (selected_branch right))))).
Qed.

Lemma graph_informative_constructor_steps :
  Gen.gen_elim_block (guard_block_skeleton mib) kn u s = Some canonical ->
  recursive_instances_are_abstract kn mib ->
  Sort.is_propositional s = false ->
  graph_informative_steps.
Proof.
  intros generated instances informative [i tuple] valid.
  unfold graph_valid_node in valid. cbn [fst snd] in valid.
  destruct (i <? #|mfix|) eqn:bound; [|destruct valid].
  apply Nat.ltb_lt in bound.
  destruct (nth_error mfix i) as [def|] eqn:chosen; [|apply nth_error_None in chosen; lia].
  destruct (graph_metadata_at i def chosen) as [entry [entry_at described]].
  unfold fdty in valid. rw chosen in valid.
  exact (graph_informative_node_laws i def entry tuple generated instances informative
    chosen entry_at described valid).
Qed.

End GuardModelAssembly.
End BranchBoundary.

Lemma elim_guard_model_cofix Σ Γ mfix :
  @cofix_guard elim_guard_checker Σ Γ mfix -> False.
Proof. exact (fun accepted => accepted). Qed.

Module ElimGuardSemanticModel (Import Z : IZFU) (C : ChoiceOp Z).
Module Boundary := BranchBoundary Z C.
Module Contract := Boundary.Raw.Constructor.Contract.
Module Pure := Boundary.Raw.Constructor.Pure.

#[export] Instance elim_guard_semantic_model {cf : checker_flags} (pc : PositivityCriterion) :
  @Contract.GuardModelSpecification cf elim_guard_checker pc Pure.current_inductive_operations.
Proof.
  refine {| Contract.guard_model_cofix := elim_guard_model_cofix;
            Contract.guard_model_solution := _ |}.
  intros pst Σ g Γ mfix wf_env coherent instances environment premises.
  pose proof premises as accepted. destruct accepted as (_ & guarded & _).
  destruct (Boundary.accepted_eliminator_block_metadata Σ Γ mfix guarded)
    as (kn & mib & u & s & canonical & metadata & at_block & generated & count & entries).
  assert (block_declared : declared_minductive Σ.1 kn mib).
  { now apply declared_minductive_from_gen. }
  constructor. intros v E valuation local.
  eapply (Boundary.solve_eliminator_graph g v E mfix kn mib u s canonical metadata entries
    Σ wf_env at_block pst Γ premises coherent environment valuation local
    generated count (instances kn mib block_declared)).
  - exact (Boundary.graph_informative_constructor_steps g v E mfix kn mib u s canonical metadata entries
      Σ wf_env at_block pst Γ premises coherent environment valuation local
      generated (instances kn mib block_declared)).
  - exact (Boundary.graph_proof_valued_constructor_step g v E mfix kn mib u s canonical metadata entries
      Σ wf_env at_block pst Γ premises coherent environment valuation local
      generated (instances kn mib block_declared)).
Defined.
End ElimGuardSemanticModel.
