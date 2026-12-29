(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuard
  PCUICLiftSubst PCUICFixObligation PCUICReflect PCUICUnivSubst PCUICCases
  PCUICSize PCUICWfUniverses PCUICCumulativitySpec PCUICEquality.
From MetaRocq.SetModel Require Import ReplayObligations ReplayCases.

(** Check untrusted annotations independently of the guard. In contrast
    to replaying obligations, we have no prior typing derivation from
    which to recover the predicate and branch side conditions. *)
Module CandidateTyping.
Import ReplayObligations.
Set Default Goal Selector "!".

Fixpoint cache (Γ Δ : context) :=
  match Γ, Δ with
  | [], [] => true
  | d :: Γ, e :: Δ =>
    (d.(decl_name).(binder_relevance) == e.(decl_name).(binder_relevance)) &&
    (d.(decl_sort) == e.(decl_sort)) && (d.(decl_body) == e.(decl_body)) &&
    (d.(decl_type) == e.(decl_type)) && cache Γ Δ
  | _, _ => false
  end.

Lemma cache_sound Γ Δ : cache Γ Δ = true -> eq_context_upto_names Γ Δ.
Proof.
  induction Γ as [|[na b T s] Γ ih] in Δ |- *; destruct Δ as [|[na' b' T' s'] Δ];
    try discriminate; [constructor|].
  cbn [cache decl_name decl_body decl_type decl_sort].
  intros [[[[r e]%andb_prop f]%andb_prop g]%andb_prop tail]%andb_prop.
  apply eqb_eq in r,e,f,g. subst. constructor; [destruct b'; constructor; exact r|now apply ih].
Qed.

Section Check.
Context {cf : checker_flags} (Σ : global_env_ext).

(** Reduce one redex on the left spine of an indexed motive. Each
    application crossed by congruence is checked at its own product. *)
Fixpoint head_step Γ t T : option term :=
  match t with
  | tApp na s r A B f x =>
    let Δ := vass na s A :: Γ in
    if (B{0 := x} == T) && (relevance_of_sort s == na.(binder_relevance)) &&
       exactb Σ Γ A (tSort s) && exactb Σ Δ B (tSort r) && exactb Σ Γ x A then
      match f with
      | tLambda _ _ _ _ _ b =>
        if exactb Σ Δ b B && exactb Σ Γ f (tProd na s r A B)
        then Some (b{0 := x}) else None
      | _ =>
        if wf_sortb Σ s && wf_sortb Σ r then
          option_map (fun g => tApp na s r A B g x) (head_step Γ f (tProd na s r A B))
        else None
      end
    else None
  | _ => None end.

Lemma head_step_sound {gc : GuardChecker} Γ t T y :
  wf_local Σ Γ -> head_step Γ t T = Some y -> convSpec0 typing Σ Γ t y T.
Proof.
  intros wfΓ. revert t T y. fix ih 1. intros t T y.
  destruct t as [| | | | | | | |na s r A B f x| | | | | | | | | | | ]; try discriminate.
  cbn [head_step]. destruct (_ && _) eqn:h; [|discriminate].
  apply andb_prop in h as [[[[same rel]%andb_prop dom]%andb_prop cod]%andb_prop arg].
  apply eqb_eq in same, rel. subst T.
  have d := exactb_sound Σ _ _ _ wfΓ dom.
  have bind := checked_binder Σ _ _ _ _ rel d.
  have ext : wf_local Σ (vass na s A :: Γ) by now constructor.
  have c := exactb_sound Σ _ _ _ ext cod.
  have a := exactb_sound Σ _ _ _ wfΓ arg.
  have congr : (if wf_sortb Σ s && wf_sortb Σ r then
      option_map (fun g => tApp na s r A B g x) (head_step Γ f (tProd na s r A B))
      else None) = Some y ->
      convSpec0 typing Σ Γ (tApp na s r A B f x) y (B{0 := x}).
  { destruct (_ && _) eqn:w; [|discriminate].
    destruct (head_step _ _ _) as [g|] eqn:step; [|discriminate].
    injection 1 as <-. apply andb_prop in w as [ws wr].
    eapply conv_App; [apply eq_binder_annot_refl|apply eq_sort_refl| |apply eq_sort_refl| |
      exact bind|apply conv_Refl; exact d|apply conv_Refl; exact c|exact (ih f _ g step)|apply conv_Refl; exact a].
    all: match goal with |- wf_sort _ ?u => destruct (wf_sort_reflect Σ (s:=u)); congruence end. }
  destruct f as [| | | | | |na' s' r' A' B' b| | | | | | | | | | | | | ]; try exact congr.
  clear congr. match goal with |- (if ?test then _ else _) = _ -> _ => destruct test eqn:h; [|discriminate] end. injection 1 as <-.
  apply andb_prop in h as [body fn].
  have same := ReplayObligations.check_lambda_type Σ _ _ _ _ _ _ _ _ _ fn.
  injection same as e1 e2 e3 e4 e5. subst na' s' r' A' B'.
  have tb := exactb_sound Σ _ _ _ ext body.
  exact (conv_beta _ _ _ na A b x B s r na A B s r bind c tb a bind c tb a
    (exactb_sound Σ _ _ _ wfΓ fn)).
Qed.

Definition motive_step Γ T :=
  match T with
  | tApp _ _ _ _ (tSort u) _ _ =>
    if exactb Σ Γ T (tSort u) then
      match head_step Γ T (tSort u) with
      | Some R => if exactb Σ Γ R (tSort u) then Some (R,u) else None
      | _ => None end
    else None
  | _ => None end.

Fixpoint reduce_motive Γ fuel T :=
  match fuel with
  | 0 => T
  | S k => match motive_step Γ T with
           | Some (R,_) => reduce_motive Γ k R
           | None => T end end.

Lemma reduce_sound {gc : GuardChecker} Γ fuel t T :
  wf_local Σ Γ -> ((Σ ⨾ Γ ⊢ t : T) -> (Σ ⨾ Γ ⊢ t : reduce_motive Γ fuel T)) ×
    ((Σ ⨾ Γ ⊢ t : reduce_motive Γ fuel T) -> (Σ ⨾ Γ ⊢ t : T)).
Proof.
  intro wfΓ. induction fuel as [|k ih] in T |- *; [split; trivial|].
  cbn [reduce_motive]. destruct (motive_step Γ T) as [[R u]|] eqn:h; [|split; trivial].
  specialize (ih R). destruct T as [| | | | | | | |na s r A B f x| | | | | | | | | | | ]; try discriminate.
  destruct B as [| | |v| | | | | | | | | | | | | | | | ]; try discriminate.
  unfold motive_step in h. destruct (exactb _ _ _ _) eqn:source; [|discriminate].
  destruct (head_step _ _ _) as [R'|] eqn:step; [|discriminate].
  destruct (exactb Σ Γ R' (tSort v)) eqn:target; [|discriminate]. injection h as <- <-.
  have conv := head_step_sound _ _ _ _ wfΓ step.
  destruct ih as [forth back]. split; intro ty.
  - apply forth. eapply type_Conv; [exact ty|exact (exactb_sound Σ _ _ _ wfΓ target)|exact conv].
  - eapply type_Conv; [exact (back ty)|exact (exactb_sound Σ _ _ _ wfΓ source)|now apply conv_Sym].
Qed.

Definition compatible Γ A T :=
  ReplayCases.matches Σ Γ A T ||
  (reduce_motive Γ (size A) A == reduce_motive Γ (size T) T).

Lemma compatible_sound {gc : GuardChecker} Γ t A T :
  wf_local Σ Γ -> Σ ⨾ Γ ⊢ t : A -> compatible Γ A T = true -> Σ ⨾ Γ ⊢ t : T.
Proof.
  intros wfΓ ty. unfold compatible.
  destruct (ReplayCases.matches Σ Γ A T) eqn:hit.
  - intro. exact (ReplayCases.matches_sound Σ _ _ _ _ wfΓ ty hit).
  - cbn [orb]. intro eq. apply eqb_eq in eq.
    apply (snd (reduce_sound _ (size T) _ _ wfΓ)). rw -eq.
    exact (fst (reduce_sound _ _ _ _ wfΓ) ty).
Qed.

Fixpoint branches (rec : ReplayCases.test) Γ ci p md id ptm i (cs : list constructor_body) bs :=
  match cs,bs with
  | [],[] => true
  | cd :: cs, b :: bs =>
    let '(Δ,T) := case_branch_type ci md id p b ptm i cd in
    cache b.(bcontext) (cstr_branch_context ci md cd) &&
    ReplayCases.extend Σ Γ Δ && rec (Γ ,,, Δ) b.(bbody) T &&
    exactb Σ (Γ ,,, Δ) T (tSort p.(psort)) &&
    branches rec Γ ci p md id ptm (S i) cs bs
  | _,_ => false end.

Definition case_check (rec : ReplayCases.test) Γ (ci : case_info) p c bs T :=
  node Σ ci.(ci_ind) p.(puinst) (fun md id =>
    let Δ := case_predicate_context ci md id p in
    let args := p.(pparams) ++ p.(pindices) in
    let R := case_type Δ p p.(pindices) c in
    (md.(ind_npars) == ci.(ci_npar)) && wf_predicateb md id p &&
    cache p.(pcontext) (ind_predicate_context ci md id) &&
    is_allowed_ind_elimination id.(ind_kelim) p.(psort) &&
    (relevance_of_sort p.(psort) == ci.(ci_relevance)) &&
    negb (isCoFinite md.(ind_finite)) && negb (eta_record id) &&
    wf_branchesb id bs &&
    ReplayCases.extend Σ Γ Δ && exactb Σ (Γ ,,, Δ) p.(preturn) (tSort p.(psort)) &&
    rec Γ c (tInd ci p.(puinst) args) &&
    actuals (exactb Σ Γ) args (List.rev (ind_telescope md id p.(puinst))) &&
    branches rec Γ ci p md id (case_motive Δ p) 0 id.(ind_ctors) bs &&
    exactb Σ Γ R (tSort p.(psort)) && compatible Γ R T).

Context {gc : GuardChecker}.

Lemma branches_sound rec Γ (ci : case_info) p md id ptm bs :
  ReplayCases.sound Σ rec -> wf_local Σ Γ -> wf_branchesb id bs = true ->
  branches rec Γ ci p md id ptm 0 id.(ind_ctors) bs = true ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort)
    md id ptm bs.
Proof.
  intros ok local wb pass. constructor.
  - destruct (wf_branchesP id bs); congruence.
  - clear wb. revert pass. generalize 0 as i. generalize (ind_ctors id) as cs.
    induction cs as [|cd cs ih] in bs |- *; intros i; destruct bs as [|b bs];
      try discriminate; [constructor|].
    cbn [branches]. destruct (case_branch_type _ _ _ _ _ _ _ _) as [Δ T] eqn:branch.
    intros [[[[ctx ext]%andb_prop body]%andb_prop sorted]%andb_prop tail]%andb_prop.
    constructor; [|exact (ih bs _ tail)]. split; [now apply cache_sound|].
    cbn zeta. rw branch. have wf := ReplayCases.extend_sound Σ _ _ local ext.
    exact (wf,(ok _ _ _ wf body,exactb_sound Σ _ _ _ wf sorted)).
Qed.

Lemma case_sound rec Γ ci p c bs T :
  ReplayCases.sound Σ rec -> wf_local Σ Γ -> case_check rec Γ ci p c bs T = true ->
  Σ ⨾ Γ ⊢ tCase ci p c bs : T.
Proof.
  intros ok local pass.
  destruct (node_sound Σ _ _ _ pass) as [md [id [decl [cons h]]]].
  apply andb_prop in h as [h result].
  apply andb_prop in h as [h sorted].
  apply andb_prop in h as [h brs].
  apply andb_prop in h as [h args].
  apply andb_prop in h as [h scrut].
  apply andb_prop in h as [h motive].
  apply andb_prop in h as [h ext].
  apply andb_prop in h as [h wb].
  apply andb_prop in h as [h eta].
  apply andb_prop in h as [h finite].
  apply andb_prop in h as [h rel].
  apply andb_prop in h as [h allowed].
  apply andb_prop in h as [h ctx].
  apply andb_prop in h as [npars wp].
  have wf := ReplayCases.extend_sound Σ _ _ local ext.
  eapply compatible_sound; [exact local| |exact result].
  eapply type_Case; [exact decl|exact (exactb_sound Σ _ _ _ wf motive)|
    exact (ok _ _ _ local scrut)| | |exact (exactb_sound Σ _ _ _ local sorted)].
  - constructor.
    + now apply eqb_eq.
    + destruct (wf_predicateP md id p); congruence.
    + exact cons.
    + exact wf.
    + now apply cache_sound.
    + exact allowed.
    + now apply eqb_eq.
    + exact (actuals_sound Σ Γ _ _ _ (fun x A => exactb_sound Σ Γ x A local) args).
    + now apply negb_true_iff.
    + now apply negb_true_iff.
    + reflexivity.
    + reflexivity.
  - apply case_branch_typing_c_of. exact (branches_sound rec _ _ _ _ _ _ _ ok local wb brs).
Qed.

(** A local method is usable only after checking every member of its
    block in the context in which the method occurs. *)
Definition valid (test : context -> mfixpoint -> bool) :=
  forall Γ mf, wf_local Σ Γ -> test Γ mf = true ->
    forall i d, nth_error mf i = Some d -> Σ ⨾ Γ ⊢ tFix mf i : d.(dtype).

Definition projection_check (rec : ReplayCases.test) Γ p u args s c T :=
  node Σ p.(proj_ind) u (fun md id =>
    match nth_error id.(ind_ctors) 0, nth_error id.(ind_projs) p.(proj_arg) with
    | Some _, Some field =>
      let R := subst0 (c :: List.rev args) (subst_instance u field.(proj_type)) in
      (md.(ind_npars) == p.(proj_npars)) && (#|args| == md.(ind_npars)) &&
      (subst_instance_sort u field.(proj_sort) == s) &&
      rec Γ c (tInd p.(proj_ind) u args) &&
      actuals (exactb Σ Γ) args (List.rev (subst_instance u (md.(ind_params) : context))) &&
      exactb Σ Γ R (tSort s) && compatible Γ R T
    | _, _ => false end).

Lemma projection_sound rec Γ p u args s c T :
  ReplayCases.sound Σ rec -> wf_local Σ Γ ->
  projection_check rec Γ p u args s c T = true ->
  Σ ⨾ Γ ⊢ tProj p u args s c : T.
Proof.
  intros ok local hit. unfold projection_check in hit.
  destruct (node_sound Σ _ _ _ hit) as [md [id [decl [inst test]]]].
  destruct (nth_error id.(ind_ctors) 0) as [cd|] eqn:ctor; [|discriminate].
  destruct (nth_error id.(ind_projs) p.(proj_arg)) as [field|] eqn:proj; [|discriminate].
  apply andb_prop in test as [[[[[[pars len]%andb_prop sorteq]%andb_prop
    scrut]%andb_prop params]%andb_prop sorted]%andb_prop same].
  apply eqb_eq in pars, len, sorteq.
  eapply compatible_sound; [exact local| |exact same].
  eapply type_Proj with (mdecl:=md) (idecl:=id) (cdecl:=cd) (pdecl:=field).
  - exact (conj (conj decl ctor) (conj proj pars)).
  - exact inst.
  - exact (ok _ _ _ local scrut).
  - exact len.
  - exact (actuals_sound Σ Γ _ _ _ (fun x A => exactb_sound Σ Γ x A local) params).
  - exact (exactb_sound Σ _ _ _ local sorted).
  - rw sorteq. apply eq_sort_refl.
Qed.

Section WithMethods.
Variable methods : context -> mfixpoint -> bool.
Hypothesis checked : valid methods.

Fixpoint body_with fuel Γ t T :=
  match fuel with
  | 0 => false
  | S k =>
    match t with
    | tLambda na s r A B b =>
      let Δ := vass na s A :: Γ in
      (relevance_of_sort s == na.(binder_relevance)) &&
      exactb Σ Γ A (tSort s) && exactb Σ Δ B (tSort r) &&
      body_with k Δ b B && compatible Γ (tProd na s r A B) T
    | tCase ci p c bs => case_check (body_with k) Γ ci p c bs T
    | tApp na s r A B f x =>
      exactb Σ Γ t T || beta_target Σ Γ t T ||
      ((relevance_of_sort s == na.(binder_relevance)) &&
       exactb Σ Γ A (tSort s) && exactb Σ (vass na s A :: Γ) B (tSort r) &&
       body_with k Γ f (tProd na s r A B) && body_with k Γ x A &&
       compatible Γ (B{0 := x}) T)
    | tProj p u args s c => projection_check (body_with k) Γ p u args s c T
    | tFix mf i =>
      match nth_error mf i with
      | Some d => methods Γ mf && compatible Γ d.(dtype) T
      | None => false end
    | _ => exactb Σ Γ t T || beta_target Σ Γ t T ||
           exactb Σ Γ t (reduce_motive Γ (size T) T)
    end
  end.

Lemma body_with_sound fuel : ReplayCases.sound Σ (body_with fuel).
Proof.
  induction fuel as [|k ih]; intros Γ t T local; [discriminate|].
  destruct t; cbn [body_with];
    try solve [match goal with |- (?test || _) = true -> _ => destruct test eqn:hit end;
      [intros _; match type of hit with ?e || _ = _ => destruct e eqn:leaf end;
       [exact (exactb_sound Σ _ _ _ local leaf)|exact (beta_target_sound Σ _ _ _ local hit)]
      |intro reduced; apply (snd (reduce_sound _ (size T) _ _ local));
       exact (exactb_sound Σ _ _ _ local reduced)]].
  - intros [[[[rel dom]%andb_prop cod]%andb_prop term]%andb_prop eq]%andb_prop.
    apply eqb_eq in rel.
    have bind := checked_binder Σ _ _ _ _ rel (exactb_sound Σ _ _ _ local dom).
    eapply compatible_sound; [exact local| |exact eq].
    apply type_Lambda; [exact bind|eapply exactb_sound; [now constructor|exact cod]|
      eapply ih; [now constructor|exact term]].
  - match goal with |- ?test || _ = true -> _ => destruct test eqn:leaf end.
    + intro. match type of leaf with ?test || _ = true => destruct test eqn:hit end.
      * exact (exactb_sound Σ _ _ _ local hit).
      * exact (beta_target_sound Σ _ _ _ local leaf).
    + intro app. cbn [orb] in app. apply andb_prop in app as [parts eq].
      apply andb_prop in parts as [parts arg].
      apply andb_prop in parts as [parts fn].
      apply andb_prop in parts as [parts cod].
      apply andb_prop in parts as [rel dom]. apply eqb_eq in rel.
      have bind := checked_binder Σ _ _ _ _ rel (exactb_sound Σ _ _ _ local dom).
      eapply compatible_sound; [exact local| |exact eq].
      eapply type_App; [exact bind|eapply exactb_sound; [now constructor|exact cod]|
        exact (ih _ _ _ local fn)|exact (ih _ _ _ local arg)].
  - now apply case_sound.
  - now apply projection_sound.
  - destruct (nth_error _ _) as [d|] eqn:sel; [|discriminate].
    intros [ok eq]%andb_prop. exact (compatible_sound _ _ _ _ local
      (checked _ _ local ok _ _ sel) eq).
Qed.

Definition member_with Γ Δ (d : def sort term) :=
  let T := lift0 #|Δ| d.(dtype) in
  (relevance_of_sort d.(dsort) == d.(dname).(binder_relevance)) &&
  exactb Σ Γ d.(dtype) (tSort d.(dsort)) &&
  exactb Σ (Γ ,,, Δ) T (tSort d.(dsort)) &&
  body_with (size d.(dbody)) (Γ ,,, Δ) d.(dbody) T.

Definition block_with Γ mf :=
  let Δ := fix_context mf in
  ReplayCases.extend Σ Γ Δ && forallb (member_with Γ Δ) mf.

Theorem block_with_sound Γ mf :
  wf_local Σ Γ -> block_with Γ mf = true ->
  All (PCUICTyping.on_def_type (lift_typing1 (typing Σ)) Γ) mf ×
  All (PCUICTyping.on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf.
Proof.
  intros local [ctx tests]%andb_prop.
  have ext := ReplayCases.extend_sound Σ _ _ local ctx.
  apply pair; [apply All_def_type_of_c|apply All_def_body_of_c].
  all: clear ctx; revert tests ext; generalize (fix_context mf);
    intros Δ; induction mf as [|d rest ih]; intros tests ext; [constructor 1|];
    cbn [forallb] in tests;
    destruct (andb_prop _ _ tests) as [head tail];
    destruct (andb_prop _ _ head) as [h tm];
    destruct (andb_prop _ _ h) as [h' ty];
    destruct (andb_prop _ _ h') as [rel sig]; apply eqb_eq in rel;
    econstructor 2 with (s:=d.(dsort)); try (constructor; now split);
    try exact (ih tail ext); try exact (exactb_sound Σ _ _ _ local sig);
    try exact (exactb_sound Σ _ _ _ ext ty); exact (body_with_sound _ _ _ _ ext tm).
Qed.

End WithMethods.

Definition plain (_ : context) (_ : mfixpoint) := false.
Lemma plain_valid : valid plain.
Proof. intros Γ mf w. discriminate. Qed.

Definition body := body_with plain.
Definition member := member_with plain.
Definition block Γ mf :=
  let Δ := fix_context mf in
  ReplayCases.extend Σ Γ Δ && forallb (member Γ Δ) mf.

Definition body_sound := body_with_sound plain plain_valid.
Definition block_sound := block_with_sound plain plain_valid.

(** A test for the typed domain obligations of a block: each obligation
    is checked by [body] in its own local context. Only a proof aid: no
    guard calls it. *)
Definition domains_check Γ mf :=
  let Δ := Γ ,,, fix_context mf in
  forallb (fun ob =>
    ReplayCases.extend Σ Δ (ob_ctx ob) &&
    body (size (ob_term ob)) (Δ ,,, ob_ctx ob) (ob_term ob) (ob_type ob))
    (domain_obligations Σ mf).

Theorem domains_check_sound Γ mf :
  wf_local Σ (Γ ,,, fix_context mf) -> domains_check Γ mf = true ->
  All (fun ob => Σ ⨾ Γ ,,, fix_context mf ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
    (domain_obligations Σ mf).
Proof.
  intros local. unfold domains_check.
  induction (domain_obligations Σ mf) as [|ob obs ih]; [constructor|].
  cbn [forallb]. intros [[ctx tm]%andb_prop tail]%andb_prop.
  constructor; [|exact (ih tail)].
  exact (body_sound _ _ _ _ (ReplayCases.extend_sound Σ _ _ local ctx) tm).
Qed.

Lemma bodies_context Γ (mf : mfixpoint) :
  wf_local Σ Γ ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ->
  wf_local Σ (Γ ,,, fix_context mf).
Proof.
  intros w h. destruct mf as [|d ds]; [exact w|].
  inversion h; subst. eapply lift_typing_wf_local; eassumption.
Qed.

(** A decision that also tests the domain obligations: it supplies the
    [domains] hypothesis of [certificate_sound] in tests. *)
Definition with_domains (decide : context -> mfixpoint -> bool) Γ mf :=
  decide Γ mf && domains_check Γ mf.

Lemma with_domains_typed decide Γ mf :
  wf_local Σ Γ -> with_domains decide Γ mf = true ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ->
  All (on_obligation (typing Σ) Γ) (guard_obligations Σ mf) ->
  All (fun ob => Σ ⨾ Γ ,,, fix_context mf ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
    (domain_obligations Σ mf).
Proof.
  intros w [_ h]%andb_prop bodies _.
  exact (domains_check_sound Γ mf (bodies_context Γ mf w bodies) h).
Qed.

Lemma block_context Γ mf :
  wf_local Σ Γ -> block Γ mf = true -> wf_local Σ (Γ ,,, fix_context mf).
Proof.
  intros local [ctx _]%andb_prop. exact (ReplayCases.extend_sound Σ _ _ local ctx).
Qed.

(** [depth] counts nested fixpoint blocks. A method appearing in an
    obligation is checked in its own local context, with the same guard
    and obligation generator as the enclosing block. *)
Definition resolves methods Γ ob :=
  body_with methods (size (ob_lambda ob)) Γ (ob_lambda ob) (ob_pi ob) &&
  exactb Σ Γ (ob_pi ob) (tSort (ob_pi_sort ob)).

Lemma resolve_all methods (ok : valid methods) Γ obs :
  wf_local Σ Γ -> forallb (resolves methods Γ) obs = true ->
  All (on_obligation (typing Σ) Γ) obs.
Proof.
  intro local. induction obs as [|ob obs ih]; [constructor|].
  cbn [forallb resolves]. intros [[tm ty]%andb_prop tail]%andb_prop.
  constructor; [|exact (ih tail)]. split.
  - exact (body_with_sound methods ok _ _ _ _ local tm).
  - exact (exactb_sound Σ _ _ _ local ty).
Qed.

Variable decision : context -> mfixpoint -> bool.
Hypothesis accepted : forall Γ mf, decision Γ mf = true -> fix_guard Σ Γ mf.
(** The typed domain obligations of an accepted block whose bodies and
    guard obligations are typed. The certificate does not test them. *)
Hypothesis domains : forall Γ mf, wf_local Σ Γ -> decision Γ mf = true ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ->
  All (on_obligation (typing Σ) Γ) (guard_obligations Σ mf) ->
  All (fun ob => Σ ⨾ Γ ,,, fix_context mf ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
    (domain_obligations Σ mf).

Fixpoint certificate depth Γ mf :=
  match depth with
  | O => false
  | S k =>
    let nested := certificate k in
    wf_fixpoint Σ mf && decision Γ mf && block_with nested Γ mf &&
    forallb (resolves nested Γ)
      (ReplayCases.remaining Σ Γ mf (guard_obligations Σ mf))
  end.

Theorem certificate_sound depth : valid (certificate depth).
Proof.
  induction depth as [|k ih]; intros Γ mf w; [discriminate|].
  cbn [certificate]. intros [[[shape ok]%andb_prop test]%andb_prop obs]%andb_prop i d sel.
  destruct (block_with_sound _ ih Γ mf w test) as [sigs bodies].
  refine (type_Fix Σ Γ mf i d w (accepted Γ mf ok) sel
    (All_def_type_c_of sigs) (All_def_body_c_of bodies) shape _ _).
  - exact (ReplayCases.complete Σ Γ mf _ w bodies (resolve_all _ ih Γ _ w obs)).
  - exact (domains Γ mf w ok bodies
      (ReplayCases.complete Σ Γ mf _ w bodies (resolve_all _ ih Γ _ w obs))).
Qed.

Lemma certificate_obligations depth Γ mf :
  wf_local Σ Γ ->
  certificate (S depth) Γ mf = true ->
  All (on_obligation (typing Σ) Γ) (guard_obligations Σ mf).
Proof.
  intro w. have ih := certificate_sound depth. cbn [certificate].
  intros [[_ test]%andb_prop obs]%andb_prop.
  destruct (block_with_sound _ ih Γ mf w test) as [_ bodies].
  exact (ReplayCases.complete Σ Γ mf _ w bodies (resolve_all _ ih Γ _ w obs)).
Qed.

End Check.

(** The typed domain obligations of the blocks a decision accepts, in every
    environment. The readback pipeline runs the certificate in pruned
    environments, where the kernel assumptions are not available, so this
    is a premise of its soundness statements. *)
Definition domains_typed {cf : checker_flags} {gc : GuardChecker}
    (decide : global_env_ext -> context -> mfixpoint -> bool) : Type :=
  forall (Σ : global_env_ext) Γ mf, wf_local Σ Γ -> decide Σ Γ mf = true ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ->
  All (on_obligation (typing Σ) Γ) (guard_obligations Σ mf) ->
  All (fun ob => Σ ⨾ Γ ,,, fix_context mf ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob)
    (domain_obligations Σ mf).
End CandidateTyping.
