(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuard
  PCUICLiftSubst PCUICFixObligation PCUICReflect PCUICUnivSubst PCUICCases
  PCUICSize PCUICCumulativitySpec PCUICEquality.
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
    exactb Σ Γ R (tSort p.(psort)) && ReplayCases.matches Σ Γ R T).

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
  eapply ReplayCases.matches_sound; [exact local| |exact result].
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

Fixpoint body fuel Γ t T :=
  match fuel with
  | 0 => false
  | S k =>
    match t with
    | tLambda na s r A B b =>
      let Δ := vass na s A :: Γ in
      (relevance_of_sort s == na.(binder_relevance)) &&
      exactb Σ Γ A (tSort s) && exactb Σ Δ B (tSort r) &&
      body k Δ b B && ReplayCases.matches Σ Γ (tProd na s r A B) T
    | tCase ci p c bs => case_check (body k) Γ ci p c bs T
    | _ => exactb Σ Γ t T || beta_target Σ Γ t T
    end
  end.

Lemma body_sound fuel : ReplayCases.sound Σ (body fuel).
Proof.
  induction fuel as [|k ih]; intros Γ t T local; [discriminate|].
  destruct t; cbn [body];
    try solve [destruct (exactb Σ Γ _ T) eqn:hit;
      [intros _; exact (exactb_sound Σ _ _ _ local hit)|exact (beta_target_sound Σ _ _ _ local)]].
  - intros [[[[rel dom]%andb_prop cod]%andb_prop term]%andb_prop eq]%andb_prop.
    apply eqb_eq in rel.
    have bind := checked_binder Σ _ _ _ _ rel (exactb_sound Σ _ _ _ local dom).
    eapply ReplayCases.matches_sound; [exact local| |exact eq].
    apply type_Lambda; [exact bind|eapply exactb_sound; [now constructor|exact cod]|
      eapply ih; [now constructor|exact term]].
  - now apply case_sound.
Qed.

Definition member Γ Δ (d : def sort term) :=
  let T := lift0 #|Δ| d.(dtype) in
  (relevance_of_sort d.(dsort) == d.(dname).(binder_relevance)) &&
  exactb Σ Γ d.(dtype) (tSort d.(dsort)) &&
  exactb Σ (Γ ,,, Δ) T (tSort d.(dsort)) &&
  body (size d.(dbody)) (Γ ,,, Δ) d.(dbody) T.

Definition block Γ mf :=
  let Δ := fix_context mf in
  ReplayCases.extend Σ Γ Δ && forallb (member Γ Δ) mf.

Theorem block_sound Γ mf :
  wf_local Σ Γ -> block Γ mf = true ->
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
    try exact (exactb_sound Σ _ _ _ ext ty); exact (body_sound _ _ _ _ ext tm).
Qed.
End Check.
End CandidateTyping.
