(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuard
  PCUICLiftSubst PCUICFixObligation PCUICReflect PCUICUnivSubst PCUICCases
  PCUICSize PCUICCumulativitySpec.
From MetaRocq.SetModel Require Import ReplayObligations.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.

Module ReplayCases.
Import ReplayObligations.
Set Default Goal Selector "!".

(** A branch obligation can retain a match from a definition body.
    [FixShape.abstract] preserves the case info, universe instance,
    sort and cached contexts. Parameters, indices, motive, scrutinee
    and branches can change and must be checked afresh. *)
Definition contexts (bs : list (branch term)) := map bcontext bs.

Definition header (p : predicate term) :=
  (p.(puinst), p.(psort), p.(pcontext), #|p.(pparams)|).

Fixpoint occurs fuel ci p ctxs (t : term) :=
  match fuel with
  | 0 => false
  | S k =>
    let rec := occurs k ci p ctxs in
    match t with
    | tLambda _ _ _ _ _ b => rec b
    | tApp _ _ _ _ _ f a => rec f || rec a
    | tCase ci' p' c bs =>
      ((ci == ci') && (p == header p') && (ctxs == contexts bs)) ||
      rec c || existsb (fun b => rec b.(bbody)) bs
    | _ => false end
  end.

Definition present (mf : mfixpoint) ci p ctxs :=
  existsb (fun d => occurs (size d.(dbody)) ci p ctxs d.(dbody)) mf.

Lemma saved_contexts (f : branch term -> option term) bs bs' :
  map_option_out (map (fun b => FixShape.obind (f b)
    (fun t => Some (mk_branch b.(bcontext) t))) bs) = Some bs' ->
  contexts bs' = contexts bs.
Proof.
  induction bs as [|b bs ih] in bs' |- *; [now intros [= <-]|].
  cbn [map map_option_out].
  destruct (f b); [|discriminate]. cbn [FixShape.obind].
  destruct (map_option_out _) eqn:rest; [|discriminate].
  intros [= <-]. unfold contexts. cbn. f_equal. exact (ih _ eq_refl).
Qed.

(** The very information used to find the old derivation survives
    abstraction, independently of the recursive-call replacement. *)
Lemma abstract_case nloc nfix nih call k ci p c bs ci' q c' bs' :
  FixShape.abstract nloc nfix nih call k [] (tCase ci p c bs) =
    Some (tCase ci' q c' bs') ->
  ci' = ci /\ header q = header p /\ contexts bs' = contexts bs.
Proof.
  cbn [FixShape.abstract].
  destruct (map_option_out _) eqn:params; [|discriminate]. cbn [FixShape.obind].
  destruct (map_option_out (map _ p.(pindices))); [|discriminate]. cbn [FixShape.obind].
  destruct (FixShape.abstract nloc nfix nih call _ [] p.(preturn)); [|discriminate]. cbn [FixShape.obind].
  destruct (FixShape.abstract nloc nfix nih call k [] c); [|discriminate]. cbn [FixShape.obind].
  destruct (map_option_out (map _ bs)) eqn:branches; [|discriminate].
  cbn [FixShape.obind mkApps]. intro h. inversion h; subst. split; [reflexivity|]. split.
  - pose proof (map_option_out_length _ _ params) as len. rw List.length_map in len.
    unfold header. cbn. now rw len.
  - exact (saved_contexts _ _ _ branches).
Qed.

Section Proofs.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).

Definition known ci p ctxs :=
  ∑ Γ md id bs (q : predicate term),
    (p = header q) × declared_inductive Σ ci.(ci_ind) md id ×
    (ctxs = contexts bs) ×
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci q q.(psort)
      md id q.(pindices) (case_predicate_context ci md id q) ×
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci q q.(psort)
      md id (case_motive (case_predicate_context ci md id q) q) bs.

Lemma some_checked {A} (P : A -> Type) (f : A -> bool) (Q : Type) xs :
  All P xs -> (forall a, P a -> f a = true -> Q) -> existsb f xs = true -> Q.
Proof.
  induction 1; [discriminate|]. intros step. cbn [existsb].
  destruct (f x) eqn:e; [intro; exact (step x p e)|now apply IHX].
Qed.

(** Extract only typing premises on the path to the match. These
    inversions need no weakening law for the replay guard. *)
Definition typed t := ∑ Γ T, Σ ⨾ Γ ⊢ t : T.

Definition children (t : term) : Type :=
  match t with
  | tLambda _ _ _ _ _ b => typed b
  | tApp _ _ _ _ _ f a => typed f × typed a
  | tCase ci p c bs => known ci (header p) (contexts bs) × typed c × All (fun b => typed b.(bbody)) bs
  | _ => unit end.

End Proofs.

Section Transfer.
Context {cf : checker_flags} {gc : GuardChecker}.
Lemma children_typed (Σ : global_env_ext) Γ t T : Σ ⨾ Γ ⊢ t : T -> children Σ t.
Proof.
  revert Σ Γ t T. fix ih 5. intros Σ Γ t T ty. destruct ty; cbn [children]; try exact tt;
    try (eapply (ih _ _ _ _); eassumption).
  - do 2 eexists; eassumption.
  - split; do 2 eexists; eassumption.
  - match goal with
    | side : case_side_conditions _ _ _ _ _ _ _ _ _ _ _,
      br : case_branch_typing _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      pose proof (case_side_conditions_of_c side) as sc;
      pose proof (case_branch_typing_of_c br) as bt
    end.
    pose proof sc as copy. destruct copy as [_ _ _ _ _ _ _ _ _ _ ei es].
    subst indices ps. split.
    + do 4 eexists. exists p. split; [reflexivity|]. split; [eassumption|]. split; [reflexivity|]. exact (sc,bt).
    + split; [do 2 eexists; eassumption|].
      destruct bt as [_ arms]. eapply (All2i_All_right arms).
      intros i cd b [_ [_ [body _]]]. do 2 eexists. exact body.
Qed.

Context (Σ : global_env_ext).

Lemma occurs_known n ci p ctxs t :
  typed Σ t -> occurs n ci p ctxs t = true -> known Σ ci p ctxs.
Proof.
  induction n as [|n ih] in t |- *; [discriminate|].
  intros [Γ [T ty]]. pose proof (children_typed _ _ _ _ ty) as sub.
  destruct t; try discriminate; cbn [children] in sub; cbn [occurs].
  - exact (ih _ sub).
  - destruct sub as [fn arg]. destruct (occurs _ _ _ _ _) eqn:h.
    + intro. exact (ih _ fn h).
    + exact (ih _ arg).
  - destruct sub as [here [scr arms]].
    destruct (_ && _) eqn:id.
    + intro. apply andb_true_iff in id as [id c].
      apply andb_true_iff in id as [a b]. apply eqb_eq in a,b,c.
      subst. exact here.
    + destruct (occurs _ _ _ _ _) eqn:e; [intro; exact (ih _ scr e)|].
      cbn [orb]. eapply some_checked; [exact arms|].
      intros br h. exact (ih _ h).
Qed.

Lemma present_known Γ mf ci p ctxs :
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ->
  present mf ci p ctxs = true -> known Σ ci p ctxs.
Proof.
  intro bodies. unfold present. eapply some_checked; [exact bodies|].
  intros d [body _]. apply occurs_known. do 2 eexists. exact body.
Qed.


(** Checking every matching declaration avoids any freshness assumption
    about Σ. The typing derivation supplies the declaration actually used. *)
Definition for_decl (i : inductive) (f : mutual_inductive_body -> one_inductive_body -> bool) :=
  forallb (fun '(kn,d) =>
    if kn == i.(inductive_mind) then
      match d with
      | InductiveDecl md =>
        match nth_error md.(ind_bodies) i.(inductive_ind) with
        | Some id => f md id
        | None => false end
      | _ => false end
    else true) Σ.1.(declarations).

Lemma for_decl_sound i f md id :
  declared_inductive Σ.1 i md id ->
  for_decl i f = true -> f md id = true.
Proof.
  intros [decl at_i] h. unfold for_decl in h.
  pose proof (proj1 (List.forallb_forall _ _) h _ decl) as e.
  cbn beta iota in e. now rw eqb_refl at_i in e.
Qed.

Definition matches Γ A T := (A == T) ||
  match beta_result Σ Γ A, beta_result Σ Γ T with
  | Some (R,u), Some (R2,v) => (R == R2) && exactb Σ Γ R (tSort u)
  | Some (R,u), None => (R == T) && exactb Σ Γ T (tSort u)
  | None, Some (R2,_) => A == R2
  | _,_ => false end.

Lemma matches_sound Γ t A T : wf_local Σ Γ ->
  Σ ⨾ Γ ⊢ t : A -> matches Γ A T = true -> Σ ⨾ Γ ⊢ t : T.
Proof.
  intros wfΓ ty. unfold matches.
  destruct (A == T) eqn:same; [intro; apply eqb_eq in same; now subst|].
  cbn [orb]. destruct (beta_result Σ Γ A) as [[R u]|] eqn:a;
    destruct (beta_result Σ Γ T) as [[R2 v]|] eqn:b; try discriminate.
  - intro h. apply andb_true_iff in h as [e sr]. apply eqb_eq in e. subst R2.
    destruct (beta_result_sound Σ _ _ _ _ wfΓ a) as [_ left].
    destruct (beta_result_sound Σ _ _ _ _ wfΓ b) as [s right].
    eapply type_Conv; [|exact s|apply conv_Sym; exact right].
    eapply type_Conv; [exact ty|exact (exactb_sound Σ _ _ _ wfΓ sr)|exact left].
  - intro h. apply andb_true_iff in h as [e st]. apply eqb_eq in e. subst T.
    destruct (beta_result_sound Σ _ _ _ _ wfΓ a) as [s left].
    eapply type_Conv; [exact ty| |exact left].
    exact (exactb_sound Σ _ _ _ wfΓ st).
  - intro e. apply eqb_eq in e. subst R2.
    destruct (beta_result_sound Σ _ _ _ _ wfΓ b) as [s right].
    eapply type_Conv; [exact ty|exact s|now apply conv_Sym].
Qed.


Fixpoint extend Γ (Δ : context) :=
  match Δ with
  | [] => true
  | mkdecl na None A s :: tail =>
    extend Γ tail && (relevance_of_sort s == na.(binder_relevance)) &&
    exactb Σ (Γ ,,, tail) A (tSort s)
  | _ => false end.

Lemma extend_sound Γ Δ : wf_local Σ Γ -> extend Γ Δ = true -> wf_local Σ (Γ ,,, Δ).
Proof.
  intro wfΓ. induction Δ as [|[na body A s] Δ ih]; [now intros|].
  destruct body; [discriminate|]. cbn [extend]. intro h.
  apply andb_true_iff in h as [h sortA]. apply andb_true_iff in h as [tail rel].
  apply eqb_eq in rel. constructor; [exact (ih tail)|].
  exact (checked_binder Σ _ _ _ _ rel (exactb_sound Σ _ _ _ (ih tail) sortA)).
Qed.

Definition test := context -> term -> term -> bool.
Definition sound (f : test) := forall Γ t T,
  wf_local Σ Γ -> f Γ t T = true -> Σ ⨾ Γ ⊢ t : T.

Fixpoint arms (rec : test) Γ ci p md id ptm i (cs : list constructor_body) bs :=
  match cs,bs with
  | [],[] => true
  | cd :: cs, b :: bs =>
    let '(Δ,T) := case_branch_type ci md id p b ptm i cd in
    extend Γ Δ && rec (Γ ,,, Δ) b.(bbody) T &&
    exactb Σ (Γ ,,, Δ) T (tSort p.(psort)) &&
    arms rec Γ ci p md id ptm (S i) cs bs
  | _,_ => false end.


Lemma arms_sound rec Γ Γ' ci p md id ptm q oldptm old bs :
  sound rec -> wf_local Σ Γ -> contexts bs = contexts old ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ' ci q q.(psort)
    md id oldptm old ->
  arms rec Γ ci.(ci_ind) p md id ptm 0 id.(ind_ctors) bs = true ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort)
    md id ptm bs.
Proof.
  intros ok wfΓ eq [wb typed_old] pass. constructor.
  - unfold wf_branches in *. clear typed_old pass.
    induction wb in bs,eq |- *; destruct bs; try discriminate; [constructor|].
    injection eq as e es. constructor; [unfold wf_branch; now rw e|now apply IHwb].
  - clear wb. induction typed_old in bs,eq,pass |- *;
      destruct bs as [|b bs]; try discriminate; [constructor|].
    injection eq as e es. cbn [arms] in pass.
    destruct (case_branch_type _ _ _ _ _ _ _ _) as [Δ T] eqn:branch in pass.
    apply andb_true_iff in pass as [h tail].
    apply andb_true_iff in h as [h sortT]. apply andb_true_iff in h as [w body].
    have ext := extend_sound _ _ wfΓ w.
    constructor; [|now apply IHtyped_old].
    split; [rw e; match goal with H : _ × _ |- _ => exact H.1 end|].
    cbn zeta. rw branch. exact (ext,(ok _ _ _ ext body,exactb_sound Σ _ _ _ ext sortT)).
Qed.


Definition caseb (rec : test) mf Γ ci p c bs T :=
  present mf ci (header p) (contexts bs) &&
  for_decl ci.(ci_ind) (fun md id =>
    let Δ := case_predicate_context ci md id p in
    let args := p.(pparams) ++ p.(pindices) in
    let R := case_type Δ p p.(pindices) c in
    extend Γ Δ && exactb Σ (Γ ,,, Δ) p.(preturn) (tSort p.(psort)) &&
    rec Γ c (tInd ci p.(puinst) args) &&
    actuals (exactb Σ Γ) args (List.rev (ind_telescope md id p.(puinst))) &&
    arms rec Γ ci p md id (case_motive Δ p) 0 id.(ind_ctors) bs &&
    exactb Σ Γ R (tSort p.(psort)) && matches Γ R T).

Lemma caseb_sound rec mf Γ0 Γ ci p c bs T :
  sound rec -> All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ0) mf ->
  wf_local Σ Γ -> caseb rec mf Γ ci p c bs T = true ->
  Σ ⨾ Γ ⊢ tCase ci p c bs : T.
Proof.
  intros ok defs wfΓ h. unfold caseb in h.
  apply andb_true_iff in h as [hit check].
  destruct (present_known _ _ _ _ _ defs hit) as [Γ' [md [id [old [q [key [decl [eq [sc bt]]]]]]]]].
  pose proof (for_decl_sound _ _ _ _ decl check) as test. cbn beta zeta in test.
  apply andb_true_iff in test as [test conv].
  apply andb_true_iff in test as [test ret].
  apply andb_true_iff in test as [test br].
  apply andb_true_iff in test as [test arg].
  apply andb_true_iff in test as [test scr].
  apply andb_true_iff in test as [ctx pred].
  have ext := extend_sound _ _ wfΓ ctx.
  eapply matches_sound; [exact wfΓ| |exact conv].
  eapply type_Case; [exact decl| | | | |].
  - exact (exactb_sound Σ _ _ _ ext pred).
  - exact (ok _ _ _ wfΓ scr).
  - unfold header in key. injection key as u r cache len.
    destruct sc as [pars predok hu _ ctxok elim rel _ fin eta _ _].
    constructor; try assumption; try reflexivity.
    + unfold wf_predicate, wf_predicate_gen in *. now rw len cache.
    + now rw u.
    + exact (wf_local_c_of_wf_local ext).
    + now rw cache.
    + now rw r.
    + now rw r.
    + exact (actuals_sound Σ Γ _ _ _ (fun x A => exactb_sound Σ _ _ _ wfΓ) arg).
  - exact (case_branch_typing_c_of (arms_sound _ _ _ _ _ _ _ _ _ _ _ _ ok wfΓ eq bt br)).
  - exact (exactb_sound Σ _ _ _ wfΓ ret).
Qed.


(** Recheck the obligation in its own telescope. Only the context-free
    parts of the old case judgment survive. In particular no variable
    lookup or recursive call is transported between contexts. *)
Fixpoint replay (mf : mfixpoint) fuel Γ t T :=
  match fuel with
  | 0 => false
  | S k =>
    match t with
    | tLambda na s r A B b =>
      let Δ := vass na s A :: Γ in
      (tProd na s r A B == T) &&
      (relevance_of_sort s == na.(binder_relevance)) &&
      exactb Σ Γ A (tSort s) && exactb Σ Δ B (tSort r) &&
      replay mf k Δ b B
    | tCase ci p c bs => caseb (replay mf k) mf Γ ci p c bs T
    | _ => exactb Σ Γ t T || beta_target Σ Γ t T
    end
  end.

Lemma replay_sound mf Γ0 n :
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ0) mf ->
  sound (replay mf n).
Proof.
  intro defs. induction n as [|n ih]; intros Γ t T wfΓ; [discriminate|].
  have leaf : forall a, exactb Σ Γ a T || beta_target Σ Γ a T = true -> Σ ⨾ Γ ⊢ a : T.
  { intros a. destruct (exactb Σ Γ a T) eqn:h.
    - intro. exact (exactb_sound Σ _ _ _ wfΓ h).
    - exact (beta_target_sound Σ _ _ _ wfΓ). }
  destruct t as [| | | | | |na s r A B b| | | | | |ci p c bs| | | | | | | ];
    try exact (leaf _).
  - cbn [replay]. intro h.
    apply andb_true_iff in h as [h body].
    apply andb_true_iff in h as [h cod].
    apply andb_true_iff in h as [h dom].
    apply andb_true_iff in h as [eq rel]. apply eqb_eq in eq, rel. subst T.
    pose proof (checked_binder Σ _ _ _ _ rel (exactb_sound Σ _ _ _ wfΓ dom)) as bind.
    have ext : wf_local Σ (vass na s A :: Γ) by now constructor.
    exact (type_Lambda _ _ _ _ _ _ _ _ bind (exactb_sound Σ _ _ _ ext cod)
      (ih _ _ _ ext body)).
  - exact (caseb_sound _ _ _ _ _ _ _ _ _ ih defs wfΓ).
Qed.

Definition resolves Γ mf ob :=
  replay mf (size (ob_lambda ob)) Γ (ob_lambda ob) (ob_pi ob) &&
  exactb Σ Γ (ob_pi ob) (tSort (ob_pi_sort ob)).

Definition remaining Γ mf obs :=
  filter (fun ob => negb (resolves Γ mf ob)) (pending Σ Γ obs).

Lemma remaining_of_all Γ mf obs :
  All (on_obligation (typing Σ) Γ) obs ->
  All (on_obligation (typing Σ) Γ) (remaining Γ mf obs).
Proof.
  intro h. unfold remaining. pose proof (pending_of_all Σ Γ obs h) as r.
  induction r; [constructor|]. cbn [filter].
  destruct (negb _); [now constructor|assumption].
Qed.

Theorem complete Γ mf obs :
  wf_local Σ Γ ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mf) Γ) mf ->
  All (on_obligation (typing Σ) Γ) (remaining Γ mf obs) ->
  All (on_obligation (typing Σ) Γ) obs.
Proof.
  intros wfΓ defs h. apply complete_pending; [exact wfΓ|].
  revert h. unfold remaining.
  generalize (pending Σ Γ obs). intro rest. induction rest as [|ob rest ih]; [constructor|].
  cbn [filter]. destruct (resolves Γ mf ob) eqn:h; cbn [negb].
  - intro tail. constructor; [|exact (ih tail)]. apply andb_true_iff in h as [body ty].
    exact (replay_sound mf Γ _ defs _ _ _ wfΓ body,exactb_sound Σ _ _ _ wfΓ ty).
  - intro all. inversion all; subst. constructor; [assumption|now apply ih].
Qed.

End Transfer.
End ReplayCases.
