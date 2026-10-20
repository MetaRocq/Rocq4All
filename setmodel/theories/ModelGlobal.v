(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWeakeningEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelSound ConsistencySpec.

(** * The interpretation of a global environment

    A constant denotes its body, interpreted in the environment before it, at
    the valuation its universe instance determines.  By induction on a
    well-formed environment with no inductives and no axioms, this
    interpretation satisfies the two hypotheses [model_sound] asks of it,
    so every typing derivation in the environment is sound. *)

Module ModelGlobal (Import Z : IZFU).
Include ModelSound.ModelSound Z.
Import L.

Set Default Goal Selector "!".

Definition const_of (g : genv) (kn : kername) (d : global_decl) : kername -> Instance.t -> valuation -> ZFSet :=
  fun c u v =>
    if c == kn then
      match d with
      | ConstantDecl cb =>
        match cb.(cst_body) with
        | Some b => interp g (subst_instance_valuation u v) (fun _ => ∅) b
        | None => ∅
        end
      | InductiveDecl _ => ∅
      end
    else g.(g_const) c u v.

Fixpoint genv_of (decls : global_declarations) : genv :=
  match decls with
  | [] => mk_genv (fun _ _ _ => ∅) (fun _ _ _ _ => ∅) (fun _ _ _ _ _ => ∅) (fun _ _ _ _ _ _ => [])
  | (kn, d) :: rest =>
    let g := genv_of rest in
    mk_genv (const_of g kn d) g.(g_ind) g.(g_ctor) g.(g_branch)
  end.

Lemma genv_of_ok decls : genv_ok (genv_of decls).
Proof.
  induction decls as [|[kn d] rest IH]; cbn.
  - split; [|split; [|split]]; intros; reflexivity.
  - pose proof IH as IH'. destruct IH' as [hc [hi [hk hb]]].
    split; [|split; [|split]]; [|exact hi|exact hk|exact hb].
    intros c u1 u2 v1 v2 [hm hp]. unfold const_of. cbn.
    destruct (c == kn); [|now apply hc; split].
    destruct d as [cb|]; [|reflexivity].
    destruct cst_body; [|reflexivity].
    apply interp_agree; [exact IH|]. split; [exact hm|exact hp].
Qed.

Lemma genv_of_fresh kn d rest c u v :
  c <> kn -> (genv_of ((kn, d) :: rest)).(g_const) c u v = (genv_of rest).(g_const) c u v.
Proof.
  intros hc. cbn. unfold const_of. destruct (eqb_spec c kn); [contradiction|reflexivity].
Qed.

Lemma genv_of_head kn cb rest u v :
  (genv_of ((kn, ConstantDecl cb) :: rest)).(g_const) kn u v =
  match cb.(cst_body) with
  | Some b => interp (genv_of rest) (subst_instance_valuation u v) (fun _ => ∅) b
  | None => ∅
  end.
Proof. cbn. unfold const_of. now rw eqb_refl. Qed.

Lemma declared_name_fresh univs retro kn rest c :
  fresh_global kn rest -> declared_name (mk_global_env univs rest retro) c -> c <> kn.
Proof.
  intros hfresh hc ->. unfold declared_name in hc. cbn in hc.
  apply existsb_exists in hc. destruct hc as [[c d] [hin e]]. cbn in e.
  apply eqb_eq in e. subst c.
  unfold fresh_global in hfresh. rw Forall_forall in hfresh.
  exact (hfresh _ hin eq_refl).
Qed.

(** The interpretation of a term over the declarations before a fresh one
    does not see it. *)
Lemma interp_genv_fresh univs retro kn d rest v γ k t :
  fresh_global kn rest ->
  wfm (declared_name (mk_global_env univs rest retro)) k t ->
  interp (genv_of ((kn, d) :: rest)) v γ t ≡ interp (genv_of rest) v γ t.
Proof.
  intros hfresh ht. apply (interp_genv _ _ _ k _ _ _ ht).
  split; [|split; [|split]]; intros; cbn; try reflexivity.
  unfold const_of. destruct (eqb_spec c kn) as [e|]; [|reflexivity].
  exfalso. exact (declared_name_fresh univs retro kn rest c hfresh ltac:(assumption) e).
Qed.

Lemma declared_cons_inv univs retro kn d rest c cb :
  fresh_global kn rest ->
  declared_constant (mk_global_env univs ((kn, d) :: rest) retro) c cb ->
  (c = kn /\ d = ConstantDecl cb) \/
  (c <> kn /\ declared_constant (mk_global_env univs rest retro) c cb).
Proof.
  intros hfresh [e|hin].
  - left. injection e as -> ->. now split.
  - right. split; [|exact hin].
    intros ->. unfold fresh_global in hfresh. rw Forall_forall in hfresh.
    exact (hfresh _ hin eq_refl).
Qed.

Lemma declared_name_cons univs retro kn d rest c :
  declared_name (mk_global_env univs rest retro) c ->
  declared_name (mk_global_env univs ((kn, d) :: rest) retro) c.
Proof. unfold declared_name. cbn. intros ->. now rw orb_true_r. Qed.

Lemma no_inductives_tail univs retro kn d rest :
  no_inductives (mk_global_env univs ((kn, d) :: rest) retro) ->
  no_inductives (mk_global_env univs rest retro).
Proof. intros h. now inversion h. Qed.

Lemma no_axioms_tail univs retro kn d rest :
  no_axioms (mk_global_env univs ((kn, d) :: rest) retro) ->
  no_axioms (mk_global_env univs rest retro).
Proof. intros h. now inversion h. Qed.

(** What the environment's interpretation provides, for every constant: the
    syntactic invariant of its type and body, the membership of its value in
    its type, and the equation with its body. *)
Record env_model {cf : checker_flags} (Σ : global_env) : Type := {
  em_wfm : forall c cb, declared_constant Σ c cb ->
    wfm (declared_name Σ) 0 cb.(cst_type) /\
    forall b, cb.(cst_body) = Some b -> wfm (declared_name Σ) 0 b;
  em_type : forall φ c cb u v γ,
    declared_constant Σ c cb -> consistent_instance_ext (Σ, φ) cb.(cst_universes) u ->
    satisfies v (global_ext_constraints (Σ, φ)) ->
    Box ((genv_of Σ.(declarations)).(g_const) c u v ∈
         interp (genv_of Σ.(declarations)) v γ (subst_instance u cb.(cst_type)));
  em_body : forall c cb b u v γ,
    declared_constant Σ c cb -> cb.(cst_body) = Some b ->
    Box ((genv_of Σ.(declarations)).(g_const) c u v ≡
         interp (genv_of Σ.(declarations)) v γ (subst_instance u b))
}.

Lemma sound_in {cf : checker_flags} (Σ : global_env) φ :
  env_model Σ -> no_inductives Σ ->
  (forall Γ t T, (Σ, φ) ;;; Γ |- t : T -> Pty (Σ, φ) (genv_of Σ.(declarations)) Γ t T) ×
  (forall Γ pb t u A, cumulSpec0 typing (Σ, φ) Γ pb t u A ->
     Pcm (Σ, φ) (genv_of Σ.(declarations)) Γ pb t u A).
Proof.
  intros hm hni. apply model_sound.
  all: try (intros *; intros hd; exfalso; exact (no_inductives_declared _ _ _ hni (proj1 hd))).
  - apply genv_of_ok.
  - intros c cb u v γ hc hu hv. destruct (em_type _ hm φ c cb u v γ hc hu hv) as [h]. exact h.
  - intros c cb b u v γ hc hb. destruct (em_body _ hm c cb b u v γ hc hb) as [h]. exact h.
  - intros mfix h. exact (no_inductives_wf_fixpoint _ _ hni h).
Qed.

(** The valuation a constant's body is interpreted at satisfies the
    constraints of the constant's universe declaration. *)
Lemma instance_valuation_satisfies {cf : checker_flags} (Σ : global_env) φ univs u v :
  wf Σ -> on_udecl Σ.(universes) univs ->
  consistent_instance_ext (Σ, φ) univs u ->
  satisfies v (global_ext_constraints (Σ, φ)) ->
  satisfies (subst_instance_valuation u v) (global_ext_constraints (Σ, univs)).
Proof.
  intros wfΣ hud hu hv.
  eapply satisfies_subst_instance; [|exact hv].
  eapply consistent_instance_valid_constraints; [|exact hu].
  split; [exact wfΣ|].
  destruct univs as [|ctx]; [intros x hx; cbn in hx; ucsets|].
  now apply on_udecl_on_udecl_prop.
Qed.

Theorem env_model_wf {cf : checker_flags} univs retro decls :
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  no_inductives (mk_global_env univs decls retro) ->
  no_axioms (mk_global_env univs decls retro) ->
  env_model (mk_global_env univs decls retro).
Proof.
  intros hu hdecls. induction hdecls as [|rest kn d hrest IH hd]; intros hni hna.
  { constructor; intros * hc; destruct hc. }
  set (Σr := mk_global_env univs rest retro).
  set (Σf := mk_global_env univs ((kn, d) :: rest) retro).
  have wff : wf Σf by (split; [exact hu|]; now constructor).
  have wfr : wf Σr by (split; [exact hu|exact hrest]).
  pose proof (no_inductives_tail _ _ _ _ _ hni) as hnir.
  pose proof (no_axioms_tail _ _ _ _ _ hna) as hnar.
  specialize (IH hnir hnar).
  pose proof (kn_fresh _ _ _ _ _ _ hd) as hfresh. pose proof (on_udecl_udecl _ _ _ _ _ _ hd) as hud.
  pose proof (on_global_decl_d _ _ _ _ _ _ hd) as hon. cbn in hud, hon.
  (* The new declaration is a definition. *)
  assert (hdef : forall cb, d = ConstantDecl cb ->
    (forall b, cb.(cst_body) = Some b ->
      wfm (declared_name Σr) 0 cb.(cst_type) /\ wfm (declared_name Σr) 0 b /\
      Box (forall v, satisfies v (global_ext_constraints (Σr, cst_universes cb)) ->
             interp (genv_of rest) v (fun _ => ∅) b ∈
             interp (genv_of rest) v (fun _ => ∅) cb.(cst_type)))).
  { intros cb -> b hb. cbn in hon. unfold on_constant_decl in hon.
    destruct hon as [hbody [s [hty _]]]. cbn in hbody, hty. rw hb in hbody. cbn in hbody.
    destruct (sound_in Σr (cst_universes cb) IH hnir) as [snd _].
    destruct (snd [] _ _ hty) as [hwty _].
    destruct (snd [] _ _ hbody) as [hwb [hsem]].
    split; [exact hwty|]. split; [exact hwb|].
    constructor. intros v hv. exact (hsem v (fun _ => ∅) hv ttS). }
  constructor.
  - intros c cb hc.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + have hbody : cb.(cst_body) <> None.
      { unfold no_axioms in hna. now inversion hna. }
      destruct (cst_body cb) as [b|] eqn:hb; [|contradiction].
      destruct (hdef cb eq_refl b hb) as [hwty [hwb _]].
      split.
      * exact (wfm_impl _ _ _ _ (declared_name_cons _ _ _ _ _) hwty).
      * intros b' e. injection e as <-. exact (wfm_impl _ _ _ _ (declared_name_cons _ _ _ _ _) hwb).
    + destruct (em_wfm _ IH c cb hc') as [h1 h2]. split.
      * exact (wfm_impl _ _ _ _ (declared_name_cons _ _ _ _ _) h1).
      * intros b hb. exact (wfm_impl _ _ _ _ (declared_name_cons _ _ _ _ _) (h2 b hb)).
  - intros φ c cb u v γ hc hcu hv. constructor.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + have hbody : cb.(cst_body) <> None.
      { unfold no_axioms in hna. now inversion hna. }
      destruct (cst_body cb) as [b|] eqn:hb; [|contradiction].
      destruct (hdef cb eq_refl b hb) as [hwty [_ [hsem]]].
      rw genv_of_head hb.
      have hv' := instance_valuation_satisfies Σf φ (cst_universes cb) u v wff hud hcu hv.
      refine (transpS (fun X => _ ∈ X) _ (hsem _ hv')).
      refine (trans _ (sym (interp_subst_instance _ _ _ _ _ (genv_of_ok _)))).
      refine (trans _ (sym (interp_genv_fresh univs retro kn _ rest _ γ 0 _ hfresh hwty))).
      apply (interp_closed _ _ 0 _ _ _ _ hwty). intros n hn. lia.
    + destruct (em_type _ IH φ c cb u v γ hc' hcu hv) as [h].
      rw genv_of_fresh; [exact hne|].
      destruct (em_wfm _ IH c cb hc') as [hwty _].
      refine (transpS (fun X => _ ∈ X) _ h).
      refine (trans (interp_subst_instance _ _ _ _ _ (genv_of_ok _)) _).
      refine (trans _ (sym (interp_subst_instance _ _ _ _ _ (genv_of_ok _)))).
      exact (sym (interp_genv_fresh univs retro kn d rest _ γ 0 _ hfresh hwty)).
  - intros c cb b u v γ hc hb. constructor.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct (hdef cb eq_refl b hb) as [_ [hwb _]].
      rw genv_of_head hb.
      refine (trans _ (sym (interp_subst_instance _ _ _ _ _ (genv_of_ok _)))).
      refine (trans _ (sym (interp_genv_fresh univs retro kn _ rest _ γ 0 _ hfresh hwb))).
      apply (interp_closed _ _ 0 _ _ _ _ hwb). intros n hn. lia.
    + destruct (em_body _ IH c cb b u v γ hc' hb) as [h].
      rw genv_of_fresh; [exact hne|].
      destruct (em_wfm _ IH c cb hc') as [_ hwb].
      refine (trans h _).
      refine (trans (interp_subst_instance _ _ _ _ _ (genv_of_ok _)) _).
      refine (trans _ (sym (interp_subst_instance _ _ _ _ _ (genv_of_ok _)))).
      exact (sym (interp_genv_fresh univs retro kn d rest _ γ 0 _ hfresh (hwb b hb))).
Qed.

End ModelGlobal.
