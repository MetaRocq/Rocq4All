(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICWeakeningEnv
     PCUICFixShape PCUICFixShapeSubst PCUICGuardCorrectSpec.
Import FixShape.

(** * The properties of the guard of [PCUICGuardSpec.v]

    The guard holds when [fix_obligations] succeeds.  That reads the global
    environment only to look up the inductive block the fixpoints recurse
    on, so the guard is stable under any environment that answers that
    lookup the same way.  It does not read the local context. *)

Set Default Goal Selector "!".

(** ** Changing the environment *)

Ltac nope := try discriminate; try (intros ?; discriminate).

Lemma def_shape_lk_lookup lk lk' d sh :
  def_shape_lk lk d = Some sh ->
  lk' sh.(fs_ind).(inductive_mind) = lk sh.(fs_ind).(inductive_mind) ->
  def_shape_lk lk' d = Some sh.
Proof.
  rw /def_shape_lk. destruct strip_prods as [[Δ T]|]; cbn [obind]; nope.
  destruct T; nope. destruct T1; nope. intros h hl.
  have hsh : fs_ind sh = ind.
  { move: h. destruct (lk (inductive_mind ind)) as [m|]; cbn [obind]; nope.
    intros e. rw /obind in e.
    repeat (match type of e with context [match ?x with _ => _ end] => destruct x end;
            try discriminate e).
    injection e as <-. reflexivity. }
  rw hsh in hl. rw hl. exact h.
Qed.

(** A successful check looks up one block only, which has an eliminator. *)
Lemma fix_obligations_lk_block lk mfix obs :
  fix_obligations_lk lk mfix = Some obs ->
  exists kn mdecl idecl,
    lk kn = Some mdecl /\
    In idecl mdecl.(ind_bodies) /\ idecl.(ind_kelim) <> None /\
    (forall lk', lk' kn = lk kn -> fix_obligations_lk lk' mfix = Some obs).
Proof.
  rw /fix_obligations_lk. intros h.
  apply obind_Some in h as [shapes [hs h]].
  have hall := map_option_out_map_Some _ _ _ hs.
  destruct shapes as [|sh rest]; [discriminate|].
  destruct forallb eqn:hf; [|discriminate].
  destruct uniform_block eqn:hu; [|discriminate].
  destruct (lk _) as [mdecl|] eqn:e; try discriminate.
  destruct recargs_prefix_ok eqn:hra; [|discriminate].
  exists (inductive_mind (fs_ind sh)), mdecl.
  have h' := h. apply obind_Some in h' as [obss [hobs _]].
  have hobs' := map_option_out_map_Some _ _ _ hobs. depelim hobs'.
  move: e0. rw /def_obligations. destruct (nth_error _ _) as [idecl|] eqn:hn; cbn; [|discriminate].
  destruct (ind_kelim idecl) eqn:hk; cbn; [|discriminate]. intros _.
  exists idecl. split; [exact e|]. split; [eapply nth_error_In; exact hn|]. split; [congruence|].
  intros lk' hl.
  have hmind : All (fun sh' => inductive_mind (fs_ind sh') = inductive_mind (fs_ind sh)) (sh :: rest).
  { constructor; [reflexivity|]. eapply forallb_All in hf. eapply All_impl; [exact hf|].
    cbn. intros x hx. move/andP: hx => [hx _]. now apply/eqb_spec. }
  have hs' : map_option_out (map (def_shape_lk lk') mfix) = Some (sh :: rest).
  { rw -(map_id (sh :: rest)). apply map_option_out_map_All2.
    eapply All2_impl; [eapply All2_All_mix_right; [exact hmind|exact hall]|].
    cbn. intros d sh' [hd hm]. eapply def_shape_lk_lookup; [exact hd|]. rw hm. exact hl. }
  rw hs' /= hf hu hl e hra //.
Qed.

Lemma lookup_ind_Some Σ kn mdecl :
  lookup_ind Σ kn = Some mdecl <-> lookup_env Σ kn = Some (InductiveDecl mdecl).
Proof.
  rw /lookup_ind. destruct (lookup_env Σ kn) as [[|m]|]; split; try discriminate; congruence.
Qed.

Lemma fix_obligations_block Σ mfix obs :
  fix_obligations Σ mfix = Some obs ->
  exists kn mdecl idecl,
    lookup_env Σ kn = Some (InductiveDecl mdecl) /\
    In idecl mdecl.(ind_bodies) /\ idecl.(ind_kelim) <> None /\
    (forall Σ', lookup_env Σ' kn = lookup_env Σ kn -> fix_obligations Σ' mfix = Some obs).
Proof.
  intros h. apply fix_obligations_lk_block in h as (kn & mdecl & idecl & hl & hin & hk & hall).
  exists kn, mdecl, idecl. split; [now apply lookup_ind_Some|]. do 2 (split; [assumption|]).
  intros Σ' e. apply hall. rw /lookup_ind e //.
Qed.

Lemma lookup_env_arities_env Σ kn md c :
  c <> kn -> lookup_env (arities_env Σ kn md).1 c = lookup_env Σ.1 c.
Proof.
  intros hc. rw /arities_env /lookup_env /=.
  destruct (eqb_spec c kn); [contradiction|reflexivity].
Qed.

(** A block of the arities environment has no eliminator, so a guarded
    block of that environment is another one. *)
Lemma fix_obligations_arities Σ kn md mfix obs :
  fix_obligations (arities_env Σ kn md).1 mfix = Some obs ->
  fix_obligations Σ.1 mfix = Some obs.
Proof.
  intros h. apply fix_obligations_block in h as [kn' [mdecl [idecl [hl [hin [hk hall]]]]]].
  apply hall. destruct (eqb_spec kn' kn) as [->|hne].
  - exfalso. move: hl. rw /arities_env /lookup_env /= eqb_refl. intros [= <-].
    move: hin. rw /arities_decl /=. intros hin. apply in_map_iff in hin as [i [<- _]].
    now apply hk.
  - symmetry. now apply lookup_env_arities_env.
Qed.

(** ** The properties *)

Lemma guard_iff b Σ Γ mfix :
  guard b Σ Γ mfix <-> GuardDef.structural_guard b Σ.1 mfix.
Proof. exact (Guard.guard_spec b Σ Γ mfix). Qed.

Module GuardCorrect : GuardCorrectSig.
  Lemma guard_core_correct `{checker_flags} : GuardCoreCorrect.
  Proof.
    constructor; intros;
      match goal with h : guard _ _ _ _ |- _ => apply guard_iff in h end;
      apply guard_iff; destruct b; cbn [GuardDef.structural_guard fst] in *; try discriminate.
    - destruct (fix_obligations Σ.1 mfix) eqn:e; [|discriminate].
      apply fix_obligations_block in e as [kn' [mdecl [idecl [hl [_ [_ hall]]]]]].
      rw hall //. destruct H0 as [_ hlook _ _]. rw hl. now apply hlook.
    - destruct (fix_obligations _ mfix) eqn:e; [|discriminate].
      now rw (fix_obligations_arities _ _ _ _ _ e).
    - assumption.
  Qed.
End GuardCorrect.

(** ** The obligations along lookup agreement

    A guarded block has the same obligations in an environment that answers
    the lookups the same way, so the typing premise [type_Fix] asks for them
    is about the same terms there. *)
Lemma fix_obligation_list_agree {cf : checker_flags} (Σ Σ' : global_env_ext) Γ mfix :
  lookup_agree Σ.1 Σ'.1 -> guard Fix Σ Γ mfix ->
  guard_obligations Σ' mfix = guard_obligations Σ mfix.
Proof.
  rw !guard_obligations_spec. intros [_ hlook _ _] h. apply guard_iff in h. cbn [GuardDef.structural_guard] in h.
  destruct (fix_obligations Σ.1 mfix) as [l|] eqn:e; [|discriminate].
  have e' := e.
  apply fix_obligations_block in e' as [kn [mdecl [idecl [hl [_ [_ hall]]]]]].
  have e2 : fix_obligations Σ'.1 mfix = Some l.
  { apply hall. rw hl. now apply hlook. }
  rw /fix_obligation_list.
  exact (f_equal (fun o => match o with Some l => l | None => [] end) (eq_trans e2 (eq_sym e))).
Qed.

(** A block guarded in the arities environment has the same obligations once
    the block is completed. *)
Lemma fix_obligations_All_arities {P : fix_obligation -> Type} (Σ : global_env_ext) kn md Γ mfix :
  guard Fix (arities_env Σ kn md) Γ mfix ->
  All P (guard_obligations (arities_env Σ kn md) mfix) ->
  All P (guard_obligations Σ mfix).
Proof.
  rw !guard_obligations_spec. intros h hall. apply guard_iff in h. cbn [GuardDef.structural_guard] in h.
  destruct (fix_obligations (arities_env Σ kn md).1 mfix) as [l|] eqn:e; [|discriminate].
  have e2 := fix_obligations_arities _ _ _ _ _ e.
  have e1 : fix_obligation_list (arities_env Σ kn md) mfix = l.
  { rw /fix_obligation_list. exact (f_equal (fun o => match o with Some l => l | None => [] end) e). }
  have e3 : fix_obligation_list Σ mfix = l.
  { rw /fix_obligation_list. exact (f_equal (fun o => match o with Some l => l | None => [] end) e2). }
  rw e3. rw e1 in hall. exact hall.
Qed.

(** Two arities environments for the same name agree on every block a
    guarded fixpoint can recurse on, since the arity view has no eliminator. *)
Lemma fix_obligations_arities_swap Σ kn md md' mfix obs :
  fix_obligations (arities_env Σ kn md).1 mfix = Some obs ->
  fix_obligations (arities_env Σ kn md').1 mfix = Some obs.
Proof.
  intros h. apply fix_obligations_block in h as [kn' [mdecl [idecl [hl [hin [hk hall]]]]]].
  apply hall. destruct (eqb_spec kn' kn) as [->|hne].
  - exfalso. move: hl. rw /arities_env /lookup_env /= eqb_refl. intros [= <-].
    move: hin. rw /arities_decl /=. intros hin. apply in_map_iff in hin as [i [<- _]].
    now apply hk.
  - rw !lookup_env_arities_env //.
Qed.

Lemma fix_obligations_All_arities_swap {P : fix_obligation -> Type} (Σ : global_env_ext) kn md md'
    Γ mfix :
  guard Fix (arities_env Σ kn md) Γ mfix ->
  All P (guard_obligations (arities_env Σ kn md) mfix) ->
  All P (guard_obligations (arities_env Σ kn md') mfix).
Proof.
  rw !guard_obligations_spec. intros h hall. apply guard_iff in h. cbn [GuardDef.structural_guard] in h.
  destruct (fix_obligations (arities_env Σ kn md).1 mfix) as [l|] eqn:e; [|discriminate].
  have e2 := fix_obligations_arities_swap _ _ _ md' _ _ e.
  have e1 : fix_obligation_list (arities_env Σ kn md) mfix = l.
  { rw /fix_obligation_list. exact (f_equal (fun o => match o with Some l => l | None => [] end) e). }
  have e3 : fix_obligation_list (arities_env Σ kn md') mfix = l.
  { rw /fix_obligation_list. exact (f_equal (fun o => match o with Some l => l | None => [] end) e2). }
  rw e3. rw e1 in hall. exact hall.
Qed.
