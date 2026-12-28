(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICClosed PCUICTyping PCUICSigmaCalculus
     PCUICWeakeningEnv.
From MetaRocq.PCUIC Require Export PCUICGuardCorrectSpec.
From MetaRocq.PCUIC Require Import PCUICInductiveRenaming.

(** * The laws of the obligations of a guard

    A guard checker gives, besides the guard, the obligations [type_Fix]
    and [conv_Fix] ask to be typed for a guarded block
    ([PCUICGuard.guard_obligations]).  The metatheory moves
    typing derivations between environments and along substitutions, so it
    needs the obligations of a guarded block to move along: they are the
    same under extension preserving inductive blocks and definitions, in the
    environment that completes an arities environment, and they commute
    with universe instantiation, instantiation and renaming. The lookup law
    and the last three
    are asked for guarded blocks whose obligations are typed, which is what
    the typing rules have in hand.  A guard without obligations satisfies them
    all by [reflexivity].  The class is a field of
    [PCUICGuardSpecification.GuardCheckerCorrect]. *)

(** The two environments declare the same inductive blocks (the second may
    declare more). *)
Definition inductive_lookup_agree (Σ Σ' : global_env) : Prop :=
  forall kn m, lookup_env Σ kn = Some (InductiveDecl m) -> lookup_env Σ' kn = Some (InductiveDecl m).

(** A checked guard may read the body of a helper constant. Only constants
    with a body must be preserved, so an axiom may still gain a body. *)
Definition definition_lookup_agree (Σ Σ' : global_env) : Prop :=
  forall kn d b, lookup_env Σ kn = Some (ConstantDecl d) -> d.(cst_body) = Some b ->
    lookup_env Σ' kn = Some (ConstantDecl d).

Definition guard_lookup_agree (Σ Σ' : global_env) : Prop :=
  inductive_lookup_agree Σ Σ' /\ definition_lookup_agree Σ Σ'.

Lemma guard_lookup_agree_of (Σ Σ' : global_env) :
  lookup_agree Σ Σ' -> guard_lookup_agree Σ Σ'.
Proof.
  intros [_ keep _ _]. split.
  - intros kn md. apply keep.
  - intros kn d b found _. exact (keep _ _ found).
Qed.

(** A failed check may become successful when a missing definition is
    supplied. The weakening proofs have typings of the source obligations,
    which exclude failure. *)
Definition GuardObligationsLookup {cf : checker_flags} {gc : GuardChecker} : Prop :=
  forall (Σ Σ' : global_env_ext) Γ mfix,
    guard_lookup_agree Σ.1 Σ'.1 -> fix_guard Σ Γ mfix ->
    All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ->
    guard_obligations Σ' mfix = guard_obligations Σ mfix.

(** ** Raising the type of a definition (TO_REVIEW note 37)

    [up_def s d] is the definition [d] read at the larger sort [s]: same
    name, body and recursive argument, its type lifted at its root from its
    sort [d.(dsort)] to [s].  [check_one_fix] and [check_one_cofix] strip the
    lifts at the root of a type before decomposing it, so the raise keeps
    [wf_fixpoint] ([wf_fixpoint_raised]) and [wf_cofixpoint]
    ([wf_cofixpoint_raised]). *)
Definition up_def (s : sort) (d : def sort term) : def sort term :=
  {| dname := d.(dname); dtype := tUp d.(dsort) s d.(dtype); dbody := d.(dbody);
     rarg := d.(rarg); dsort := s |}.

(** [mfix'] is [mfix] with some of its definitions raised. *)
Definition raised_mfix (mfix mfix' : mfixpoint) : Prop :=
  Forall2 (fun d d' => d' = d \/ exists s, d' = up_def s d) mfix mfix'.

(** *** A raise keeps [wf_fixpoint] and [wf_cofixpoint] *)

Lemma check_one_fix_up s d : check_one_fix (up_def s d) = check_one_fix d.
Proof. destruct d; reflexivity. Qed.

Lemma check_one_cofix_up s d : check_one_cofix (up_def s d) = check_one_cofix d.
Proof. destruct d; reflexivity. Qed.

Lemma raised_mfix_map {A} (f : def sort term -> A) mfix mfix' :
  (forall s d, f (up_def s d) = f d) ->
  raised_mfix mfix mfix' -> map f mfix' = map f mfix.
Proof.
  intros hf r. induction r as [|d d' l l' h r IH]; cbn; [reflexivity|].
  rw IH. f_equal. destruct h as [->|[s ->]]; [reflexivity|exact (hf _ _)].
Qed.

Lemma raised_mfix_forallb (f : def sort term -> bool) mfix mfix' :
  (forall s d, f (up_def s d) = f d) ->
  raised_mfix mfix mfix' -> forallb f mfix' = forallb f mfix.
Proof.
  intros hf r. induction r as [|d d' l l' h r IH]; cbn; [reflexivity|].
  rw IH. f_equal. destruct h as [->|[s ->]]; [reflexivity|exact (hf _ _)].
Qed.

Lemma wf_fixpoint_raised Σ mfix mfix' :
  wf_fixpoint Σ mfix -> raised_mfix mfix mfix' -> wf_fixpoint Σ mfix'.
Proof.
  intros wf r. unfold wf_fixpoint, wf_fixpoint_gen in *.
  rw (raised_mfix_forallb (isLambda_up ∘ dbody) mfix mfix'); [reflexivity|exact r|].
  now rw (raised_mfix_map _ _ _ check_one_fix_up r).
Qed.

Lemma wf_cofixpoint_raised Σ mfix mfix' :
  wf_cofixpoint Σ mfix -> raised_mfix mfix mfix' -> wf_cofixpoint Σ mfix'.
Proof.
  intros wf r. unfold wf_cofixpoint, wf_cofixpoint_gen in *.
  now rw (raised_mfix_map _ _ _ check_one_cofix_up r).
Qed.

Class GuardObligationsCorrect `{checker_flags} {gc : GuardChecker} :=
{
  guard_obligations_lookups : GuardObligationsLookup ;

  guard_obligations_complete (Σ : global_env_ext) kn md Γ mfix :
    declared_minductive Σ kn md -> fix_guard (arities_env Σ kn md) Γ mfix ->
    guard_obligations Σ mfix = guard_obligations (arities_env Σ kn md) mfix ;

  guard_obligations_arities_swap (Σ : global_env_ext) kn md md' Γ mfix :
    fix_guard (arities_env Σ kn md) Γ mfix ->
    guard_obligations (arities_env Σ kn md') mfix = guard_obligations (arities_env Σ kn md) mfix ;

  guard_obligations_subst_instance (Σ : global_env_ext) Γ mfix u univs :
    fix_guard Σ Γ mfix ->
    All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ->
    guard_obligations (Σ.1, univs) (subst_instance_mfix mfix u) =
      map (si_ob u) (guard_obligations Σ mfix) ;

  guard_obligations_inst {pc : PositivityCriterion} (Σ : global_env_ext) {wfΣ : wf Σ} Γ mfix σ :
    fix_guard Σ Γ mfix ->
    All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ->
    guard_obligations Σ (inst_mfix mfix σ) = map (inst_ob σ) (guard_obligations Σ mfix) ;

  guard_obligations_rename {pc : PositivityCriterion} (Σ : global_env_ext) {wfΣ : wf Σ} Γ mfix f :
    fix_guard Σ Γ mfix ->
    All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ->
    guard_obligations Σ (rename_mfix mfix f) = map (inst_ob (ren f)) (guard_obligations Σ mfix) ;

  (* Raising the types of a guarded block keeps its obligations
     (TO_REVIEW note 37); the guard itself is preserved separately by
     [guard_raise_condition] in [PCUICGuardSpecification]. *)
  guard_obligations_raise (Σ : global_env_ext) Γ mfix mfix' :
    fix_guard Σ Γ mfix -> raised_mfix mfix mfix' ->
    guard_obligations Σ mfix' = guard_obligations Σ mfix ;

  (* The depth to which [type_Fix] asks domain agreement
     ([PCUICGuard.guard_depth]) is that of the block under the same
     operations, for a guarded block. *)
  guard_depth_complete (Σ : global_env_ext) kn md Γ mfix :
    declared_minductive Σ kn md -> fix_guard (arities_env Σ kn md) Γ mfix ->
    map (guard_depth Σ) mfix = map (guard_depth (arities_env Σ kn md)) mfix ;

  guard_depth_lookups (Σ Σ' : global_env_ext) Γ mfix :
    guard_lookup_agree Σ.1 Σ'.1 -> fix_guard Σ Γ mfix ->
    map (guard_depth Σ') mfix = map (guard_depth Σ) mfix ;

  guard_depth_subst_instance (Σ : global_env_ext) Γ mfix u univs :
    fix_guard Σ Γ mfix ->
    map (guard_depth (Σ.1, univs)) (subst_instance_mfix mfix u) = map (guard_depth Σ) mfix ;

  guard_depth_inst {pc : PositivityCriterion} (Σ : global_env_ext) {wfΣ : wf Σ} Γ mfix σ :
    fix_guard Σ Γ mfix ->
    All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ->
    map (guard_depth Σ) (inst_mfix mfix σ) = map (guard_depth Σ) mfix ;

  guard_depth_rename (Σ : global_env_ext) Γ mfix f :
    fix_guard Σ Γ mfix ->
    map (guard_depth Σ) (rename_mfix mfix f) = map (guard_depth Σ) mfix ;

  guard_depth_raise (Σ : global_env_ext) Γ mfix mfix' :
    fix_guard Σ Γ mfix -> raised_mfix mfix mfix' ->
    map (guard_depth Σ) mfix' = map (guard_depth Σ) mfix ;
  (* An accepted block has the shape its depth asks: the abstractions of the
     bodies and the products of the signatures the walk reads are there. *)
  guard_depth_shape {pc : PositivityCriterion} (Σ : global_env_ext) {wfΣ : wf Σ} Γ mfix :
    fix_guard Σ Γ mfix ->
    All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ->
    forallb (fun d => dom_shape (guard_depth Σ d) d.(dbody) d.(dtype)) mfix ;

}.

(** ** Consequences, in the shape the typing proofs use *)

(** Depth laws of a guard whose depth is constant: the lists have equal lengths. *)
Lemma map_const_length {A B C} (c : C) (l : list A) (l' : list B) :
  #|l| = #|l'| -> map (fun _ => c) l = map (fun _ => c) l'.
Proof.
  induction l in l' |- *; destruct l'; cbn; intros e; try discriminate; [reflexivity|].
  f_equal. apply IHl. now injection e.
Qed.

Lemma raised_mfix_length mfix mfix' : raised_mfix mfix mfix' -> #|mfix'| = #|mfix|.
Proof. intros r. symmetry. exact (Forall2_length r). Qed.

Lemma forallb_const_true {A} (l : list A) : forallb (fun _ => true) l.
Proof. induction l; cbn; auto. Qed.

Ltac constant_depth_laws :=
  intros;
  try reflexivity;
  try exact (forallb_const_true _);
  try (apply map_const_length;
       first [ now apply raised_mfix_length
             | unfold subst_instance_mfix, inst_mfix, rename_mfix; now rewrite length_map ]).

Section Obligations.
Context `{checker_flags} {gc : GuardChecker} {goc : GuardObligationsCorrect}.

Lemma inductive_lookup_agree_of (Σ Σ' : global_env) :
  lookup_agree Σ Σ' -> inductive_lookup_agree Σ Σ'.
Proof. intros [_ hl _ _] kn m. apply hl. Qed.

Lemma fix_obligation_list_agree (Σ Σ' : global_env_ext) Γ mfix :
  lookup_agree Σ.1 Σ'.1 -> fix_guard Σ Γ mfix ->
  All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ->
  guard_obligations Σ' mfix = guard_obligations Σ mfix.
Proof. intros hag. apply guard_obligations_lookups, guard_lookup_agree_of, hag. Qed.

Lemma domain_obligations_lookup_agree (Σ Σ' : global_env_ext) Γ mfix :
  lookup_agree Σ.1 Σ'.1 -> fix_guard Σ Γ mfix ->
  domain_obligations Σ' mfix = domain_obligations Σ mfix.
Proof.
  intros hag hg. apply domain_obligations_at_ext.
  exact (guard_depth_lookups Σ Σ' Γ mfix (guard_lookup_agree_of _ _ hag) hg).
Qed.

(** A raised block has the domain obligations of the block: the walk passes
    the lift at the root of a signature. *)
Lemma domain_obligations_raise (Σ : global_env_ext) Γ mfix mfix' :
  fix_guard Σ Γ mfix -> raised_mfix mfix mfix' ->
  domain_obligations Σ mfix' = domain_obligations Σ mfix.
Proof.
  intros hg r.
  pose proof (hd := guard_depth_raise Σ Γ mfix mfix' hg r).
  pose proof (hl := raised_mfix_length mfix mfix' r).
  unfold domain_obligations, domain_obligations_at. rewrite hl.
  generalize #|mfix| as k. clear hl hg. revert hd.
  induction r as [|x y l l' hxy r ih]; intros hd k; [reflexivity|].
  cbn in hd. injection hd as h1 h2. cbn. f_equal; [|exact (ih h2 k)].
  destruct hxy as [->|[s ->]]; [reflexivity|].
  rewrite h1. cbn. destruct (guard_depth Σ x); [|reflexivity].
  match goal with |- _ = dom_obligations 0 _ _ ?T => destruct T; reflexivity end.
Qed.

Lemma domain_obligations_arities (Σ : global_env_ext) kn md Γ mfix :
  declared_minductive Σ kn md -> fix_guard (arities_env Σ kn md) Γ mfix ->
  domain_obligations Σ mfix = domain_obligations (arities_env Σ kn md) mfix.
Proof.
  intros hd hg. apply domain_obligations_at_ext.
  exact (guard_depth_complete Σ kn md Γ mfix hd hg).
Qed.

(** A block guarded in the arities environment has the same obligations once
    the block is completed. *)
Lemma fix_obligations_All_arities {P : fix_obligation -> Type}
    (Σ : global_env_ext) kn md Γ mfix :
  declared_minductive Σ kn md ->
  fix_guard (arities_env Σ kn md) Γ mfix ->
  All P (guard_obligations (arities_env Σ kn md) mfix) ->
  All P (guard_obligations Σ mfix).
Proof. intros hd h hall. rw (guard_obligations_complete Σ kn md Γ mfix hd h) //. Qed.

Lemma fix_obligations_All_arities_swap {P : fix_obligation -> Type}
    (Σ : global_env_ext) kn md md' Γ mfix :
  fix_guard (arities_env Σ kn md) Γ mfix ->
  All P (guard_obligations (arities_env Σ kn md) mfix) ->
  All P (guard_obligations (arities_env Σ kn md') mfix).
Proof. intros h hall. rw (guard_obligations_arities_swap Σ kn md md' Γ mfix h) //. Qed.

(** The typings of the obligations a block has move to the obligations of
    the instantiated block; [obligations_typed] closes the premise that the
    hypotheses at hand type them. *)
Lemma fix_obligations_All_si (Σ : global_env_ext) Γ mfix u univs
    {P Q : fix_obligation -> Type} :
  fix_guard Σ Γ mfix ->
  All P (guard_obligations Σ mfix) ->
  (forall ob, P ob -> Q (si_ob u ob)) ->
  (forall ob, P ob -> on_obligation (typing Σ) Γ ob) ->
  All Q (guard_obligations ((Σ.1, univs) : global_env_ext) (subst_instance_mfix mfix u)).
Proof.
  intros h hP hPQ hty. rw (guard_obligations_subst_instance Σ Γ mfix u univs h (All_impl hP hty)).
  apply All_map. eapply All_impl; [exact hP|exact hPQ].
Qed.

Lemma fix_obligations_All_inst {pc : PositivityCriterion} (Σ : global_env_ext) (wfΣ : wf Σ) Γ mfix σ
    {P Q : fix_obligation -> Type} :
  fix_guard Σ Γ mfix ->
  All P (guard_obligations Σ mfix) ->
  (forall ob, P ob -> Q (inst_ob σ ob)) ->
  (forall ob, P ob -> on_obligation (typing Σ) Γ ob) ->
  All Q (guard_obligations Σ (inst_mfix mfix σ)).
Proof.
  intros h hP hPQ hty. rw (guard_obligations_inst Σ Γ mfix σ h (All_impl hP hty)).
  apply All_map. eapply All_impl; [exact hP|exact hPQ].
Qed.

Lemma fix_obligations_All_rename {pc : PositivityCriterion} (Σ : global_env_ext) (wfΣ : wf Σ) Γ mfix f
    {P Q : fix_obligation -> Type} :
  fix_guard Σ Γ mfix ->
  All P (guard_obligations Σ mfix) ->
  (forall ob, P ob -> Q (inst_ob (ren f) ob)) ->
  (forall ob, P ob -> on_obligation (typing Σ) Γ ob) ->
  All Q (guard_obligations Σ (rename_mfix mfix f)).
Proof.
  intros h hP hPQ hty. rw (guard_obligations_rename Σ Γ mfix f h (All_impl hP hty)).
  apply All_map. eapply All_impl; [exact hP|exact hPQ].
Qed.

End Obligations.

(** Closes the premise [forall ob, P ob -> on_obligation (typing Σ) Γ ob] of
    the lemmas above, [P ob] being the typings of the obligation, possibly
    paired with induction hypotheses. *)
Ltac obligations_typed :=
  let h := fresh "h" in
  intros ? h; cbv beta in h;
  first [exact h | exact (fst (fst h), fst (snd h)) | exact (fst h, snd h)].
