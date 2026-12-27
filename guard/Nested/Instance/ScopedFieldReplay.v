(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuard
  PCUICRecursionSyntax PCUICReflect PCUICSize PCUICCumulativitySpec.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateConversionFoundations
  TemplateConversionDeltaHeightSoundness.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelNestedGlobal
  ScopedDescent ScopedReplay CandidateTyping ReplayCases ReplayObligations GuardInst.
Set Default Goal Selector "!".

(** A sufficient test for the data flow required by [ScopedFields].
    Only the original certificate checks that a recursive call decreases. *)
Module ScopedFieldReplay (Import Z : IZFU) (C : ChoiceOp Z) (D : GlobalT Z C).
Module R := ScopedReplay.ScopedReplay Z C D.
Module F := R.F.
Import D D.L TemplateConversionContexts.

Section Check.
Context (kn : kername) (id : one_inductive_body) (n : nat).
Let i := mkInd kn 0.
Definition outside h t :=
  forallb (fun q => noccur_plain_idx q 1 t) (seq h n).
Definition tree_slot (ordinary : list nat) h x :=
  Nat.ltb x h && negb (existsb (Nat.eqb (h - S x)) ordinary).

Lemma outside_ok h t : outside h t -> forall q, h <= q -> q < h+n -> noccur_plain_idx q 1 t.
Proof.
  unfold outside. move/forallb_forall => free q lo hi. apply free. now apply in_seq.
Qed.
Lemma slot_ok ordinary h x : tree_slot ordinary h x -> x < h /\ ~ In (h - S x) ordinary.
Proof.
  move/andP => [/Nat.ltb_lt lo /negbTE absent]. split; [exact lo|].
  intro mem. apply Bool.diff_true_false. rw -absent. symmetry.
  apply existsb_exists. exists (h - S x). split; [exact mem|apply Nat.eqb_refl].
Qed.

Definition test := list nat -> nat -> term -> bool.
Definition valid (r : test) :=
  forall ordinary h t, r ordinary h t -> F.reads_at kn id n ordinary h t.

Fixpoint branches (r : test) ordinary h (cs : list constructor_body) (bs : list (branch term)) :=
  match cs, bs with
  | [], [] => true
  | c :: cs, b :: bs =>
      Nat.eqb #|b.(bcontext)| #|c.(cstr_args)| &&
      r (F.payloads kn h c ++ ordinary) (#|b.(bcontext)| + h) b.(bbody) &&
      branches r ordinary h cs bs
  | _, _ => false
  end.

Lemma branches_ok r (ok : valid r) ordinary h cs bs :
    branches r ordinary h cs bs -> forall k c, nth_error cs k = Some c ->
    exists b, nth_error bs k = Some b /\ #|b.(bcontext)| = #|c.(cstr_args)| /\
      F.reads_at kn id n (F.payloads kn h c ++ ordinary) (#|b.(bcontext)| + h) b.(bbody).
Proof.
  induction cs as [|c cs ih] in bs |- *.
  - intros _ [] d sel; discriminate.
  - destruct bs as [|b bs]; [discriminate|]. cbn.
    move/andP => [/andP [/Nat.eqb_eq len body] rest] [|k] d sel.
    + injection sel as <-. exists b. split; [reflexivity|]. split; [exact len|now apply ok].
    + exact (ih bs rest k d sel).
Qed.

Definition application (r : test) ordinary h (f a : term) :=
  match f with
  | tRel j =>
      if Nat.leb h j && Nat.ltb j (h+n) then
        match a with tRel x => tree_slot ordinary h x | _ => false end
      else r ordinary h a
  | tConst _ _ => r ordinary h a
  | tLambda _ _ _ A _ b =>
      match a with
      | tRel x => (A == tInd i [] []) && tree_slot ordinary h x && r ordinary (S h) b
      | _ => false
      end
  | _ => false
  end ||
  match PCUICToTemplate.trans f with
  | Ast.tApp (Ast.tRel _) _ => r ordinary h f && r ordinary h a
  | _ => false
  end.

Lemma application_ok r (ok : valid r) ordinary h na s p A B f a :
    application r ordinary h f a -> F.reads_at kn id n ordinary h (tApp na s p A B f a).
Proof.
  unfold application. move/orP => [head|cont].
  - destruct f; try discriminate.
    + destruct (Nat.leb h n0 && Nat.ltb n0 (h+n)) eqn:bound.
      * move/andP: bound => [/Nat.leb_le lo /Nat.ltb_lt hi].
        destruct a; try discriminate. destruct (slot_ok _ _ _ head). now apply F.call.
      * apply F.method; [|now apply ok]. apply Bool.andb_false_iff in bound.
        destruct bound as [e|e]; [apply Nat.leb_gt in e|apply Nat.ltb_ge in e]; auto.
    + destruct a; try discriminate. move/andP: head => [/andP [ty slot] body].
      apply eqb_eq in ty. rw ty. destruct (slot_ok _ _ _ slot).
      apply F.apply_local; auto.
    + apply F.constant. now apply ok.
  - destruct (PCUICToTemplate.trans f) eqn:tf; try discriminate.
    match type of tf with _ = Ast.tApp ?head _ => destruct head end; try discriminate.
    move/andP: cont => [hf ha]. eapply F.continue; [exact tf|now apply ok|now apply ok].
Qed.

Fixpoint reads (fuel : nat) : test :=
  match fuel with
  | 0 => fun _ _ _ => false
  | S k => fun ordinary h t =>
    let r := reads k in
    outside h t ||
    match t with
    | tUp _ _ a => r ordinary h a
    | tLambda _ _ _ A _ b => outside h A && r (h :: ordinary) (S h) b
    | tApp _ _ _ _ _ f a => application r ordinary h f a
    | tConstruct _ _ _ args => forallb (r ordinary h) args
    | tCase ci p (tRel x) bs =>
      (ci.(ci_ind) == i) && (p.(puinst) == []) && (p.(pparams) == []) &&
      (p.(pindices) == []) && tree_slot ordinary h x &&
      branches r ordinary h id.(ind_ctors) bs
    | _ => false
    end
  end.

Lemma reads_ok fuel : valid (reads fuel).
Proof.
  induction fuel as [|k ih]; intros ordinary h t; [discriminate|].
  cbn [reads]. move/orP => [free|step].
  - apply F.independent. now apply outside_ok.
  - destruct t; try discriminate.
    + apply F.lift_type. now apply ih.
    + move/andP: step => [free body]. apply F.abstraction; [now apply outside_ok|now apply ih].
    + eapply application_ok; [exact ih|exact step].
    + apply F.construct. move/forallb_forall: step => all a ha. apply ih. now apply all.
    + destruct t; try discriminate.
      move/andP: step => [/andP [/andP [/andP [/andP [ii u] params] indices] slot] br].
      destruct (slot_ok _ _ _ slot) as [lt var].
      apply F.select; [now apply eqb_eq|now apply eqb_eq|now apply eqb_eq|now apply eqb_eq|exact lt|exact var| |].
      * intros j c sel. destruct (branches_ok _ ih _ _ _ _ br j c sel) as [b [at_b [len _]]].
        exists b. now split.
      * intros j c b sel at_b. destruct (branches_ok _ ih _ _ _ _ br j c sel) as [d [at_d [_ rec]]].
        rw at_b in at_d. now injection at_d as ->.
Qed.

Definition member (d : def sort term) :=
  match d.(rarg), d.(dtype), d.(BasicAst.dbody) with
  | 0, tProd _ _ s A _, tLambda _ _ _ A' _ t =>
      (A == tInd i [] []) && negb (Sort.is_propositional s) &&
      (A' == tInd i [] []) && reads (PCUICSize.size t) [] 1 t
  | _, _, _ => false
  end.
End Check.

Definition fields kn id (mf : mfixpoint) := forallb (member kn id #|mf|) mf.
Lemma fields_ok kn id mf :
    fields kn id mf -> forall d, In d mf -> F.shape kn id mf d.
Proof.
  unfold fields. move/forallb_forall => all d hd.
  have check := all d hd. unfold member in check.
  unfold F.shape. destruct d as [na ty body arg sort]. cbn in check |- *.
  destruct arg, ty; try discriminate. destruct body; try discriminate.
  move/andP: check => [/andP [/andP [a /negbTE rel] b] r].
  apply eqb_eq in a,b. subst. split; [reflexivity|]. split.
  - do 4 eexists. now split.
  - do 5 eexists. split; [reflexivity|]. eapply reads_ok. exact r.
Qed.

(** Replay the same guard-independent annotation checks twice. The scoped
    derivations supply the kernel premises, and the structural derivations
    supply semantic typing without using scoped fixpoint soundness. *)
Lemma checked_prems {cf : checker_flags} (Σ : global_env_ext) g
    (env : guard_environment (cf:=cf) Σ g) mf
    (accepted : @fix_guard ScopedDescent.policy Σ [] mf)
    (wf : wf_fixpoint Σ mf) (annotations : CandidateTyping.block Σ [] mf) :
    @fix_prems cf ScopedDescent.policy Σ g [] mf.
Proof.
  destruct (andb_prop _ _ annotations) as [ctx tests].
  have scoped := ReplayCases.extend_sound (gc:=ScopedDescent.policy) Σ [] (fix_context mf) localenv_nil ctx.
  have base := ReplayCases.extend_sound (gc:=structural_guard_checker) Σ [] (fix_context mf) localenv_nil ctx.
  split; [constructor|]. split; [exact accepted|]. split.
  - clear - tests env. revert tests. generalize (fix_context mf). intro Δ.
    induction mf as [|d rest ih]; intro checks; [constructor|].
    destruct (andb_prop _ _ checks) as [hd tail].
    destruct (andb_prop _ _ hd) as [both _].
    destruct (andb_prop _ _ both) as [sig _].
    destruct (andb_prop _ _ sig) as [rel ty]. apply eqb_eq in rel.
    constructor; [|exact (ih tail)]. split; [exact tt|]. exists d.(dsort).
    split; [split|constructor; now split].
    + exact (ReplayObligations.exactb_sound _ _ _ _ localenv_nil ty).
    + apply (R.structural_typing Σ g env). exact (ReplayObligations.exactb_sound _ _ _ _ localenv_nil ty).
  - split; [|split; [exact wf|constructor]].
    clear - tests scoped base env. revert tests scoped base. generalize (fix_context mf). intro Δ.
    induction mf as [|d rest ih]; intros checks scoped base; [constructor|].
    destruct (andb_prop _ _ checks) as [hd tail].
    destruct (andb_prop _ _ hd) as [both body].
    destruct (andb_prop _ _ both) as [sig ty].
    destruct (andb_prop _ _ sig) as [rel _]. apply eqb_eq in rel.
    constructor; [|exact (ih tail scoped base)]. split.
    + split.
      * exact (CandidateTyping.body_sound _ _ _ _ _ scoped body).
      * apply (R.structural_typing Σ g env). exact (CandidateTyping.body_sound _ _ _ _ _ base body).
    + exists d.(dsort). split; [split|constructor; now split].
      * exact (ReplayObligations.exactb_sound _ _ _ _ scoped ty).
      * apply (R.structural_typing Σ g env). exact (ReplayObligations.exactb_sound _ _ _ _ base ty).
Qed.

(** Both tests are syntactic. The field test runs on the inspected
    source and candidate checking runs on the final block. A closed
    witness works in every ambient context because every valuation
    satisfies the empty context. *)
Theorem checked_solution {cf : checker_flags} (Σ : global_env_ext) g
    (env : guard_environment (cf:=cf) Σ g) kn md id
    (decl : declared_minductive Σ.1 kn md)
    (finite : check_recursivity_kind (lookup_env Σ.1) kn Finite)
    (single : md.(ind_bodies) = [id])
    (zero : md.(ind_npars) = 0)
    (mono : #|abstract_instance md.(ind_universes)| = 0)
    (computes : Sort.is_propositional id.(ind_sort) = false)
    Γ final (hp : @fix_prems cf ScopedDescent.policy Σ g Γ final)
    prefix ds original (evidence : ScopedDescent.evidence Fix prefix ds original)
    (path : ScopedDescent.family Fix prefix original Σ.1 final)
    (syntax : fields kn id (F.I.inspected original))
    (seeds : R.candidates Σ [] final) :
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      exS (list ZFSet) (uniqueS (fix_sol #|final| (fix_tys g v γ final) (fix_bods g v γ final)))).
Proof.
  constructor. intros v γ hv hγ.
  apply (sndS (F.scoped_fields_iff Σ g env kn md id decl finite single zero mono computes
    Γ final hp prefix ds original evidence path (fields_ok _ _ _ syntax) v γ hv hγ)).
  have terms := @R.checked_witnesses cf Σ [] final localenv_nil seeds.
  destruct (R.replay_vector Σ g env [] final terms v γ hv ttS) as [l [len members]].
  exists l. split; [exact len|]. intros k hk. cbn [F.T.types F.T.equations].
  rw (nth_tys g v γ final k hk). exact (members k hk).
Qed.

(** When exposure preserves the erased bodies, the annotation checks
    supply all conversion witnesses by reflexivity. This works for
    arbitrary mutual blocks. *)
Lemma checked_evidence {cf : checker_flags} (Σ : global_env_ext) ds mf
    (annotations : CandidateTyping.block Σ [] mf)
    (same : ScopedDescent.view (F.I.raw mf) = F.I.raw mf)
    (scan : ScopedDescent.test 0 ds (F.I.raw mf)) :
    ScopedDescent.evidence Fix Σ.1 ds mf.
Proof.
  have cert := ScopedDescent.certify _ _ _ scan.
  exists 0. split; [exact (ScopedDescent.scoped _ _ _ cert)|]. split.
  - exists cf, ScopedDescent.policy, [], Σ.2. split; [reflexivity|].
    destruct (@CandidateTyping.block_sound cf Σ ScopedDescent.policy
      [] mf localenv_nil annotations) as [_ bodies].
    constructor. unfold F.I.raw in same. rw same. destruct Σ.
    clear - bodies. remember (fix_context mf) as Δ in *; clear HeqΔ.
    induction bodies as [|d rest hd tl ih]; [constructor|].
    constructor; [exact (rewrites_refl _ _ _ hd.1)|exact ih].
  - unfold F.I.raw in same. now rw same.
Qed.

(** A single block checked in the empty context. Only the guard
    environment is semantic. The remaining premises can be verified
    on declarations and annotated terms. *)
Theorem checked_block {cf : checker_flags} (Σ : global_env_ext) g
    (env : guard_environment (cf:=cf) Σ g) kn md id
    (decl : declared_minductive Σ.1 kn md)
    (finite : check_recursivity_kind (lookup_env Σ.1) kn Finite)
    (single : md.(ind_bodies) = [id])
    (zero : md.(ind_npars) = 0)
    (mono : #|abstract_instance md.(ind_universes)| = 0)
    (computes : Sort.is_propositional id.(ind_sort) = false)
    ds mf (tr : ∥ staged_declarations_translation Σ.1.(declarations) ds ∥)
    (wf : wf_fixpoint Σ mf) (annotations : CandidateTyping.block Σ [] mf)
    (same : ScopedDescent.view (F.I.raw mf) = F.I.raw mf)
    (scan : ScopedDescent.test 0 ds (F.I.raw mf))
    (syntax : fields kn id (F.I.inspected mf))
    (seeds : R.candidates Σ [] mf) :
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ [] ->
      exS (list ZFSet) (uniqueS (fix_sol #|mf| (fix_tys g v γ mf) (fix_bods g v γ mf)))).
Proof.
  have ev := checked_evidence Σ ds mf annotations same scan.
  have accepted : @fix_guard ScopedDescent.policy Σ [] mf.
  { exists Σ.1, mf, ds. split; [exact tr|]. split; [exact ev|constructor]. }
  refine (checked_solution Σ g env kn md id decl finite single zero mono computes
    [] mf (checked_prems Σ g env mf accepted wf annotations)
    Σ.1 ds mf ev _ syntax seeds). constructor.
Qed.
End ScopedFieldReplay.
