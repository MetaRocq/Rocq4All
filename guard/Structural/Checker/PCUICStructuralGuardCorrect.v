(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICEquality PCUICSigmaCalculus PCUICGuardSpecification.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard PCUICGuardCorrectProofs
     PCUICFixShapeAlpha PCUICFixShapeInst PCUICFixShapeUnivSubst PCUICFixShapeRenameInd.
From MetaRocq.PCUIC Require Import PCUICInductiveRenaming PCUICFixObligation PCUICGuardDepth.
Import FixShape.

(** * The structural guard satisfies the laws

    [structural_guard_checker] ([PCUICStructuralGuard.v]) satisfies
    [GuardCheckerCorrect] for every [checker_flags]; its obligations satisfy
    [GuardObligationsCorrect].  The laws are proved in
    [PCUICGuardCorrectProofs.v], [PCUICFixShapeAlpha.v], [PCUICFixShapeInst.v]
    and [PCUICFixShapeUnivSubst.v]. *)

#[local] Existing Instance structural_guard_checker.

Section Obligations.
Context {cf : checker_flags}.

(** Typed obligations are those of a block whose annotations pass the
    check, whose obligations commute with the operations. *)
Lemma structural_obligations_eq (Σ Σ' : global_env_ext) Γ mfix mfix' (f : fix_obligation -> fix_obligation) :
  All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ->
  (forall obs, fix_obligations Σ.1 mfix = Some obs -> fix_obligations Σ'.1 mfix' = Some (map f obs)) ->
  guard_obligations Σ' mfix' = map f (guard_obligations Σ mfix).
Proof.
  intros hty h. destruct (typed_obligations_real Σ Γ mfix (fun ob h => fst h) hty) as [obs e].
  rw !structural_obligations_spec /fix_obligation_list (h _ e) e //.
Qed.

(** Raising a definition ([up_def]) lifts its whole type at the root. The
    shape reads types through [strip_up] at every product it crosses and at
    the domain it stops at, and [sorted_prods] does too, so the root lift is
    invisible: the shape, hence the obligations, do not change. *)
Lemma def_shape_up lk s d :
  def_shape_lk lk (up_def s d) = def_shape_lk lk d.
Proof.
  destruct d as [na ty body r so]. unfold def_shape_lk, up_def; cbn [dtype rarg dbody].
  destruct r; reflexivity.
Qed.

Lemma fix_obligation_list_raise (Σ : global_env) mfix mfix' :
  raised_mfix mfix mfix' -> fix_obligation_list Σ mfix' = fix_obligation_list Σ mfix.
Proof.
  intros h.
  assert (hs : map (def_shape Σ) mfix' = map (def_shape Σ) mfix).
  { induction h as [|d d' l l' hd _ IH]; cbn; [reflexivity|]. f_equal; [|exact IH].
    destruct hd as [-> | [s' ->]]; [reflexivity|]. exact (def_shape_up _ _ _). }
  assert (hl : #|mfix'| = #|mfix|) by (symmetry; exact (Forall2_length h)).
  unfold fix_obligation_list, fix_obligations, fix_obligations_lk.
  unfold def_shape in hs. rw hs hl. reflexivity.
Qed.


(** ** The depth of the domain obligations

    [guard_depth] of the structural guard is the number of abstractions in
    front of a body.  For a block whose annotations pass the check
    ([def_shape] succeeds) this is [S rarg + nrest], the body under them is a
    [tCase], and the type has as many products, read through lifts. *)
Lemma head_prod_strip_up T na sA sB A B :
  strip_up T = tProd na sA sB A B -> head_prod T = Some B.
Proof.
  induction T; cbn; try discriminate.
  - intros [= _ _ _ _ <-]. reflexivity.
  - exact IHT.
Qed.

Lemma peel_count_strip n : forall t b,
  strip_lambdas n t = Some b ->
  peel_lambdas t = (n + (peel_lambdas b).1, (peel_lambdas b).2).
Proof.
  induction n; intros t b; cbn.
  - intros [= <-]. now destruct (peel_lambdas t).
  - destruct t; try discriminate. intros h. cbn [peel_lambdas].
    rewrite (IHn _ _ h). reflexivity.
Qed.

Lemma strip_lambdas_peel t : forall n c, peel_lambdas t = (n, c) -> strip_lambdas n t = Some c.
Proof.
  induction t; intros dn c; cbn [peel_lambdas]; try (intros [= <- <-]; reflexivity).
  destruct (peel_lambdas t3) as [n' c'] eqn:e. intros [= <- <-]. cbn. now apply IHt3.
Qed.

Lemma strip_lambdas_last n : forall t b,
  strip_lambdas (S n) t = Some b ->
  ∑ na s1 s2 A B, strip_lambdas n t = Some (tLambda na s1 s2 A B b).
Proof.
  induction n; intros t b.
  - destruct t; try discriminate. cbn. intros [= <-]. now do 5 eexists.
  - destruct t; try discriminate. intros h.
    change (strip_lambdas (S n) t3 = Some b) in h. exact (IHn _ _ h).
Qed.

Lemma dom_shape_strip_prods n : forall b T Δ T' b' m,
  strip_prods n T = Some (Δ, T') -> strip_lambdas n b = Some b' ->
  dom_shape m b' T' -> dom_shape (n + m) b T.
Proof.
  induction n; intros b T Δ T' b' m; cbn [strip_prods strip_lambdas].
  - intros [= _ <-] [= <-]. exact id.
  - destruct (strip_up T) as [| | | | | na sA sB A B| | | | | | | | | | | | | | ] eqn:eT; try discriminate.
    destruct (strip_prods n B) as [[Δ' T'']|] eqn:e; cbn; [|discriminate].
    intros [= _ <-]. destruct b; try discriminate. intros hb hs.
    cbn [Nat.add dom_shape]. rewrite (head_prod_strip_up _ _ _ _ _ _ eT).
    exact (IHn _ _ _ _ _ _ e hb hs).
Qed.

Lemma dom_shape_strip_prods_s n : forall b T s Δ T' s' b',
  strip_prods_s n T s = Some (Δ, T', s') -> strip_lambdas n b = Some b' ->
  dom_shape n b T.
Proof.
  induction n; intros b T s Δ T' s' b'; cbn [strip_prods_s strip_lambdas]; [reflexivity|].
  destruct (strip_up T) as [| | | | | na sA sB A B| | | | | | | | | | | | | | ] eqn:eT; try discriminate.
  destruct (strip_prods_s n B sB) as [[[Δ' T''] s'']|] eqn:e; cbn; [|discriminate].
  intros _. destruct b; try discriminate. intros hb.
  cbn [dom_shape]. rewrite (head_prod_strip_up _ _ _ _ _ _ eT).
  exact (IHn _ _ _ _ _ _ _ e hb).
Qed.

Lemma matched_depth_le_peel b : forall T, matched_depth b T <= (peel_lambdas b).1.
Proof.
  induction b; intro T; cbn; try lia.
  destruct (head_prod T) as [B|]; [|lia].
  specialize (IHb3 B). destruct (peel_lambdas b3) as [m c]. cbn in *. lia.
Qed.

Lemma def_shape_depth lk d sh :
  def_shape_lk lk d = Some sh ->
  (∑ ci p c brs, peel_lambdas d.(dbody) = ((peel_lambdas d.(dbody)).1, tCase ci p c brs))
  × dom_shape (peel_lambdas d.(dbody)).1 d.(dbody) d.(dtype).
Proof.
  rw /def_shape_lk.
  destruct (strip_prods (rarg d) (dtype d)) as [[Δ T]|] eqn:e; cbn [obind]; [|discriminate].
  destruct (strip_up T) as [| | | | | na sA0 sB X B| | | | | | | | | | | | | native_ind native_value | ] eqn:eT; try discriminate.
  destruct (strip_up_s X sA0) as [X' sA] eqn:ex.
  destruct X' as [| | | | | | | | | | ind u args| | | | | | | | native_ind native_value | ]; try discriminate.
  destruct (lk (inductive_mind ind)) as [mdecl|]; cbn [obind]; try discriminate.
  destruct ((ind_npars mdecl <=? #|args|) && _ && _); [|discriminate].
  destruct (strip_lambdas (S (rarg d)) (dbody d)) as [body|] eqn:eb; cbn [obind]; [|discriminate].
  destruct (peel_lambdas body) as [nrest core] eqn:ep.
  destruct (strip_prods_s nrest B sB) as [[[Δr B'] sB']|] eqn:er; cbn [obind]; [|discriminate].
  destruct core as [| | | | | | | | | | | | ci p c brs | | | | | | native_ind native_value | ]; try discriminate.
  intros _.
  have hpe := peel_count_strip _ _ _ eb. rw ep in hpe. cbn in hpe.
  rw hpe. cbn [fst]. split; [now exists ci, p, c, brs|].
  destruct (strip_lambdas_last _ _ _ eb) as (na' & s1 & s2 & A' & B'' & eb').
  rw -Nat.add_succ_r.
  apply (dom_shape_strip_prods _ _ _ _ _ _ _ e eb').
  cbn [dom_shape]. rw (head_prod_strip_up _ _ _ _ _ _ eT).
  exact (dom_shape_strip_prods_s _ _ _ _ _ _ _ _ er (strip_lambdas_peel _ _ _ ep)).
Qed.

Lemma fix_obligations_shapes lk mfix obs :
  fix_obligations_lk lk mfix = Some obs ->
  All (fun d => ∑ sh, def_shape_lk lk d = Some sh) mfix.
Proof.
  rw /fix_obligations_lk.
  destruct (map_option_out (map (def_shape_lk lk) mfix)) as [shs|] eqn:e; [|discriminate].
  intros _. apply map_option_out_map_Some in e.
  exact (All2_All_left e (fun d sh h => (sh; h))).
Qed.

Lemma structural_depth_inst lk mfix obs σ :
  fix_obligations_lk lk mfix = Some obs ->
  map def_depth (inst_mfix mfix σ) = map def_depth mfix.
Proof.
  intro e. have hsh := fix_obligations_shapes _ _ _ e.
  rw /inst_mfix map_map. apply All_map_eq. eapply All_impl; [exact hsh|].
  intros d [sh hd]. destruct (def_shape_depth _ _ _ hd) as [(ci & p & c & brs & hp) hs].
  apply (def_depth_inst_at _ _ _ _ _ hs (matched_depth_le_peel _ _)).
  have hle := matched_depth_le_peel (dbody d).[up #|mfix| σ] (dtype d).[σ].
  rw (peel_lambdas_inst _ _ _ _ _ _ _ hp) in hle. exact hle.
Qed.

Lemma head_prod_strip T : head_prod (strip_up T) = head_prod T.
Proof. induction T; cbn; try reflexivity. exact IHT. Qed.

(** A body with one abstraction facing the product of the type, when
    nothing under it can face the codomain. *)
Lemma def_depth_inst_one (d : def sort term) σ τ na s1 s2 A B t C :
  dbody d = tLambda na s1 s2 A B t -> head_prod (dtype d) = Some C ->
  matched_depth t C = 0 -> (forall σ' τ', matched_depth t.[τ'] C.[σ'] = 0) ->
  def_depth (map_def (inst σ) (inst τ) d) = def_depth d.
Proof.
  intros eb eC e0 e1. rw /def_depth. cbn. rw eb. cbn.
  destruct (head_prod_inst _ σ _ eC) as [σ' e]. rw e eC e0 e1. reflexivity.
Qed.

Lemma structural_guard_obligations_correct : GuardObligationsCorrect.
Proof.
  constructor.
  - intros Σ Σ' Γ mfix [hag _] h _.
    exact (structural_obligations_lookups Σ Σ' Γ mfix (answers_alike_inductive _ _ hag) h).
  - intros Σ kn md Γ mfix _ h.
    exact (structural_obligations_lookups (arities_env Σ kn md) Σ Γ mfix (answers_alike_arities Σ kn md) h).
  - intros Σ kn md md' Γ mfix h.
    exact (structural_obligations_lookups (arities_env Σ kn md) (arities_env Σ kn md') Γ mfix
             (answers_alike_arities_swap Σ kn md md') h).
  - intros Σ Γ mfix u univs _ hty. apply (structural_obligations_eq Σ (Σ.1, univs) Γ mfix); [exact hty|].
    intros obs e. exact (fix_obligations_lk_si _ mfix u obs e).
  - intros pc Σ wfΣ Γ mfix σ _ hty. apply (structural_obligations_eq Σ Σ Γ mfix); [exact hty|].
    intros obs e. exact (fix_obligations_inst (wfΣ := wfΣ) mfix σ obs e).
  - intros pc Σ wfΣ Γ mfix f _ hty. rw rename_mfix_inst.
    apply (structural_obligations_eq Σ Σ Γ mfix); [exact hty|].
    intros obs e. exact (fix_obligations_inst (wfΣ := wfΣ) mfix (ren f) obs e).
  - intros Σ Γ mfix mfix' _ h. rw !structural_obligations_spec.
    exact (fix_obligation_list_raise Σ mfix mfix' h).
  - intros; reflexivity.
  - intros; reflexivity.
  - intros Σ Γ mfix u univs _. exact (def_depth_si mfix u).
  - intros pc Σ wfΣ Γ mfix σ _ hty.
    destruct (typed_obligations_real Σ Γ mfix (fun ob h => fst h) hty) as [obs e].
    exact (structural_depth_inst _ mfix obs σ e).
  - intros Σ Γ mfix f _. exact (def_depth_rename mfix f).
  - intros Σ Γ mfix mfix' _ h. exact (def_depth_raise mfix mfix' h).
  - intros pc Σ wfΣ Γ mfix _ _. exact (def_depth_shape mfix).
Qed.

(** StructuralGuard preserves its obligations under the inductive renamings
    used by the nested model. This property is specific to that construction. *)
Lemma structural_obligations_rename_inductives F (Σ Σ' : global_env) φ Γ mfix :
  rename_inductives_agree F Σ Σ' -> fix_guard (Σ, φ) Γ mfix ->
  All (on_obligation (typing (Σ', φ)) (nested_map_context F Γ))
    (map (rename_ob F) (guard_obligations (Σ, φ) mfix)) ->
  guard_obligations (Σ', φ) (map (nested_map_def F) mfix) =
    map (rename_ob F) (guard_obligations (Σ, φ) mfix).
Proof.
  intros hag _ hty. have [hi _ _] := hag.
  rw !structural_obligations_spec /FixShape.fix_obligation_list in hty |- *. cbn in hty |- *.
  destruct (FixShape.fix_obligations Σ mfix) as [obs|] eqn:e.
  - rw (fix_obligations_rename F hi Σ Σ' mfix obs hag e) //.
  - inversion hty as [|? ? [ht _] _]. destruct (typing_annotation_mismatch ht).
Qed.

End Obligations.

(** StructuralGuard acceptance survives the global renaming used by the
    nested model, including extensions of a mutual block. *)
Lemma structural_fix_guard_rename_inductives F Σ Σ' φ Γ mfix :
  rename_inductives_agree F Σ Σ' -> fix_guard (Σ, φ) Γ mfix ->
  fix_guard (Σ', φ) (nested_map_context F Γ) (map (nested_map_def F) mfix).
Proof.
  intros hag h. have [hi _ _] := hag.
  apply structural_guard_spec in h. apply structural_guard_spec. cbn in *.
  exact (skeleton_accepted_rename F hi Σ Σ' mfix hag h).
Qed.

Lemma structural_guard_checker_correct {cf : checker_flags} : GuardCheckerCorrect.
Proof.
  constructor.
  - constructor.
    + intros Σ Γ mfix mfix' raised accepted.
      eapply (structural_term_reannotation Fix); [exact (raised_mfix_skeleton mfix mfix' raised)|exact accepted].
    + intros Σ Γ mfix mfix' idx he h.
      apply structural_guard_spec in h. apply structural_guard_spec. cbn in *.
      rw -(skeleton_accepted_upto_names Σ.1 mfix mfix' idx he) //.
    + intros Σ Σ' Γ mfix agree accepted.
      exact (structural_guard_extends Fix Σ Σ' Γ mfix agree accepted).
    + exact (structural_guard_complete Fix).
    + intros cf' Σ Γ Γ' mfix _. exact (guard_local_context Fix Σ Γ Γ' mfix).
    + intros cf' Σ Γ mfix u univs _ h.
      exact (structural_fix_guard_subst_instance Σ Γ mfix u univs h).
    + intros cf' pc Σ wfΣ Γ Δ mfix σ _ h. exact (structural_fix_guard_inst Σ Γ Δ mfix σ h).
    + intros cf' pc P Σ wfΣ Γ Δ mfix f _ h; rw rename_mfix_inst.
      exact (structural_fix_guard_inst Σ Δ Γ mfix (ren f) h).
  - (* No block of cofixpoints is guarded. *)
    constructor; intros;
      match goal with h : guard CoFix _ _ _ |- _ => destruct (structural_cofix_guard_false _ _ _ h) end.
  - exact structural_guard_obligations_correct.
Qed.

(** The guard and its laws as instances, for the files about this guard (the
    set model, examples, extraction).  Neither is global: the code generic in
    the guard must not resolve an open guard to this one. *)
Module StructuralGuardInstances.
  #[export] Existing Instances structural_guard_checker structural_guard_checker_correct.
End StructuralGuardInstances.
