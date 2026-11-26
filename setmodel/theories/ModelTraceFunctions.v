(* Distributed under the terms of the MIT license. *)
From MetaRocq.SetModel Require Import SetLogic SetTheory ZFLibrary ModelSets.

(** Trace function semantics, relative to the existing IZFU signature.
    These operations are uniform on proof- and Type-valued families. They
    are available to the trace interpreter; the legacy graph interpreter
    is deliberately retained until full model soundness is ported. *)
Module ModelTraceFunctions (Import Z : IZFU).
Include ModelSets.ModelSets Z.
Import L.

Definition trace_lam A f := ⋃ (repl A (fun a => setSingl a ⨯ f a)).
Definition trace_app F a := ZFcomp (⋃ (⋃ F)) (fun b => ⟨ a ; b ⟩ ∈ F).

Lemma in_trace_lam A f p :
  p ∈ trace_lam A f ↔ (∃ a ∈ A, (∃ b ∈ f a, p ≡ ⟨ a ; b ⟩)).
Proof.
  split.
  - intro hp. apply ZFinunion in hp. destruct hp as [piece [member hp]].
    apply in_repl in member. destruct member as [a [ha equal]].
    pose proof (transpS (fun X => p ∈ X) equal hp) as pair_member.
    apply ZFincomp in pair_member.
    destruct pair_member as [_ [a' [single [b [hb equal_pair]]]]].
    apply inSetSingl in single. destruct single.
    exists a'. split; [exact ha | ]. exists b; split; assumption.
  - intros [a [ha [b [hb equal]]]].
    apply ZFinunion. exists (setSingl a ⨯ f a). split.
    + exact (repl_in A (fun x => setSingl x ⨯ f x) a ha).
    + refine (transpS (fun x => x ∈ _) (sym equal) _).
      apply setMkPair_typing; [apply inSetSingl; reflexivity | exact hb].
Qed.

Lemma pair_in_trace_lam A f a b :
  ⟨ a ; b ⟩ ∈ trace_lam A f ↔ a ∈ A ∧ b ∈ f a.
Proof.
  split.
  - intro h. apply in_trace_lam in h. destruct h as [a' [ha [b' [hb equal]]]].
    destruct (pair_inj _ _ _ _ equal) as [ea eb]. destruct ea, eb. split; assumption.
  - intros [ha hb]. apply in_trace_lam. exists a; split; [exact ha | ].
    exists b; split; [exact hb | reflexivity].
Qed.

Lemma in_trace_app F a b : b ∈ trace_app F a ↔ ⟨ a ; b ⟩ ∈ F.
Proof.
  split.
  - intro h. apply ZFincomp in h. exact (sndS h).
  - intro h. apply ZFincomp. split; [exact (snd_in_union_union _ _ _ h) | exact h].
Qed.

Lemma trace_beta A f a : a ∈ A -> trace_app (trace_lam A f) a ≡ f a.
Proof.
  intro ha. apply ZFext; intros b hb.
  - apply in_trace_app, pair_in_trace_lam in hb. exact (sndS hb).
  - apply in_trace_app, pair_in_trace_lam. split; assumption.
Qed.

Lemma trace_app_empty a : trace_app ∅ a ≡ ∅.
Proof.
  apply ZFext; [ | apply empty_sub].
  intros b hb. apply in_trace_app in hb. destruct (ZFinempty _ hb).
Qed.

Lemma trace_lam_incl A f g :
  (∀ a ∈ A, f a ⊂ g a) -> trace_lam A f ⊂ trace_lam A g.
Proof.
  intros included p hp. apply in_trace_lam in hp.
  destruct hp as [a [ha [b [hb eq]]]]. apply in_trace_lam.
  exists a; split; [exact ha | ]. exists b; split; [ | exact eq].
  exact (included a ha b hb).
Qed.

Lemma trace_lam_ext A f g :
  (∀ a ∈ A, f a ≡ g a) -> trace_lam A f ≡ trace_lam A g.
Proof.
  intro same. apply ZFext; apply trace_lam_incl; intros a ha b hb.
  - exact (transpS (fun X => b ∈ X) (same a ha) hb).
  - exact (transpS (fun X => b ∈ X) (sym (same a ha)) hb).
Qed.

Lemma trace_lam_zero A f : (∀ a ∈ A, f a ≡ ∅) -> trace_lam A f ≡ ∅.
Proof.
  intro zero. apply ZFext; [ | apply empty_sub].
  intros p hp. apply in_trace_lam in hp. destruct hp as [a [ha [b [hb _]]]].
  destruct (ZFinempty _ (transpS (fun X => b ∈ X) (zero a ha) hb)).
Qed.

Definition trace_pi n A B := repl (setPi n A B) (fun f => trace_lam A (app f)).

Lemma trace_pi_app n A B F a :
  F ∈ trace_pi n A B -> a ∈ A -> trace_app F a ∈ B a.
Proof.
  intros member ha. apply in_repl in member. destruct member as [f [hf equal]].
  refine (transpS (fun X => trace_app X a ∈ B a) (sym equal) _).
  refine (transpS (fun X => X ∈ B a) (sym (trace_beta A (app f) a ha)) _).
  exact (app_in_pi _ _ _ _ _ hf ha).
Qed.

Lemma trace_eta n A B F :
  F ∈ trace_pi n A B -> trace_lam A (trace_app F) ≡ F.
Proof.
  intro member. apply in_repl in member. destruct member as [f [hf equal]].
  refine (transpS (fun X => trace_lam A (trace_app X) ≡ X) (sym equal) _).
  apply trace_lam_ext; intros a ha. apply trace_beta; exact ha.
Qed.

(** For proof-valued families, the UNIFORM trace product is exactly the
    pre-existing proof-irrelevant product. No domain-size bound is needed. *)
Lemma trace_pi_propositional n A B :
  (∀ a ∈ A, B a ⊂ oneS) -> trace_pi n A B ≡ propPi A B.
Proof.
  intro prop. apply ZFext.
  - intros F member. apply in_repl in member. destruct member as [f [hf equal]].
    assert (zero : ∀ a ∈ A, app f a ≡ ∅).
    { intros a ha. apply in_oneS. exact (prop a ha _ (app_in_pi _ _ _ _ _ hf ha)). }
    assert (empty : F ≡ ∅) by exact (trans equal (trace_lam_zero A (app f) zero)).
    refine (transpS (fun X => X ∈ propPi A B) (sym empty) _).
    apply empty_in_propPi. intros a ha.
    exact (transpS (fun X => X ∈ B a) (zero a ha) (app_in_pi _ _ _ _ _ hf ha)).
  - intros F member. apply ZFincomp in member. destruct member as [one inhab].
    apply in_oneS in one. apply in_repl. exists (lam A (fun _ => ∅)). split.
    + apply lam_in_pi; [intros a ha; apply sub_oneS_in_univ; exact (prop a ha) | exact inhab].
    + refine (trans one (sym _)). apply trace_lam_zero; intros a ha. apply app_lam; exact ha.
Qed.

Lemma trace_lam_in_universe n A f :
  A ∈ 𝕍 n -> (∀ a ∈ A, f a ∈ 𝕍 n) -> trace_lam A f ∈ 𝕍 n.
Proof.
  intros domain values.
  assert (image : repl A (fun a => setSingl a ⨯ f a) ∈ 𝕍 n).
  { apply repl_in_univ; [exact domain | ].
    intros a ha. apply setProd_typing.
    - apply setSingl_sorting. exact (ZFuniv_trans _ _ _ ha domain).
    - exact (values a ha). }
  exact (union_in_univ _ _ image (fun a ha => ZFuniv_trans _ _ _ ha image)).
Qed.

Lemma trace_pi_in_universe n A B :
  A ∈ 𝕍 n -> (∀ a ∈ A, B a ∈ 𝕍 n) -> trace_pi n A B ∈ 𝕍 n.
Proof.
  intros domain fibers. apply repl_in_univ; [apply setPi_typing; assumption | ].
  intros f hf. apply trace_lam_in_universe; [exact domain | ].
  intros a ha. exact (ZFuniv_trans _ _ _ (app_in_pi _ _ _ _ _ hf ha) (fibers a ha)).
Qed.

Lemma trace_pi_level n m A B :
  n <= m -> (∀ a ∈ A, B a ⊂ 𝕍 n) -> trace_pi n A B ≡ trace_pi m A B.
Proof.
  intros below fibers. unfold trace_pi.
  exact (fequal (fun X => repl X (fun f => trace_lam A (app f)))
    (setPi_level n m A B below fibers)).
Qed.

Lemma trace_lam_ext_domain A A' f f' :
  A ≡ A' -> (∀ a ∈ A, f a ≡ f' a) -> trace_lam A f ≡ trace_lam A' f'.
Proof. intros same pointwise; destruct same. apply trace_lam_ext; exact pointwise. Qed.

Lemma trace_pi_ext n A A' B B' :
  A ≡ A' -> (∀ a ∈ A, B a ≡ B' a) -> trace_pi n A B ≡ trace_pi n A' B'.
Proof.
  intros same pointwise; destruct same. unfold trace_pi.
  apply (fequal (fun X => repl X (fun f => trace_lam A (app f)))).
  apply setPi_ext; [reflexivity | exact pointwise].
Qed.

Lemma trace_lam_in_pi n A B f :
  (∀ a ∈ A, B a ∈ 𝕍 n) -> (∀ a ∈ A, f a ∈ B a) ->
  trace_lam A f ∈ trace_pi n A B.
Proof.
  intros fibers values. apply in_repl. exists (lam A f). split.
  - apply lam_in_pi; assumption.
  - apply trace_lam_ext. intros a ha. symmetry. apply app_lam; exact ha.
Qed.

Example former_product_counterexample_repaired n :
  trace_pi n oneS (fun _ => oneS) ≡ propPi oneS (fun _ => oneS).
Proof. apply trace_pi_propositional. intros a ha x hx; exact hx. Qed.

End ModelTraceFunctions.
