(* Distributed under the terms of the MIT license. *)
(** The accepted neutral-projection regression admits semantic factorization,
    even though no block-free mask of its raw captured context exists.

    This verifies factorization and the observation bound for this concrete
    container. It is not the general source/copy model-extension theorem. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelInductive ModelNestedObservedFamily NestedGenericMaterialCapturesTests.
From Stdlib Require Import ssreflect.
Module ModelNestedProjectionCaptureTests (Import Z : IZFU).
Module Import M := ModelInductive.ModelInductive Z.
Module O := ModelNestedObservedFamily.ModelNestedObservedFamily Z.
Import L.
Definition code_observation c := dnth 0 (psnd c).
Local Definition shape_carrier code :=
 repl (⋃ (repl code (fun a => repl (setSingl ∅) (fun e => ⟨a;e⟩)))) (fun e => ⟨∅;e⟩) ∪ ∅.
Lemma family_payload_independent g v A B c d :
 code_observation c ≡ code_observation d ->
 ind_sem g ngp_family_block ngp_family_body [] v [A;c] ≡
 ind_sem g ngp_family_block ngp_family_body [] v [B;d].
Proof.
 intro same.
 let md := eval vm_compute in ngp_family_block in
 let body := eval vm_compute in ngp_family_body in
 change (ind_sem g md body [] v [A;c] ≡ ind_sem g md body [] v [B;d]).
 unfold ind_sem, ind_carrier, is_ctor_val, ctor_fits, ctor_val, cindices, ctel, penv, ptel.
 cbn.
 unfold code_observation in same. cbn in same.
 apply ZFext.
 - intros x member. apply ZFincomp in member. destruct member as [carrier [k [bs [value fits]]]].
   apply ZFincomp. split.
   + exact (transpS (fun code => x ∈ shape_carrier code) same carrier).
   + exists k, bs. split; [exact value|].
     destruct k; cbn in fits |- *; [|destruct k; exact fits].
     change (#|bs| ≡ 1 ∧ (hd ∅ bs ∈ pfst (psnd c) ∧ TrueS) ∧ ([] : list ZFSet) ≡ []) in fits.
     change (#|bs| ≡ 1 ∧ (hd ∅ bs ∈ pfst (psnd d) ∧ TrueS) ∧ ([] : list ZFSet) ≡ []).
     exact (transpS (fun code => #|bs| ≡ 1 ∧ (hd ∅ bs ∈ code ∧ TrueS) ∧ ([] : list ZFSet) ≡ []) same fits).
 - intros x member. apply ZFincomp in member. destruct member as [carrier [k [bs [value fits]]]].
   apply ZFincomp. split.
   + exact (transpS (fun code => x ∈ shape_carrier code) (sym same) carrier).
   + exists k, bs. split; [exact value|].
     destruct k; cbn in fits |- *; [|destruct k; exact fits].
     change (#|bs| ≡ 1 ∧ (hd ∅ bs ∈ pfst (psnd d) ∧ TrueS) ∧ ([] : list ZFSet) ≡ []) in fits.
     change (#|bs| ≡ 1 ∧ (hd ∅ bs ∈ pfst (psnd c) ∧ TrueS) ∧ ([] : list ZFSet) ≡ []).
     exact (transpS (fun code => #|bs| ≡ 1 ∧ (hd ∅ bs ∈ code ∧ TrueS) ∧ ([] : list ZFSet) ≡ []) (sym same) fits).
Qed.
Lemma code_observation_constructor tag code rest :
 code_observation ⟨tag; enc (code::rest)⟩ ≡ code.
Proof.
 unfold code_observation. cbn [dnth].
 refine (trans (fequal pfst (psnd_pair _ _)) _). apply pfst_pair.
Qed.
Definition family_by_code g v code :=
 ind_sem g ngp_family_block ngp_family_body [] v
   [∅;⟨tag 0;enc [code;∅]⟩].
Lemma family_factors_through_code g v A c :
 ind_sem g ngp_family_block ngp_family_body [] v [A;c] ≡
 family_by_code g v (code_observation c).
Proof.
 apply family_payload_independent. apply sym. apply code_observation_constructor.
Qed.
Lemma observed_code_small g v A c :
 c ∈ ind_sem g ngp_capsule_block ngp_capsule_record [] v [A] ->
 code_observation c ∈ interp_sort v Universes.Sort.type0.
Proof.
 let md := eval vm_compute in ngp_capsule_block in
 let body := eval vm_compute in ngp_capsule_record in
 change (c ∈ ind_sem g md body [] v [A] -> code_observation c ∈ interp_sort v Universes.Sort.type0).
 unfold ind_sem, is_ctor_val, ctor_fits, ctor_val, cindices, ctel, penv, ptel.
 cbn. intro member. apply ZFincomp in member.
 destruct member as [_ [k [bs [value fits]]]].
 destruct k as [|k]; cbn in fits.
 - destruct bs as [|code rest].
   + pose proof (transpS (fun n => match n with 0 => FalseS | S _ => TrueS end)
        (sym (fstS fits)) ttS) as impossible. destruct impossible.
   + pose proof (trans (fequal code_observation value)
       (code_observation_constructor (tag 0) code rest)) as observation.
     exact (transpS (fun code => code ∈ interp_sort v Universes.Sort.type0)
       (sym observation) (fstS (fstS (sndS fits)))).
 - destruct k; destruct fits.
Qed.
(** Exact source values, with no abstraction or generated-typing premise. *)
Lemma family_exact_values g v A c x :
 x ∈ ind_sem g ngp_family_block ngp_family_body [] v [A;c] ↔
 (∃ a ∈ code_observation c, x ≡ ⟨tag 0;enc [a]⟩).
Proof.
 let md := eval vm_compute in ngp_family_block in
 let body := eval vm_compute in ngp_family_body in
 change (x ∈ ind_sem g md body [] v [A;c] ↔
   (∃ a ∈ code_observation c, x ≡ ⟨tag 0;enc [a]⟩)).
 split.
 - intro member. unfold ind_sem, is_ctor_val, ctor_fits, ctor_val,
     cindices, ctel, penv, ptel in member. cbn in member.
   apply ZFincomp in member. destruct member as [_ [k [bs [value fits]]]].
   destruct k as [|k]; cbn in fits, value.
   + destruct bs as [|a [|b rest]].
     * destruct (eqS_S_0 _ (sym (fstS fits))).
     * exists a. split; [exact (fstS (fstS (sndS fits)))|exact value].
     * destruct (eqS_S_0 _ (fequal Nat.pred (fstS fits))).
   + destruct k; destruct fits.
 - intros [a [present value]].
   assert (introduced : ctor_sem ngp_family_block ngp_family_body 0 [] v ([A;c] ++ [a]) ∈
     ind_sem g ngp_family_block ngp_family_body [] v ([A;c] ++ [])).
   { apply ind_sem_intro; [reflexivity|].
     unfold ctor_fits, ctel, cindices, penv, ptel. cbn.
     split; [reflexivity|]. split; [split; [exact present|exact ttS]|reflexivity]. }
   exact (transpS (fun value => value ∈ ind_sem g ngp_family_block ngp_family_body [] v [A;c]) (sym value) introduced).
Qed.
Theorem observed_fibre_realizes_source g v A c :
 c ∈ ind_sem g ngp_capsule_block ngp_capsule_record [] v [A] ->
 ind_sem g ngp_family_block ngp_family_body [] v [A;c] ≡
 O.observed_family 0 (code_observation c).
Proof.
 intro capsule. apply ZFext; intros x member.
 - apply (sndS (O.observed_family_values _ _ _)).
   split; [exact (observed_code_small _ _ _ _ capsule)|].
   exact (fstS (family_exact_values _ _ _ _ _) member).
 - apply (sndS (family_exact_values _ _ _ _ _)).
   exact (sndS (fstS (O.observed_family_values _ _ _) member)).
Qed.
Theorem observed_source_family_small g v A c :
 c ∈ ind_sem g ngp_capsule_block ngp_capsule_record [] v [A] ->
 ind_sem g ngp_family_block ngp_family_body [] v [A;c] ∈ 𝕍 0.
Proof.
 intro capsule. refine (transpS (fun family => family ∈ 𝕍 0)
   (sym (observed_fibre_realizes_source _ _ _ _ capsule)) _).
 apply O.observed_family_small. exact (observed_code_small _ _ _ _ capsule).
Qed.
Theorem source_observed_elimination g v A c (B : ZFSet -> ZFSet) branch :
 c ∈ ind_sem g ngp_capsule_block ngp_capsule_record [] v [A] ->
 (forall a, a ∈ code_observation c -> branch a ∈ B ⟨tag 0;enc [a]⟩) ->
 forall value, value ∈ ind_sem g ngp_family_block ngp_family_body [] v [A;c] ->
 O.observed_case branch value ∈ B value.
Proof.
 intros capsule step value present.
 apply (O.observed_dependent_elimination 0 (code_observation c) B branch step).
 exact (transpS (fun family => value ∈ family)
   (observed_fibre_realizes_source _ _ _ _ capsule) present).
Qed.
Lemma source_constructor_value v A c a :
 ctor_sem ngp_family_block ngp_family_body 0 [] v [A;c;a] ≡
 O.observed_value (code_observation c) 0 a (fun _ _ => ∅).
Proof. reflexivity. Qed.
Lemma source_branch_observation g v A c value :
 branch_sem g ngp_family_block ngp_family_body 0 [] v [A;c] value ≡
 [code_observation value].
Proof. reflexivity. Qed.
Definition family_case_sem g v A c (branch : ZFSet -> ZFSet) value :=
 case_sel value [branch (nth 0
   (branch_sem g ngp_family_block ngp_family_body 0 [] v [A;c] value) ∅)].
Lemma source_case_is_observed g v A c branch value :
 value ∈ ind_sem g ngp_family_block ngp_family_body [] v [A;c] ->
 family_case_sem g v A c branch value ≡ O.observed_case branch value.
Proof.
 intro member. apply (fstS (family_exact_values _ _ _ _ _)) in member.
 destruct member as [a [present value_eq]].
 refine (trans (fequal (fun args => case_sel value [branch (nth 0 args ∅)])
   (source_branch_observation g v A c value)) _).
 refine (transpS (fun value => case_sel value [O.observed_case branch value] ≡
   O.observed_case branch value) (sym value_eq) _).
 exact (case_sel_ctor 0 (enc [a]) [O.observed_case branch ⟨tag 0;enc [a]⟩] ltac:(cbn; lia)).
Qed.
Theorem source_case_dependent_elimination g v A c (B : ZFSet -> ZFSet) branch :
 c ∈ ind_sem g ngp_capsule_block ngp_capsule_record [] v [A] ->
 (forall a, a ∈ code_observation c -> branch a ∈ B ⟨tag 0;enc [a]⟩) ->
 forall value, value ∈ ind_sem g ngp_family_block ngp_family_body [] v [A;c] ->
 family_case_sem g v A c branch value ∈ B value.
Proof.
 intros capsule step value member.
 exact (transpS (fun result => result ∈ B value)
   (sym (source_case_is_observed _ _ _ _ _ _ member))
   (source_observed_elimination _ _ _ _ _ _ capsule step _ member)).
Qed.
End ModelNestedProjectionCaptureTests.
