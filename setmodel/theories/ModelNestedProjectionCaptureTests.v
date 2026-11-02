(* Distributed under the terms of the MIT license. *)
(** The accepted neutral-projection regression admits semantic factorization,
    even though no block-free mask of its raw captured context exists.

    This verifies factorization and the observation bound for this concrete
    container. It is not the general source/copy model-extension theorem. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelInductive NestedGenericMaterialCapturesTests.
From Stdlib Require Import ssreflect.
Module ModelNestedProjectionCaptureTests (Import Z : IZFU).
Module Import M := ModelInductive.ModelInductive Z.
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
End ModelNestedProjectionCaptureTests.
