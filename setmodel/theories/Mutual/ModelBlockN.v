(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWeakeningEnv PCUICCumulativitySpec.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker.GuardChecker Require PCUICFixShapeInst.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelPCUICLemmas ModelFixType
  ConsistencySpec.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SetModel Require Import GuardShape.
From MetaRocq.PCUIC Require Import PCUICAstUtils PCUICSigmaCalculus PCUICLiftSubst PCUICCtxInst.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.SetModel Require Import ModelGlobal ModelAccPos SupportedSpec SupportedPositivity.

(** * Nested-aware block records, in parallel (run 242, T2)

    [postel_n] is [postel] with one more constructor, [ptn_nest]: a field
    whose type carries accessibility data ([ModelAccPos.apos]) in the genv
    the block is interpreted over, for every bound in [𝕍 n].  (Run 243: the
    parallel record [block_ok_n] of run 242 is gone; [GM.block_ok] itself now
    carries positivity semantically, as [ctor_mono].)
    [postel_n_of_cpc] reads [postel_n] off the default criterion
    ([comparison_positive_constructor]) for a constructor telescope whose
    [let] bodies are block-free, from the two semantic premises of
    [ModelAccPos.acc_of_cpa].  No existing statement is changed. *)
Module ModelBlockN (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelGlobal.ModelGlobal Z C.
Include ModelAccPosF Z.
Import L.
Set Default Goal Selector "!".

Inductive postel_n (kn : kername) (mdecl : mutual_inductive_body) (i : nat) (n : nat) (g0 : genv) :
    list context_decl -> term -> Type :=
| ptn_nil (Σ : global_env_ext) Γ t :
    (forall ind u args, t = tInd ind u args -> All (fun occurrence_term => MRSquash.Box (no_block_occ kn Γ occurrence_term)) args) ->
    postel_n kn mdecl i n g0 [] t
| ptn_ass Γ d T t : d.(decl_body) = None -> mpos_arg kn mdecl Γ d.(decl_type) ->
    postel_n kn mdecl i n g0 T t -> postel_n kn mdecl i n g0 (d :: T) t
| ptn_nest d T t : d.(decl_body) = None ->
    (forall bnd, (forall j, bnd j ∈ 𝕍 n) -> apos n g0 kn bnd d.(decl_type)) ->
    postel_n kn mdecl i n g0 T t -> postel_n kn mdecl i n g0 (d :: T) t
| ptn_def d b T t : d.(decl_body) = Some b -> no_ind_occ kn b ->
    postel_n kn mdecl i n g0 (subst_telescope [b] 0 T) (subst [b] #|T| t) -> postel_n kn mdecl i n g0 (d :: T) t.

Lemma postel_n_of_postel kn mdecl i n g0 T t :
  postel kn mdecl i T t -> postel_n kn mdecl i n g0 T t.
Proof.
  induction 1 as [Σ Γ t hp|Γ d T t hb ha _ IH|d b T t hb free _ IH].
  - exact (ptn_nil _ _ _ _ _ Σ Γ t hp).
  - exact (ptn_ass _ _ _ _ _ Γ d T t hb ha IH).
  - exact (ptn_def _ _ _ _ _ d b T t hb free IH).
Qed.

(** Constructor telescopes whose [let] bodies are block-free. *)
Definition nested_tel (kn : kername) (Δ : context) : Prop :=
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) Δ.

Lemma nested_tel_of_plain kn Δ : plain_tel kn Δ -> nested_tel kn Δ.
Proof.
  unfold plain_tel, nested_tel. induction 1 as [|d Δ [h1 _] _ IH]; constructor; [exact h1|exact IH].
Qed.

Lemma nested_tel_subst kn b k Δ :
  no_ind_occ kn b -> nested_tel kn Δ -> nested_tel kn (subst_context [b] k Δ).
Proof.
  intros free. induction Δ as [|d Δ IH]; intros plain; [constructor|].
  inversion plain as [|? ? body rest]; subst.
  rw subst_context_snoc. constructor; [|exact (IH rest)].
  destruct d as [na [value|] A sd]; cbn in *; [|reflexivity].
  apply no_ind_occ_subst; [cbn; now rw free|exact body].
Qed.

Section OfCriterion.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (kn : kername)
  (mdecl : mutual_inductive_body) (n : nat) (g0 : genv).
Context (hred : forall bnd, red_sem g0 kn bnd Σ).
Context (hnest : forall bnd Γ ind u args, inductive_mind ind <> kn ->
     comparison_positive_argument (convSpec0 typing) Σ kn mdecl [] Γ (tInd ind u args) ->
     forall v γ, nest_sem n (opT g0 kn bnd v γ (tInd ind u args))).

Lemma postel_n_of_cpc i m : forall Γ Δ s t, #|Δ| = m -> nested_tel kn Δ ->
  comparison_positive_constructor (convSpec0 typing) Σ kn mdecl i Γ (it_mkProd_or_LetIn Δ s t) ->
  postel_n kn mdecl i n g0 (List.rev Δ) t.
Proof.
  induction m as [m IH] using (well_founded_induction_type Wf_nat.lt_wf). intros Γ Δ s t hm hpl h.
  destruct Δ as [|d Δ'] using rev_ind.
  - apply (ptn_nil _ _ _ _ _ Σ Γ t). intros ind u args ->. now inversion h.
  - rw List.rev_app_distr. cbn [List.rev app].
    rw it_mkProd_or_LetIn_app in h. cbn in h. unfold mkProd_or_LetIn in h.
    rw length_app in hm. cbn in hm.
    pose proof (proj1 (Forall_app _ _ _ hpl)) as hpl'.
    pose proof (Forall_inv (proj2 (Forall_app _ _ _ hpl))) as hd1. cbv beta in hd1.
    destruct (decl_body d) as [b|] eqn:hb.
    + inversion h as [| | ? ? ? ? ? ? h']; subst.
      rw subst_it_mkProd_or_LetIn in h'. cbn in h'.
      apply (ptn_def _ _ _ _ _ d b); [exact hb|exact hd1|].
      rw subst_telescope_subst_context List.length_rev. rw Nat.add_0_r in h'.
      exact (IH #|Δ'| ltac:(lia) Γ _ _ _ (subst_context_length _ _ _)
               (nested_tel_subst _ _ _ _ hd1 hpl') h').
    + inversion h as [| ? ? ? ? ? ha h' |]; subst.
      apply (ptn_nest _ _ _ _ _ d); [exact hb| |exact (IH #|Δ'| ltac:(lia) _ Δ' _ t eq_refl hpl' h')].
      intros bnd _. exact (acc_of_cpa n g0 kn bnd Σ mdecl (hred bnd) (hnest bnd) _ _ ha).
Qed.
End OfCriterion.

End ModelBlockN.
