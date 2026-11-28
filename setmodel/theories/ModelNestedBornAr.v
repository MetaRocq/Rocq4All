From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.SetModel Require Import SetTheory SetLogic.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import FreshNameInvariance.
From MetaRocq.PCUIC Require PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelTelescope ModelRealizedEnvironment.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedGenv SupportedNestedSpec NestedMutualSyntax.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedMvpNonUniform.
From MetaRocq.SetModel Require Import NestedMvpNpCapSyn NestedMvpNpCapSynIx NestedMvpShare NestedMvpShareIx NestedMvpBorn.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpIContainerIx NestedMvpOrigIxChecks NestedMvpBornTwinsIx NestedMvpBornNoInner.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelGenericBlockRealization ModelNestedFieldOkG ModelNestedNewInd ModelNestedIndexedRealization.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr NestedMvpXOracle ModelNestedTauNp.
From MetaRocq.SetModel Require Import ModelNestedBornBlock.
From MetaRocq.SetModel Require Import ModelNestedBornNp ModelNestedBornKbx ModelNestedBornKbxNp ModelNestedBornKbxTau ModelNestedKKBornFoldIx NestedMvpNormGenUpA NestedMvpBornBeta2 NestedMvpBornInstIx NestedMvpBornChecks NestedMvpBornIxK NestedMvpNormGen.
From MetaRocq.SetModel Require Import ModelNestedEnvCons NestedMvpNorm NestedMvpNormPass ModelNestedNormBlock NestedMvpNormPassOn NestedMvpZeta NestedMvpZetaTyping ModelNestedZetaBlock ModelNestedEnv.
From MetaRocq.SetModel Require Import ModelNestedBornOrc ModelNestedBornCaps ModelNestedBornArgs ModelNestedBetaInst ModelNestedBornCert.
From MetaRocq.SetModel Require Import NestedMvpArgSOpenZ14 NestedMvpArgSOpenD15 ModelNestedBornWf.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.PCUIC Require PCUICWeakeningEnvTyp.

From MetaRocq.SetModel Require Import ModelRecursive ModelNestedBornKargs.

(** * Run 144 (R144-kargs section 6, step 2): the tau family as a block family.

    [born_xtau] reads the target family [tg] of the born step genv through its
    tau image, as a [vfam] (the shape [arities_rec_sound] interprets an
    arities block with).  It is instance invariant, and its fibres under the
    block bound are the tau images themselves once these are below the bound. *)

Module ModelNestedBornAr (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornKargs.ModelNestedBornKargs Z C.
Import FX.BX.BF.KE.KM.E.
Import TauGenv.

Definition born_xtau (g0 : genv) (tg : kername) (mt : mutual_inductive_body) (caps : nat -> nat) : vfam :=
  fun w j args x => x ∈ tau_ind (block_step g0 tg mt) tg mt caps j [] w args.

Lemma inst_agree_nil w w' : vagree w w' -> inst_agree [] [] w w'.
Proof. intros [hm _]. split; [exact hm|intros [|i]; reflexivity]. Qed.

Lemma born_xtau_inv g0 tg mt caps : genv_ok g0 -> tau_nopib tg mt xpredT = true ->
  vfam_inv (born_xtau g0 tg mt caps).
Proof.
  intros hg nopi w w' va j args x hx. unfold born_xtau in *.
  exact (transpS (fun A => x ∈ A) (tau_ind_agree g0 tg mt caps hg nopi j [] [] w w' args (inst_agree_nil w w' va)) hx).
Qed.

Lemma born_xtau_fib g0 tg mt caps w j args :
  (forall x, x ∈ tau_ind (block_step g0 tg mt) tg mt caps j [] w args -> x ∈ bbnd mt w j) ->
  fib (bbnd mt w) (born_xtau g0 tg mt caps w) j args ≡ tau_ind (block_step g0 tg mt) tg mt caps j [] w args.
Proof.
  intros hb. apply ZFext; intros x hx.
  - exact (sndS (fstS (ZFincomp _ _ _) hx)).
  - apply (sndS (ZFincomp _ _ _)). split; [exact (hb x hx)|exact hx].
Qed.

Lemma inst_agree_siv_nil v : inst_agree [] [] (subst_instance_valuation [] v) v.
Proof. split; [intros s; reflexivity|intros [|i]; reflexivity]. Qed.

(** Size side condition of [arities_rec_sound] for the tau family, at the
    monomorphic instance (only fitting parameters are asked for). *)
Lemma born_xtau_small {cf : checker_flags} Σt g0 tg mt caps
  (modeled : realized_env_model Σt (block_step g0 tg mt)) (hg : genv_ok g0)
  (shape : iblock_shape mt xpredT) (declared : declared_minductive Σt tg mt)
  φ (instance : consistent_instance_ext (Σt,φ) mt.(ind_universes) [])
  v (valid : satisfies v (global_ext_constraints (Σt,φ)))
  (nopi : tau_nopib tg mt xpredT = true) {Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = Σt.(universes))
  j body args :
  nth_error mt.(ind_bodies) j = Some body ->
  pars_fit (block_step g0 tg mt) mt (subst_instance_valuation [] v) args ->
  fib (bbnd mt (subst_instance_valuation [] v)) (born_xtau g0 tg mt caps (subst_instance_valuation [] v)) j args
    ∈ 𝕍 (lvl (subst_instance_valuation [] v) body.(ind_sort)).
Proof.
  intros eb fit.
  pose proof (hl := pars_fit_len _ _ _ _ fit).
  pose proof (fit' := pars_fit_firstn _ _ _ _ fit).
  assert (len : #|firstn mt.(ind_npars) args| = mt.(ind_npars)) by (rewrite length_firstn; lia).
  pose proof (sm := TauSource.tau_img_small Σt (block_step g0 tg mt) modeled tg mt xpredT shape declared φ []
     instance v valid caps nopi wellformed heq0 (firstn mt.(ind_npars) args) (skipn mt.(ind_npars) args) j body
     len eq_refl eb fit').
  assert (e : tau_ind (block_step g0 tg mt) tg mt caps j [] (subst_instance_valuation [] v) args
     ≡ Tau.tau_img (block_step g0 tg mt) tg mt xpredT caps [] v (firstn mt.(ind_npars) args) j (skipn mt.(ind_npars) args)).
  { exact (tau_ind_agree g0 tg mt caps hg nopi j [] [] _ v args (inst_agree_siv_nil v)). }
  apply (ZFuniv_trans _ _ (𝒫 (tau_ind (block_step g0 tg mt) tg mt caps j [] (subst_instance_valuation [] v) args))).
  - apply (sndS (ZFinpower _ _)). intros x hx. exact (sndS (fstS (ZFincomp _ _ _) hx)).
  - apply ZFuniv_power. exact (transpS (fun S => S ∈ 𝕍 _) (sym e) sm).
Qed.

End ModelNestedBornAr.
