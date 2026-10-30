(* Distributed under the terms of the MIT license. *)
(** * LazyGuard.v — the guard laws the value engines use

    [LazyGuardCorrect] bundles upstream's [GuardCheckerCorrect] with
    [PCUICRed1Guard.GuardRed1Stable]: the guard, and the typing of the
    obligations of a guarded fixpoint block, are preserved by one reduction
    step inside the block.  On lv-lazy-urp the stability was a field of
    [GuardCheckerCorrect] ([guard_red1_condition]); on PR #8 upstream proves
    [GuardCheckerCorrect] for concrete guards, so the stability is a separate
    hypothesis, part of the value engines' engine assumptions
    ([ValueTreeRoot.lazy_engine_assumptions]) and so of their checker
    certificate, not an axiom.  Both components are instances, so the
    upstream lemmas generic in [GuardCheckerCorrect] apply unchanged. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification PCUICRed1Guard.
From MetaRocq.PCUIC Require Export PCUICRed1Guard.
From MetaRocq.PCUIC.Conversion Require PCUICNormalInjectivity.

Class LazyGuardCorrect {cf : checker_flags} {gc : GuardChecker} : Type := {
  lazy_guard_correct :: GuardCheckerCorrect ;
  lazy_guard_stable :: GuardRed1Stable
}.

Coercion lazy_guard_correct : LazyGuardCorrect >-> GuardCheckerCorrect.

(** The neutral injectivity of the environment ([DeclarativeNeutralInjectivity],
    the first component of [DeclarativeComparisonInjectivity]), which PR #8's
    conversion metatheory asks for next to [Property1] (the quotient
    reductions' retyping, [PCUICQuotReductRetyping]).  A class, so that the
    lazy sections take it as an implicit argument next to [hInj : Property1 Σ]
    and their positional interfaces are unchanged. *)
Class LazyHeads {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) : Type :=
  Build_LazyHeads { lazy_heads : PCUICNormalInjectivity.DeclarativeNeutralInjectivity Σ }.
Arguments lazy_heads {cf gc Σ} _.

(** ** Universe comparisons in their prepared form

    PR #8 prepares the constraints once ([UniversesDec.prepare_universes]);
    the Template side of a comparison then reads [is_left] of the prepared
    decision, the PCUIC side [PCUICNormalForms.normal_sort_eqb]. *)
From MetaRocq.Common Require UniversesDec.
From Corelib Require ssrbool.
From MetaRocq.PCUIC.Conversion Require PCUICNormalForms.

Lemma normal_sort_eqb_prepared phi s t :
  PCUICNormalForms.normal_sort_eqb phi s t =
  (if ssrbool.is_left (UniversesDec.eq_sort__dec
      (UniversesDec.prepared_universe_eq_dec (UniversesDec.prepare_universes phi)) s t)
   then true else false).
Proof.
  unfold PCUICNormalForms.normal_sort_eqb, UniversesDec.eq_sort_dec, UniversesDec.eq_universe_dec,
    UniversesDec.eq0_universe_dec. cbn. now destruct UniversesDec.eq_sort__dec.
Qed.

Lemma normal_universe_eqb_prepared phi u v :
  PCUICNormalForms.normal_universe_eqb phi u v =
  (if ssrbool.is_left (UniversesDec.prepared_universe_eq_dec (UniversesDec.prepare_universes phi) u v)
   then true else false).
Proof.
  unfold PCUICNormalForms.normal_universe_eqb, UniversesDec.eq_universe_dec,
    UniversesDec.eq0_universe_dec. cbn. now destruct UniversesDec.prepared_universe_eq_dec.
Qed.
