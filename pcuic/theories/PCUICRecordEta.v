(* Distributed under the terms of the MIT license. *)
(** * Record eta as a TYPING fact.

    [Conversion/PCUICAlgoConvSound.v] proves the open statement (O10),
    [cumul_eta_record_pairwise], modulo two hypotheses.  This file closes as
    much of the second of them,

      [record_eta_typing Σ := forall Γ p mdecl idecl cdecl pdecl univ args w,
         declared_projection Σ p mdecl idecl cdecl pdecl ->
         #|args| = mdecl.(ind_npars) ->
         Σ ;;; Γ |- w : mkApps (tInd p.(proj_ind) univ) args ->
         Σ ;;; Γ |- mkApps (tConstruct p.(proj_ind) 0 univ)
               (args ++ mapi (fun i _ => tProj (mkProjection p.(proj_ind)
                                                  mdecl.(ind_npars) i) w)
                         idecl.(ind_projs))
           : mkApps (tInd p.(proj_ind) univ) args],

    as this branch allows, and states the rest as two [Context] hypotheses.
    The statement is imported verbatim from [Conversion/PCUICAlgoConvSound.v]
    and discharged as [record_eta_typing_of], so it plugs straight into
    [record_eta_spine].

    ** What the proof needs, and how it is split

    The term whose typing is asked for is one application spine, so the proof
    is: type the head, type every argument, and walk down the head's type.
    Section 1 sets up that walk.  [prod_telescope Γ T l tys U] is the purely
    structural relation "the type [T], applied to the arguments [l], arrives
    at [U], and the domain each argument is consumed at is the corresponding
    entry of [tys]".  It has three constructors, and only [tProd] consumes an
    argument: a [tLetIn] is zeta-unfolded without consuming one, which is
    what makes the relation match [it_mkProd_or_LetIn] over a parameter
    context that has let-ins.  This is upstream's [typing_spine] of
    PCUICSpine.v with two differences: the argument typings are pulled OUT of
    the relation into a separate [All2], which is what lets the projection
    half below be proved here rather than assumed, and the cumulativity step
    is dropped, which makes [U] a function of [T] and [l] (see the note on
    [hRecordProjTelescope]).  The zeta-unfolding constructor carries the two
    typing premises that [cumul_zeta] asks for, since a [tLetIn] type is
    passed through by [type_Cumul] and there is no inversion for typing on
    this branch to recover them from.

    [type_mkApps_telescope] is then [type_App] iterated, and it is proved
    here.  Its one non-structural ingredient is the "paranoid" premise of
    [type_App], the sorting of the product being eliminated, which comes from
    validity; validity is conditional on this branch, so [validity_global] is
    a section hypothesis exactly as it is in (O2) of
    [Conversion/PCUICAlgoConvSound.v].

    Section 2 proves the projection half of the argument list outright: the
    [i]th argument after the parameters is [tProj (mkProjection ind npars i) w],
    the [i]th declared projection of [idecl] is [pd], and [type_Proj] types
    the former at [subst0 (w :: List.rev args) pd.(proj_type)@[univ]], which
    is the [i]th entry of the expected telescope.  Nothing is assumed for
    this: [declared_projection] at index [i] follows from
    [declared_projection] at [p] and [nth_error idecl.(ind_projs) i], and the
    premise [#|args| = ind_npars mdecl] is the one [type_Proj] itself wants.

    Section 3 assembles.  The head is typed by [type_Construct], whose
    [declared_constructor] premise is the first component of
    [declared_projection] and whose [consistent_instance_ext] premise comes
    from [ind_spine_inversion], the companion hypothesis of (O10) (another
    agent's lemma; see the comment there).

    ** What is left

    Two hypotheses, both about the shape of the record constructor's type,
    and neither mentioning the eta-expanded term:

    - [hCtorParamTelescope]: the parameters [args] walk
      [type_of_constructor mdecl cdecl (ind, 0) univ] down to some [T], and
      each of them is typed at the domain it is consumed at.  Upstream this
      is the parameter half of the constructor's arity spine, reached through
      [PCUICArities.v] and [PCUICSpine.v]; its typing half is what
      [PCUICInductives.isType_mkApps_Ind_inv] gives, in the same form
      [PCUICValidityProj.v] assumes as [hIndParams].

    - [hRecordProjTelescope]: what is left of the constructor's type after
      the parameters is exactly the telescope of the projection types, and it
      ends at the record type [mkApps (tInd ind univ) args].  This is the
      content of the [on_projections] invariant of a record declaration, and
      upstream it is [PCUICInductives.declared_projections], an [Alli]
      induction over [ind_projs] rebuilding the single constructor's argument
      context one projection at a time; every step of it goes through
      [PCUICSpine.v].  It is also the only place [ind_indices idecl = []] and
      [#|ind_projs| = context_assumptions (cstr_args cdecl)] would be used.

    [hRecordProjTelescope] quantifies over the [T] the parameters arrive at,
    rather than taking it from [hCtorParamTelescope]'s existential.  That is
    not a strengthening: [prod_telescope] has no cumulativity step, so at
    every step the head of the type decides which constructor applies, and
    [T] is determined by the constructor type and [args].

    Nothing here is admitted and this file declares no axiom. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
     PCUICUnivSubst PCUICTyping PCUICCumulativitySpec PCUICGlobalEnv
     PCUICSubslet PCUICSubstitution PCUICValidity PCUICAlgoConvSound.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

Section RecordEta.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(* ========================================================================== *)
(** * 1. Walking down the type of an application spine                        *)
(* ========================================================================== *)

(** [prod_telescope Γ T l tys U]: applying a term of type [T] to the arguments
    [l] lands at type [U], and [tys] lists, in order, the domain each argument
    of [l] has to be typed at.  Only [tProd] consumes an argument; a [tLetIn]
    is unfolded and consumes none, so the relation follows an
    [it_mkProd_or_LetIn] over a context with let-ins.

    The argument typings are deliberately NOT part of the relation: they are
    supplied separately, as an [All2] against [tys], by
    [type_mkApps_telescope].  That is what lets section 2 prove the
    projection half of the spine while section 3 only assumes its shape. *)
Inductive prod_telescope (Γ : context) : term -> list term -> list term -> term -> Type :=
| pt_nil T : prod_telescope Γ T [] [] T

| pt_prod na A B a l tys U :
    prod_telescope Γ (B {0 := a}) l tys U ->
    prod_telescope Γ (tProd na A B) (a :: l) (A :: tys) U

(** The two premises are the ones [cumul_zeta] asks for.  They cannot be
    recovered from a typing of [tLetIn na a A t] itself: the only rule that
    can conclude a sorting of a [tLetIn] is [type_Cumul], and there is no
    inversion for typing on this branch. *)
| pt_letin na a A t s l tys U :
    lift_typing typing Σ Γ (j_vdef na a A) ->
    Σ ;;; Γ ,, vdef na a A |- t : tSort s ->
    prod_telescope Γ (t {0 := a}) l tys U ->
    prod_telescope Γ (tLetIn na a A t) l tys U.

(** Splitting a spine in two, used to put the parameters and the projections
    of the eta expansion end to end. *)
Lemma prod_telescope_app {Γ T l1 tys1 T' l2 tys2 U} :
  prod_telescope Γ T l1 tys1 T' ->
  prod_telescope Γ T' l2 tys2 U ->
  prod_telescope Γ T (l1 ++ l2) (tys1 ++ tys2) U.
Proof using Type.
  induction 1 as [?|? ? ? ? ? ? ? _ IH|? ? ? ? ? ? ? ? hj ht _ IH];
    cbn; intros h.
  - exact h.
  - constructor. now apply IH.
  - econstructor; [exact hj|exact ht|]. now apply IH.
Qed.

(** Validity, which this branch parks behind [validity_global] (PCUICValidity.v),
    is what supplies the "paranoid" sorting premise of [type_App]. *)
Context (gv : validity_global Σ).

(** [type_App] and [type_Cumul] iterated along a [prod_telescope]. *)
Lemma type_mkApps_telescope {Γ f T l tys U} :
  Σ ;;; Γ |- f : T ->
  prod_telescope Γ T l tys U ->
  All2 (fun a A => Σ ;;; Γ |- a : A) l tys ->
  Σ ;;; Γ |- mkApps f l : U.
Proof using wfΣ gv.
  intros hf sp.
  induction sp as [?|? ? ? ? ? ? ? sp IH|? ? ? ? s ? ? ? hj ht sp IH] in f, hf |- *.
  - intros _. exact hf.
  - intros hall. depelim hall.
    cbn [mkApps]. apply IH; [|assumption].
    destruct (validity_mod gv hf) as (_ & s & hs & _). cbn in hs.
    eapply type_App; [exact hs|exact hf|assumption].
  - intros hall. apply IH; [|assumption].
    eapply type_Cumul; [exact hf| |].
    + exact (substitution_let (Γ := Γ) ht).
    + exact (@cumul_zeta cf typing Σ Γ Cumul _ _ _ _ (tSort s) hj ht).
Qed.

(* ========================================================================== *)
(** * 2. The projection half of the spine, proved                             *)
(* ========================================================================== *)

(** [mapi] over one list on both sides: an [Alli] transposes to an [All2].
    The [All3] counterpart is [Alli_mapi_rec_All3] of
    Conversion/PCUICAlgoConvSound.v. *)
Lemma Alli_mapi_rec_All2 {A} {f g : nat -> A -> term} {R : term -> term -> Type}
  {n} {l : list A} :
  Alli (fun i x => R (f i x) (g i x)) n l ->
  All2 R (mapi_rec f l n) (mapi_rec g l n).
Proof using Type.
  induction 1; cbn; constructor; auto.
Qed.

(** Each projection of the record value is typed at the corresponding entry of
    the projection telescope.  This is [type_Proj], once per projection; the
    [declared_projection] it needs at index [i] is the one at [p] with the
    [nth_error] into [ind_projs] replaced. *)
Lemma type_projections {Γ p mdecl idecl cdecl pdecl univ args w} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  #|args| = mdecl.(ind_npars) ->
  Σ ;;; Γ |- w : mkApps (tInd p.(proj_ind) univ) args ->
  All2 (fun a A => Σ ;;; Γ |- a : A)
    (mapi (fun i (_ : projection_body) =>
             tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) w)
          idecl.(ind_projs))
    (mapi (fun i pd => subst0 (w :: List.rev args) pd.(proj_type)@[univ])
          idecl.(ind_projs)).
Proof using Type.
  intros hd hlen hw.
  unfold mapi. apply Alli_mapi_rec_All2.
  apply forall_nth_error_Alli. intros i pd hi. cbn [Nat.add].
  eapply (type_Proj _ _ _ _ _ mdecl idecl cdecl); [|exact hw|exact hlen].
  split; [|split].
  - exact (proj1 hd).
  - exact hi.
  - reflexivity.
Qed.

(* ========================================================================== *)
(** * 3. Record eta for typing                                                *)
(* ========================================================================== *)

(** Spine inversion at an inductive application.  This is the OTHER hypothesis
    (O10) is parked on in Conversion/PCUICAlgoConvSound.v, and it is being
    proved separately in PCUICIndSpine.v; it is taken here as a hypothesis
    rather than reproved.  Only its [consistent_instance_ext] half is used,
    for the [type_Construct] premise of the same name. *)
Context (hIndSpine : ind_spine_inversion Σ).

(** The parameter half of the constructor's spine: the parameters walk the
    constructor's type down to some [T], each typed at the domain it is
    consumed at.  Upstream this is the parameter part of the constructor's
    arity spine (PCUICArities.v, PCUICSpine.v), whose typing half is
    [PCUICInductives.isType_mkApps_Ind_inv]; PCUICValidityProj.v assumes the
    latter in its own form, as [hIndParams]. *)
Context (hCtorParamTelescope :
  forall Γ p mdecl idecl cdecl pdecl univ args w,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    #|args| = mdecl.(ind_npars) ->
    Σ ;;; Γ |- w : mkApps (tInd p.(proj_ind) univ) args ->
    ∑ ptys T,
      prod_telescope Γ (type_of_constructor mdecl cdecl (p.(proj_ind), 0) univ)
        args ptys T
      × All2 (fun a A => Σ ;;; Γ |- a : A) args ptys).

(** The projection half of the constructor's spine, as a SHAPE: what is left
    of the constructor's type after the parameters is the telescope of the
    stored projection types, instantiated at the record value [w], and it ends
    at the record type.  This is the [on_projections] invariant of a record
    declaration; upstream it is [PCUICInductives.declared_projections].

    [T] is quantified rather than taken from [hCtorParamTelescope]: since
    [prod_telescope] has no cumulativity step, the head of the type decides
    which of its three constructors applies at each step, so [T] is a function
    of the constructor's type and [args] and the two forms are equivalent. *)
Context (hRecordProjTelescope :
  forall Γ p mdecl idecl cdecl pdecl univ args w ptys T,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    #|args| = mdecl.(ind_npars) ->
    Σ ;;; Γ |- w : mkApps (tInd p.(proj_ind) univ) args ->
    prod_telescope Γ (type_of_constructor mdecl cdecl (p.(proj_ind), 0) univ)
      args ptys T ->
    prod_telescope Γ T
      (mapi (fun i (_ : projection_body) =>
               tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) w)
            idecl.(ind_projs))
      (mapi (fun i pd => subst0 (w :: List.rev args) pd.(proj_type)@[univ])
            idecl.(ind_projs))
      (mkApps (tInd p.(proj_ind) univ) args)).

(** (O10)'s second hypothesis, [record_eta_typing] of
    Conversion/PCUICAlgoConvSound.v, verbatim. *)
Theorem record_eta_typing_of : record_eta_typing Σ.
Proof using wfΣ gv hIndSpine hCtorParamTelescope hRecordProjTelescope.
  intros Γ p mdecl idecl cdecl pdecl univ args w hd hlen hw.
  destruct (hIndSpine Γ p.(proj_ind) univ args mdecl idecl w
              (proj1 (proj1 hd)) hw) as [hcu _].
  destruct (hCtorParamTelescope Γ p mdecl idecl cdecl pdecl univ args w hd hlen hw)
    as (ptys & T & hpar & hargs).
  eapply type_mkApps_telescope.
  - eapply type_Construct;
      [exact (typing_wf_local hw)|exact (proj1 hd)|exact hcu].
  - eapply prod_telescope_app; [exact hpar|].
    exact (hRecordProjTelescope Γ p mdecl idecl cdecl pdecl univ args w ptys T
             hd hlen hw hpar).
  - apply All2_app; [exact hargs|].
    exact (type_projections hd hlen hw).
Qed.

End RecordEta.
