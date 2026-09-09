(* Distributed under the terms of the MIT license. *)
(** * Renaming, and hence weakening, for the algorithmic conversion.

    Weakening is a corollary of renaming here, exactly as it is for typing on
    this branch (Typing/PCUICWeakeningTyp.v derives [weakening_typing] from
    [typing_rename_P] of Typing/PCUICRenameTyp.v).  Doing it that way is not
    only economical: the renaming statement is the one that survives the
    passage under a binder, which every rule of [cd_Prod], [cd_eta_fun],
    [cn_Case] and [cn_Fix] takes.

    ** Why renaming works where substitution does not

    Conversion/PCUICAlgoConvSubst.v records that the algorithmic relation is
    NOT closed under substitution by any structural argument, because weak
    head normal forms are not: substituting a lambda for the head variable of
    a neutral application turns it into a beta redex.  A renaming cannot do
    that.  It sends a variable to a variable, so it preserves the head former
    of every term, and the only context sensitive parts of [whnf], [whne] and
    [whred1] are [whne_tRel] and [wh_rel], which look at the BODY stored at a
    variable.  Requiring the renaming to preserve that is enough, and it is
    what [ren_bodies_eq] below says.

    [urenaming] alone does not say it.  Its condition on bodies is one-sided:
    a defined variable must go to a defined variable, but an ASSUMPTION may
    legitimately go to a variable that has a body (the comment at
    Syntax/PCUICRenameDef.v says so in as many words: "renaming allows
    instantiating an assumption with a well-typed body").  Under such a
    renaming [whne_tRel] is destroyed and [wh_rel] is created, so the extra
    condition is genuinely needed.  It costs the client nothing: the
    weakening renaming, and the shift of any renaming under a context
    extension, both satisfy it.

    ** What is assumed

    Nothing.  The whole file is proved outright, over [wf Σ], and in
    particular the four judgement induction uses no open statement of
    PCUICAlgoConv.v.  That matters for the intended client, symmetry (O5):
    (O5) is one of the ingredients of (O8), so a weakening lemma resting on
    (O8) would be circular there. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICEquality PCUICOnFreeVars PCUICInduction
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICGuardCondition
     PCUICSigmaCalculus PCUICClosed PCUICClosedTyp PCUICOnFreeVarsConv
     PCUICRenameDef PCUICRenameConv PCUICInstDef PCUICWeakeningConv
     PCUICRenameTyp PCUICWeakeningTyp PCUICContextConversionTyp
     PCUICNormal PCUICAlgoConv.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

(* ========================================================================== *)
(** * Renamings that preserve the body structure of the context               *)
(* ========================================================================== *)

(** Whether the [i]th declaration exists and whether it has a body.  Only this
    much of the context is what [whne_tRel], [whne_tRel_free] and [wh_rel]
    read, so only this much has to be preserved. *)
Definition body_shape (Γ : context) (i : nat) : option bool :=
  option_map (fun d => match d.(decl_body) with Some _ => true | None => false end)
             (nth_error Γ i).

Definition ren_bodies_eq (Γ Δ : context) (f : nat -> nat) : Prop :=
  forall i, body_shape Δ (f i) = body_shape Γ i.

Lemma ren_bodies_eq_id {Γ} : ren_bodies_eq Γ Γ id.
Proof. intro i; reflexivity. Qed.

(** The body shape of a renamed context is that of the context: [rename_decl]
    is a [map_decl], and [option_map] preserves [Some]ness. *)
Lemma body_shape_rename_context {f Ξ i} :
  body_shape (rename_context f Ξ) i = body_shape Ξ i.
Proof.
  unfold body_shape.
  destruct (nth_error Ξ i) as [d|] eqn:e.
  - rewrite (rename_context_nth_error _ _ _ _ e) /=.
    now destruct d as [? [] ?].
  - rewrite nth_error_None in e.
    rewrite (proj2 (nth_error_None _ _)); [|reflexivity].
    now rewrite rename_context_length.
Qed.

(** The shift of a body preserving renaming under a context extension is one
    again; the extension on the target is the renamed extension, which is what
    every use site has. *)
Lemma ren_bodies_eq_shiftn {Γ Δ f Ξ} :
  ren_bodies_eq Γ Δ f ->
  ren_bodies_eq (Γ ,,, Ξ) (Δ ,,, rename_context f Ξ) (shiftn #|Ξ| f).
Proof.
  intros h i. unfold shiftn.
  set (n := #|Ξ|).
  assert (hlen : #|rename_context f Ξ| = n) by apply rename_context_length.
  destruct (Nat.ltb_spec i n) as [hi|hi].
  - (* inside the extension, on both sides *)
    unfold body_shape.
    rewrite nth_error_app_lt; [lia|].
    rewrite nth_error_app_lt; [exact hi|].
    exact (body_shape_rename_context (f := f) (Ξ := Ξ) (i := i)).
  - (* past the extension: the shift lands past the renamed one *)
    unfold body_shape.
    rewrite nth_error_app_ge; [lia|].
    rewrite nth_error_app_ge; [exact hi|].
    rewrite hlen.
    replace (n + f (i - n) - n) with (f (i - n)) by lia.
    exact (h (i - n)).
Qed.

(** The two facts the normal form proofs read off. *)
Lemma ren_bodies_assumption {Γ Δ f i} :
  ren_bodies_eq Γ Δ f ->
  option_map decl_body (nth_error Γ i) = Some None ->
  option_map decl_body (nth_error Δ (f i)) = Some None.
Proof.
  intros h e. specialize (h i). unfold body_shape in h.
  destruct (nth_error Γ i) as [d|]; [|discriminate].
  cbn in e, h. destruct d as [? [] ?]; [discriminate|].
  cbn in h. destruct (nth_error Δ (f i)) as [d'|]; [|discriminate].
  cbn in h |- *. now destruct d' as [? [] ?].
Qed.

Lemma ren_bodies_free {Γ Δ f i} :
  ren_bodies_eq Γ Δ f ->
  nth_error Γ i = None -> nth_error Δ (f i) = None.
Proof.
  intros h e. specialize (h i). unfold body_shape in h.
  rewrite e /= in h.
  now destruct (nth_error Δ (f i)).
Qed.

(* ========================================================================== *)
(** * Head formers, and the two syntactic guards, under a renaming            *)
(* ========================================================================== *)

Lemma head_rename f t : head (rename f t) = rename f (head t).
Proof.
  unfold head.
  destruct (decompose_app t) as [hd args] eqn:e.
  now rewrite (decompose_app_rename (r := f) e).
Qed.

Lemma isFixApp_rename f t : isFixApp (rename f t) = isFixApp t.
Proof.
  unfold isFixApp. rewrite head_rename.
  now destruct (head t).
Qed.

Lemma isConstruct_app_rename f t : isConstruct_app (rename f t) = isConstruct_app t.
Proof.
  unfold isConstruct_app.
  change (fst (decompose_app ?x)) with (head x).
  rewrite head_rename. now destruct (head t).
Qed.

(* ========================================================================== *)
(** * Normal forms and the strategy under a renaming                          *)
(* ========================================================================== *)

Section NormalRename.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The two hypotheses always travel together, and always extend together, so
    they are bundled exactly as [ctx_change] bundles the three hypotheses of
    (O12) in Conversion/PCUICAlgoConvCtx.v.  The predicate is [xpredT]: no use
    site here needs to restrict which variables the renaming is asked about,
    since the algorithmic judgements never carry an [on_free_vars] side
    condition. *)
Record ren_change (Γ Δ : context) (f : nat -> nat) : Type := mk_ren_change {
  rch_ren : renaming (shiftnP #|Γ| xpredT) Σ Γ Δ f;
  rch_bodies : ren_bodies_eq Γ Δ f }.

Arguments rch_ren {Γ Δ f}.
Arguments rch_bodies {Γ Δ f}.

Lemma rch_wf {Γ Δ f} : ren_change Γ Δ f -> wf_local Σ Δ.
Proof using Type. intro h. exact h.(rch_ren).1. Qed.

(** Extending by a context: the target extension is the renamed one, and its
    well formedness has to be supplied, exactly as [wfl_ren] supplies it at
    each site in Typing/PCUICRenameTyp.v. *)
Lemma ren_change_app {Γ Δ f Ξ} :
  ren_change Γ Δ f ->
  wf_local Σ (Δ ,,, rename_context f Ξ) ->
  ren_change (Γ ,,, Ξ) (Δ ,,, rename_context f Ξ) (shiftn #|Ξ| f).
Proof using Type.
  intros h w. split; [|exact (ren_bodies_eq_shiftn h.(rch_bodies))].
  split; [exact w|].
  eapply urenaming_ext.
  { now rewrite length_app -shiftnP_add. }
  { reflexivity. }
  apply urenaming_context. exact h.(rch_ren).2.
Qed.

(** Typing and its two derived judgements, transported. *)
Lemma ty_ren {Γ Δ f t T} :
  ren_change Γ Δ f -> Σ ;;; Γ |- t : T -> Σ ;;; Δ |- rename f t : rename f T.
Proof using wfΣ. intros h ht. exact (typing_rename_P h.(rch_ren) ht). Qed.

Lemma lt_ren {Γ Δ f j} :
  ren_change Γ Δ f ->
  lift_typing0 (typing Σ Γ) j ->
  lift_typing0 (typing Σ Δ) (judgment_map (rename f) j).
Proof using wfΣ.
  intros h X.
  apply (lift_typing_map (P := typing Σ Δ) (rename f) j); [|reflexivity].
  eapply lift_typing_impl; [exact X|]. intros t T ht. exact (ty_ren h ht).
Qed.

Lemma is_rel_ren {Γ Δ f A} :
  ren_change Γ Δ f -> is_relevant typing Σ Γ A -> is_relevant typing Σ Δ (rename f A).
Proof using wfΣ.
  intros h (s & hs & hr). exists s. split; [exact (ty_ren h hs)|exact hr].
Qed.

Lemma is_irrel_ren {Γ Δ f A} :
  ren_change Γ Δ f -> is_irrelevant typing Σ Γ A -> is_irrelevant typing Σ Δ (rename f A).
Proof using wfΣ.
  intros h (s & hs & hr). exists s. split; [exact (ty_ren h hs)|exact hr].
Qed.

(** ** Weak head normal forms

    The two go together because [whne_tFix_irrel] carries a [whnf] premise,
    and that case is also the only one that carries typing derivations. *)
Lemma whne_whnf_rename {Γ Δ f} :
  ren_change Γ Δ f ->
  (forall t, whne Σ Γ t -> whne Σ Δ (rename f t)) ×
  (forall t, whnf Σ Γ t -> whnf Σ Δ (rename f t)).
Proof using wfΣ.
  intro h.
  apply (whne_whnf_mutrect Σ Γ
    (fun t _ => whne Σ Δ (rename f t)) (fun t _ => whnf Σ Δ (rename f t))); cbn.
  - intros i e. apply whne_tRel. exact (ren_bodies_assumption h.(rch_bodies) e).
  - intros i e. apply whne_tRel_free. exact (ren_bodies_free h.(rch_bodies) e).
  - intros id. apply whne_tVar.
  - intros n l. apply whne_tEvar.
  - intros c u decl d e. now eapply whne_tConst.
  - intros c u nf. now apply whne_tConst_free.
  - intros f0 a _ IH e. apply whne_tApp; [exact IH|].
    now rewrite isFixApp_rename.
  - intros mfix idx args hu. rewrite rename_mkApps /=.
    eapply whne_tFix_undef.
    unfold unfold_fix in *. rewrite nth_error_map.
    now destruct (nth_error mfix idx).
  - intros mfix idx args narg fn hu hn. rewrite rename_mkApps /=.
    eapply whne_tFix_short; [exact (rename_unfold_fix _ _ _ _ f hu)|].
    rewrite nth_error_map. now rewrite hn.
  - intros mfix idx args narg fn a hu hn _ IH. rewrite rename_mkApps /=.
    eapply whne_tFix_stuck; [exact (rename_unfold_fix _ _ _ _ f hu)| |exact IH].
    rewrite nth_error_map hn //.
  - intros mfix idx args narg fn a Targ hu hn _ IH ht hirr.
    rewrite rename_mkApps /=.
    eapply whne_tFix_irrel; [exact (rename_unfold_fix _ _ _ _ f hu)| |exact IH| |].
    + rewrite nth_error_map hn //.
    + exact (ty_ren h ht).
    + exact (is_irrel_ren h hirr).
  - intros ci p c brs _ IH. now apply whne_tCase.
  - intros p c _ IH. now apply whne_tProj.
  - intros t _ IH. now apply whnf_ne.
  - intros s. apply whnf_tSort.
  - intros na A B. apply whnf_tProd.
  - intros na A t. apply whnf_tLambda.
  - intros i u args. rewrite rename_mkApps /=. apply whnf_tInd.
  - intros i k u args. rewrite rename_mkApps /=. apply whnf_tConstruct.
  - intros mfix idx args. rewrite rename_mkApps /=. apply whnf_tCoFix.
  - intros p. apply whnf_tPrim.
Qed.

Lemma whne_rename {Γ Δ f t} :
  ren_change Γ Δ f -> whne Σ Γ t -> whne Σ Δ (rename f t).
Proof using wfΣ. intro h. exact (fst (whne_whnf_rename h) t). Qed.

Lemma whnf_rename {Γ Δ f t} :
  ren_change Γ Δ f -> whnf Σ Γ t -> whnf Σ Δ (rename f t).
Proof using wfΣ. intro h. exact (snd (whne_whnf_rename h) t). Qed.

(** ** The strategy

    Closedness of the SUBJECT is carried, and it is needed in exactly one
    place: [wh_iota] rebuilds the branch, and [rename_iota_red] only commutes
    when the branch context is closed with respect to the parameters.  That
    condition is not decoration: [rename_branch] leaves [bcontext] alone (it
    is a cache, reconstructible from the global environment), so a renaming
    that had to reach inside it would be wrong.  Closedness of a typed term
    is [subject_closed], so every call site has it. *)
Lemma whred1_rename {Γ Δ f t v} :
  ren_change Γ Δ f ->
  Σ ;;; Γ |- t ⇝w v ->
  closedn #|Γ| t ->
  Σ ;;; Δ |- rename f t ⇝w rename f v.
Proof using wfΣ.
  intros h r.
  induction r as
    [na A b a | na b B t
    | i body e
    | cst decl body u hdecl hbody
    | ci cnum u args p brs br T hty hrel hnth hlen
    | ci p mfix idx args narg fn brs hu
    | pr mfix idx args narg fn hu
    | pr args u arg hnth
    | mfix idx args a narg fn Targ hu hlen hcon hty hrel
    | mfix idx args a a' narg fn hu hlen rstep ih
    | g g' a rstep ih
    | ci p c c' brs rstep ih
    | pr c c' rstep ih ]; intro hcl.

  (* --- wh_beta ------------------------------------------------------- *)
  - rewrite rename_subst10. cbn. apply wh_beta.

  (* --- wh_zeta ------------------------------------------------------- *)
  - rewrite rename_subst10. cbn. apply wh_zeta.

  (* --- wh_rel: the body stored at the target variable is the renamed
         body, which is the last conjunct of [urenaming] ----------------- *)
  - assert (hP : shiftnP #|Γ| xpredT i)
      by (unfold shiftnP; now destruct (Nat.ltb i #|Γ|)).
    destruct (nth_error Γ i) as [decl|] eqn:enth; [|discriminate].
    destruct (h.(rch_ren).2 i decl hP enth) as (decl' & e' & _ & _ & hb).
    cbn in e. injection e as ebody.
    rewrite ebody in hb. cbn in hb.
    destruct (decl_body decl') as [body'|] eqn:eb; cbn in hb; [|discriminate].
    injection hb as hb.
    assert (eq : rename f (lift0 (S i) body) = lift0 (S (f i)) body').
    { rewrite !lift_rename !rename_compose. exact hb. }
    cbn. rewrite eq. eapply wh_rel.
    rewrite e' /= eb //.

  (* --- wh_delta: the constant's body is closed ------------------------ *)
  - cbn. rewrite rename_subst_instance.
    rewrite (rename_closed f _ (declared_constant_closed_body _ _ _ _ wfΣ hdecl hbody)).
    now eapply wh_delta.

  (* --- wh_iota: [rename_iota_red] needs the branch context closed with
         respect to the parameters, which is what the subject's closedness
         supplies ------------------------------------------------------- *)
  - cbn in hcl. rtoProp.
    match goal with hb : is_true (test_branches_k _ _ _ _) |- _ =>
      pose proof (hbr := nth_error_forallb hnth hb) end.
    unfold test_branch_k in hbr. move/andP: hbr => [] hbctx _.
    assert (hskip : #|skipn ci.(ci_npar) args| = context_assumptions br.(bcontext)).
    { rewrite length_skipn hlen. lia. }
    rewrite (rename_iota_red f p ci.(ci_npar) args br hskip hbctx).
    cbn [rename]. rewrite rename_mkApps. cbn [rename].
    eapply wh_iota.
    + pose proof (hty' := ty_ren h hty).
      rewrite rename_mkApps /= in hty'. exact hty'.
    + exact (is_rel_ren h hrel).
    + rewrite nth_error_map hnth //.
    + cbn. rewrite length_map hlen //.

  (* --- the two cofix unfoldings -------------------------------------- *)
  - cbn. rewrite !rename_mkApps /=.
    eapply wh_cofix_case. exact (rename_unfold_cofix _ _ _ _ f hu).
  - cbn. rewrite !rename_mkApps /=.
    eapply wh_cofix_proj. exact (rename_unfold_cofix _ _ _ _ f hu).

  (* --- wh_proj ------------------------------------------------------- *)
  - cbn. rewrite rename_mkApps /=. eapply wh_proj.
    rewrite nth_error_map hnth //.

  (* --- wh_fix -------------------------------------------------------- *)
  - cbn. rewrite !rename_mkApps map_app /=.
    eapply wh_fix.
    + exact (rename_unfold_fix _ _ _ _ f hu).
    + rewrite length_map //.
    + now rewrite isConstruct_app_rename.
    + exact (ty_ren h hty).
    + exact (is_rel_ren h hrel).

  (* --- the congruences ------------------------------------------------ *)
  - cbn in hcl. rtoProp.
    cbn. rewrite !rename_mkApps /=.
    eapply wh_fix_arg; [exact (rename_unfold_fix _ _ _ _ f hu)| |].
    + rewrite length_map //.
    + apply ih. assumption.
  - cbn in hcl. rtoProp. cbn. apply wh_app. now apply ih.
  - cbn in hcl. rtoProp. cbn. apply wh_case. now apply ih.
  - cbn in hcl. rtoProp. cbn. apply wh_proj_c. now apply ih.
Qed.

(** A typed reduction sequence, renamed.  Each step's closedness comes from
    the typing derivation the sequence itself carries, so no side condition is
    needed here. *)
Lemma red_typed_rename {Γ Δ f A t u} :
  ren_change Γ Δ f ->
  red_typed typing Σ Γ A t u ->
  red_typed typing Σ Δ (rename f A) (rename f t) (rename f u).
Proof using wfΣ.
  intro h. induction 1 as [t ht|t w u ht r _ ih].
  - apply red_typed_refl. exact (ty_ren h ht).
  - eapply red_typed_step; [exact (ty_ren h ht)| |exact ih].
    eapply whred1_rename; [exact h|exact r|].
    exact (subject_closed ht).
Qed.

End NormalRename.
