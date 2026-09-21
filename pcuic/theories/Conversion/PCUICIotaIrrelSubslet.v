(* Distributed under the terms of the MIT license. *)
(** The substitution that irrelevant iota reduces with.

    [cumul_iota_irrel] instantiates its branch with [make_projections], one
    entry per assumption of the branch context. Each entry is a MATCH on the
    scrutinee, not a projection, so there is no constructor application to
    invert and no appeal to [cumul_proj]: every entry is typed by
    [type_Case] outright. That is what separates this obligation from
    [proj_arg_typing_stmt], which is blocked (COMPLETENESS_PLAN.md section
    3b).

    The rule's new [ind_relevance] premise is what makes the entries
    typeable. [case_side_conditions.elim_relevance] asks that the motive of
    each generated match, which is a FIELD's type, live at a sort of
    relevance [Irrelevant]; [ind_relevance_compat] turns the premise into
    [ind_sort = sProp] and [prop_record_ctor_sorts_gen] then puts every field
    in [sProp]. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICCumulativitySpec
     PCUICContextSubst PCUICSubslet PCUICSubstitution
     PCUICEquality PCUICGlobalEnv PCUICWeakeningEnv PCUICValidity
     PCUICOpenStatementsCore PCUICValidityFull PCUICIotaTyping
     PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWeakeningTyp
     PCUICProjTypeValid PCUICProjFieldSort PCUICRenameTyp.
From MetaRocq.PCUIC Require Import PCUICCasePredicate PCUICValidityCase
     PCUICTypeJoin.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCaseRelevance
     PCUICCaseDiscriminator PCUICNormalDeep PCUICBranchSpine.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section IotaIrrelSubslet.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The declaration data of the rule, with the relevance premise it now
    carries. *)
Context (ci : case_info) (mdecl : mutual_inductive_body)
        (idecl : one_inductive_body) (cdecl : constructor_body).
Context (isdecl : declared_inductive Σ ci.(ci_ind) mdecl idecl).
Context (hindrel : idecl.(ind_relevance) = Irrelevant).
Context (hctors : idecl.(ind_ctors) = [cdecl]).
Context (helim : forall s', is_allowed_elimination idecl.(ind_kelim) s').

(** [ind_relevance_compat] is the invariant of [on_ind_body] that ties the
    stored relevance to the declared sort. Only [sProp] has family [fProp],
    so the premise pins the sort outright. *)
Lemma ind_sort_prop : idecl.(ind_sort) = sProp.
Proof using wfΣ isdecl hindrel.
  pose proof (e := ind_relevance_compat (on_declared_inductive isdecl).2).
  rewrite hindrel in e.
  destruct idecl.(ind_sort) as [|u]; [reflexivity|discriminate e].
Qed.

(** Hence every field of the record is a proposition. *)
Lemma fields_prop :
  ∑ cs, sorts_local_ctx (lift_typing typing) (Σ.1, ind_universes mdecl)
    (arities_context (ind_bodies mdecl) ,,, ind_params mdecl) (cstr_args cdecl) cs
    × (forallb Sort.is_prop cs = true).
Proof using wfΣ isdecl hindrel hctors helim.
  eapply prop_record_ctor_sorts_gen.
  - exact isdecl.
  - exact hctors.
  - (* [IntoAny] is what the rule's elimination premise says *)
    pose proof (h := helim Sort.type0).
    destruct idecl.(ind_kelim); [discriminate h|reflexivity].
  - exact ind_sort_prop.
Qed.

(** Reading a binder's relevance off [sorts_local_ctx]. Lets consume no
    entry of the sort list, so the assumption at list position [n] is not in
    general the [n]-th sort; the induction carries both at once. *)
Lemma sorts_local_ctx_binder_irrelevant {Σ' Γ' Δ us} :
  sorts_local_ctx (lift_typing typing) Σ' Γ' Δ us ->
  forallb Sort.is_prop us = true ->
  forall n d, nth_error Δ n = Some d -> decl_body d = None ->
  d.(decl_name).(binder_relevance) = Irrelevant.
Proof using Type.
  induction Δ as [|d0 Δ IH] in us |- *; intros h hp n d e hb;
    [destruct n; discriminate e|].
  destruct d0 as [na [b|] t].
  - (* a let: the sort list is untouched *)
    cbn in h. destruct h as [h1 _].
    destruct n as [|n]; [cbn in e; injection e as <-; discriminate hb|].
    exact (IH us h1 hp n d e hb).
  - destruct us as [|u us]; [cbn in h; contradiction|].
    cbn in h. destruct h as [h1 h2].
    move: hp => /andP [hpu hpus].
    destruct n as [|n].
    + cbn in e. injection e as <-. cbn.
      destruct h2 as (_ & s & _ & eu & er). cbn in eu, er. subst u.
      destruct s as [|us0]; [cbn in er; now symmetry|discriminate hpu].
    + exact (IH us h1 hpus n d e hb).
Qed.

(** Hence every assumption of the constructor's argument context is
    declared irrelevant. *)
Lemma cstr_args_binder_irrelevant n d :
  nth_error (cstr_args cdecl) n = Some d -> decl_body d = None ->
  d.(decl_name).(binder_relevance) = Irrelevant.
Proof using wfΣ isdecl hindrel hctors helim.
  intros e hb.
  destruct fields_prop as (cs & hcs & hprop).
  exact (sorts_local_ctx_binder_irrelevant hcs hprop n d e hb).
Qed.

(** ** Transporting the relevance to the branch context

    [cstr_branch_context] is [cstr_args] under a substitution and a lift,
    and [case_branch_context_gen] then overwrites the binders with the
    branch's own. Substituting and lifting keep the binder and keep a
    declaration an assumption, so the only step that can change a relevance
    is the overwrite, and [eq_context_upto_names] forbids it. *)

Lemma nth_error_cstr_branch_context n d :
  nth_error (cstr_branch_context ci.(ci_ind) mdecl cdecl) n = Some d ->
  ∑ d0, (nth_error (cstr_args cdecl) n = Some d0)
        × (d.(decl_name) = d0.(decl_name))
        × (decl_body d = None <-> decl_body d0 = None).
Proof using Type.
  unfold cstr_branch_context, expand_lets_ctx, expand_lets_k_ctx.
  rewrite nth_error_subst_context.
  destruct (nth_error (lift_context _ _ (subst_context _ _ (cstr_args cdecl))) n)
    as [dl|] eqn:el; cbn; [|discriminate].
  rewrite nth_error_lift_context_eq' in el.
  destruct (nth_error (subst_context _ _ (cstr_args cdecl)) n) as [ds|] eqn:es;
    cbn in el; [|discriminate el].
  rewrite nth_error_subst_context in es.
  destruct (nth_error (cstr_args cdecl) n) as [d0|] eqn:e0;
    cbn in es; [|discriminate es].
  noconf es. noconf el. intro e. noconf e.
  exists d0. split; [reflexivity|]. split.
  - reflexivity.
  - destruct d0 as [na [b|] t]; cbn; split; (discriminate || reflexivity).
Qed.

Lemma nth_error_map2 {A B C} (f : A -> B -> C) (l1 : list A) (l2 : list B) n x :
  nth_error (map2 f l1 l2) n = Some x ->
  ∑ a b, (nth_error l1 n = Some a) × (nth_error l2 n = Some b) × (x = f a b).
Proof using Type.
  induction l1 as [|a l1 IH] in l2, n |- *; cbn; [destruct n; discriminate|].
  destruct l2 as [|b l2]; cbn; [destruct n; discriminate|].
  destruct n as [|n]; cbn.
  - intro e. noconf e. now exists a, b.
  - exact (IH l2 n).
Qed.

(** [inst_case_context] is a substitution after a universe instantiation, so
    it too keeps the binder and the body shape. *)
Lemma nth_error_pre_case_branch_context params puinst n d :
  nth_error (pre_case_branch_context_gen ci.(ci_ind) mdecl cdecl params puinst) n
    = Some d ->
  ∑ d0, (nth_error (cstr_branch_context ci.(ci_ind) mdecl cdecl) n = Some d0)
        × (d.(decl_name) = d0.(decl_name))
        × (decl_body d = None <-> decl_body d0 = None).
Proof using Type.
  unfold pre_case_branch_context_gen, inst_case_context.
  rewrite nth_error_subst_context.
  rewrite nth_error_map.
  destruct (nth_error (cstr_branch_context ci.(ci_ind) mdecl cdecl) n)
    as [d0|] eqn:e0; cbn; [|discriminate].
  intro e. noconf e. exists d0. split; [reflexivity|]. split.
  - reflexivity.
  - destruct d0 as [na [b|] t]; cbn; split; (discriminate || reflexivity).
Qed.

Section Branch.
Context (p : predicate term) (br : branch term).
Context (halpha : eq_context_upto_names br.(bcontext)
                    (cstr_branch_context ci.(ci_ind) mdecl cdecl)).

Let cbctx := case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl.

(** Every assumption of the branch context is declared irrelevant. The
    binders are the BRANCH's, overwritten by [set_binder_name], so the link
    back to the constructor is [eq_context_upto_names], which compares
    annotations and therefore relevances. *)
Lemma cbctx_binder_irrelevant n d :
  nth_error cbctx n = Some d -> decl_body d = None ->
  d.(decl_name).(binder_relevance) = Irrelevant.
Proof using wfΣ isdecl hindrel hctors helim halpha.
  unfold cbctx, case_branch_context, case_branch_context_gen.
  intros e hb.
  destruct (nth_error_map2 _ _ _ _ _ e) as (na0 & dpre & ena & epre & ->).
  cbn in hb |- *.
  rewrite nth_error_map in ena.
  destruct (nth_error br.(bcontext) n) as [dbr|] eqn:ebr; cbn in ena;
    [|discriminate ena].
  noconf ena.
  destruct (All2_nth_error_Some _ _ halpha ebr) as [dc [edc hdc]].
  destruct (nth_error_pre_case_branch_context p.(pparams) p.(puinst) n dpre epre)
    as (dc' & edc' & ename' & ebody').
  rewrite edc in edc'. noconf edc'.
  destruct hdc as [na na' T heq|na na' b T heq].
  - (* an assumption on both sides: the relevance travels along the alpha
       relation and then down to the constructor's own binder *)
    destruct (nth_error_cstr_branch_context n _ edc) as (d0 & e0 & ename & ebody).
    cbn. unfold eq_binder_annot in heq. rewrite heq.
    cbn in ename. rewrite ename.
    eapply cstr_args_binder_irrelevant; [exact e0|].
    apply ebody. reflexivity.
  - (* a definition: the pre-context entry would carry a body too *)
    exfalso. cbn in ebody'. apply ebody' in hb. discriminate hb.
Qed.

(** And so every field's TYPE is irrelevant, which is what the motive of
    each generated match has to be for [elim_relevance]. The sort comes from
    the branch context being well formed; the relevance comes from the
    binder, by the lemma above. *)
Lemma cbctx_field_irrelevant Γ n d :
  wf_local Σ (Γ ,,, cbctx) ->
  nth_error cbctx n = Some d -> decl_body d = None ->
  is_irrelevant typing Σ (Γ ,,, skipn (S n) cbctx) (decl_type d).
Proof using wfΣ isdecl hindrel hctors helim halpha.
  intros wfctx e hb.
  pose proof (hlen := nth_error_Some_length e).
  assert (eapp : nth_error (Γ ,,, cbctx) n = Some d)
    by (rewrite nth_error_app_lt; [exact hlen|exact e]).
  pose proof (od := All_local_env_nth_error wfctx eapp).
  assert (eskip : skipn (S n) (Γ ,,, cbctx) = Γ ,,, skipn (S n) cbctx)
    by (unfold app_context; rewrite skipn_app; rewrite (proj2 (Nat.sub_0_le _ _));
        [lia|rewrite skipn_0; reflexivity]).
  rewrite eskip in od.
  destruct d as [dna dbody dty]. cbn in hb. subst dbody. cbn in od |- *.
  destruct od as (_ & s & hs & _ & er). cbn in hs, er.
  exists s. split; [exact hs|].
  rewrite er. exact (cbctx_binder_irrelevant n _ e eq_refl).
Qed.

(** ** The substitution

    [subslet] and [make_projections] peel the same end of the context, the
    most recent declaration, so the substitution is built by a plain
    induction and no telescope reversal is needed. Each step needs the entry
    typed at the field's type under the entries already built; by
    [context_subst_subst_expand_lets] that is exactly the type
    [make_projections] gives the entry, so the only thing not settled by the
    bookkeeping is the typing of one generated match. *)

Section Subst.
Context (Γ : context) (c : term).

Let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant.
Let bctx := cstr_branch_context ci.(ci_ind) mdecl cdecl.
Let mp (ctx_args : context) :=
  make_projections ci_br c p.(pparams) p.(pindices) p.(puinst) p.(pcontext)
    bctx cbctx ctx_args.

(** The one obligation the bookkeeping leaves: each emitted match is typed
    at its own field's type, with the earlier fields replaced by the earlier
    matches. [type_Case] proves it; nine of the ten side conditions come
    from the outer match and [elim_relevance] is [cbctx_field_irrelevant]. *)
Definition ProjEntryTyping : Type :=
  forall (pre rest : context) (d : context_decl) (s : list term),
    cbctx = pre ++ (d :: rest) ->
    decl_body d = None ->
    subslet Σ Γ s rest ->
    context_subst rest (List.rev (mp rest)) s ->
    Σ ;;; Γ |- hd (tRel 0) (mp (d :: rest))
            : subst0 (mp rest) (expand_lets rest d.(decl_type)).

Context (hentry : ProjEntryTyping).
Context (wfctx : wf_local Σ (Γ ,,, cbctx)).

(** A definition of the branch context is typed under the substitution
    already built. This is the declaration's own judgement, read off the
    context being well formed, and then substituted. *)
Lemma let_entry_typing pre rest d b s :
  cbctx = pre ++ (d :: rest) ->
  decl_body d = Some b ->
  subslet Σ Γ s rest ->
  Σ ;;; Γ |- subst0 s b : subst0 s d.(decl_type).
Proof using All.
  intros e hb hsub.
  assert (enth : nth_error cbctx #|pre| = Some d)
    by (rewrite e nth_error_app_ge; [lia|];
        rewrite Nat.sub_diag; reflexivity).
  pose proof (hlen := nth_error_Some_length enth).
  assert (eapp : nth_error (Γ ,,, cbctx) #|pre| = Some d)
    by (rewrite nth_error_app_lt; [exact hlen|exact enth]).
  pose proof (od := All_local_env_nth_error wfctx eapp).
  assert (eskip : skipn (S #|pre|) (Γ ,,, cbctx) = Γ ,,, rest).
  { unfold app_context. rewrite skipn_app.
    replace (S #|pre| - #|cbctx|) with 0 by lia.
    rewrite skipn_0. f_equal.
    rewrite {1}e skipn_app skipn_all2; [lia|].
    replace (S #|pre| - #|pre|) with 1 by lia. reflexivity. }
  rewrite eskip in od.
  destruct d as [dna dbody dty]. cbn in hb. subst dbody. cbn in od |- *.
  pose proof (hbt := unlift_TermTyp od). cbn in hbt.
  exact (substitution (Γ := Γ) (Γ' := rest) (Δ := []) (s := s) hsub hbt).
Qed.

Lemma projs_subslet (ctx_args : context) :
  forall pre, cbctx = pre ++ ctx_args ->
  ∑ s, (context_subst ctx_args (List.rev (mp ctx_args)) s)
       × subslet Σ Γ s ctx_args.
Proof using All.
  induction ctx_args as [|d rest IH]; intros pre e.
  - exists []. cbn. split; [constructor|constructor].
  - destruct (IH (pre ++ [d]) ltac:(rewrite e -app_assoc; reflexivity))
      as (s & hcs & hsub).
    destruct d as [dna dbody dty].
    destruct dbody as [b|]; cbn in *.
    1:{ (* a definition: [make_projections] emits nothing, and the entry is
           the declaration's own body under the substitution so far *)
        exists (subst0 s b :: s). split.
        - exact (context_subst_def _ _ _ dna b dty hcs).
        - refine (cons_let_def _ _ _ _ _ _ _ hsub _).
          exact (let_entry_typing pre rest _ b s e eq_refl hsub). }
    (* an assumption: the emitted match is appended to the argument list and
       heads the substitution *)
    eexists. split.
    1:{ exact (context_subst_ass _ _ _ dna dty _ hcs). }
    eapply cons_let_ass; [exact hsub|].
    (* [subst0 s] on the declaration's type IS the type the entry was built
       at, by the smashed reading of the substitution so far *)
    rewrite (context_subst_subst_expand_lets _ _ _ _ 0 hcs).
    rewrite List.rev_involutive.
    exact (hentry pre rest _ s e eq_refl hsub hcs).
Qed.

(** ** One entry, typed

    [type_Case] gives the emitted match its type at the motive APPLIED to
    the index spine; the substitution wants the motive's body. The two are
    related by [beta_telescope], whose spine comes from
    [case_predicate_spine_subst] and whose let-freeness is the standing
    telescope restriction. The predicate context is unchanged, since it
    depends only on the parameters, the instance and the binder names, all
    of which the emitted predicate shares with the rule's own. *)

Section Entry.
Context (indices : list term) (ps : sort).
Context (wfΓ : wf_local Σ Γ).
Context (hc : Σ ;;; Γ |- c
               : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)).
Context (hside : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
                   mdecl idecl indices
                   (case_predicate_context ci.(ci_ind) mdecl idecl p)).
(** The two standing telescope restrictions, at this declaration. They are
    what [branch_type_spine_subst] asks for, and the predicate context's
    let-freeness follows from the first. *)
Context (hIndLF : ind_telescope_let_free Σ).
Context (hassargs : assumption_context cdecl.(cstr_args)).

Let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p.

(** The predicate context is let-free, which is what [beta_telescope] wants
    of it on both of its uses below. *)
Lemma hass : assumption_context predctx.
Proof using wfΣ isdecl hIndLF hside.
  destruct hside as [_ _ _ _ conv_pctx _ _ _ _ _ _].
  exact (assumption_context_case_predicate_context hIndLF isdecl conv_pctx).
Qed.

Definition entry_predicate (X : term) : predicate term :=
  mk_predicate p.(pparams) p.(pindices) p.(puinst) p.(pcontext)
    (lift0 #|predctx| X).

(** The last obligation: the singleton branch of the emitted match. *)
Definition BranchEntryTyping : Type :=
  forall (rest : context) (d : context_decl) (X : term) (sX : sort),
    decl_body d = None ->
    Σ ;;; Γ |- X : tSort sX ->
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci_br
      (entry_predicate X) sX mdecl idecl
      (it_mkLambda_or_LetIn predctx (lift0 #|predctx| X))
      [mk_branch bctx (tRel (#|cbctx| - S #|rest|))].

Context (hbranch : BranchEntryTyping).

(** The side conditions of the emitted match: everything but the
    elimination is the rule's own, since the emitted predicate shares its
    parameters, instance and binder names. *)
Lemma entry_side_conditions (X : term) (sX : sort) :
  Σ ;;; Γ |- X : tSort sX -> isSortRel sX Irrelevant ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ
    {| ci_ind := ci.(ci_ind); ci_npar := ci_npar ci;
       ci_relevance := Irrelevant |}
    (entry_predicate X) sX mdecl idecl indices predctx.
Proof using All.
  intros hX hrel.
  destruct hside as [eq_npars wf_pred cons wf_pctx conv_pctx hae her
                     ind_inst not_cofinite no_projs indices_eq].
  constructor; try assumption. exact (helim sX).
Qed.

(** The emitted match, typed at the field's type. *)
Lemma entry_typing (rest : context) (d : context_decl) (X : term) (sX : sort) :
  decl_body d = None ->
  Σ ;;; Γ |- X : tSort sX ->
  relevance_of_sort sX = Irrelevant ->
  Σ ;;; Γ |- tCase ci_br (entry_predicate X) c
               [mk_branch bctx (tRel (#|cbctx| - S #|rest|))] : X.
Proof using All.
  intros hb hX hrel.
  pose proof (hside0 := hside).
  destruct hside0 as [eq_npars wf_pred cons wf_pctx conv_pctx hae her
                      ind_inst not_cofinite no_projs indices_eq].
  (* the motive, weakened under the predicate context *)
  assert (hmot : Σ ;;; Γ ,,, predctx |- lift0 #|predctx| X : tSort sX).
  { change (tSort sX) with (lift0 #|predctx| (tSort sX)).
    exact (weakening Σ Γ predctx X (tSort sX) wfΣ wf_pctx hX). }
  (* the side conditions: everything but the elimination is the rule's own,
     since the emitted predicate shares its parameters, instance and binder
     names, and so has the very same predicate context *)
  pose proof (hside' := entry_side_conditions X sX hX hrel).
  assert (hcase : Σ ;;; Γ |- tCase ci_br (entry_predicate X) c
                    [mk_branch bctx (tRel (#|cbctx| - S #|rest|))]
                  : mkApps (it_mkLambda_or_LetIn predctx (lift0 #|predctx| X))
                      (indices ++ [c])).
  { refine (type_Case Σ Γ {| ci_ind := ci.(ci_ind); ci_npar := ci_npar ci;
                             ci_relevance := Irrelevant |}
              (entry_predicate X) c _ indices sX mdecl idecl isdecl _ hc
              hside' _).
    1:{ cbn. exact hmot. }
    exact (hbranch rest d X sX hb hX). }
  (* and the motive is constant, so applying it to the index spine gives it
     back: [beta_telescope] on the spine the predicate context carries *)
  destruct (case_predicate_spine_subst Γ
              {| ci_ind := ci.(ci_ind); ci_npar := ci_npar ci;
                 ci_relevance := Irrelevant |}
              (entry_predicate X) c indices sX mdecl idecl wfΓ isdecl hside' hc)
    as [σ sp].
  cbn in sp.
  destruct (beta_telescope sp hass hmot) as (_ & hconv & _).
  assert (hlen : #|predctx| = #|σ|).
  { symmetry. pose proof (sp2 := sp). destruct sp2 as [_ _ _ subsl].
    exact (subslet_length subsl). }
  rewrite (simpl_subst_k σ X 0 #|predctx| hlen) in hconv.
  exact (type_Cumul Σ Γ _ _ X sX hcase hX hconv).
Qed.

(** The branch context of [cstr_branch_context] carries the constructor's
    own binders, so the emitted branch is well formed against the
    declaration by construction. *)
Lemma forget_types_fold_context_k (f : nat -> term -> term) (Δ : context) :
  forget_types (fold_context_k f Δ) = forget_types Δ.
Proof using Type.
  induction Δ as [|d Δ IH]; [reflexivity|].
  rewrite fold_context_k_snoc0. cbn. f_equal. exact IH.
Qed.

Lemma eq_decl_upto_names_refl d : eq_decl_upto_names d d.
Proof using Type.
  destruct d as [na [b|] t]; constructor; reflexivity.
Qed.

Lemma eq_context_upto_names_refl Δ : eq_context_upto_names Δ Δ.
Proof using Type.
  induction Δ as [|d Δ IH]; constructor;
    [exact (eq_decl_upto_names_refl d)|exact IH].
Qed.

Lemma forget_types_bctx : forget_types bctx = forget_types (cstr_args cdecl).
Proof using All.
  unfold bctx, cstr_branch_context, expand_lets_ctx, expand_lets_k_ctx,
    subst_context, lift_context.
  now rewrite !forget_types_fold_context_k.
Qed.

Lemma forget_types_annots (Δ : context) :
  Forall2 (fun na d => eq_binder_annot na d.(decl_name)) (forget_types Δ) Δ.
Proof using Type.
  unfold forget_types.
  induction Δ as [|d0 Δ IH]; cbn; constructor; [reflexivity|exact IH].
Qed.

Lemma wf_branch_bctx b : wf_branch cdecl (mk_branch bctx b).
Proof using All.
  unfold wf_branch, wf_branch_gen. cbn [bcontext].
  rewrite forget_types_bctx. exact (forget_types_annots _).
Qed.

(** The emitted branch's context is the rule's own up to binder names: both
    are [inst_case_context] of alpha-equivalent contexts, by
    [case_branch_context_eq] applied on each side. Well-formedness does not
    see names. *)
Lemma wf_local_brctx (X : term) (b : term) :
  wf_local Σ (Γ ,,, (case_branch_type ci.(ci_ind) mdecl idecl (entry_predicate X)
                       (mk_branch bctx b)
                       (it_mkLambda_or_LetIn predctx (lift0 #|predctx| X))
                       0 cdecl).1).
Proof using All.
  rewrite case_branch_type_fst.
  rewrite (case_branch_context_eq (br := mk_branch bctx b)
             (eq_context_upto_names_refl _)).
  eapply wf_local_alpha; [|exact wfctx].
  apply All2_app; [|apply eq_context_upto_names_refl].
  unfold cbctx. rewrite (case_branch_context_eq halpha).
  unfold inst_case_branch_context. cbn.
  apply inst_case_context_alpha. now symmetry.
Qed.

(** What is really left: the singleton branch's own typing. The body is a
    variable of the branch context and the expected type is the constant
    motive applied to the constructor, so the two differ only in that the
    earlier fields appear as VARIABLES on one side and as the emitted
    MATCHES on the other. They are reconciled by proof irrelevance, which
    [cbctx_field_irrelevant] licenses. *)
Definition BranchBodyTyping : Type :=
  forall (rest : context) (d : context_decl) (X : term) (sX : sort),
    decl_body d = None ->
    Σ ;;; Γ |- X : tSort sX ->
    let brctxty := case_branch_type ci.(ci_ind) mdecl idecl (entry_predicate X)
                     (mk_branch bctx (tRel (#|cbctx| - S #|rest|)))
                     (it_mkLambda_or_LetIn predctx (lift0 #|predctx| X))
                     0 cdecl in
    (Σ ;;; Γ ,,, brctxty.1 |- tRel (#|cbctx| - S #|rest|) : brctxty.2)
    × (Σ ;;; Γ ,,, brctxty.1 |- brctxty.2 : tSort sX).

Lemma branch_entry_of_body (hbody : BranchBodyTyping) : BranchEntryTyping.
Proof using All.
  intros rest d X sX hb hX.
  destruct (hbody rest d X sX hb hX) as (hrel & hsort).
  pose proof (wfbr := wf_local_brctx X (tRel (#|cbctx| - S #|rest|))).
  constructor.
  - unfold wf_branches. rewrite hctors. constructor; [|constructor].
    exact (wf_branch_bctx _).
  - rewrite hctors. constructor; [|constructor].
    split; [exact (eq_context_upto_names_refl _)|].
    split; [exact wfbr|]. split; [exact hrel|exact hsort].
Qed.


End Entry.

End Subst.

End Branch.

End IotaIrrelSubslet.
