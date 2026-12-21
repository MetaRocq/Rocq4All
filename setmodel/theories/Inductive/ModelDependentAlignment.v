(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst PCUICSigmaCalculus PCUICInduction PCUICNamelessDef PCUICFixObligation PCUICUnivSubst PCUICContextSubst.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateStructuralGuard TemplateNestedStructuralGuard TemplateLeanGuard TemplateDirectListGuard PCUICFixShape.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelGlobal ModelNestedGlobal ModelNestedAlignment.

(** * Open dependent telescopes of mutual recursive blocks *)
Module ModelDependentAlignmentF (Import Z : IZFU) (Import C : ChoiceOp Z) (Import M : GlobalT Z C).
Include ModelNestedAlignmentF Z C M.
Import L.
Set Default Goal Selector "!".

(** Instantiate the called telescope in the caller's context. Values of
    slots below its arity come from the arguments in reverse order. Older
    variables come from the common environment after the caller locals. *)
Section Actuals.
Context (g : genv) (v : valuation) (γ : nat -> ZFSet).
Definition at_call h (args : list app_annot) i :=
  if i <? #|args| then nth i (List.rev (map aa_arg args)) (tRel 0)
  else tRel (h + (i - #|args|)).
Definition specialize_call h args t := t.[at_call h args]%sigma.

Lemma eval_call E h args t r :
  #|args| = r -> (forall j, E (h+j) ≡ γ j) ->
  interp g v E (specialize_call h args t) ≡
  interp g v (tenvn r γ (tup (actual_values g v E args))) t.
Proof.
  intros <- tail. unfold specialize_call.
  refine (trans (interp_inst _ _ _ _ _) _). apply interp_ext. intro i.
  have len : #|actual_values g v E args| = #|args| by (unfold actual_values; now rw length_map).
  assert (point : tenvn #|args| γ (tup (actual_values g v E args)) i ≡
      ctx_env #|args| (List.rev (actual_values g v E args)) γ i).
  { generalize (actual_values g v E args) len. intros l hl. rw -hl. apply tenvn_tup. }
  refine (trans _ (sym point)). unfold at_call, ctx_env.
  destruct (Nat.ltb_spec i #|args|) as [lt|ge]; [|exact (tail _)].
  have lt' : i < #|List.rev (map aa_arg args)| by now rw List.length_rev length_map.
  rw -(map_nth (interp g v E) _ (tRel 0)) List.map_rev map_map.
  unfold actual_values. rw (nth_indep _ _ ∅); [now rw List.length_rev length_map|reflexivity].
Qed.
End Actuals.


Section Family.
Context (g : genv) (good : genv_ok g) (kn : kername)
  (md : mutual_inductive_body) (u : Instance.t) (v : valuation) (n : nat) (nest : nest_ann n)
  (names : kername -> bool)
  (param_closed : tclosed names 0 (List.rev md.(ind_params)))
  (branch_law : forall j id k, nth_error md.(ind_bodies) j = Some id ->
    forall cd, nth_error id.(ind_ctors) k = Some cd ->
    forall pv idxs x, g.(g_branch) (mkInd kn j) k u v pv idxs x ≡ branch_sem g md id k u v pv idxs x).
Let w := subst_instance_valuation u v.
Local Abbreviation env := (nat -> ZFSet).
Definition labels := nat -> list term -> term -> bool -> Prop.

(** A field's index expressions are scoped over the earlier fields
    and the parameters. Instantiate both the universes and parameters
    before lifting through the more recent fields. *)
Definition field_terms (p : predicate term) q d args :=
  map (fun t => lift0 (S q) (inst_ty p.(pparams) u md.(ind_params) d t)) args.

Definition slots j k (cd : constructor_body) (p : predicate term) : labels :=
  fun i a x strict => strict = true /\ exists q ts,
    q < #|cd.(cstr_args)| /\ x = tRel q /\ a = field_terms p q (#|cd.(cstr_args)| - S q) ts /\
    Forall (wfm names (#|cd.(cstr_args)| - S q + #|md.(ind_params)|)) ts /\
    nest j k q = Some (hole_occ n (fun F => AC.fcode i
      (map (interp g w (fun z => F (S q + z))) ts))).

Definition realizes (R : AC.fam) (r : nat) ra rx (E : env) (l : labels) : SProp :=
  forall i a x strict, l i a x strict ->
  let args := map (interp g v E) a in let y := interp g v E x in
  if strict then R i args y else AC.fcode i args ≡ AC.fcode r ra ∧ y ≡ rx.

Definition branch_values (p : predicate term) (E : env) := map (interp g v E) p.(pparams).
Definition branch_env_at j k cd p E x :=
  ctx_env #|cd.(cstr_args)| (g.(g_branch) (mkInd kn j) k u v (branch_values p E) (map (interp g v E) p.(pindices)) x) E.

Lemma branch_points j id k cd p E pv iv bs x :
  nth_error md.(ind_bodies) j = Some id -> nth_error id.(ind_ctors) k = Some cd ->
  Sort.is_propositional id.(ind_sort) = false ->
  branch_values p E ≡ pv -> ctor_fits g w md id pv iv k bs -> x ≡ ctor_val id k bs ->
  forall q, q < #|cd.(cstr_args)| ->
    branch_env_at j k cd p E x q ≡ tenv g w (ctel cd) (penv g w md pv) bs q.
Proof.
  intros hi hk sort pars fit ex q lt. unfold ctor_fits in fit. rw hk in fit.
  destruct fit as [size _].
  unfold branch_env_at, ctx_env. rw (proj2 (Nat.ltb_lt _ _) lt).
  refine (trans (fequal (fun l => nth q l ∅) (branch_law _ _ _ hi cd hk _ _ x)) _).
  unfold branch_sem. rw hk (branch_fields_rel _ _ _ _ sort) -(eqS_nat _ _ size) (nth_map_seq _ _ _ _ lt).
  exact (fequal2 (fun p l => tenv g w (ctel cd) (penv g w md p) l q)
    pars (trans (fequal (branch_bs id #|bs|) ex) (dec_ctor_val _ _ _ sort))).
Qed.

Lemma branch_labels R r ra rx j id k cd p E pv iv bs x cs :
  nth_error md.(ind_bodies) j = Some id -> nth_error id.(ind_ctors) k = Some cd ->
  Sort.is_propositional id.(ind_sort) = false ->
  PCUICContextSubst.context_subst (subst_instance u md.(ind_params)) p.(pparams) cs ->
  branch_values p E ≡ pv -> ctor_fits g w md id pv iv k bs -> x ≡ ctor_val id k bs ->
  realizes (extend_fields n nest R j k (tenv g w (ctel cd) (penv g w md pv) bs))
    r ra rx (branch_env_at j k cd p E x) (slots j k cd p).
Proof.
  intros hi hk sort sub pars fit ex i a t strict [-> [q [ts [lt [-> [-> [closed atq]]]]]]].
  pose proof (branch_points j id k cd p E pv iv bs x hi hk sort pars fit ex) as atvar.
  set (F := tenv g w (ctel cd) (penv g w md pv) bs).
  set (H := branch_env_at j k cd p E x).
  set (d := #|cd.(cstr_args)| - S q).
  assert (shift : inst_rel g v p.(pparams) u md.(ind_params) E d
    (fun z => H (S q + z)) (fun z => F (S q + z))).
  { split.
    - intros z hz. apply atvar. unfold d in hz. lia.
    - split.
      + intro z. replace (S q + (d + z)) with (#|cd.(cstr_args)| + z) by (unfold d; lia).
        unfold H, branch_env_at. now rw ctx_env_after.
      + intros z hz. replace (S q + (d + z)) with (#|ctel cd| + z)
          by (unfold d, ctel; rw List.length_rev; lia).
        refine (trans (tenv_shift _ _ _ _ _ _) _).
        exact (fequal (fun l => penv g w md l z) (sym pars)). }
  assert (args : map (interp g v H) (field_terms p q d ts) ≡
      map (interp g w (fun z => F (S q + z))) ts).
  { unfold field_terms. rw map_map. clear atq. induction closed as [|t ts ht _ ih]; [reflexivity|].
    refine (fequal2 (@cons ZFSet) _ ih).
    refine (trans (interp_lift0 _ _ _ _ _) _).
    exact (inst_ty_sem g good names v _ _ _ _ E sub param_closed d t _ _ ht shift). }
  refine (transp2S (extend_fields n nest R j k F i) (sym args) (sym (atvar q lt)) _).
  exact (hole_ih n _ _ _ _ i _ (extend_fields_here n nest R j k F q _ atq) (eqS_refl _)).
Qed.


Lemma branch_sat_at j id k cd p E pv iv bs x cs (ns : list aname) :
  nth_error md.(ind_bodies) j = Some id -> nth_error id.(ind_ctors) k = Some cd ->
  Sort.is_propositional id.(ind_sort) = false ->
  p.(puinst) = u -> #|ns| = #|cd.(cstr_args)| ->
  tclosed names #|md.(ind_params)| (ctel cd) ->
  context_subst (subst_instance u md.(ind_params)) p.(pparams) cs ->
  branch_values p E ≡ pv -> ctor_fits g w md id pv iv k bs -> x ≡ ctor_val id k bs ->
  let Δ := case_branch_context (mkInd kn j) md p ns cd in
  #|Δ| = #|cd.(cstr_args)| ->
  sat_ass g v (branch_env_at j k cd p E x) Δ.
Proof.
  intros hi hk sort ui count closed sub pars fit ex Δ len.
  have atvar := branch_points _ _ _ _ _ _ _ _ _ _ hi hk sort pars fit ex.
  destruct pars. unfold ctor_fits in fit. rw hk in fit. destruct fit as [_ [fields _]].
  rw -ui in sub.
  have facts := branch_ctx_sem g good names v (mkInd kn j) md cd p ns cs E bs count sub param_closed closed.
  cbn zeta in facts. rw ui in facts. destruct facts as [sat point].
  refine (sat_ass_ext _ _ _ _ _ _ (tsat_sat_ass _ _ Δ _ _ (sndS sat fields))).
  intro i. destruct (Nat.ltb_spec i #|cd.(cstr_args)|) as [lt|ge].
  - exact (trans (point _ lt) (sym (atvar _ lt))).
  - replace i with (#|cd.(cstr_args)| + (i - #|cd.(cstr_args)|)) by lia.
    unfold branch_env_at. rw ctx_env_after.
    have e := tenv_shift g v (List.rev Δ) E bs (i - #|cd.(cstr_args)|).
    rw List.length_rev len in e. exact e.
Qed.
End Family.


(** Both cases and callbacks preserve earlier field paths. A case
    adds the fields of the constructor, a callback adds no paths. *)
Definition shifted (b : nat) (l : labels) : labels :=
  fun i a x strict => exists ts y, l i ts y strict /\
    a = map (lift0 b) ts /\ x = lift0 b y.

Definition under (b : nat) (fresh old : labels) : labels :=
  fun i a x strict => fresh i a x strict \/ shifted b old i a x strict.

Lemma shifted_sound g v (R P : AC.fam) r ra rx E E' b l :
  (forall i a x, R i a x -> P i a x) ->
  (forall t, interp g v E' (lift0 b t) ≡ interp g v E t) ->
  realizes g v R r ra rx E l ->
  realizes g v P r ra rx E' (shifted b l).
Proof.
  intros keep lifted prev i a x strict [ts [y [lab [-> ->]]]].
  pose proof (prev _ _ _ _ lab) as fact.
  assert (args : map (interp g v E') (map (lift0 b) ts) ≡ map (interp g v E) ts).
  { rw map_map. clear lab fact. induction ts; [reflexivity|exact (fequal2 (@cons ZFSet) (lifted _) IHts)]. }
  cbn zeta in fact |- *. destruct strict.
  - exact (transp2S (P i) (sym args) (sym (lifted y)) (keep _ _ _ fact)).
  - split.
    + exact (trans (fequal (AC.fcode i) args) (fstS fact)).
    + exact (trans (lifted y) (sndS fact)).
Qed.

Lemma under_sound g v R r ra rx E b vals fresh old n nest j k F :
  realizes g v R r ra rx E old ->
  realizes g v (extend_fields n nest R j k F) r ra rx (ctx_env b vals E) fresh ->
  realizes g v (extend_fields n nest R j k F) r ra rx (ctx_env b vals E) (under b fresh old).
Proof.
  intros prev new i a x strict [h|h]; [exact (new i a x strict h)|].
  refine (shifted_sound _ _ _ _ _ _ _ _ _ _ _ _ _ prev i a x strict h).
  - intros m ts y fact Q keep _. exact (keep fact).
  - intro t. refine (trans (interp_lift0 _ _ _ _ _) _). apply interp_ext. intro z. now rw ctx_env_after.
Qed.

(** Erasing binder names preserves the interpretation, including the
    annotations of dependent products, applications and recursive blocks. *)
Lemma interp_nl_box g v t :
  Box (forall E, interp g v E (nl t) ≡ interp g v E t).
Proof.
  induction t using term_forall_list_ind; constructor; intros E; cbn [nl]; try reflexivity.
  - destruct IHt1 as [domain], IHt2 as [codomain].
    cbn [interp].
    destruct (Sort.is_propositional sB) eqn:proof.
    + apply propPi_ext; [exact (domain E)|intros a _; apply codomain].
    + apply InformativeProducts.setPi_ext; [exact (domain E)|intros a _; apply codomain].
  - destruct IHt1 as [domain], IHt3 as [body].
    cbn [interp].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [exact (domain E)|intros a _; apply body].
  - destruct IHt1 as [value], IHt3 as [body].
    cbn [interp]. refine (trans (body _) _).
    apply interp_ext. intros [|i]; [exact (value E)|reflexivity].
  - destruct IHt3 as [function], IHt4 as [argument].
    cbn [interp].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (function E) (argument E)).
  - cbn [interp]. apply fequal. rw map_map. apply map_eqS.
    eapply All_impl; [exact X|]. intros a [argument]. constructor. apply argument.
  - cbn [interp]. apply fequal. rw map_map. apply map_eqS.
    eapply All_impl; [exact X|]. intros a [argument]. constructor. apply argument.
  - destruct X as [params [indices _]]. destruct IHt as [scrutinee].
    rw !interp_tCase. cbn [nl_predicate psort].
    destruct Sort.is_propositional; [reflexivity|].
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _).
    + cbn [nl_predicate pparams]. rw map_map. apply map_eqS.
      eapply All_impl; [exact params|]. intros a [argument]. constructor. apply argument.
    + cbn [nl_predicate pindices]. rw map_map. apply map_eqS.
      eapply All_impl; [exact indices|]. intros a [argument]. constructor. apply argument.
    + apply scrutinee.
    + unfold case_val. cbn [nl_predicate puinst]. apply fequal.
      rw mapi_map. apply mapi_eqS.
      eapply All_impl; [exact X0|]. intros br [_ [body]]. constructor. intros k.
      cbn [nl_branch bcontext bbody]. rw length_map.
      apply body.
  - destruct IHt as [scrutinee]. cbn [interp].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (scrutinee E)).
  - rw !interp_tFix /fix_tys /fix_bods !length_map !map_map. apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact X|]. intros d [[ty] _].
      constructor. apply ty.
    + apply nth_map_fun_ext. eapply All_impl; [exact X|]. intros d [_ [body]].
      constructor. intros vals. apply body.
  - destruct IHt as [same]. exact (same E).
  - destruct IHt2 as [same]. exact (same E).
  - destruct IHt as [same]. exact (same E).
Qed.

Lemma interp_nl_eq g v E t t' :
  nl t = nl t' -> interp g v E t ≡ interp g v E t'.
Proof.
  intro e. destruct (interp_nl_box g v t) as [left], (interp_nl_box g v t') as [right].
  refine (trans (sym (left E)) _). rw e. apply right.
Qed.

Lemma interp_nl_list g v E ts us :
  map nl ts = map nl us -> map (interp g v E) ts ≡ map (interp g v E) us.
Proof.
  induction ts as [|t ts ih] in us |- *; destruct us as [|u us]; try discriminate.
  - reflexivity.
  - injection 1 as hd tl. exact (fequal2 (@cons ZFSet) (interp_nl_eq g v E _ _ hd) (ih us tl)).
Qed.

Section Derivation.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
  (g : genv) (good : genv_ok g) (Γ : context) (mf : mfixpoint) (hp : obligation_prems (cf:=cf) Σ g Γ mf)
  (v : valuation) (γ : nat -> ZFSet)
  (hv : satisfies v (global_ext_constraints Σ)) (hγ : sat_ctx g v γ Γ)
  (ds : template_staged_declarations) (defs : B.mfixpoint Ast.term)
  (kn : kername) (md : mutual_inductive_body) (u : Instance.t)
  (n : nat) (nest : nest_ann n) (names : kername -> bool)
  (param_closed : tclosed names 0 (List.rev md.(ind_params)))
  (branch_law : forall j id k, nth_error md.(ind_bodies) j = Some id ->
    forall cd, nth_error id.(ind_ctors) k = Some cd ->
    forall pv idxs x, g.(g_branch) (mkInd kn j) k u v pv idxs x ≡ branch_sem g md id k u v pv idxs x)
  (m target : nat -> nat) (indices : nat -> list term) (data : bool).

Let node_env := fun t : fnode => tenvn (m t.1) γ t.2.
Let family := fun t : fnode => target t.1.
Let params := fun t : fnode => map (interp g v (node_env t)) (indices t.1).
Let major := fun t : fnode => node_env t 0.
Local Abbreviation env := (nat -> ZFSet).

(** In a branch, a local argument can be read directly from its
    assumption. Only other argument expressions need checked entries. *)
Inductive argument : context -> term -> term -> Prop :=
| arg_var_names Δ i d A : nth_error Δ i = Some d -> d.(decl_body) = None ->
    nl (lift0 (S i) d.(decl_type)) = nl A -> argument Δ (tRel i) A
| arg_checked Δ t A : entry Σ mf true Δ t A -> argument Δ t A.

Lemma arg_var Δ i d : nth_error Δ i = Some d -> d.(decl_body) = None ->
    argument Δ (tRel i) (lift0 (S i) d.(decl_type)).
Proof. intros hd hb. exact (arg_var_names Δ i d _ hd hb eq_refl). Qed.

Lemma argument_mem Δ E t A :
  outer_assumption Δ -> sat_ass g v E Δ -> (forall j, E (#|Δ|+j) ≡ γ j) ->
  argument Δ t A -> interp g v E t ∈ interp g v E A.
Proof.
  intros shape sat tail h. destruct h as [Δ i d A hd ass names_eq|Δ t A ht].
  - refine (transpS (fun X => E i ∈ X) (interp_nl_eq g v E _ _ names_eq) _).
    clear A names_eq. refine (transpS (fun X => E i ∈ X) (sym (interp_lift0 _ _ _ _ _)) _).
    clear shape tail. revert E sat i hd. induction Δ as [|d' Δ ih]; intros E sat [|i] hd;
      try discriminate.
    + injection hd as ->. destruct sat as [_ hit]. rw ass in hit. exact hit.
    + exact (ih (fun z => E (S z)) (fstS sat) i hd).
  - exact (entry_mem Σ g Γ mf hp v γ hv hγ true Δ t A E ht shape sat tail).
Qed.

Lemma spine_sat Δ E args telescope :
  ctx_inst argument Δ (map aa_arg args) (List.rev (lift_context #|Δ| 0 telescope)) ->
  outer_assumption Δ -> sat_ass g v E Δ -> (forall i, E (#|Δ| + i) ≡ γ i) ->
  tsat g v (List.rev telescope) γ (actual_values g v E args).
Proof.
  intros typed shape sat tail.
  assert (h : tsat g v (List.rev (lift_context #|Δ| 0 telescope)) E
    (map (interp g v E) (map aa_arg args))).
  { apply (ctx_inst_tsat g v (fun F => sat_ass g v F Δ ∧ (forall j, F (#|Δ| + j) ≡ γ j)) Δ);
      [|exact (mkAndS sat tail)].
    eapply ctx_inst_impl; [exact typed|].
    intros t A ht. constructor. intros F [sat' tail'].
    exact (argument_mem Δ F t A shape sat' tail' ht). }
  rw map_map in h.
  refine (tsat_ext g v _ _ _ _ _ (fstS (tsat_lift_context g v #|Δ| 0 telescope E _) h)).
  intro i. rw (proj2 (Nat.ltb_ge i 0) (Nat.le_0_l i)). apply tail.
Qed.

Lemma actual_indices E h args k :
  #|args| = m k -> (forall j, E (h+j) ≡ γ j) ->
  map (interp g v E) (map (specialize_call h args) (indices k)) ≡
  params (k,tup (actual_values g v E args)).
Proof.
  intros len tail. unfold params. cbn. rw map_map.
  induction (indices k) as [|t ts ih]; [reflexivity|].
  exact (fequal2 (@cons ZFSet) (eval_call g v γ E h args t _ len tail) ih).
Qed.


(** A dependent branch is checked in its own PCUIC telescope. A call
    can target a different member with a different number of arguments.
    Its result is the residual type specialized at the actual spine. *)
Inductive checked : labels -> list guard_slot -> context -> Ast.term -> term -> term -> Prop :=
| check_names l ctx Δ src t A A' :
    checked l ctx Δ src t A -> nl A = nl A' -> checked l ctx Δ src t A'
| check_leaf l ctx Δ src t A :
    entry Σ mf data Δ t A ->
    checked l ctx Δ src (lift #|mf| #|ctx| t) A
| check_var l ctx Δ src t A :
    data = true -> argument Δ t A ->
    checked l ctx Δ src (lift #|mf| #|ctx| t) A
| check_call (l : labels) ctx Δ actuals k d args tel U :
    nth_error defs k = Some d -> k < #|mf| ->
    FixShape.strip_prods (m k) (fdty mf k) = Some (tel,U) ->
    #|args| = m k ->
    (data = true -> Forall (fun a => Sort.is_propositional a.(aa_scod) = false) args) ->
    ctx_inst argument Δ (map aa_arg args) (List.rev (lift_context #|Δ| 0 tel)) ->
    (exists us, l (target k) us (specialize_call #|Δ| args (tRel 0)) true /\
      map nl us = map nl (map (specialize_call #|Δ| args) (indices k))) ->
    checked l ctx Δ (Ast.tApp (Ast.tRel (reference ctx defs k)) actuals)
      (mkApps (tRel (reference ctx defs k)) (insert_args mf #|ctx| args))
      (specialize_call #|Δ| args U)
| check_lambda l ctx Δ na0 A0 src na s r A B b :
    data = true -> Sort.is_propositional r = false ->
    entry Σ mf true (vass na s A :: Δ) B (tSort r) ->
    checked (shifted 1 l) (Unknown :: ctx) (vass na s A :: Δ) src b B ->
    checked l ctx Δ (Ast.tLambda na0 A0 src)
      (tLambda na s r (lift #|mf| #|ctx| A) (lift #|mf| (S #|ctx|) B) b)
      (tProd na s r A B)
| check_beta l ctx Δ src na sA sB U V b x (a : app_annot) rest T :
    Sort.is_propositional sB = false ->
    Sort.is_propositional a.(aa_scod) = false ->
    a.(aa_arg) = lift #|mf| #|ctx| x ->
    argument Δ x U ->
    checked l ctx Δ src (mkApps (b {0 := a.(aa_arg)}) rest) T ->
    checked l ctx Δ src (mkApps (tLambda na sA sB (lift #|mf| #|ctx| U) V b) (a :: rest)) T
| check_apply l ctx Δ j args i src na s r U V f a A B :
    data = true -> Sort.is_propositional r = false ->
    nth_error args i = Some src ->
    checked l ctx Δ src a A ->
    checked l ctx Δ (Ast.tApp (Ast.tRel j) args) f (tProd na s r A (lift0 1 B)) ->
    checked l ctx Δ (Ast.tApp (Ast.tRel j) args) (tApp na s r U V f a) B
| check_method l ctx Δ j args i src a na s A b B :
    nth_error args i = Some src -> checked l ctx Δ src a A ->
    entry Σ mf data (vass na s A :: Δ) b (lift0 1 B) ->
    checked l ctx Δ (Ast.tApp (Ast.tRel j) args) ((lift #|mf| (S #|ctx|) b) {0 := a}) B
| check_case (l : labels) ctx Δ ci0 p0 src bs0 j a c strict ci p bs cs
    (left : nat -> Ast.branch Ast.term) (right : nat -> branch term) A :
    l j a c strict -> ci.(ci_ind) = mkInd kn j -> p.(puinst) = u ->
    map nl p.(pparams) = map nl (firstn md.(ind_npars) a) ->
    context_subst (subst_instance u md.(ind_params)) p.(pparams) cs ->
    (data = true -> Sort.is_propositional p.(psort) = false) ->
    (forall id k cd, nth_error md.(ind_bodies) j = Some id ->
      nth_error id.(ind_ctors) k = Some cd ->
      Sort.is_propositional id.(ind_sort) = false /\
      nth_error bs0 k = Some (left k) /\ nth_error bs k = Some (right k) /\
      #|branch_slots ds ci0.(BasicAst.ci_ind) k (left k) (observe ds ctx src)| =
        #|cd.(cstr_args)| /\ #|(right k).(bcontext)| = #|cd.(cstr_args)| /\
      #|case_branch_context (mkInd kn j) md p (map decl_name (right k).(bcontext)) cd| = #|cd.(cstr_args)| /\
      tclosed names #|md.(ind_params)| (ctel cd)) ->
    (forall id k cd, nth_error md.(ind_bodies) j = Some id ->
      nth_error id.(ind_ctors) k = Some cd ->
      checked (under #|cd.(cstr_args)| (slots g md u v n nest names j k cd p) l)
        (branch_slots ds ci0.(BasicAst.ci_ind) k (left k) (observe ds ctx src) ++ ctx)
        (case_branch_context (mkInd kn j) md p (map decl_name (right k).(bcontext)) cd ++ Δ)
        (left k).(Ast.bbody) (right k).(bbody) (lift0 #|cd.(cstr_args)| A)) ->
    checked l ctx Δ (Ast.tCase ci0 p0 src bs0)
      (tCase ci (map_predicate_k id (lift #|mf|) #|ctx| p) (lift #|mf| #|ctx| c) bs) A.

Lemma checked_open l ctx Δ src t A :
  checked l ctx Δ src t A ->
  forall root R E, outer_assumption Δ -> sat_ass g v E Δ ->
    (forall i, E (#|Δ|+i) ≡ γ i) ->
    realizes g v R (family root) (params root) (major root) E l ->
    derives ds defs g md u v n nest γ mf m family params major data root R ctx E src t
      (interp g v E A).
Proof.
  intro h. induction h as
    [l ctx Δ src t A A' sub ih names_eq
    |l ctx Δ src t A leaf
    |l ctx Δ src t A mode var
    |l ctx Δ actuals k d args tel U hd hk strip len rel typed child
    |l ctx Δ na0 A0 src na s r A B b mode nr cod sub ih
    |l ctx Δ src na sA sB U V b x a rest T lr ar eq arg sub ih
    |l ctx Δ j args i src na s r U V f a A B mode nr idx _ ia _ ihf
    |l ctx Δ j args i src a na s A b B idx sub ih meth
    |l ctx Δ ci0 p0 src bs0 j a c strict ci p bs cs left right A atc key ui pp sub rel meta arms ih];
    intros root R E shape sat tail scope.
  - eapply ty_change; [exact (ih root R E shape sat tail scope)|exact (interp_nl_eq _ _ _ _ _ names_eq)].
  - apply ty_const. exact (entry_mem Σ g Γ mf hp v γ hv hγ data Δ t A E leaf shape sat tail).
  - apply ty_const. rw mode. exact (argument_mem Δ E t A shape sat tail var).
  - eapply ty_change.
    + eapply ty_recur; [exact hd|exact hk|exact strip|exact len|exact rel| |].
      * exact (spine_sat Δ E args tel typed shape sat tail).
      * destruct child as [us [child same]].
        exact (transp2S (R (target k))
          (trans (interp_nl_list g v E _ _ same) (actual_indices E _ args k len tail))
          (eval_call g v γ E _ args (tRel 0) _ len tail) (scope _ _ _ true child)).
    + unfold fconcl. cbn. rw (strip_prods_concl _ _ _ _ strip).
      exact (sym (eval_call g v γ E _ args U _ len tail)).
  - cbn [interp]. rw nr.
    assert (ext : outer_assumption (vass na s A :: Δ)).
    { destruct shape as [older [d [eq ass]]]. exists (vass na s A :: older), d.
      split; [now rw eq|exact ass]. }
    apply ty_lambda; [exact mode|exact nr|].
    + intros x hx. exact (ih root R (scons x E) ext (mkAndS sat hx) tail
        (shifted_sound _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ h => h)
          (fun t => interp_lift0 g v 1 t (scons x E)) scope)).
  - eapply ty_beta; [exact lr|exact ar|exact eq| |exact (ih root R E shape sat tail scope)].
    exact (argument_mem Δ E x U shape sat tail arg).
  - eapply ty_apply; [exact mode|exact nr|exact idx|exact (ia root R E shape sat tail scope)|
      exact (ihf root R E shape sat tail scope)|].
    intros x hx h hh. cbn [interp] in hh. rw nr in hh.
    refine (transpS (fun z => app h x ∈ z) (interp_lift0 g v 1 B (scons x E)) _).
    exact (InformativeProducts.app_in_pi _ _ _ _ hh hx).
  - exact (checked_method Σ g Γ mf hp v γ hv hγ ds defs md u n nest m family params major data
      root R ctx E j args i src a na s Δ A b B idx (ih root R E shape sat tail scope)
      meth shape sat tail).
  - refine (ty_case ds defs g md u v n nest γ mf m family params major data root R ctx E
      ci0 p0 src bs0 j (map (interp g v E) a) c ci p bs left right _ rel _ _ _).
    + intros id k cd hi hk. destruct (meta _ _ _ hi hk) as [nr [hl [hr [ls [lb _]]]]].
      split; [intros _; congruence|]. split; [exact hl|]. split; [exact hr|congruence].
    + intros id k cd pv iv children hi hk np vs fit eq ex.
      destruct (meta _ _ _ hi hk) as [nr [hl [hr [ls [lb [lc closed]]]]]].
      assert (pars : branch_values g v p E ≡ pv).
      { unfold branch_values. refine (trans (interp_nl_list g v E _ _ pp) _). rw -firstn_map.
        refine (trans (fequal (firstn md.(ind_npars)) eq) _).
        now rw (firstn_app_left _ _ _ (eq_sym np)). }
      rw lb key ui.
      set (F := branch_env_at g kn u v j k cd p E (interp g v E c)).
      eapply ty_change.
      * apply (ih id k cd hi hk root _ F).
        -- destruct shape as [base [d [e h]]]. rw e app_assoc. eexists. exists d. now split.
        -- apply sat_ass_app_intro.
           ++ exact (branch_sat_at g good kn md u v names param_closed branch_law
               j id k cd p E pv iv children _ cs (map decl_name (right k).(bcontext)) hi hk nr ui ltac:(now rw length_map lb) closed sub pars fit ex lc).
           ++ rw lc. refine (sat_ass_ext g v Δ E _ _ sat).
              intro z. unfold F, branch_env_at. now rw ctx_env_after.
        -- intro z. rw length_app lc -Nat.add_assoc. unfold F, branch_env_at.
           rw ctx_env_after. apply tail.
        -- apply under_sound; [exact scope|].
           exact (branch_labels g good kn md u v n nest names param_closed branch_law
             R _ _ _ j id k cd p E pv iv children _ cs hi hk nr sub pars fit ex).
      * refine (trans (interp_lift0 _ _ _ _ _) _). apply interp_ext. intro z.
        unfold F, branch_env_at. now rw ctx_env_after.
    + specialize (scope _ _ _ _ atc). destruct strict; [left|right]; exact scope.
Qed.


(** The major is the newest declaration of the stripped telescope.
    All preceding arguments, including indices and nonuniform parameters,
    remain in scope. No two members need share a telescope or a motive. *)
Definition signature k := exists na s ts Δ U,
  FixShape.strip_prods (m k) (fdty mf k) =
    Some (vass na s (tInd (mkInd kn (target k)) u ts) :: Δ, U) /\
  indices k = map (lift0 1) ts.

Definition root_labels (k : nat) : labels :=
  fun i a x strict => i = target k /\ a = indices k /\ x = tRel 0 /\ strict = false.

Definition checked_block (inner : nat -> term) :=
  forall k d src Δ U, nth_error defs k = Some d ->
    peel (S d.(B.rarg)) d.(B.dbody) = Some src ->
    FixShape.strip_prods (m k) (fdty mf k) = Some (Δ,U) ->
    checked (root_labels k) (inputs d) Δ src (inner k) U.

Context (sigs : forall k, k < #|mf| -> signature k)
  (len : #|defs| = #|mf|)
  (arity : forall k d, nth_error defs k = Some d -> m k = S d.(B.rarg)).

Lemma telescope k : k < #|mf| ->
  exists Δ U, FixShape.strip_prods (m k) (fdty mf k) = Some (Δ,U).
Proof. intro hk. destruct (sigs k hk) as [na [s [ts [Δ [U [h _]]]]]]. eauto. Qed.

Lemma major_member k e :
  k < #|mf| -> proof_domain g v γ mf m k e ->
  major (k,e) ∈ g.(g_ind) (mkInd kn (target k)) u v (params (k,e)).
Proof.
  intros hk dom. destruct (sigs k hk) as [na [s [ts [Δ [U [strip hi]]]]]].
  have sat := strip_prods_sat g v _ _ _ _ _ _ strip dom.
  unfold params, node_env. cbn. rw hi map_map.
  refine (transpS (fun l => major (k,e) ∈ g.(g_ind) (mkInd kn (target k)) u v l) _
    (sndS sat)).
  clear sat strip hi. induction ts as [|a ts ih]; [reflexivity|].
  exact (fequal2 (@cons ZFSet) (sym (interp_lift0 g v 1 a _)) ih).
Qed.

Lemma checked_recursors inner :
  checked_block inner -> typed_recursors ds defs g md u v n nest γ mf m family params major data inner.
Proof.
  intros syntax k d src Δ U hd peel' strip e sat.
  refine (checked_open _ _ _ _ _ _ (syntax k d src Δ U hd peel' strip) (k,e) _ _ _ sat _ _).
  - have hlen := strip_prods_length _ _ _ _ strip.
    have ass := strip_prods_ass _ _ _ _ strip.
    rw (arity _ _ hd) in hlen. clear sat strip.
    destruct Δ as [|a rest] using rev_ind; [discriminate|].
    exists rest, a. split; [reflexivity|]. apply (proj1 (Forall_forall _ _) ass a).
    apply in_or_app. right. now left.
  - rw (strip_prods_length _ _ _ _ strip). apply tenvn_shift.
  - intros i a x strict [-> [-> [-> ->]]]. split; reflexivity.
Qed.

Section Decision.
Context (outer : nat) (accepted : DirectList.guard outer ds defs = true).

Theorem dependent_alignment inner :
  checked_block inner ->
  (if data then
    (forall k, k < #|mf| -> FixShape.relprods (m k) (fdty mf k)) ->
    block_alignment ds defs g kn md u v n nest γ mf m family params major inner
   else proof_alignment ds defs g kn md u v n nest γ mf m family params major).
Proof.
  intro syntax. have typed := checked_recursors inner syntax.
  destruct data.
  - intro rel. exact (derive_block_alignment ds defs g kn md u v n nest γ mf m family params major
      outer accepted len arity telescope inner rel typed).
  - exact (derive_proof_alignment ds defs g kn md u v n nest γ mf m family params major
      outer accepted len arity telescope inner typed).
Qed.

Theorem dependent_certificate inner :
  checked_block inner ->
  (forall k, k < #|mf| -> FixShape.strip_lambdas (m k) (fdbody mf k) = Some (inner k)) ->
  (forall k, k < #|mf| -> if data then FixShape.relprods (m k) (fdty mf k)
                         else FixShape.proprods (m k) (fdty mf k)) ->
  branch_certificate g v γ mf kn md u n nest m family params major.
Proof.
  intros syntax strip prods. have h := dependent_alignment inner syntax.
  destruct data.
  - refine (data_branches _ _ _ _ _ _ _ _ _ _ _ _ _ inner _ prods strip _).
    + intros [k e] node. destruct (fnodes_inv _ _ _ _ _ _ node) as [hk [mem]].
      exact (major_member k e hk (dsetn_dsetp _ _ _ _ _ _ mem)).
    + exact (guarded_branches outer ds defs g kn md u v n nest γ mf m family params major inner
        len accepted (h prods)).
  - refine (proof_branches _ _ _ _ _ _ _ _ _ _ _ _ _ major_member _ _).
    + intros k hk. split; [|exact (prods _ hk)].
      destruct (nth_error defs k) as [d|] eqn:hd.
      * rw (arity k d hd). lia.
      * apply nth_error_None in hd. lia.
    + exact (guarded_proofs outer ds defs g kn md u v n nest γ mf m family params major
        len accepted h).
Qed.
End Decision.

Theorem lean_dependent_block check_univs decl check_retro ctx originals inner :
  defs = LeanGuard.block originals ->
  @template_recursive_guard lean_template_guard check_univs decl check_retro ds false ctx originals = true ->
  (negb (template_structural_fix_guard ds defs) || DirectList.guard #|ctx| ds defs) = true ->
  checked_block inner ->
  (forall k, k < #|mf| -> FixShape.strip_lambdas (m k) (fdbody mf k) = Some (inner k)) ->
  (forall k, k < #|mf| -> if data then FixShape.relprods (m k) (fdty mf k)
                         else FixShape.proprods (m k) (fdty mf k)) ->
  (forall P, rec_step_nested g kn md u v nest P ->
      forall j a x, x ∈ g.(g_ind) (mkInd kn j) u v a -> P j a x) ->
  nested_block g v γ mf.
Proof.
  intros eq ok nonstruct syntax strip prods ind.
  refine (nested_at g v γ mf kn md u n nest m family params major ind _).
  refine (dependent_certificate #|ctx| _ inner syntax strip prods).
  apply orb_true_iff in nonstruct as [nonstruct|scanned]; [|exact scanned].
  apply negb_true_iff in nonstruct. rw eq. rw eq in nonstruct.
  exact (lean_nested_scan check_univs decl check_retro ds ctx originals ok nonstruct).
Qed.
End Derivation.

End ModelDependentAlignmentF.

Module ModelDependentAlignment (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelGlobal.ModelGlobal Z C.
Include ModelDependentAlignmentF Z C.
End ModelDependentAlignment.
