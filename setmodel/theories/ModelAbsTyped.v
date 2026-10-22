(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICFixShape
  PCUICCases PCUICCtxInst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelFix ModelFixOk ModelAbsSyntax.

(** * Replacing recursive calls, semantically, relative to typing

    [ModelFix.abstract_sem] replaces every call by its induction hypothesis
    at every assignment of the variables.  For a recursive family of
    propositions the two differ at arguments outside their domains, so the
    replacement is only sound where the arguments are typed.  This file
    states the typed replacement property [PabsT0] and the facts its proof
    needs. *)

Module ModelAbsTyped (Import Z : IZFU).
Include ModelFixOk.ModelFixOk Z.
Import L.

Set Default Goal Selector "!".

(** ** The model ignores the annotations [erase] forgets *)

Lemma interp_erase_box g v t : Box (forall γ, interp g v γ (erase t) ≡ interp g v γ t).
Proof.
  induction t using term_forall_list_ind; constructor; intros γ; cbn [erase]; try reflexivity.
  - (* tProd *)
    destruct IHt1 as [IHt1], IHt2 as [IHt2]. cbn [interp].
    destruct Sort.is_propositional.
    + apply propPi_ext; [exact (IHt1 γ)|intros a _; apply IHt2].
    + apply setPi_ext; [exact (IHt1 γ)|intros a _; apply IHt2].
  - (* tLambda *)
    destruct IHt1 as [IHt1], IHt3 as [IHt3]. cbn [interp].
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [exact (IHt1 γ)|intros a _; apply IHt3].
  - (* tLetIn *)
    destruct IHt1 as [IHt1], IHt3 as [IHt3]. cbn [interp].
    refine (trans (IHt3 _) _). apply interp_ext. intros [|i]; [exact (IHt1 γ)|reflexivity].
  - (* tApp *)
    destruct IHt3 as [IHt3], IHt4 as [IHt4]. cbn [interp]. rw erase_sort_propositional.
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 γ) (IHt4 γ)).
  - (* tInd *)
    cbn [interp]. apply fequal. rw map_map. apply map_eqS. eapply All_impl; [exact X|].
    intros a [h]. constructor. exact (h γ).
  - (* tConstruct *)
    cbn [interp]. apply fequal. rw map_map. apply map_eqS. eapply All_impl; [exact X|].
    intros a [h]. constructor. exact (h γ).
  - (* tCase *)
    destruct X as [hpars _]. destruct IHt as [IHt].
    rw !interp_tCase. cbn [map_predicate psort]. destruct Sort.is_propositional; [reflexivity|].
    refine (trans (case_val_args _ _ _ _ _ _ _ _ _ _ _ _) _).
    + rw map_map. apply map_eqS. eapply All_impl; [exact hpars|]. intros a [h]. constructor. exact (h γ).
    + exact (IHt γ).
    + unfold case_val. apply fequal. rw /map_branches mapi_map. apply mapi_eqS.
      eapply All_impl; [exact X0|]. intros br [_ [h]]. constructor. intros k. apply h.
  - (* tProj *)
    destruct IHt as [IHt]. cbn [interp].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth (proj_arg s) (psnd x)) (IHt γ)).
  - (* tFix *)
    rw !interp_tFix /fix_tys /fix_bods !length_map !map_map. apply fix_val_ext.
    + apply map_eqS. eapply All_impl; [exact X|]. intros d [[h] _]. constructor. exact (h γ).
    + apply nth_map_fun_ext. eapply All_impl; [exact X|]. intros d [_ [h]]. constructor.
      intros vals. apply h.
Qed.

Lemma interp_erase g v γ t : interp g v γ (erase t) ≡ interp g v γ t.
Proof. destruct (interp_erase_box g v t) as [h]. apply h. Qed.

(** ** Replacing no call is sound everywhere *)

Lemma abstract_nocall_sem g v nloc nfix nih BaseRel
  (hbase_ext : forall Bo Ba Bo' Ba', (forall i, Bo i ≡ Bo' i) -> (forall i, Ba i ≡ Ba' i) ->
    BaseRel Bo Ba -> BaseRel Bo' Ba')
  (hbase_loc : forall Bo Ba, BaseRel Bo Ba -> forall i, i < nloc -> Ba (nih + i) ≡ Bo i)
  (hbase_out : forall Bo Ba, BaseRel Bo Ba -> forall i, nloc + nfix <= i -> Ba (i - nfix + nih) ≡ Bo i)
  k stk t r Eo Ea so :
  FixShape.abstract nloc nfix nih FixShape.no_call k stk t = Some r -> AgreeE BaseRel k Eo Ea ->
  StkRel g v Eo Ea so stk -> interp g v Ea r ≡ interp g v Eo (mkApps t so).
Proof.
  destruct (abstract_sem g v nloc nfix nih FixShape.no_call BaseRel hbase_ext hbase_loc hbase_out
              (fun _ _ _ _ _ _ _ e => ltac:(discriminate e)) t) as [h].
  exact (h k stk r Eo Ea so).
Qed.

(** ** Application spines and the domains of their arguments *)

Fixpoint spine_annots (t : term) : list app_annot :=
  match t with
  | tApp na sA sB A B f a => spine_annots f ++ [mk_app_annot na sA sB A B a]
  | _ => []
  end.

Lemma spine_annots_mkApps h l : spine_annots (mkApps h l) = spine_annots h ++ l.
Proof.
  induction l as [|a l IH] in h |- *; cbn; [rw app_nil_r //|]. rw IH /= -app_assoc //.
Qed.

Lemma spine_annots_noapp h : isApp h = false -> spine_annots h = [].
Proof. destruct h; intros hh; cbn in *; try reflexivity. discriminate hh. Qed.

(** Every argument is in the domain its node is annotated with. *)
Fixpoint ArgsIn g v (E : nat -> ZFSet) (l : list app_annot) : SProp :=
  match l with
  | [] => TrueS
  | a :: l => (interp g v E a.(aa_arg) ∈ interp g v E a.(aa_dom)) ∧ ArgsIn g v E l
  end.

Lemma ArgsIn_app g v E l l' : ArgsIn g v E (l ++ l') ↔ ArgsIn g v E l ∧ ArgsIn g v E l'.
Proof.
  induction l as [|a l IH]; cbn.
  - split; [intros h; split; [exact ttS|exact h]|intros [_ h]; exact h].
  - split.
    + intros [h1 h2]. destruct (fstS IH h2) as [h3 h4]. split; [split; assumption|exact h4].
    + intros [[h1 h2] h3]. split; [exact h1|exact (sndS IH (mkAndS h2 h3))].
Qed.

Lemma dsetn_env g v m t γ γ' e : (forall i, γ i ≡ γ' i) -> e ∈ dsetn g v m t γ -> e ∈ dsetn g v m t γ'.
Proof.
  induction m as [|m IH] in t, γ, γ', e |- *; intros hγ he; [exact he|].
  destruct t; try (cbn in he; destruct (ZFinempty _ he)).
  destruct (Sort.is_propositional sB) eqn:hs; [cbn in he; rw hs in he; destruct (ZFinempty _ he)|].
  destruct (fstS (in_dsetn_prod _ _ _ _ _ _ _ _ _ _ hs) he) as [a [ha [e' [he' ee]]]].
  refine (transpS (fun x => x ∈ _) (sym ee) _).
  apply pair_in_dsetn; [exact hs|exact (transpS (fun X => a ∈ X) (interp_ext _ _ _ _ _ hγ) ha)|].
  refine (IH _ _ _ _ _ he'). intros [|i]; [reflexivity|apply hγ].
Qed.

(** The arguments of a spine along a telescope of assumptions, each in its
    annotated domain, form a tuple of the products of the telescope. *)
Lemma spine_ArgsIn_dsetn_tel g v Δt s T σ args E :
  Forall (fun d => d.(decl_body) = None) Δt -> #|args| = #|Δt| -> Sort.is_propositional s = false ->
  ArgsIn g v E (app_spine_tel Δt s T σ args) ->
  tup (map (interp g v E) args) ∈
    dsetn g v #|Δt| (it_mkProd_or_LetIn (List.rev Δt) s T) (ctx_env #|σ| (map (interp g v E) σ) E).
Proof.
  induction Δt as [|d Δt IH] in σ, args |- *; intros hd hl hs hin; destruct args as [|a args];
    cbn in hl; try discriminate; [cbn; apply inSetSingl; reflexivity|].
  inversion hd as [|? ? hb hd']; subst. cbn in hin. rw hb in hin. cbn in hin. destruct hin as [ha hin].
  have e : forall s0 t0, it_mkProd_or_LetIn [d] s0 t0 = tProd d.(decl_name) d.(decl_sort) s0 d.(decl_type) t0
    by (intros; rw /it_mkProd_or_LetIn /= /mkProd_or_LetIn hb //).
  cbn [List.rev length map tup]. rw it_mkProd_or_LetIn_app e.
  apply pair_in_dsetn.
  - rw it_sort_of_prod_propositional. exact hs.
  - exact (transpS (fun X => _ ∈ X) (interp_subst_list _ _ _ _ _) ha).
  - refine (dsetn_env _ _ _ _ _ _ _ _ (IH (a :: σ) args hd' ltac:(lia) hs hin)).
    intros [|i]; cbn; unfold ctx_env; cbn; [reflexivity|].
    destruct (Nat.ltb_spec i #|σ|); destruct (Nat.ltb_spec (S i) (S #|σ|)); try lia; [reflexivity|].
    reflexivity.
Qed.

Lemma spine_ArgsIn_dsetn g v Δ s T args E :
  Forall (fun d => d.(decl_body) = None) Δ -> #|args| = #|Δ| -> Sort.is_propositional s = false ->
  ArgsIn g v E (app_spine Δ s T args) ->
  tup (map (interp g v E) args) ∈ dsetn g v #|Δ| (it_mkProd_or_LetIn Δ s T) E.
Proof.
  intros hd hl hs hin. unfold app_spine in hin.
  have h := spine_ArgsIn_dsetn_tel g v (List.rev Δ) s T [] args E (Forall_rev hd)
              ltac:(rw List.length_rev; exact hl) hs hin.
  rw List.rev_involutive List.length_rev in h. refine (dsetn_env _ _ _ _ _ _ _ _ h).
  intros i. unfold ctx_env. cbn. rw Nat.sub_0_r. reflexivity.
Qed.

(** ** Blocks of fixpoints whose bodies agree on the solutions' types *)

Lemma fix_sol_ext_typed n tys tys' bods bods' l :
  tys ≡ tys' ->
  (forall l, #|l| ≡ n -> (forall k, k < n -> nth k l ∅ ∈ nth k tys ∅) ->
     forall k, k < n -> nth k bods (fun _ => ∅) (List.rev l) ≡ nth k bods' (fun _ => ∅) (List.rev l)) ->
  fix_sol n tys bods l -> fix_sol n tys' bods' l.
Proof.
  intros et eb [hl h]. split; [exact hl|].
  assert (hin : forall k, k < n -> nth k l ∅ ∈ nth k tys ∅) by (intros k hk; exact (fstS (h k hk))).
  intros k hk. destruct (h k hk) as [h1 h2]. split.
  - exact (transpS (fun t => nth k l ∅ ∈ nth k t ∅) et h1).
  - exact (trans h2 (eb l hl hin k hk)).
Qed.

Lemma fix_val_ext_typed n tys tys' bods bods' idx :
  tys ≡ tys' ->
  (forall l, #|l| ≡ n -> (forall k, k < n -> nth k l ∅ ∈ nth k tys ∅) ->
     forall k, k < n -> nth k bods (fun _ => ∅) (List.rev l) ≡ nth k bods' (fun _ => ∅) (List.rev l)) ->
  fix_val n tys bods idx ≡ fix_val n tys' bods' idx.
Proof.
  intros et eb.
  assert (eb' : forall l, #|l| ≡ n -> (forall k, k < n -> nth k l ∅ ∈ nth k tys' ∅) ->
     forall k, k < n -> nth k bods' (fun _ => ∅) (List.rev l) ≡ nth k bods (fun _ => ∅) (List.rev l)).
  { intros l hl hin k hk. apply sym. apply (eb l hl); [|exact hk].
    intros j hj. exact (transpS (fun t => nth j l ∅ ∈ nth j t ∅) (sym et) (hin j hj)). }
  assert (hu : forall l, uniqueS (fix_sol n tys bods) l -> uniqueS (fix_sol n tys' bods') l).
  { intros l [h1 h2]. split; [exact (fix_sol_ext_typed _ _ _ _ _ _ et eb h1)|].
    intros l' h'. apply h2. exact (fix_sol_ext_typed _ _ _ _ _ _ (sym et) eb' h'). }
  assert (hu' : forall l, uniqueS (fix_sol n tys' bods') l -> uniqueS (fix_sol n tys bods) l).
  { intros l [h1 h2]. split; [exact (fix_sol_ext_typed _ _ _ _ _ _ (sym et) eb' h1)|].
    intros l' h'. apply h2. exact (fix_sol_ext_typed _ _ _ _ _ _ et eb h'). }
  destruct et. unfold fix_val. apply fequal. apply ZFext.
  - intros y hy. apply ZFincomp in hy. destruct hy as [hy [l [h e]]].
    apply ZFincomp. split; [exact hy|]. exists l. split; [exact (hu l h)|exact e].
  - intros y hy. apply ZFincomp in hy. destruct hy as [hy [l [h e]]].
    apply ZFincomp. split; [exact hy|]. exists l. split; [exact (hu' l h)|exact e].
Qed.

(** ** A match only reads the branch its scrutinee selects *)

Lemma select_ext (cs cs' : list (SProp * ZFSet)) :
  All2 (fun c c' => (c.1 = c'.1) × Box (c.1 -> c.2 ≡ c'.2)) cs cs' -> select cs ≡ select cs'.
Proof.
  induction 1 as [|[P x] [P' x'] cs cs' [e [h]] _ IH]; [reflexivity|]. cbn in e, h |- *. subst P'.
  apply ZFext.
  - intros y hy. apply inSetUnion in hy. apply inSetUnion. destruct hy as [hy|hy].
    + left. apply ZFincomp in hy. destruct hy as [hy hP]. apply ZFincomp. split; [|exact hP].
      apply inSetSingl. apply inSetSingl in hy. exact (trans hy (h hP)).
    + right. exact (transpS (fun X => y ∈ X) IH hy).
  - intros y hy. apply inSetUnion in hy. apply inSetUnion. destruct hy as [hy|hy].
    + left. apply ZFincomp in hy. destruct hy as [hy hP]. apply ZFincomp. split; [|exact hP].
      apply inSetSingl. apply inSetSingl in hy. exact (trans hy (sym (h hP))).
    + right. exact (transpS (fun X => y ∈ X) (sym IH) hy).
Qed.

Lemma mapi_rec_guards_All2 cv vals vals' n :
  #|vals| = #|vals'| -> (forall k, ctor_guard (n + k) cv -> nth k vals ∅ ≡ nth k vals' ∅) ->
  All2 (fun c c' => (c.1 = c'.1) × Box (c.1 -> c.2 ≡ c'.2))
    (mapi_rec (fun k x => (ctor_guard k cv, x)) vals n) (mapi_rec (fun k x => (ctor_guard k cv, x)) vals' n).
Proof.
  induction vals as [|a vals IH] in vals', n |- *; destruct vals' as [|b vals']; cbn; intros hl h;
    try discriminate; constructor.
  - cbn. split; [reflexivity|]. constructor. intros hg. apply (h 0). rw Nat.add_0_r. exact hg.
  - apply IH; [lia|]. intros k hk. apply (h (S k)). rw Nat.add_succ_r. exact hk.
Qed.

Lemma case_sel_sel cv vals vals' :
  #|vals| = #|vals'| -> (forall k, ctor_guard k cv -> nth k vals ∅ ≡ nth k vals' ∅) ->
  case_sel cv vals ≡ case_sel cv vals'.
Proof.
  intros hl h. unfold case_sel, choose, mapi. apply fequal. apply select_ext.
  apply mapi_rec_guards_All2; [exact hl|exact h].
Qed.

(** ** Peeling the outermost binder of an abstraction *)

Lemma it_mkLambda_or_LetIn_snoc_inv Δ d T s t :
  let Ts := it_type_of_lambda_or_LetIn Δ (T, s) in
  ((d.(decl_body) = None) ×
   (it_mkLambda_or_LetIn (Δ ++ [d]) T s t =
    tLambda d.(decl_name) d.(decl_sort) Ts.2 d.(decl_type) Ts.1 (it_mkLambda_or_LetIn Δ T s t))) +
  (∑ b, (d.(decl_body) = Some b) ×
   (it_mkLambda_or_LetIn (Δ ++ [d]) T s t =
    tLetIn d.(decl_name) d.(decl_sort) b d.(decl_type) (it_mkLambda_or_LetIn Δ T s t) Ts.1)).
Proof.
  cbn zeta. rw it_mkLambda_or_LetIn_app.
  destruct (decl_body d) as [b|] eqn:hb; [right; exists b|left]; (split; [reflexivity|]);
    rw /it_mkLambda_or_LetIn /= /mkLambda_or_LetIn hb //.
Qed.

(** ** Arguments related one by one *)

Lemma stkrel_of g v nloc nfix nih call k Eo Ea so sa :
  All2 (annot_abs nloc nfix nih call k) so sa ->
  (forall p ao aa, nth_error so p = Some ao -> nth_error sa p = Some aa ->
     interp g v Ea aa.(aa_arg) ≡ interp g v Eo ao.(aa_arg)) ->
  StkRel g v Eo Ea so sa.
Proof.
  intros hl. unfold StkRel. induction hl as [|ao aa so sa hab _ IH]; intros h; constructor.
  - split; [exact (eq_sym (proj1 (proj2 (proj2 hab))))|constructor; exact (h 0 ao aa eq_refl eq_refl)].
  - apply IH. intros p ao' aa' h1 h2. exact (h (S p) ao' aa' h1 h2).
Qed.

(** ** The induction hypotheses of a branch, syntactically

    Their telescopes are assumptions, and their indices do not mention the
    [m + 1 + q] variables between the type of the recursive argument at
    position [m] and the [q]-th hypothesis. *)
Definition ihs_ok (ihs : list FixShape.ih_entry) : Prop :=
  forall q e, nth_error ihs q = Some e ->
    Forall (fun d => d.(decl_body) = None) e.(FixShape.ih_tele) /\
    exists xs, e.(FixShape.ih_idx) = map (lift (e.(FixShape.ih_pos) + 1 + q) #|e.(FixShape.ih_tele)|) xs.

Lemma ih_entries_ok kn npars shapes nidx nB dctx brctx ihs :
  FixShape.ih_entries kn npars shapes nidx nB dctx brctx = Some ihs -> ihs_ok ihs.
Proof.
  intros h q e hq.
  destruct (ih_entries_spec _ _ _ _ _ _ _ _ h q e hq)
    as [m dd decl Δd ind0 u0 args0 s0 Δ i' u' args' sI k' sh hdd hdecl hass hdec hkn hstrip hsh hshi hnargs ->].
  cbn. split.
  - apply lift_context_assumptions. exact (strip_prods_ass _ _ _ _ (strip_prods_s_strip _ _ _ _ _ _ hstrip)).
  - exists (skipn npars args'). rw lift_context_length //.
Qed.

(** ** The typed replacement property *)

Section AbsTyped.
  Context {cf : checker_flags} (Σ : global_env_ext) (g : genv).

  (** The replacement property of a term [t'] typed in [Γ']: for every
      configuration of [abstract] whose calls denote what they replace at
      arguments in their domains, every preimage of [t'] denotes what [t']
      denotes, at every assignment that satisfies [Γ']. *)
  (** The hypotheses on a configuration of [abstract]: the base relation
      relates the variables kept, and a call denotes what it replaces, given
      that the arguments of its replacement are in their domains and denote
      what their preimages do. *)
  Definition AbsHyps v nloc nfix nih (call : nat -> nat -> list app_annot -> option term)
      (BaseRel : (nat -> ZFSet) -> (nat -> ZFSet) -> SProp) : SProp :=
    (forall Bo Ba Bo' Ba', (forall i, Bo i ≡ Bo' i) -> (forall i, Ba i ≡ Ba' i) ->
       BaseRel Bo Ba -> BaseRel Bo' Ba') ∧
    (forall Bo Ba, BaseRel Bo Ba -> forall i, i < nloc -> Ba (nih + i) ≡ Bo i) ∧
    (forall Bo Ba, BaseRel Bo Ba -> forall i, nloc + nfix <= i -> Ba (i - nfix + nih) ≡ Bo i) ∧
    (forall k k' stk r so Eo Ea, call k k' stk = Some r ->
       All2 (annot_abs nloc nfix nih call k) so stk -> AgreeE BaseRel k Eo Ea ->
       ArgsIn g v Ea (spine_annots r) ->
       All (fun a => Box (forall b, FixShape.abstract nloc nfix nih call k [] b = Some a.(aa_arg) ->
                            interp g v Ea a.(aa_arg) ≡ interp g v Eo b)) (spine_annots r) ->
       interp g v Ea r ≡ interp g v Eo (mkApps (tRel (k + nloc + nfix - 1 - k')) so)).

  (** The replacement property of a term [t'] typed in [Γ']: for every
      configuration of [abstract] with these hypotheses, every preimage of
      [t'] denotes what [t'] denotes, at every assignment that satisfies
      [Γ']. *)
  Definition PabsT0 (Γ' : context) (t' : term) : Type :=
    Box (forall v, satisfies v (global_ext_constraints Σ) ->
      forall (nloc nfix nih : nat) (call : nat -> nat -> list app_annot -> option term)
        (BaseRel : (nat -> ZFSet) -> (nat -> ZFSet) -> SProp) (n1 : nat -> nat),
      AbsHyps v nloc nfix nih call BaseRel -> CallSyn nloc nfix nih call n1 ->
      forall k body Eo Ea, FixShape.abstract nloc nfix nih call k [] body = Some t' ->
        AgreeE BaseRel k Eo Ea -> sat_ctx g v Ea Γ' -> interp g v Ea t' ≡ interp g v Eo body).

  (** The property survives peeling a prefix of abstractions: obligations are
      typed as their closures [ob_lambda]. *)
  Definition PabsT (Γ : context) (t : term) : Type :=
    forall Δ T s t0, t = it_mkLambda_or_LetIn Δ T s t0 -> PabsT0 (Γ ,,, Δ) t0.

  (** Every argument of the application spine of [t] is typed at its
      annotated domain and has the property. *)
  Definition PArgs (Γ : context) (t : term) : Type :=
    All (fun a => Pty Σ g Γ a.(aa_arg) a.(aa_dom) × PabsT0 Γ a.(aa_arg)) (spine_annots t).

  Definition PtyX (Γ : context) (t T : term) : Type := Pty Σ g Γ t T × PabsT Γ t × PArgs Γ t.
  (** *** The rules whose conclusion is not an application *)

  Ltac pabs_intro :=
    constructor; intros v hv nloc nfix nih call BaseRel n1 hh hcs k body Eo Ea e ha hsat.

  Ltac pabs_atom :=
    match goal with e : FixShape.abstract _ _ _ _ _ _ ?body = Some _, hcs : CallSyn _ _ _ _ _ |- _ =>
      let hp := fresh "hp" in let htag := fresh "htag" in
      destruct (abs_atom _ _ _ _ _ _ _ _ hcs e eq_refl ltac:(discriminate)) as [hp htag];
      destruct body; try discriminate htag; cbn [FixShape.abstract] in e; obinds e;
      injection e; intros; subst
    end.

  Lemma pabs_rel Γ n : PabsT0 Γ (tRel n).
  Proof.
    pabs_intro.
    destruct (abstract_spine _ _ _ _ _ _ _ _ e) as [[h [args [h' [args' [et [hp [eh [hl er]]]]]]]]|
                                                  [i [args [args' [et [hf [hl ec]]]]]]].
    - rw app_nil_r in er.
      have ha' : args' = [] by (apply (mkApps_nil_of_noapp h'); rw -er //).
      subst args'. inversion hl. subst args body. cbn [mkApps] in er |- *. subst h'.
      destruct (abstract_plain_rel _ _ _ _ _ _ _ hp eh) as [i [-> [hf ev]]].
      destruct hh as [_ [hloc [hout _]]].
      rw -ev. exact (agree_var g v nloc nfix nih BaseRel hloc hout k Eo Ea i ha hf).
    - subst body. rw app_nil_r in ec. destruct hh as [_ [_ [_ hsite]]].
      refine (trans (hsite _ _ _ _ _ _ _ ec hl ha ttS (All_nil)) _).
      have hi : k + nloc + nfix - 1 - (k + nloc + nfix - 1 - i) = i.
      { move: hf. rw /is_fixvar. move/andP => [/Nat.leb_le h1 /Nat.ltb_lt h2]. lia. }
      rw hi. reflexivity.
  Qed.

  Lemma pabs_sort Γ s : PabsT0 Γ (tSort s).
  Proof. pabs_intro. pabs_atom. reflexivity. Qed.

  Lemma pabs_const Γ c u : PabsT0 Γ (tConst c u).
  Proof. pabs_intro. pabs_atom. reflexivity. Qed.

  Lemma pabs_prim Γ p : PabsT0 Γ (tPrim p).
  Proof. pabs_intro. pabs_atom. reflexivity. Qed.

  Lemma pabs_cofix Γ mfix idx : PabsT0 Γ (tCoFix mfix idx).
  Proof. pabs_intro. pabs_atom. reflexivity. Qed.

  Lemma sat_ctx_vass v γ Γ na s A a : sat_ctx g v γ Γ -> a ∈ interp g v γ A ->
    sat_ctx g v (scons a γ) (Γ ,, vass na s A).
  Proof. intros h ha. split; [exact h|split; [exact ha|exact ttS]]. Qed.

  Lemma sat_ctx_vdef v γ Γ na s b B : sat_ctx g v γ Γ -> interp g v γ b ∈ interp g v γ B ->
    sat_ctx g v (scons (interp g v γ b) γ) (Γ ,, vdef na s b B).
  Proof. intros h hb. split; [exact h|split; [exact hb|reflexivity]]. Qed.

  Lemma pabs_prod Γ na sA sB A B : PabsT0 Γ A -> PabsT0 (Γ ,, vass na sA A) B ->
    PabsT0 Γ (tProd na sA sB A B).
  Proof.
    intros [hA] [hB]. pabs_intro. pabs_atom.
    have eA := hA v hv nloc nfix nih call BaseRel n1 hh hcs k _ Eo Ea eo ha hsat.
    assert (eB : ∀ a ∈ interp g v Ea A, interp g v (scons a Ea) B ≡ interp g v (scons a Eo) body2).
    { intros a hin. exact (hB v hv nloc nfix nih call BaseRel n1 hh hcs (S k) _ _ _ eo0
                             (agree_up _ _ _ _ a a (eqS_refl a) ha) (sat_ctx_vass _ _ _ _ _ _ _ hsat hin)). }
    cbn [interp]. destruct Sort.is_propositional.
    - apply propPi_ext; [exact eA|exact eB].
    - apply setPi_ext; [exact eA|exact eB].
  Qed.

  Lemma pabs_lambda Γ na sA sB A B b : PabsT0 Γ A -> PabsT0 (Γ ,, vass na sA A) b ->
    PabsT0 Γ (tLambda na sA sB A B b).
  Proof.
    intros [hA] [hb]. pabs_intro. pabs_atom.
    cbn [interp]. destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext.
    - exact (hA v hv nloc nfix nih call BaseRel n1 hh hcs k _ Eo Ea eo ha hsat).
    - intros a hin. exact (hb v hv nloc nfix nih call BaseRel n1 hh hcs (S k) _ _ _ eo1
                             (agree_up _ _ _ _ a a (eqS_refl a) ha) (sat_ctx_vass _ _ _ _ _ _ _ hsat hin)).
  Qed.

  Lemma pabs_letin Γ na s b B t T : Pty Σ g Γ b B -> PabsT0 Γ b -> PabsT0 (Γ ,, vdef na s b B) t ->
    PabsT0 Γ (tLetIn na s b B t T).
  Proof.
    intros [_ [hmem _]] [hb] [ht]. pabs_intro. pabs_atom.
    cbn [interp].
    have eb := hb v hv nloc nfix nih call BaseRel n1 hh hcs k _ Eo Ea eo ha hsat.
    exact (ht v hv nloc nfix nih call BaseRel n1 hh hcs (S k) _ _ _ eo1
             (agree_up _ _ _ _ _ _ eb ha) (sat_ctx_vdef _ _ _ _ _ _ _ hsat (hmem v Ea hv hsat))).
  Qed.

  Lemma pabs_list Γ v nloc nfix nih call BaseRel n1 k Eo Ea l l' :
    satisfies v (global_ext_constraints Σ) -> AbsHyps v nloc nfix nih call BaseRel ->
    CallSyn nloc nfix nih call n1 -> All (PabsT0 Γ) l' ->
    map_option_out (map (FixShape.abstract nloc nfix nih call k []) l) = Some l' ->
    AgreeE BaseRel k Eo Ea -> sat_ctx g v Ea Γ -> map (interp g v Ea) l' ≡ map (interp g v Eo) l.
  Proof.
    intros hv hh hcs hl e ha hsat. apply map_interp_All2.
    have h2 := map_option_out_map_inv _ _ _ e. clear e.
    induction h2 as [|a b l l' hab _ IH]; [constructor|].
    inversion hl as [|? ? [hb] hl']; subst. constructor; [|exact (IH hl')].
    constructor. exact (hb v hv nloc nfix nih call BaseRel n1 hh hcs k a Eo Ea hab ha hsat).
  Qed.

  Lemma pabs_ind Γ ind u args : All (PabsT0 Γ) args -> PabsT0 Γ (tInd ind u args).
  Proof.
    intros hl. pabs_intro. pabs_atom. cbn [interp]. apply fequal.
    exact (pabs_list _ _ _ _ _ _ _ _ _ _ _ _ _ hv hh hcs hl eo ha hsat).
  Qed.

  Lemma pabs_construct Γ ind c u args : All (PabsT0 Γ) args -> PabsT0 Γ (tConstruct ind c u args).
  Proof.
    intros hl. pabs_intro. pabs_atom. cbn [interp]. apply fequal.
    exact (pabs_list _ _ _ _ _ _ _ _ _ _ _ _ _ hv hh hcs hl eo ha hsat).
  Qed.

  Lemma pabs_proj Γ p u pars s c : PabsT0 Γ c -> PabsT0 Γ (tProj p u pars s c).
  Proof.
    intros [hc]. pabs_intro. pabs_atom. cbn [interp].
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal (fun x => dnth _ (psnd x)) (hc v hv nloc nfix nih call BaseRel n1 hh hcs k _ Eo Ea eo0 ha hsat)).
  Qed.

  (** *** The arguments of a spine *)

  Lemma pargs_app Γ na sA sB A B f a : PArgs Γ f -> Pty Σ g Γ a A -> PabsT0 Γ a ->
    PArgs Γ (tApp na sA sB A B f a).
  Proof.
    intros hf ha hpa. unfold PArgs. cbn [spine_annots]. apply All_app_inv; [exact hf|].
    constructor; [split; [exact ha|exact hpa]|constructor].
  Qed.

  Lemma pargs_noapp Γ t : isApp t = false -> PArgs Γ t.
  Proof. intros h. unfold PArgs. rw spine_annots_noapp //. Qed.

  (** *** The application rule *)

  (** The arguments of a spine are in their domains. *)
  Lemma args_in_of v γ Γ l : satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
    All (fun a => Pty Σ g Γ a.(aa_arg) a.(aa_dom) × PabsT0 Γ a.(aa_arg)) l -> ArgsIn g v γ l.
  Proof.
    intros hv hsat hl. induction hl as [|a l [[_ [hmem _]] _] _ IH]; [exact ttS|].
    split; [exact (hmem v γ hv hsat)|exact IH].
  Qed.

  (** The arguments of a spine denote what their preimages do. *)
  Lemma args_abs_of v nloc nfix nih call BaseRel n1 k Eo Ea Γ l :
    satisfies v (global_ext_constraints Σ) -> AbsHyps v nloc nfix nih call BaseRel ->
    CallSyn nloc nfix nih call n1 -> AgreeE BaseRel k Eo Ea -> sat_ctx g v Ea Γ ->
    All (fun a => Pty Σ g Γ a.(aa_arg) a.(aa_dom) × PabsT0 Γ a.(aa_arg)) l ->
    All (fun a => Box (forall b, FixShape.abstract nloc nfix nih call k [] b = Some a.(aa_arg) ->
                         interp g v Ea a.(aa_arg) ≡ interp g v Eo b)) l.
  Proof.
    intros hv hh hcs ha hsat hl. eapply All_impl; [exact hl|]. intros a [_ [hp]].
    constructor. intros b e. exact (hp v hv nloc nfix nih call BaseRel n1 hh hcs k b Eo Ea e ha hsat).
  Qed.

  Lemma pabs_app Γ na sA sB A B f a : PabsT0 Γ f -> PArgs Γ f -> PabsT0 Γ a -> Pty Σ g Γ a A ->
    PabsT0 Γ (tApp na sA sB A B f a).
  Proof.
    intros hpf hargs hpa hta.
    have hargs' := pargs_app Γ na sA sB A B f a hargs hta hpa.
    destruct hpf as [hf], hpa as [ha']. pabs_intro.
    destruct (abstract_spine _ _ _ _ _ _ _ _ e) as [[h [args [h' [args' [et [hp [eh [hl er]]]]]]]]|
                                                  [i [args [args' [et [hfv [hl ec]]]]]]].
    - (* a kept head: the function and the argument separately *)
      rw app_nil_r in er. subst body.
      have hcase : args' = [] \/ exists l x, args' = l ++ [x].
      { destruct args' as [|x l _] using rev_ind; [left; reflexivity|right; exists l, x; reflexivity]. }
      destruct hcase as [->|[args'' [a' ->]]]. 2: rename args'' into args'.
      { exfalso. cbn [mkApps] in er. have hn := abstract_plain_noapp _ _ _ _ _ _ _ hp eh.
        rw -er in hn. discriminate hn. }
      destruct (All2_app_inv_r _ _ _ _ _ _ hl) as [args0 [l1 [-> [hl0 hl1]]]].
      inversion hl1 as [|aa ? ? ? haa hnil]; subst. inversion hnil; subst.
      rw mkApps_app in er. cbn [mkApps mkApp] in er. injection er as en esA esB eA eB ef ea.
      subst. rw mkApps_app. cbn [mkApps mkApp interp].
      destruct haa as [_ [_ [-> [_ [_ hab]]]]].
      destruct Sort.is_propositional; [reflexivity|]. apply fequal2.
      + refine (hf v hv nloc nfix nih call BaseRel n1 hh hcs k _ Eo Ea _ ha hsat).
        rw (abstract_mkApps _ _ _ _ _ _ _ _ _ hl0) (abstract_head _ _ _ _ _ _ _ hp) eh /= app_nil_r //.
      + exact (ha' v hv nloc nfix nih call BaseRel n1 hh hcs k _ Eo Ea hab ha hsat).
    - (* a call: the call-site hypothesis *)
      subst body. rw app_nil_r in ec.
      refine (trans (sndS (sndS (sndS hh)) _ _ _ _ _ _ _ ec hl ha (args_in_of _ _ _ _ hv hsat hargs')
                       (args_abs_of _ _ _ _ _ _ _ _ _ _ _ _ hv hh hcs ha hsat hargs')) _).
      have hi : k + nloc + nfix - 1 - (k + nloc + nfix - 1 - i) = i.
      { move: hfv. rw /is_fixvar. move/andP => [/Nat.leb_le h1 /Nat.ltb_lt h2]. lia. }
      rw hi. reflexivity.
  Qed.

  (** *** The call site of a branch

      The kernel's handler [branch_call] meets the call-site hypothesis of
      [AbsHyps] whenever its calls denote what they replace given that their
      arguments are related ([StkRel]) and the arguments of the replacement
      are in their domains: the fixed arguments are variables, the recursive
      argument [y b̄] is a variable applied to arguments of the replacement,
      the index arguments are forced by [b̄] ([abstract_inj] and the canonical
      preimage [unabs]), and the remaining arguments are arguments of the
      replacement. *)
  Lemma branch_call_site v nloc nfix nB nfixed nrest nidx nidxs ihs BaseRel
    (hbase_ext : forall Bo Ba Bo' Ba', (forall i, Bo i ≡ Bo' i) -> (forall i, Ba i ≡ Ba' i) ->
       BaseRel Bo Ba -> BaseRel Bo' Ba')
    (hbase_loc : forall Bo Ba, BaseRel Bo Ba -> forall i, i < nloc -> Ba (#|ihs| + i) ≡ Bo i)
    (hbase_out : forall Bo Ba, BaseRel Bo Ba -> forall i, nloc + nfix <= i -> Ba (i - nfix + #|ihs|) ≡ Bo i) :
    ihs_ok ihs ->
    (forall k k' stk r Eo Ea so,
       FixShape.branch_call nB nfixed nrest nidx nidxs ihs k k' stk = Some r ->
       AgreeE BaseRel k Eo Ea -> StkRel g v Eo Ea so stk -> ArgsIn g v Ea (spine_annots r) ->
       interp g v Ea r ≡ interp g v Eo (mkApps (tRel (k + nloc + nfix - 1 - k')) so)) ->
    AbsHyps v nloc nfix #|ihs| (FixShape.branch_call nB nfixed nrest nidx nidxs ihs) BaseRel.
  Proof.
    intros hok hsem.
    have hass : Forall (fun e => Forall (fun d => d.(decl_body) = None) e.(FixShape.ih_tele)) ihs.
    { apply Forall_forall. intros e he. destruct (In_nth_error _ _ he) as [q hq]. exact (proj1 (hok q e hq)). }
    have hcs := branch_call_syn nloc nfix nB nfixed nrest nidx nidxs ihs hass.
    split; [exact hbase_ext|split; [exact hbase_loc|split; [exact hbase_out|]]].
    intros k k' stk r so Eo Ea hc hso ha hin hbox.
    refine (hsem k k' stk r Eo Ea so hc ha (stkrel_of _ _ _ _ _ _ _ _ _ _ _ hso _) hin).
    intros p ao aa hpo hpa.
    (* the shape of the call *)
    destruct (branch_call_spec _ _ _ _ _ _ _ _ _ _ hc) as [hlen [hfx [recarg [jj [bargs [hr [ea [hjj hf]]]]]]]].
    destruct (find_ih_spec _ _ _ _ _ _ _ _ _ _ _ hf)
      as [q [e [hq [_ [hpos [hdef [hlb [hidx [_ [_ er]]]]]]]]]].
    rw Nat.sub_0_r in hq. have hql := nth_error_Some_length hq.
    destruct (hok q e hq) as [hte [xs hxs]].
    set (N1 := nfixed + nth k' nidxs 0) in *.
    set (L := k + #|ihs| - q) in *.
    set (SP := app_spine (lift_context L 0 (FixShape.ih_tele e)) (FixShape.ih_sort e)
                 (lift L #|FixShape.ih_tele e| (FixShape.ih_body e)) (map aa_arg bargs)) in *.
    have hSP : map aa_arg SP = map aa_arg bargs.
    { apply app_spine_args; [exact (lift_context_assumptions _ _ _ hte)|rw length_map lift_context_length //]. }
    have hSPl : #|SP| = #|bargs| by (rw -(length_map aa_arg SP) hSP length_map //).
    have hsp : spine_annots r = SP ++ skipn (N1 + 1) stk by (rw er spine_annots_mkApps //).
    (* the arguments of the replacement denote what their preimages do *)
    assert (hb : forall t a b, nth_error (SP ++ skipn (N1 + 1) stk) t = Some a ->
               FixShape.abstract nloc nfix #|ihs| (FixShape.branch_call nB nfixed nrest nidx nidxs ihs) k [] b =
                 Some a.(aa_arg) -> interp g v Ea a.(aa_arg) ≡ interp g v Eo b).
    { intros t a b ht eb. rw -hsp in ht. destruct (All_nth_error _ _ _ _ _ hbox ht) as [h]. exact (h b eb). }
    assert (hbarg : forall t a b, nth_error bargs t = Some a ->
               FixShape.abstract nloc nfix #|ihs| (FixShape.branch_call nB nfixed nrest nidx nidxs ihs) k [] b =
                 Some a.(aa_arg) -> interp g v Ea a.(aa_arg) ≡ interp g v Eo b).
    { intros t a b ht eb.
      have hm : nth_error (map aa_arg SP) t = Some a.(aa_arg) by rw hSP nth_error_map ht //.
      rw nth_error_map in hm. destruct (nth_error SP t) as [a'|] eqn:ha'; cbn in hm; [|discriminate].
      injection hm as hm. rw -hm in eb |- *. apply (hb t a' b); [|exact eb].
      rw nth_error_app1 //. exact (nth_error_Some_length ha'). }
    (* the recursive argument of the original call *)
    destruct (All2_nth_error_Some_r _ _ hso hr) as [ao_r [hro har]].
    have har' := proj2 (proj2 (proj2 (proj2 (proj2 har)))). rw ea in har'.
    destruct (abs_spine_inv _ _ _ _ (cs_head _ _ _ _ _ hcs) _ _ _ _ har' (or_intror (proj1 hjj)))
      as [i [bo [eao [hfi [evi hbo]]]]].
    have hstb : StkRel g v Eo Ea bo bargs.
    { apply (stkrel_of _ _ _ _ _ _ _ _ _ _ _ hbo). intros t ao' aa' h1 h2.
      exact (hbarg t aa' _ h2 (proj2 (proj2 (proj2 (proj2 (proj2 (All2_nth_error _ _ _ hbo h1 h2))))))). }
    have habs := proj2 (proj2 (proj2 (proj2 (proj2 (All2_nth_error _ _ _ hso hpo hpa))))).
    have hcase : p < nfixed \/ (nfixed <= p < N1) \/ p = N1 \/ N1 < p by lia.
    destruct hcase as [hp|[hp|[hp|hp]]].
    - (* a fixed argument: a variable *)
      destruct (hfx p hp) as [a [ha' ea']]. rw hpa in ha'. injection ha' as <-.
      rw ea' in habs.
      have hj : k + #|ihs| <= k + #|ihs| + nB + nrest + nidx + nfixed - p by lia.
      destruct (abs_rel_inv _ _ _ _ (cs_head _ _ _ _ _ hcs) _ _ _ habs (or_intror hj)) as [i' [-> [hfi' ev]]].
      rw ea' -ev. exact (agree_var g v nloc nfix #|ihs| BaseRel hbase_loc hbase_out k Eo Ea i' ha hfi').
    - (* an index argument: forced by the arguments of the recursive argument *)
      have hix : nth_error (map aa_arg (firstn (nth k' nidxs 0) (skipn nfixed stk))) (p - nfixed) = Some aa.(aa_arg).
      { rw nth_error_map nth_error_firstn_lt; [lia|]. rw nth_error_skipn.
        replace (nfixed + (p - nfixed)) with p by lia. rw hpa //. }
      rw hidx hxs !nth_error_map in hix.
      destruct (nth_error xs (p - nfixed)) as [y|]; cbn in hix; [|discriminate]. injection hix as hix.
      set (n := #|FixShape.ih_tele e|) in *.
      set (s := List.rev (map aa_arg bo)). set (s' := List.rev (map aa_arg bargs)).
      have hsl : #|s| = n by (rw /s List.length_rev length_map (All2_length hbo) hlb //).
      set (w := lift (k + FixShape.ih_pos e + 1) n y).
      have ew : aa.(aa_arg) = subst s' 0 (lift #|ihs| (#|s| + k) w).
      { rw -hix /w hsl simpl_lift; try lia. rw simpl_lift; try lia. f_equal. f_equal. lia. }
      have hss : All2 (fun a a' => FixShape.abstract nloc nfix #|ihs|
                         (FixShape.branch_call nB nfixed nrest nidx nidxs ihs) k [] a = Some a') s s'.
      { apply All2_rev. apply All2_map. eapply All2_impl; [exact hbo|]. intros x x' hx.
        exact (proj2 (proj2 (proj2 (proj2 (proj2 hx))))). }
      have hc' := abstract_subst_clean _ _ _ _ _ (cs_short _ _ _ _ _ hcs) (cs_app _ _ _ _ _ hcs)
                    (cs_lift _ _ _ _ _ hcs) k s s' hss w.
      rw -ew in hc'.
      have he := abstract_inj _ _ _ _ (cs_head _ _ _ _ _ hcs) (cs_inj _ _ _ _ _ hcs) _ _ _ _ _ habs hc' eq_refl.
      assert (hoc : interp g v Eo ao.(aa_arg) ≡ interp g v Eo (subst s 0 (unabs nloc nfix (#|s| + k) w))).
      { refine (trans (sym (interp_erase _ _ _ _)) _). rw he. exact (interp_erase _ _ _ _). }
      refine (trans _ (sym hoc)). rw ew.
      refine (trans (interp_subst_list _ _ _ _ _) (sym (trans (interp_subst_list _ _ _ _ _) _))).
      assert (hvals : map (interp g v Ea) s' ≡ map (interp g v Eo) s).
      { apply map_interp_All2. apply All2_rev. apply All2_map.
        eapply All2_impl; [exact hstb|]. intros x x' [_ hx]. exact hx. }
      have hsl' : #|s'| = #|s| by (rw /s' List.length_rev length_map hlb hsl //).
      rw hsl'. apply sym.
      exact (abstract_nocall_sem g v nloc nfix #|ihs| BaseRel hbase_ext hbase_loc hbase_out (#|s| + k) []
               (unabs nloc nfix (#|s| + k) w) _ _ _ [] (abstract_unabs _ _ _ _ _ _ _)
               (agree_ctx _ hbase_ext _ _ _ #|s| _ _ hvals ha) All2_nil).
    - (* the recursive argument: a variable applied to arguments of the replacement *)
      subst p. rw hpa in hr. injection hr as <-. rw hro in hpo. injection hpo as <-.
      rw ea eao. refine (mkApps_rel g v Eo Ea _ _ _ _ _ hstb).
      rw -evi. exact (agree_var g v nloc nfix #|ihs| BaseRel hbase_loc hbase_out k Eo Ea i ha hfi).
    - (* a remaining argument: an argument of the replacement *)
      apply (hb (#|SP| + (p - (N1 + 1))) aa _); [|exact habs].
      rw nth_error_app2; [lia|]. replace (#|SP| + (p - (N1 + 1)) - #|SP|) with (p - (N1 + 1)) by lia.
      rw nth_error_skipn. replace (N1 + 1 + (p - (N1 + 1))) with p by lia. exact hpa.
  Qed.

  (** *** Peeling abstractions *)

  Lemma pabsT_atom Γ t : (forall Δ d T s t0, t <> it_mkLambda_or_LetIn (Δ ++ [d]) T s t0) ->
    PabsT0 Γ t -> PabsT Γ t.
  Proof.
    intros hn h Δ T s t0 et. destruct Δ as [|d Δ _] using rev_ind; [cbn in et; subst t; exact h|].
    exfalso. exact (hn _ _ _ _ _ et).
  Qed.

  Lemma not_it_mkLambda_or_LetIn_snoc t Δ d T s t0 : isLambda t = false -> (forall na sB b B t1 T1, t <> tLetIn na sB b B t1 T1) ->
    t <> it_mkLambda_or_LetIn (Δ ++ [d]) T s t0.
  Proof.
    intros hl hlet et. destruct (it_mkLambda_or_LetIn_snoc_inv Δ d T s t0) as [[_ e]|[b [_ e]]];
      rw e in et; subst t; [discriminate hl|exact (hlet _ _ _ _ _ _ eq_refl)].
  Qed.

  Lemma pabsT_lambda Γ na sA sB A B b : PabsT0 Γ (tLambda na sA sB A B b) -> PabsT (Γ ,, vass na sA A) b ->
    PabsT Γ (tLambda na sA sB A B b).
  Proof.
    intros h hb Δ T s t0 et. destruct Δ as [|d Δ _] using rev_ind; [cbn in et; rw -et; exact h|].
    destruct (it_mkLambda_or_LetIn_snoc_inv Δ d T s t0) as [[hd e]|[b' [hd e]]]; rw e in et; [|discriminate et].
    injection et as en es esB eA eB eb.
    have -> : d = vass na sA A by (destruct d; cbn in *; subst; reflexivity).
    rw app_context_assoc. exact (hb Δ T s t0 eb).
  Qed.

  Lemma pabsT_letin Γ na s b B t T : PabsT0 Γ (tLetIn na s b B t T) -> PabsT (Γ ,, vdef na s b B) t ->
    PabsT Γ (tLetIn na s b B t T).
  Proof.
    intros h ht Δ T' s' t0 et. destruct Δ as [|d Δ _] using rev_ind; [cbn in et; rw -et; exact h|].
    destruct (it_mkLambda_or_LetIn_snoc_inv Δ d T' s' t0) as [[hd e]|[b' [hd e]]]; rw e in et; [discriminate et|].
    injection et as en es eb eB et' eT.
    have -> : d = vdef na s b B by (destruct d; cbn in *; subst; reflexivity).
    rw app_context_assoc. exact (ht Δ T' s' t0 et').
  Qed.

  (** *** Matches and blocks of fixpoints *)

  #[local] Abbreviation TPa := (fun Δ t T => ((Σ ;;; Δ |- t : T) × Pty Σ g Δ t T)%type).

  Section CaseFix.
    Context (hg : genv_ok g).
    Context (hind_sub : forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
      ind_informative idecl ->
      x ∈ g.(g_ind) ind u v args ->
      pars_fit g mdecl (subst_instance_valuation u v) args ∧ x ∈ ind_sem g mdecl idecl u v args ∧
      projs_ok idecl x).
    Context (hbranch : forall ind k mdecl idecl u v pv cv, declared_inductive Σ ind mdecl idecl ->
      g.(g_branch) ind k u v pv cv ≡ branch_sem g mdecl idecl k u v pv cv).
    Context (hclosed : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
      ind_closed (declared_name Σ) mdecl idecl).
    Context (hsingle_ctors : forall ind mdecl idecl (s : sort) k cdecl,
      declared_inductive Σ ind mdecl idecl ->
      Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
      is_allowed_ind_elimination idecl.(ind_kelim) s ->
      nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0).
    Context (hsingle_args : forall ind mdecl idecl (s : sort) cdecl u v pv bs,
      declared_inductive Σ ind mdecl idecl ->
      Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
      is_allowed_ind_elimination idecl.(ind_kelim) s ->
      nth_error idecl.(ind_ctors) 0 = Some cdecl ->
      consistent_instance_ext Σ mdecl.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
      #|pv| = context_assumptions mdecl.(ind_params) ->
      tsat g (subst_instance_valuation u v) (ptel mdecl) junk pv ->
      #|bs| = context_assumptions cdecl.(cstr_args) ->
      tsat g (subst_instance_valuation u v) (ctel cdecl) (penv g (subst_instance_valuation u v) mdecl pv) bs ->
      all_in (fun x => x ≡ ∅) bs).

    (** A match: both sides take the branch of the scrutinee's constructor,
        whose environment satisfies the branch's context. *)
    Lemma pabs_case Γ ci p c brs indices ps mdecl idecl :
      let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
      let ptm := case_motive predctx p in
      declared_inductive Σ ci.(ci_ind) mdecl idecl ->
      Pty Σ g Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) -> PabsT0 Γ c ->
      All (PabsT0 Γ) p.(pparams) ->
      case_side_conditions (fun _ Δ => All_local_env (lift_typing1 TPa) Δ) (fun _ => TPa)
        Σ Γ ci p ps mdecl idecl indices predctx ->
      case_branch_typing (fun _ Δ => All_local_env (lift_typing1 TPa) Δ) (fun _ => TPa)
        Σ Γ ci p ps mdecl idecl ptm brs ->
      (forall k cdecl br, nth_error idecl.(ind_ctors) k = Some cdecl -> nth_error brs k = Some br ->
         PabsT0 (Γ ,,, (case_branch_type ci.(ci_ind) mdecl idecl p br ptm k cdecl).1) br.(bbody)) ->
      PabsT0 Γ (tCase ci p c brs).
    Proof.
      intros predctx ptm hd [_ [hc _]] [hpc] hpars hsc hbt hbrs.
      destruct hsc as [eq_npars wf_pred hcons wf_pctx conv_pctx allowed_elim elim_rel ind_inst
                       not_cofinite no_eta indices_eq sort_eq].
      destruct hbt as [wf_brs brs_ty].
      have hcl := hclosed _ _ _ hd. have hn := ic_npars _ _ _ hcl.
      have hpp : #|p.(pparams)| = mdecl.(ind_npars) by apply wf_pred.
      destruct (ind_inst_params_subst Σ Γ mdecl idecl (puinst p) (pparams p) indices (ltac:(lia))
                  (ctx_inst_impl _ _ _ _ _ ind_inst (fun t T h => h.1))) as [s hsub].
      pabs_intro.
      destruct (abs_atom _ _ _ _ _ _ _ _ hcs e eq_refl ltac:(discriminate)) as [hp htag].
      destruct body; try discriminate htag. cbn [FixShape.abstract] in e. obinds e.
      injection e as eci ep ec ebrs. subst indn c brs.
      have hpl : pparams p = l by rw -ep.
      have hpsort : psort p0 = psort p by rw -ep.
      have hpu : puinst p0 = puinst p by rw -ep.
      rw !interp_tCase hpsort.
      destruct (Sort.is_propositional (psort p)) eqn:hps; [reflexivity|].
      rw -hpl in eo.
      have epv := pabs_list _ _ _ _ _ _ _ _ _ _ _ _ _ hv hh hcs hpars eo ha hsat.
      have ecv := hpc v hv nloc nfix nih call BaseRel n1 hh hcs k body Eo Ea eo2 ha hsat.
      refine (trans _ (case_val_args g v Eo _ _ brs0 _ _ _ _ epv ecv)).
      (* the scrutinee is a constructor's value *)
      pose proof (hc v Ea hv hsat) as hcm. cbn [interp] in hcm. rw map_app in hcm.
      pose proof (fstS (sndS (hind_sub _ _ _ _ v _ _ hd (allowed_informative _ _ allowed_elim) hcm))) as hcm'.
      apply ind_sem_elim in hcm'; [|rw length_map; exact hpp].
      destruct hcm' as [kk [bs [hcv hfit]]].
      unfold ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) kk) as [cdecl|] eqn:hk; [|destruct hfit].
      destruct hfit as [hbl [hbs _]].
      apply (eqS_nat_elim _ _ _ hbl). intros hbl'.
      destruct (All2i_nth_error_l _ _ _ _ _ _ brs_ty hk) as [br [hbr [heq [hwfl _]]]].
      have hbcl : #|br.(bcontext)| = #|cdecl.(cstr_args)|
        by (rw (All2_length heq); apply cstr_branch_context_length).
      destruct (All2_nth_error_Some_r _ _ (map_option_out_map_inv _ _ _ eo3) hbr) as [br0 [hbr0 ebr]].
      destruct (FixShape.abstract _ _ _ _ _ _ (bbody br0)) as [b'|] eqn:eb; cbn in ebr; [|discriminate].
      injection ebr as ebr.
      have hbc : bcontext br = bcontext br0 by rw -ebr.
      have hbb : bbody br = b' by rw -ebr.
      have hpf := case_params_fit Σ g hg hclosed Γ _ mdecl idecl p indices v Ea hd ind_inst hpp hv hsat.
      have hpvl : #|map (interp g v Ea) (pparams p)| = context_assumptions mdecl.(ind_params) by (rw length_map; lia).
      have hps' : Sort.is_propositional ps = false by (rw -sort_eq; exact hps).
      (* both sides take that branch *)
      refine (trans (case_select Σ g hbranch hsingle_ctors hsingle_args v Ea _ _ _ mdecl idecl kk cdecl _ bs
                       _ _ ps hd hk hbr hbcl hbl' hps' allowed_elim hcons hv hpvl hpf hbs hcv) _).
      have hcons0 := hcons. have hpf0 := hpf. have hbs0 := hbs. rw -hpu in hcons0 hpf0 hbs0.
      refine (sym (trans (case_select Σ g hbranch hsingle_ctors hsingle_args v Eo _ p0 _ mdecl idecl kk cdecl _ bs
                       _ _ ps hd hk hbr0 ltac:(rw -hbc; exact hbcl) hbl' hps' allowed_elim hcons0 hv hpvl hpf0 hbs0 hcv) _)).
      apply sym. rw hpu.
      destruct (hbrs kk cdecl _ hk hbr) as [hb].
      rw hbb. rw hbb in hb.
      refine (hb v hv nloc nfix nih call BaseRel n1 hh hcs (#|bcontext br0| + k) (bbody br0) _ _ eb _ _).
      - unfold branch_env. rw -hbc hbcl. apply (agree_ctx _ (fstS hh)); [reflexivity|exact ha].
      - exact (branch_env_sat Σ g hg hclosed v Ea Γ _ mdecl idecl _ _ kk cdecl s bs hd hk hsub heq hwfl hv hsat hbs).
    Qed.
    (** The values of a block's functions in their types satisfy the
        block's context. *)
    Lemma fix_mem_sat Γ mfix v γ l :
      All_local_env (lift_typing1 TPa) (Γ ,,, fix_context mfix) ->
      satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      #|l| = #|mfix| -> (forall k, k < #|mfix| -> nth k l ∅ ∈ nth k (fix_tys g v γ mfix) ∅) ->
      sat_ctx g v (ctx_env #|mfix| (List.rev l) γ) (fix_context mfix ++ Γ).
    Proof.
      intros hw hv hγ hl hs.
      destruct (wfl_sat Σ g Γ (fix_context mfix) hw) as [h]. apply (h v _ hv).
      - refine (sat_ctx_ext g v Γ γ _ _ hγ). intros i. unfold ctx_env. rw fix_context_length.
        destruct (Nat.ltb_spec (#|mfix| + i) #|mfix|); [lia|].
        now replace (#|mfix| + i - #|mfix|) with i by lia.
      - exact (sat_ass_fix_context g v γ mfix l hl hs).
    Qed.

    (** A block of fixpoints: the types agree, and the bodies agree at
        values of the functions in their types, which satisfy the block's
        context; only those values matter for the solution. *)
    Lemma pabs_fix Γ mfix n :
      All_local_env (lift_typing1 TPa) (Γ ,,, fix_context mfix) ->
      All (fun d => PabsT0 Γ d.(dtype)) mfix ->
      All (fun d => PabsT0 (Γ ,,, fix_context mfix) d.(dbody)) mfix ->
      PabsT0 Γ (tFix mfix n).
    Proof.
      intros hw hty hbo. pabs_intro.
      destruct (abs_atom _ _ _ _ _ _ _ _ hcs e eq_refl ltac:(discriminate)) as [hp htag].
      destruct body; try discriminate htag. cbn [FixShape.abstract] in e. obinds e.
      injection e as emfix en. subst.
      have hall := map_option_out_map_inv _ _ _ eo.
      have hlen := All2_length hall.
      rw !interp_tFix -hlen.
      apply fix_val_ext_typed.
      - (* the types *)
        unfold fix_tys. rw -!(map_map dtype (interp g v _)). apply map_interp_All2.
        apply All2_map. clear eo hlen hw hbo hp htag.
        induction hall as [|d0 d ms ms' hd _ IH]; [constructor|].
        inversion hty as [|? ? [hd'] hty']; subst. constructor; [|exact (IH hty')].
        destruct (FixShape.abstract _ _ _ _ _ _ (dtype d0)) as [ty|] eqn:ety; cbn in hd; [|discriminate].
        destruct (FixShape.abstract _ _ _ _ _ _ (dbody d0)); cbn in hd; [|discriminate].
        injection hd as <-. constructor. exact (hd' v hv nloc nfix nih call BaseRel n1 hh hcs k _ Eo Ea ety ha hsat).
      - (* the bodies *)
        intros l hl hin kk hk. apply (eqS_nat_elim _ _ _ hl). intros hl'.
        destruct (nth_error mfix kk) as [d|] eqn:hdk; [|exfalso; apply nth_error_None in hdk; lia].
        destruct (All2_nth_error_Some_r _ _ hall hdk) as [d0 [hd0k hd]].
        destruct (FixShape.abstract _ _ _ _ _ _ (dtype d0)); cbn in hd; [|discriminate].
        destruct (FixShape.abstract _ _ _ _ _ _ (dbody d0)) as [bo|] eqn:ebo; cbn in hd; [|discriminate].
        injection hd as <-.
        rw (nth_fix_bods g v Ea mfix kk _ _ hdk) (nth_fix_bods g v Eo mfix0 kk _ _ hd0k).
        destruct (All_nth_error _ _ _ _ _ hbo hdk) as [hb]. cbn [dbody] in hb |- *.
        rw hlen in ebo |- *.
        refine (hb v hv nloc nfix nih call BaseRel n1 hh hcs (#|mfix| + k) _ _ _ ebo _ _).
        + apply (agree_ctx _ (fstS hh)); [reflexivity|exact ha].
        + rw hlen in hl' hin. exact (fix_mem_sat Γ mfix v Ea l hw hv hsat hl' hin).
    Qed.
  End CaseFix.

End AbsTyped.

End ModelAbsTyped.
