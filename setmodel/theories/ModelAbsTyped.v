(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICFixShape.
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

(** ** The typed replacement property *)

Section AbsTyped.
  Context {cf : checker_flags} (Σ : global_env_ext) (g : genv).

  (** The replacement property of a term [t'] typed in [Γ']: for every
      configuration of [abstract] whose calls denote what they replace at
      arguments in their domains, every preimage of [t'] denotes what [t']
      denotes, at every assignment that satisfies [Γ']. *)
  Definition PabsT0 (Γ' : context) (t' : term) : Type :=
    Box (forall v, satisfies v (global_ext_constraints Σ) ->
      forall (nloc nfix nih : nat) (call : nat -> nat -> list app_annot -> option term)
        (BaseRel : (nat -> ZFSet) -> (nat -> ZFSet) -> SProp) (n1 : nat -> nat),
      (forall Bo Ba Bo' Ba', (forall i, Bo i ≡ Bo' i) -> (forall i, Ba i ≡ Ba' i) ->
         BaseRel Bo Ba -> BaseRel Bo' Ba') ->
      (forall Bo Ba, BaseRel Bo Ba -> forall i, i < nloc -> Ba (nih + i) ≡ Bo i) ->
      (forall Bo Ba, BaseRel Bo Ba -> forall i, nloc + nfix <= i -> Ba (i - nfix + nih) ≡ Bo i) ->
      CallSyn nloc nfix nih call n1 ->
      (forall k k' stk r Eo Ea so, call k k' stk = Some r -> AgreeE BaseRel k Eo Ea ->
         StkRel g v Eo Ea so stk -> ArgsIn g v Ea (spine_annots r) ->
         interp g v Ea r ≡ interp g v Eo (mkApps (tRel (k + nloc + nfix - 1 - k')) so)) ->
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
End AbsTyped.

End ModelAbsTyped.
