(* Distributed under the terms of the MIT license. *)
(** * OriginSyntactic.v — a [red1t] step of an erasure lifts to a [red1a]
      step of the annotated term (WP-C1 of the lazy port).

    [origin_syntactic]: if [Σ] erases to [decls] and the erasure of an
    annotated term [t] makes a [red1t] step to [raw'], then [t] makes a
    [red1a] step to an annotated [u] that erases to [raw'].

    The lemma is syntactic (no typing), but [trans] forgets three pieces of
    data that [red1a] reads, so the lifting needs the annotated term to agree
    with what the erasure shows on them.  [origin_ready Σ t] collects these
    three conditions, hereditarily over the erased positions of [t]; each is
    a consequence of typing (see the remarks at [origin_ready]):
    - no saturated constructor node is applied ([construct_head f = false]
      in [ready_app]): the
      erasure merges [tApp (tConstruct i k u args) a] into the spine
      [mkApps (tConstruct i k u) (args ++ [a])], which [red1t]'s ι and
      projection rules match and [red1a]'s do not;
    - the branches of a case on a relevant inductive have the declared
      context ([case_shape_ready]): the ι contractum substitutes the let-bound
      fields of the branch's OWN context ([iota_red]), which the erasure
      drops, while [red1t] can only read them off the declaration;
    - a fixpoint spine's recursive argument has a relevant domain sort when
      the declared type says the binder is relevant ([fix_spine_ready]): [ra_fix]
      reads [aa_sdom], which the erasure drops, while [red1t] reads the
      binder of the fixpoint's declared type.

    The proof is by induction on [red1t], inverting [trans] on each shape.
    Binder contexts are compared only on their let bodies ([bodies_agree]):
    [red1t] reads nothing else of a context. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICCases
  PCUICLiftSubst PCUICOnOne PCUICContextSubst PCUICSigmaCalculus PCUICTyping PCUICEquality.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Lazy Require Import EngineSpec TemplateRed.
From MetaRocq.Lazy Require StagedAgree.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** Erasure commutes with the syntactic operations

    Copies of [safechecker/theories/TemplateConversionTranslation.v:12-105]
    (the [lazy] sub-project cannot import [safechecker]). *)

Lemma tred_lift_mkApps n k f args :
  Ast.lift n k (Ast.mkApps f args) =
  Ast.mkApps (Ast.lift n k f) (map (Ast.lift n k) args).
Proof.
  destruct args; [reflexivity|]. destruct f; cbn; try reflexivity.
  now rw map_app.
Qed.

Lemma tred_subst_mkApps σ k f args :
  Ast.subst σ k (Ast.mkApps f args) =
  Ast.mkApps (Ast.subst σ k f) (map (Ast.subst σ k) args).
Proof.
  destruct args; [reflexivity|]. destruct f; cbn; try reflexivity.
  now rw map_app -AstUtils.mkApps_app.
Qed.

Lemma tred_subst_instance_mkApps u f args :
  subst_instance u (Ast.mkApps f args) =
  Ast.mkApps (subst_instance u f) (map (subst_instance u) args).
Proof.
  destruct args; [reflexivity|]. destruct f;
    cbn [Ast.mkApps subst_instance Ast.subst_instance_constr]; try reflexivity.
  now rw map_app.
Qed.

Lemma tred_trans_lift t n k : trans (lift n k t) = Ast.lift n k (trans t).
Proof.
  induction t in n, k |- * using term_forall_list_ind;
    cbn [lift trans Ast.lift];
    try rw tred_lift_mkApps;
    autorewrite with map; unfold test_def in *; cbn in *;
    solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
  - now rw IHt3 IHt4.
  - unfold Ast.map_predicate. cbn. repeat progress (f_equal; solve_all).
  - unfold Ast.map_branch. cbn. repeat progress (f_equal; solve_all).
  - unfold TemplateBasicAst.map_def. cbn. repeat progress (f_equal; solve_all).
  - unfold TemplateBasicAst.map_def. cbn. repeat progress (f_equal; solve_all).
  - destruct p as [tag value]. destruct value; cbn in *;
      autorewrite with map; solve_all; try easy;
      repeat progress (f_equal; solve_all).
Qed.

Lemma tred_trans_subst t σ k :
  trans (subst σ k t) = Ast.subst (map trans σ) k (trans t).
Proof.
  induction t in σ, k |- * using term_forall_list_ind;
    cbn [subst trans Ast.subst];
    try rw tred_subst_mkApps;
    autorewrite with map; unfold test_def in *; cbn in *;
    solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
  - destruct (Nat.leb k n); cbn; [|reflexivity].
    rw nth_error_map. destruct (nth_error σ (n-k)); cbn.
    + apply tred_trans_lift.
    + reflexivity.
  - now rw IHt3 IHt4.
  - unfold Ast.map_predicate. cbn. repeat progress (f_equal; solve_all).
  - unfold Ast.map_branch. cbn. repeat progress (f_equal; solve_all).
  - unfold TemplateBasicAst.map_def. cbn. repeat progress (f_equal; solve_all).
  - unfold TemplateBasicAst.map_def. cbn. repeat progress (f_equal; solve_all).
  - destruct p as [tag value]. destruct value; cbn in *;
      autorewrite with map; solve_all; try easy;
      repeat progress (f_equal; solve_all).
Qed.

Lemma tred_trans_subst_instance t u : trans (subst_instance u t) = subst_instance u (trans t).
Proof.
  induction t in u |- * using term_forall_list_ind;
    cbn [subst_instance PCUICAst.subst_instance_constr trans Ast.subst_instance_constr];
    try rw tred_subst_instance_mkApps;
    autorewrite with map; unfold test_def in *; cbn in *;
    solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
  - now rw IHt3 IHt4.
  - unfold Ast.map_predicate. cbn. repeat progress (f_equal; solve_all).
  - unfold Ast.map_branch. cbn. repeat progress (f_equal; solve_all).
  - unfold TemplateBasicAst.map_def. cbn. repeat progress (f_equal; solve_all).
  - unfold TemplateBasicAst.map_def. cbn. repeat progress (f_equal; solve_all).
  - destruct p as [tag value]. destruct value; cbn in *;
      autorewrite with map; solve_all; try easy;
      repeat progress (f_equal; solve_all).
Qed.

Lemma tred_trans_decl_subst_instance u d :
  trans_decl (subst_instance u d) =
    TemplateBasicAst.map_decl (subst_instance u) (trans_decl d).
Proof.
  destruct d as [na [body|] A s];
    unfold trans_decl, PCUICEnvironment.subst_instance_decl,
      BasicAst.map_decl_su, TemplateBasicAst.map_decl; cbn;
    now rw !tred_trans_subst_instance.
Qed.

Lemma tred_trans_local_subst_instance u Γ :
  trans_local (subst_instance u Γ) =
    TemplateBasicAst.map_context (subst_instance u) (trans_local Γ).
Proof.
  change (map trans_decl (map (subst_instance u) Γ) =
    map (TemplateBasicAst.map_decl (subst_instance u)) (map trans_decl Γ)).
  rw !map_map. apply map_ext. intro d. apply tred_trans_decl_subst_instance.
Qed.

Lemma tred_trans_decl_subst σ k d :
  trans_decl (map_decl (subst σ k) d) =
  TemplateBasicAst.map_decl (Ast.subst (map trans σ) k) (trans_decl d).
Proof.
  destruct d as [na [b|] A s]; unfold trans_decl, map_decl, TemplateBasicAst.map_decl; cbn;
    now rw !tred_trans_subst.
Qed.

Lemma tred_trans_subst_context σ k Γ :
  trans_local (subst_context σ k Γ) = tred_subst_context (map trans σ) k (trans_local Γ).
Proof.
  induction Γ as [|d Γ ih]; [reflexivity|].
  rw subst_context_snoc.
  change (trans_decl (subst_decl σ (#|Γ| + k) d) :: trans_local (subst_context σ k Γ) =
    TemplateBasicAst.map_decl (Ast.subst (map trans σ) (#|trans_local Γ| + k)) (trans_decl d) ::
      tred_subst_context (map trans σ) k (trans_local Γ)).
  rw trans_local_length ih. f_equal. apply tred_trans_decl_subst.
Qed.

Lemma tred_context_names_trans names Γ : #|names| = #|Γ| ->
  tred_context_names names (trans_local Γ) =
    Some (trans_local (map2 set_binder_name names Γ)).
Proof.
  induction names as [|na names ih] in Γ |- *; destruct Γ as [|d Γ];
    cbn [length]; intro same; try discriminate; [reflexivity|].
  cbn [trans_local map tred_context_names map2].
  rw (ih Γ ltac:(lia)). destruct d as [old body A s]. reflexivity.
Qed.

(** The value substitution of [red1t]'s ι is the kernel's telescope
    substitution, including local definitions
    ([TemplateConversionContexts.v:166-190]). *)
Lemma tred_context_values_outer_trans Δ args acc :
  (match tred_context_values_outer (trans_local Δ) (map trans acc) (map trans args) with
   | Some (values, []) => Some values
   | _ => None
   end) = option_map (map trans) (make_context_subst Δ args acc).
Proof.
  induction Δ as [|[na [body|] A s] Δ ih] in args, acc |- *.
  - destruct args; reflexivity.
  - cbn [trans_local trans_decl map tred_context_values_outer make_context_subst].
    cbn. rw -tred_trans_subst. exact (ih args (subst0 acc body :: acc)).
  - destruct args as [|a args]; [reflexivity|].
    cbn [trans_local trans_decl map tred_context_values_outer make_context_subst].
    exact (ih args (a :: acc)).
Qed.

Lemma tred_context_values_trans Δ args :
  tred_context_values (trans_local Δ) (map trans args) =
    option_map (map trans) (make_context_subst (List.rev Δ) args []).
Proof.
  unfold tred_context_values.
  change ((match tred_context_values_outer (List.rev (map trans_decl Δ)) [] (map trans args) with
    | Some (values, []) => Some values | _ => None end) =
    option_map (map trans) (make_context_subst (List.rev Δ) args [])).
  rw -map_rev. exact (tred_context_values_outer_trans (List.rev Δ) args []).
Qed.

(** ** Restoring a mutual block's references

    [trans_constructor_body] abstracts a constructor's references to its
    own block at the declaration's abstract instance
    ([abstract_inductive_block]); substituting the block's inductive types
    at that same instance restores the erasure exactly. *)

Lemma tred_block_values_length kn u bodies :
  #|tred_block_values kn u bodies| = #|bodies|.
Proof. unfold tred_block_values. now rw List.length_rev mapi_length. Qed.

Lemma tred_block_values_nth kn u bodies i :
  i < #|bodies| ->
  nth_error (tred_block_values kn u bodies) i =
    Some (Ast.tInd (mkInd kn (#|bodies| - S i)) u).
Proof.
  intro bound. unfold tred_block_values.
  assert (reversed_bound : i < #|List.rev (mapi (fun i _ => Ast.tInd (mkInd kn i) u) bodies)|).
  { now rw List.length_rev mapi_length. }
  rw (nth_error_rev _ i reversed_bound).
  rw rev_involutive List.length_rev mapi_length nth_error_mapi.
  destruct (nth_error bodies (#|bodies| - S i)) as [body|] eqn:selected; [reflexivity|].
  apply nth_error_None in selected. lia.
Qed.

Lemma tred_abstract_mkApps kn ninds k u f args :
  abstract_inductive_block kn ninds k u (Ast.mkApps f args) =
  Ast.mkApps (abstract_inductive_block kn ninds k u f)
    (map (abstract_inductive_block kn ninds k u) args).
Proof.
  destruct args as [|a args]; [reflexivity|].
  destruct f; cbn; try reflexivity.
  rw map_app -AstUtils.mkApps_app. reflexivity.
Qed.

Section Restore.
Context (kn : kername) (u : Instance.t) (bodies : list Ast.Env.one_inductive_body).
#[local] Abbreviation ninds := #|bodies|.
#[local] Abbreviation vals := (tred_block_values kn u bodies).

Lemma tred_restore_rel k i :
  Ast.subst vals k (abstract_inductive_block kn ninds k u (Ast.tRel i)) = Ast.tRel i.
Proof.
  cbn [abstract_inductive_block Ast.subst]. destruct (Nat.leb_spec k i) as [le|gt].
  - rw (proj2 (Nat.leb_le k (ninds + i)) ltac:(lia)).
    rw (proj2 (nth_error_None vals (ninds + i - k))).
    { rw tred_block_values_length. lia. }
    rw tred_block_values_length. f_equal. lia.
  - rw (proj2 (Nat.leb_gt k i) gt). reflexivity.
Qed.

Lemma tred_restore_ind k ind ui :
  Ast.subst vals k (abstract_inductive_block kn ninds k u (Ast.tInd ind ui)) = Ast.tInd ind ui.
Proof.
  cbn [abstract_inductive_block].
  destruct (eqb (inductive_mind ind) kn && Nat.ltb (inductive_ind ind) ninds && eqb ui u)
    eqn:abstracted; [|reflexivity].
  apply andb_true_iff in abstracted as [matched instance].
  apply andb_true_iff in matched as [name index].
  apply ReflectEq.eqb_eq in name. apply Nat.ltb_lt in index.
  apply ReflectEq.eqb_eq in instance.
  subst ui. destruct ind as [mind i]. cbn in *. subst mind.
  cbn [Ast.subst]. rw (proj2 (Nat.leb_le k (k + (ninds - S i))) ltac:(lia)).
  rw (tred_block_values_nth kn u bodies (k + (ninds - S i) - k) ltac:(lia)).
  cbn. do 3 f_equal. lia.
Qed.

Definition tred_restores (t : term) : Prop :=
  forall k, Ast.subst vals k (abstract_inductive_block kn ninds k u (trans t)) = trans t.

Lemma tred_restores_list args (children : All tred_restores args) k :
  map (Ast.subst vals k) (map (abstract_inductive_block kn ninds k u) (map trans args)) = map trans args.
Proof.
  rw !map_map. apply All_map_eq. eapply All_impl; [exact children|].
  intros t ht. exact (ht k).
Qed.

Theorem tred_restore_trans t : tred_restores t.
Proof.
  revert t. apply PCUICInduction.term_forall_list_ind.
  - intros i k. apply tred_restore_rel.
  - intros i k. reflexivity.
  - intros n args children k. cbn.
    f_equal. exact (tred_restores_list args children k).
  - intros s k. reflexivity.
  - intros na sA sB A hA B hB k. cbn. rw hA hB. reflexivity.
  - intros na sA sB A hA B hB b hb k. cbn. rw hA hb. reflexivity.
  - intros na sd b hb A hA t ht T hT k. cbn. rw hb hA ht. reflexivity.
  - intros na sA sB A hA B hB f a hf ha k.
    cbn -[Ast.mkApps]. rw tred_abstract_mkApps tred_subst_mkApps.
    cbn. rw hf ha. reflexivity.
  - intros c ui k. reflexivity.
  - intros ind ui args children k.
    cbn -[Ast.mkApps]. rw tred_abstract_mkApps tred_subst_mkApps.
    rw tred_restore_ind (tred_restores_list args children k). reflexivity.
  - intros ind i ui args children k.
    cbn -[Ast.mkApps]. rw tred_abstract_mkApps tred_subst_mkApps.
    rw (tred_restores_list args children k). reflexivity.
  - intros ci p hp c hc branches hbranches k.
    destruct hp as [params [indices [context ret]]].
    cbn -[Ast.mkApps List.map].
    unfold Ast.map_predicate, Ast.map_branch. cbn [T.pparams T.puinst T.pcontext T.preturn T.pinvert T.bcontext T.bbody option_map id]. rw !length_map hc ret.
    rw (tred_restores_list _ params k).
    rw (tred_restores_list _ indices k).
    f_equal. rw !map_map. apply All_map_eq.
    eapply All_impl; [exact hbranches|].
    intros b [_ body]. cbn. rw !length_map body. reflexivity.
  - intros pr ui pars sp c children hc k. cbn. rw hc. reflexivity.
  - intros defs i children k. cbn -[Ast.mkApps]. rw !length_map.
    f_equal. rw !map_map. apply All_map_eq.
    eapply All_impl; [exact children|].
    intros d [ty body]. destruct d as [na T b r sd]. unfold TemplateBasicAst.map_def. cbn in ty, body |- *. rw ty body. reflexivity.
  - intros defs i children k. cbn -[Ast.mkApps]. rw !length_map.
    f_equal. rw !map_map. apply All_map_eq.
    eapply All_impl; [exact children|].
    intros d [ty body]. destruct d as [na T b r sd]. unfold TemplateBasicAst.map_def. cbn in ty, body |- *. rw ty body. reflexivity.
  - intros [tag value] children k. destruct value; cbn in children |- *; try reflexivity.
    destruct a as [ui ty default elems]. cbn in children |- *.
    destruct children as [ht [hd he]]. rw hd ht.
    f_equal. exact (tred_restores_list elems he k).
Qed.

Lemma tred_subst_context_alt values base ctx :
  tred_subst_context values base ctx =
  mapi (fun i d => TemplateBasicAst.map_decl
    (Ast.subst values (base + (Nat.pred #|ctx| - i))) d) ctx.
Proof.
  induction ctx as [|d ctx ih]; [reflexivity|].
  rw mapi_cons. cbn [tred_subst_context length Nat.pred Nat.sub].
  f_equal.
  - now rw Nat.add_comm.
  - rw ih. apply mapi_ext. intros i decl. f_equal. f_equal. lia.
Qed.

Theorem tred_restore_context base Γ :
  tred_subst_context vals base (abstract_block_context kn ninds base u (trans_local Γ)) = trans_local Γ.
Proof.
  rw tred_subst_context_alt. unfold abstract_block_context.
  rw mapi_length mapi_mapi. unfold trans_local. rw mapi_map length_map.
  transitivity (mapi (fun _ d => trans_decl d) Γ).
  - apply mapi_ext. intros i [na [b|] T sd]; unfold TemplateBasicAst.map_decl, trans_decl; cbn;
      rw (tred_restore_trans T); try rw (tred_restore_trans b); reflexivity.
  - apply mapi_cst_map.
Qed.
End Restore.

(** ** Erased records *)

Definition tred_erased_def (d : def sort term) : TemplateBasicAst.def Ast.term :=
  {| TemplateBasicAst.dname := d.(dname); TemplateBasicAst.dtype := trans d.(dtype);
     TemplateBasicAst.dbody := trans d.(dbody); TemplateBasicAst.rarg := d.(rarg) |}.

Definition tred_erased_predicate (p : predicate term) : Ast.predicate Ast.term :=
  {| Ast.puinst := p.(puinst); Ast.pparams := map trans p.(pparams);
     Ast.pcontext := map decl_name p.(pcontext); Ast.preturn := trans p.(preturn);
     Ast.pinvert := Some (map trans p.(pindices)) |}.

Definition tred_erased_branch (br : branch term) : Ast.branch Ast.term :=
  {| Ast.bcontext := map decl_name br.(bcontext); Ast.bbody := trans br.(bbody) |}.

Lemma tred_trans_case ci p c brs :
  trans (tCase ci p c brs) = Ast.tCase ci (tred_erased_predicate p) (trans c) (map tred_erased_branch brs).
Proof. reflexivity. Qed.

Lemma tred_trans_fix mfix idx : trans (tFix mfix idx) = Ast.tFix (map tred_erased_def mfix) idx.
Proof. reflexivity. Qed.

Lemma tred_trans_cofix mfix idx : trans (tCoFix mfix idx) = Ast.tCoFix (map tred_erased_def mfix) idx.
Proof. reflexivity. Qed.

Lemma tred_trans_fix_context ds :
  trans_local (fix_context ds) = tred_fix_context (map tred_erased_def ds).
Proof.
  unfold trans_local, fix_context, tred_fix_context.
  rw map_rev map_mapi mapi_map. f_equal. apply mapi_ext. intros k d.
  unfold trans_decl, Ast.Env.vass. cbn. now rw tred_trans_lift.
Qed.

Lemma tred_trans_recursive_subst is_cofix ds :
  map trans ((if is_cofix then cofix_subst else fix_subst) ds) =
  tred_recursive_subst is_cofix (map tred_erased_def ds).
Proof.
  destruct is_cofix; unfold fix_subst, cofix_subst, tred_recursive_subst; rw length_map;
  generalize (List.length ds); intro n; induction n as [|n ih]; cbn; try reflexivity; now rw ih.
Qed.

Lemma tred_trans_unfold_fix ds idx :
  tred_unfold false (map tred_erased_def ds) idx =
  option_map (fun result => (fst result, trans (snd result))) (unfold_fix ds idx).
Proof.
  unfold tred_unfold, unfold_fix. rw nth_error_map.
  destruct (nth_error ds idx) as [d|]; [|reflexivity].
  cbn [option_map tred_erased_def]. rw tred_trans_subst.
  now rw -(tred_trans_recursive_subst false).
Qed.

Lemma tred_trans_unfold_cofix ds idx :
  tred_unfold true (map tred_erased_def ds) idx =
  option_map (fun result => (fst result, trans (snd result))) (unfold_cofix ds idx).
Proof.
  unfold tred_unfold, unfold_cofix. rw nth_error_map.
  destruct (nth_error ds idx) as [d|]; [|reflexivity].
  cbn [option_map tred_erased_def]. rw tred_trans_subst.
  now rw -(tred_trans_recursive_subst true).
Qed.

(** ** The erased environment *)

Lemma tred_map_option_out_nth {A B} (f : A -> option B) l l' i y :
  map_option_out (map f l) = Some l' -> nth_error l' i = Some y ->
  ∑ x, (nth_error l i = Some x) × (f x = Some y).
Proof.
  induction l as [|x l ih] in l', i |- *; cbn.
  - intro e. injection e as <-. destruct i; discriminate.
  - destruct (f x) as [fx|] eqn:fx_eq; [|discriminate].
    destruct (map_option_out (map f l)) as [tl|] eqn:tl_eq; [|discriminate].
    intro e. injection e as <-. destruct i as [|i]; cbn.
    + intro e. injection e as <-. exists x. split; [reflexivity|exact fx_eq].
    + intro sel. exact (ih tl i eq_refl sel).
Qed.

Lemma tred_lookup_trans {ds ds' kn d'} :
  trans_global_decls ds = Some ds' -> tred_lookup ds' kn = Some d' ->
  ∑ d, (In (kn, d) ds) × (trans_global_decl kn d = Some d').
Proof.
  induction ds as [|[kn0 d0] ds ih] in ds' |- *; unfold trans_global_decls; cbn.
  - intro e. injection e as <-. discriminate.
  - destruct (trans_global_decl kn0 d0) as [g|] eqn:g_eq; cbn; [|discriminate].
    destruct (map_option_out _) as [tl|] eqn:tl_eq; [|discriminate].
    intro e. injection e as <-. cbn.
    destruct (eqb kn0 kn) eqn:same.
    + apply ReflectEq.eqb_eq in same. subst kn0. intro e. injection e as <-.
      exists d0. split; [left; reflexivity|exact g_eq].
    + intro found. destruct (ih tl tl_eq found) as [d [inside tr]].
      exists d. split; [right; exact inside|exact tr].
Qed.

(** The same under the engines' agreement ([StagedAgree]): the engine's
    declarations are those of a suffix of the environment. *)
Lemma tred_lookup_agree {ds ds' kn d'} :
  StagedAgree.env_agree ds ds' -> tred_lookup ds' kn = Some d' ->
  ∑ d, (In (kn, d) ds) × (trans_global_decl kn d = Some d').
Proof.
  intros agree found. destruct (StagedAgree.agree_prefix agree) as [pre [rest [-> [translated _]]]].
  destruct (tred_lookup_trans translated found) as [d [inside tr]].
  exists d. split; [apply in_or_app; right; exact inside|exact tr].
Qed.

Section Environment.
Context {Σ : global_env} {decls : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.(declarations) decls).

Lemma tred_constant_trans {c cb'} :
  tred_constant decls c = Some cb' ->
  ∑ cb, (declared_constant Σ c cb) × (trans_constant_body cb = cb').
Proof.
  unfold tred_constant. destruct (tred_lookup decls c) as [d'|] eqn:found; [|discriminate].
  destruct (tred_lookup_agree translated found) as [d [inside tr]].
  destruct d as [cb|md]; cbn in tr.
  - injection tr as <-. intro e. injection e as <-. exists cb. split; [exact inside|reflexivity].
  - destruct (trans_minductive_body c md); cbn in tr; [|discriminate].
    injection tr as <-. discriminate.
Qed.

Lemma tred_inductive_trans {ind md' id'} :
  tred_inductive decls ind = Some (md', id') ->
  ∑ md id, (declared_inductive Σ ind md id) ×
    (trans_minductive_body ind.(inductive_mind) md = Some md') ×
    (trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some id').
Proof.
  unfold tred_inductive. destruct (tred_lookup decls ind.(inductive_mind)) as [d'|] eqn:found; [|discriminate].
  destruct (tred_lookup_agree translated found) as [d [inside tr]].
  destruct d' as [cb'|md0']; [discriminate|].
  destruct (nth_error (Ast.Env.ind_bodies md0') (inductive_ind ind)) as [id0'|] eqn:sel; cbn; [|discriminate].
  intro e. injection e as <- <-.
  destruct d as [cb|md]; cbn in tr; [discriminate|].
  destruct (trans_minductive_body (inductive_mind ind) md) as [md1|] eqn:block; cbn in tr; [|discriminate].
  injection tr as ->.
  pose proof block as block'. unfold trans_minductive_body in block'.
  destruct (map_option_out _) as [bodies|] eqn:bodies_eq; [|discriminate].
  injection block' as <-. cbn in sel.
  destruct (tred_map_option_out_nth _ _ _ _ _ bodies_eq sel) as [id [sel' tr']].
  exists md, id. split; [split; [exact inside|exact sel']|]. split; [exact block|exact tr'].
Qed.
End Environment.

Lemma tred_translated_block kn md md' :
  trans_minductive_body kn md = Some md' ->
  (md'.(Ast.Env.ind_params) = trans_local md.(ind_params)) ×
  (md'.(Ast.Env.ind_universes) = md.(ind_universes)) ×
  (#|md'.(Ast.Env.ind_bodies)| = #|md.(ind_bodies)|).
Proof.
  unfold trans_minductive_body.
  destruct (map_option_out _) as [bodies|] eqn:translated; [|discriminate].
  intro same. injection same as <-. cbn. split; [reflexivity|]. split; [reflexivity|].
  pose proof (map_option_out_length _ _ translated) as lengths.
  rw length_map in lengths. symmetry. exact lengths.
Qed.

Lemma tred_translated_body kn count npars u id id' :
  trans_one_ind_body kn count npars u id = Some id' ->
  (id'.(Ast.Env.ind_ctors) = map (trans_constructor_body kn count npars u) id.(ind_ctors)) ×
  (id'.(Ast.Env.ind_relevance) = id.(ind_relevance)) ×
  (id'.(Ast.Env.ind_indices) = trans_local id.(ind_indices)).
Proof.
  unfold trans_one_ind_body. destruct (ind_kelim id); [|discriminate].
  intro e. injection e as <-. cbn. split; [reflexivity|split; reflexivity].
Qed.

(** ** The contexts [red1t] computes from the declarations *)

(** Two contexts with the same let bodies at the same positions: all that
    [red1t] reads of a context. *)
Definition bodies_agree (Γ Δ : Ast.Env.context) : Prop :=
  Forall2 (fun d d' => d.(TemplateBasicAst.decl_body) = d'.(TemplateBasicAst.decl_body)) Γ Δ.

Lemma bodies_agree_refl Γ : bodies_agree Γ Γ.
Proof. induction Γ; constructor; auto. Qed.

Lemma tred_context_values_outer_agree Γ Δ values args :
  bodies_agree Γ Δ ->
  tred_context_values_outer Γ values args = tred_context_values_outer Δ values args.
Proof.
  intro agree. induction agree as [|d d' Γ Δ same rest ih] in values, args |- *; [reflexivity|].
  cbn. rw same. destruct (TemplateBasicAst.decl_body d'); [apply ih|].
  destruct args; [reflexivity|apply ih].
Qed.

Lemma tred_context_values_agree Γ Δ args :
  bodies_agree Γ Δ -> tred_context_values Γ args = tred_context_values Δ args.
Proof.
  intro agree. unfold tred_context_values.
  rw (tred_context_values_outer_agree (List.rev Γ) (List.rev Δ)); [|reflexivity].
  unfold bodies_agree in *. now apply Forall2_rev.
Qed.

Lemma tred_context_names_length names Γ Δ :
  tred_context_names names Γ = Some Δ -> #|names| = #|Γ|.
Proof.
  induction names as [|na names ih] in Γ, Δ |- *; destruct Γ as [|d Γ]; cbn; try discriminate; [reflexivity|].
  destruct (tred_context_names names Γ) as [Δ'|] eqn:rest; cbn; [|discriminate].
  intros _. f_equal. exact (ih Γ Δ' rest).
Qed.

Lemma tred_parameter_values_trans md md' inst params values :
  md'.(Ast.Env.ind_params) = trans_local md.(ind_params) ->
  tred_parameter_values md' inst (map trans params) = Some values ->
  ∑ s, (values = map trans s) × context_subst (subst_instance inst md.(ind_params)) params s.
Proof.
  intro eparams. unfold tred_parameter_values. rw eparams -tred_trans_local_subst_instance.
  rw tred_context_values_trans.
  destruct (make_context_subst _ _ _) as [s|] eqn:made; cbn; [|discriminate].
  intro e. injection e as <-. exists s. split; [reflexivity|].
  pose proof (make_context_subst_spec _ _ _ made) as spec. now rw List.rev_involutive in spec.
Qed.

Lemma tred_inst_context s inst params Γp Δ :
  context_subst (subst_instance inst Γp) params s ->
  subst_context s 0 (subst_instance inst Δ) = inst_case_context params inst (expand_lets_ctx Γp Δ).
Proof.
  intro sub. rw (context_subst_subst_extended_subst _ _ _ sub).
  rw subst_context_map_subst_expand_lets.
  - pose proof (context_subst_length2 sub) as size. rw List.length_rev. exact (eq_sym size).
  - unfold inst_case_context. now rw subst_instance_expand_lets_ctx.
Qed.

Section Contexts.
Context {ind : inductive} {mdecl : mutual_inductive_body} {md : Ast.Env.mutual_inductive_body}
  (block : trans_minductive_body ind.(inductive_mind) mdecl = Some md).

(** The context [red1t] gives a branch is the erasure of the one [red1a]
    gives it ([ra_case_br]'s [case_branch_context]), exactly. *)
Theorem tred_branch_context_trans cdecl inst params names fields :
  tred_branch_context ind md
    (trans_constructor_body ind.(inductive_mind) #|mdecl.(ind_bodies)| #|mdecl.(ind_params)|
      (Instance.of_level_instance (abstract_instance mdecl.(ind_universes))) cdecl)
    inst (map trans params) names = Some fields ->
  fields = trans_local (case_branch_context_gen ind mdecl params inst names cdecl).
Proof.
  destruct (tred_translated_block _ _ _ block) as [eparams [euniv elen]].
  unfold tred_branch_context.
  destruct (tred_parameter_values md inst (map trans params)) as [values|] eqn:pv; [|discriminate].
  destruct (tred_parameter_values_trans mdecl md inst params values eparams pv) as [s [-> sub]].
  cbn [trans_constructor_body Ast.Env.cstr_args].
  unfold tred_abstract_instance. rw euniv eparams trans_local_length -elen.
  rw tred_restore_context -tred_trans_local_subst_instance -tred_trans_subst_context.
  rw (tred_inst_context s inst params _ _ sub).
  intro named. pose proof (tred_context_names_length _ _ _ named) as size.
  rw tred_context_names_trans in named.
  { rw size trans_local_length. reflexivity. }
  injection named as <-. reflexivity.
Qed.

(** The context [red1t] gives a return type agrees on its let bodies with
    the erasure of [ra_case_ret]'s [case_predicate_context] (the self
    binder's type is spelled differently; both are assumptions). *)
Theorem tred_predicate_context_agree ci idecl id p Δ :
  ci.(ci_ind) = ind ->
  trans_one_ind_body ind.(inductive_mind) #|mdecl.(ind_bodies)| #|mdecl.(ind_params)|
    (Instance.of_level_instance (abstract_instance mdecl.(ind_universes))) idecl = Some id ->
  tred_predicate_context ci md id (tred_erased_predicate p) = Some Δ ->
  bodies_agree Δ (trans_local (case_predicate_context ci.(ci_ind) mdecl idecl p)).
Proof.
  intros -> body. destruct (tred_translated_block _ _ _ block) as [eparams [euniv elen]].
  destruct (tred_translated_body _ _ _ _ _ _ body) as [_ [_ eindices]].
  unfold tred_predicate_context. cbn [tred_erased_predicate Ast.puinst Ast.pparams Ast.pcontext].
  destruct (tred_parameter_values md (puinst p) (map trans (pparams p))) as [values|] eqn:pv; [|discriminate].
  destruct (tred_parameter_values_trans mdecl md _ _ values eparams pv) as [s [-> sub]].
  rw eindices -tred_trans_local_subst_instance -tred_trans_subst_context.
  rw (tred_inst_context s _ _ _ _ sub).
  destruct (pcontext p) as [|self names] eqn:pctx; cbn [map]; [discriminate|].
  destruct (tred_context_names _ _) as [indices|] eqn:named; cbn; [|discriminate].
  intro e. injection e as <-.
  pose proof (tred_context_names_length _ _ _ named) as size.
  rw tred_context_names_trans in named.
  { rw size trans_local_length. reflexivity. }
  injection named as <-.
  unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
  rw pctx. unfold ind_predicate_context, inst_case_context. cbn [forget_types map].
  rw [subst_instance _ (_ :: _)]/= subst_context_snoc. cbn [map2].
  unfold trans_local at 1. cbn [map]. constructor; [reflexivity|].
  fold (trans_local (map2 set_binder_name (map decl_name names)
    (subst_context (List.rev (pparams p)) 0 (subst_instance (puinst p) (expand_lets_ctx (ind_params mdecl) (ind_indices idecl)))))).
  apply bodies_agree_refl.
Qed.
End Contexts.

(** ** [origin_ready]: the annotated data the erasure forgets agrees with
    what [red1t] reads instead

    Each condition is a consequence of typing, for the WP that proves
    [typing Σ Γ t A -> origin_ready Σ t] (WP-C3, which needs it to iterate
    [origin_syntactic] along a typed reduction sequence):
    - [construct_head f = false] at every application node: [type_App] types
      the function at a product, while a constructor node and an
      application of one are typed at a [tInd] node ([type_Construct]),
      which no product is convertible to.
    - [case_shape_ready]: [type_Case]'s [case_branch_typing] states
      [eq_context_upto_names br.(bcontext) (cstr_branch_context ci mdecl cdecl)]
      for every branch, for the declaration of the derivation (unique in a
      well-formed environment).
    - [fix_spine_ready]: the binder that [tred_fix_relevance] reads has the
      relevance of the recursive argument's type
      ([safechecker/theories/PCUICFixArgumentRelevance.fix_argument_binder],
      from [wf] and [Property1]), and the argument's application node
      records the sort of that type in [aa_sdom] ([type_App]). *)

Fixpoint construct_head (t : term) : bool :=
  match t with
  | tApp _ _ _ _ _ f _ => construct_head f
  | tConstruct _ _ _ _ => true
  | _ => false
  end.

Definition case_shape_ready (Σ : global_env) ci (brs : list (branch term)) : Type :=
  forall mdecl idecl, declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  idecl.(ind_relevance) = Relevant ->
  forall i br cdecl, nth_error brs i = Some br -> nth_error idecl.(ind_ctors) i = Some cdecl ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl).

Definition fix_spine_ready (t : term) : Prop :=
  forall mfix idx args d a, t = mkApps (tFix mfix idx) args ->
  nth_error mfix idx = Some d -> nth_error args d.(rarg) = Some a ->
  tred_fix_relevance (map tred_erased_def mfix) idx = Some Relevant ->
  isSortRel a.(aa_sdom) Relevant.

Inductive origin_ready (Σ : global_env) : term -> Type :=
| ready_rel n : origin_ready Σ (tRel n)
| ready_var i : origin_ready Σ (tVar i)
| ready_evar n l : origin_ready Σ (tEvar n l)
| ready_sort s : origin_ready Σ (tSort s)
| ready_prod na sA sB A B :
    origin_ready Σ A -> origin_ready Σ B -> origin_ready Σ (tProd na sA sB A B)
| ready_lambda na sA sB A B t :
    origin_ready Σ A -> origin_ready Σ t -> origin_ready Σ (tLambda na sA sB A B t)
| ready_letin na sA b A t B :
    origin_ready Σ b -> origin_ready Σ A -> origin_ready Σ t ->
    origin_ready Σ (tLetIn na sA b A t B)
| ready_app na sA sB A B f a :
    construct_head f = false -> fix_spine_ready (tApp na sA sB A B f a) ->
    origin_ready Σ f -> origin_ready Σ a -> origin_ready Σ (tApp na sA sB A B f a)
| ready_const c u : origin_ready Σ (tConst c u)
| ready_ind ind u args : All (origin_ready Σ) args -> origin_ready Σ (tInd ind u args)
| ready_construct ind k u args :
    All (origin_ready Σ) args -> origin_ready Σ (tConstruct ind k u args)
| ready_case ci p c brs :
    case_shape_ready Σ ci brs ->
    All (origin_ready Σ) p.(pparams) -> All (origin_ready Σ) p.(pindices) ->
    origin_ready Σ p.(preturn) -> origin_ready Σ c ->
    All (fun br => origin_ready Σ br.(bbody)) brs ->
    origin_ready Σ (tCase ci p c brs)
| ready_proj p u pars s c : origin_ready Σ c -> origin_ready Σ (tProj p u pars s c)
| ready_fix mfix idx :
    All (fun d => origin_ready Σ d.(dtype) × origin_ready Σ d.(dbody)) mfix ->
    origin_ready Σ (tFix mfix idx)
| ready_cofix mfix idx :
    All (fun d => origin_ready Σ d.(dtype) × origin_ready Σ d.(dbody)) mfix ->
    origin_ready Σ (tCoFix mfix idx)
| ready_prim p : origin_ready Σ (tPrim p).

(** ** Spines *)

Lemma tred_mkApps_cons_isApp f a l : Ast.isApp (Ast.mkApps f (a :: l)) = true.
Proof. destruct f; reflexivity. Qed.

Lemma tred_mkApps_nonapp f l : Ast.isApp f = false -> l <> [] -> Ast.mkApps f l = Ast.tApp f l.
Proof. intros nonapp nonempty. destruct l; [congruence|]. destruct f; try discriminate; reflexivity. Qed.

Lemma tred_mkApps_tApp_inv f l g m :
  Ast.isApp f = false -> Ast.mkApps f l = Ast.tApp g m -> f = g /\ l = m.
Proof.
  intros nonapp e. destruct l as [|x l].
  - cbn in e. subst f. discriminate.
  - destruct f; try discriminate nonapp; cbn in e; injection e as -> ->; now split.
Qed.

Lemma tred_mkApps_inj f f' l l' :
  Ast.isApp f = false -> Ast.isApp f' = false -> Ast.mkApps f l = Ast.mkApps f' l' -> f = f' /\ l = l'.
Proof.
  intros nf nf' e. destruct l' as [|x l'].
  - destruct l as [|y l]; [now split|]. cbn in e. subst f'.
    destruct f; try discriminate nf; discriminate.
  - assert (e' : Ast.mkApps f l = Ast.tApp f' (x :: l')).
    { rw e. destruct f'; try discriminate nf'; reflexivity. }
    exact (tred_mkApps_tApp_inv _ _ _ _ nf e').
Qed.

Definition tred_head (t : Ast.term) : Ast.term := fst (AstUtils.decompose_app t).

Lemma tred_head_mkApps f l : tred_head (Ast.mkApps f l) = tred_head f.
Proof. destruct l; [reflexivity|]. destruct f; reflexivity. Qed.

Lemma tred_isConstruct_app_mkApps f l : tred_isConstruct_app (Ast.mkApps f l) = tred_isConstruct_app f.
Proof. destruct l; [reflexivity|]. destruct f; reflexivity. Qed.

Lemma tred_construct_head_trans t : tred_isConstruct_app (trans t) = construct_head t.
Proof.
  induction t; cbn [trans construct_head]; rw ?tred_isConstruct_app_mkApps; try assumption; try reflexivity.
  destruct prim as [? []]; reflexivity.
Qed.

Lemma ready_construct_head {Σ a} : origin_ready Σ a -> construct_head a = isConstruct_app a.
Proof. intro r. destruct r; cbn; try reflexivity. assumption. Qed.

Lemma ready_top_fix {Σ t} : origin_ready Σ t -> isApp t = true -> fix_spine_ready t.
Proof. intros r app. destruct r; try discriminate app. assumption. Qed.

Lemma isApp_mkApps_cons h x l : isApp (mkApps h (x :: l)) = true.
Proof. induction l as [|y l ih] in h, x |- *; [reflexivity|]. cbn. apply ih. Qed.

Lemma ready_mkApps_inv {Σ h spine} : origin_ready Σ (mkApps h spine) ->
  origin_ready Σ h × All (fun a => origin_ready Σ a.(aa_arg)) spine.
Proof.
  induction spine as [|x spine ih] in h |- *; cbn; intro r; [split; [exact r|constructor]|].
  destruct (ih _ r) as [rh rs]. unfold mkApp in rh. inversion rh; subst.
  split; [assumption|]. constructor; assumption.
Qed.

Lemma tred_spine t : ∑ h spine, (t = mkApps h spine) × (isApp h = false).
Proof.
  induction t; try solve [eexists _, nil; split; reflexivity].
  match goal with IH : ∑ h spine, (?f = _) × _ |- context [tApp ?na ?sA ?sB ?A ?B ?f ?a] =>
    destruct IH as [h [spine [-> nonapp]]];
    exists h, (spine ++ [mk_app_annot na sA sB A B a]) end.
  split; [|assumption]. rw mkApps_app. reflexivity.
Qed.

Lemma tred_trans_nonapp h : isApp h = false ->
  (∑ i u l, h = tInd i u l) + (∑ i k u l, h = tConstruct i k u l) + (Ast.isApp (trans h) = false).
Proof.
  intro nonapp. destruct h; try discriminate nonapp; try (right; reflexivity).
  - left; left. eexists _, _, _; reflexivity.
  - left; right. eexists _, _, _, _; reflexivity.
  - right. destruct prim as [? []]; reflexivity.
Qed.

Lemma tred_construct_scrutinee {Σ c i k u args} : origin_ready Σ c ->
  trans c = Ast.mkApps (Ast.tConstruct i k u) args ->
  ∑ nargs, (c = tConstruct i k u nargs) × (map trans nargs = args).
Proof.
  intros r e. pose proof (tred_construct_head_trans c) as head.
  rw e (ready_construct_head r) tred_isConstruct_app_mkApps in head.
  destruct c; try discriminate head. cbn [trans] in e.
  apply tred_mkApps_inj in e; [|reflexivity|reflexivity]. destruct e as [same <-]. injection same as -> -> ->.
  exists args0. split; reflexivity.
Qed.

(** ** Lists, at [Type] *)

Lemma tred_map_split {A B} (f : A -> B) l l1 b l2 :
  map f l = l1 ++ b :: l2 ->
  ∑ m1 x m2, (l = m1 ++ x :: m2) × (map f m1 = l1) × (f x = b) × (map f m2 = l2).
Proof.
  induction l1 as [|y l1 ih] in l |- *; destruct l as [|x l]; cbn; try discriminate.
  - intro e. injection e as <- <-. exists [], x, l. repeat split; reflexivity.
  - intro e. injection e as <- rest. destruct (ih l rest) as [m1 [z [m2 [-> [e1 [ez e2]]]]]].
    exists (x :: m1), z, m2. repeat split; cbn; try congruence.
Qed.

Lemma tred_app_split {A} (m1 m2 l1 l2 : list A) a :
  m1 ++ m2 = l1 ++ a :: l2 ->
  (∑ k, (m1 = l1 ++ a :: k) × (l2 = k ++ m2)) + (∑ k, (m2 = k ++ a :: l2) × (l1 = m1 ++ k)).
Proof.
  induction l1 as [|y l1 ih] in m1 |- *; destruct m1 as [|x m1]; cbn.
  - intro e. right. exists []. split; [exact e|reflexivity].
  - intro e. injection e as -> <-. left. exists m1. split; reflexivity.
  - intro e. right. exists (y :: l1). split; [exact e|reflexivity].
  - intro e. injection e as -> rest. destruct (ih m1 rest) as [[k [-> ->]]|[k [-> ->]]].
    + left. exists k. split; reflexivity.
    + right. exists k. split; reflexivity.
Qed.

Lemma tred_firstn_middle {A} (l r : list A) x : firstn #|l| (l ++ x :: r) = l.
Proof. induction l; cbn; congruence. Qed.

Lemma tred_skipn_middle {A} (l r : list A) x : skipn (S #|l|) (l ++ x :: r) = r.
Proof. induction l; cbn; [reflexivity|]. exact IHl. Qed.

Lemma tred_nth_middle {A} (l r : list A) x : nth_error (l ++ x :: r) #|l| = Some x.
Proof. induction l; cbn; [reflexivity|]. exact IHl. Qed.

Lemma tred_OnOne2_middle {A} (P : A -> A -> Type) l r x y :
  P x y -> OnOne2 P (l ++ x :: r) (l ++ y :: r).
Proof. intro p. apply OnOne2_app. constructor. exact p. Qed.

(** ** [red1a] along a spine *)

Section Red1aSpine.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} (Σ : global_env_ext).

Lemma red1a_mkApps_l Γ f f' l :
  red1a Σ Γ f f' -> red1a Σ Γ (mkApps f l) (mkApps f' l).
Proof.
  induction l as [|x l ih] in f, f' |- *; cbn; intro step; [exact step|].
  apply ih. unfold mkApp. apply ra_app_l. exact step.
Qed.

Definition tred_set_arg (x : app_annot) v : app_annot :=
  mk_app_annot x.(aa_name) x.(aa_sdom) x.(aa_scod) x.(aa_dom) x.(aa_cod) v.

Lemma red1a_mkApps_r Γ h s1 x s2 v :
  red1a Σ Γ x.(aa_arg) v ->
  red1a Σ Γ (mkApps h (s1 ++ x :: s2)) (mkApps h (s1 ++ tred_set_arg x v :: s2)).
Proof.
  intro step. rw !mkApps_app. cbn [mkApps]. apply red1a_mkApps_l.
  unfold mkApp, tred_set_arg. cbn. apply ra_app_r. exact step.
Qed.
End Red1aSpine.

Lemma tred_trans_spine_set h s1 x s2 v :
  trans (mkApps h (s1 ++ tred_set_arg x v :: s2)) =
  Ast.mkApps (trans h) (map (fun a => trans a.(aa_arg)) s1 ++ trans v :: map (fun a => trans a.(aa_arg)) s2).
Proof. rw trans_mkApps map_app. reflexivity. Qed.

(** ** Inverting the erasure *)

Ltac tred_inv H :=
  match type of H with trans ?t = _ =>
    destruct t; cbn [trans] in H; try discriminate H;
    try (match type of H with
      | Ast.mkApps _ (_ :: _) = _ =>
          apply (f_equal Ast.isApp) in H; rw tred_mkApps_cons_isApp in H; cbn in H; discriminate H
      end);
    try (match type of H with
      | Ast.mkApps _ (map trans ?l) = _ => destruct l; cbn in H; discriminate H
      end);
    try (match type of H with
      | trans_prim _ ?p = _ => destruct p as [? []]; cbn in H; discriminate H
      end)
  end.

Lemma tred_rel_inv {t i} : trans t = Ast.tRel i -> t = tRel i.
Proof. intro e. tred_inv e. injection e as ->. reflexivity. Qed.

Lemma tred_const_inv {t c u} : trans t = Ast.tConst c u -> t = tConst c u.
Proof. intro e. tred_inv e. injection e as -> ->. reflexivity. Qed.

Lemma tred_prod_inv {t na A B} : trans t = Ast.tProd na A B ->
  ∑ sA sB A0 B0, (t = tProd na sA sB A0 B0) × (A = trans A0) × (B = trans B0).
Proof. intro e. tred_inv e. injection e; intros; subst. eexists _, _, _, _. repeat split; reflexivity. Qed.

Lemma tred_lambda_inv {t na A b} : trans t = Ast.tLambda na A b ->
  ∑ sA sB A0 B0 b0, (t = tLambda na sA sB A0 B0 b0) × (A = trans A0) × (b = trans b0).
Proof. intro e. tred_inv e. injection e; intros; subst. eexists _, _, _, _, _. repeat split; reflexivity. Qed.

Lemma tred_letin_inv {t na b A t'} : trans t = Ast.tLetIn na b A t' ->
  ∑ sA b0 A0 t0 B0, (t = tLetIn na sA b0 A0 t0 B0) × (b = trans b0) × (A = trans A0) × (t' = trans t0).
Proof. intro e. tred_inv e. injection e; intros; subst. eexists _, _, _, _, _. repeat split; reflexivity. Qed.

Lemma tred_case_inv {t ci p c brs} : trans t = Ast.tCase ci p c brs ->
  ∑ p0 c0 brs0, (t = tCase ci p0 c0 brs0) × (p = tred_erased_predicate p0) × (c = trans c0) ×
    (brs = map tred_erased_branch brs0).
Proof. intro e. tred_inv e. injection e; intros; subst. eexists _, _, _. repeat split; reflexivity. Qed.

Lemma tred_proj_inv {t p c} : trans t = Ast.tProj p c ->
  ∑ u pars s c0, (t = tProj p u pars s c0) × (c = trans c0).
Proof. intro e. tred_inv e. injection e; intros; subst. eexists _, _, _, _. repeat split; reflexivity. Qed.

Lemma tred_fix_inv {t mfix idx} : trans t = Ast.tFix mfix idx ->
  ∑ mfix0, (t = tFix mfix0 idx) × (mfix = map tred_erased_def mfix0).
Proof. intro e. tred_inv e. injection e; intros; subst. eexists _. repeat split; reflexivity. Qed.

Lemma tred_cofix_inv {t mfix idx} : trans t = Ast.tCoFix mfix idx ->
  ∑ mfix0, (t = tCoFix mfix0 idx) × (mfix = map tred_erased_def mfix0).
Proof. intro e. tred_inv e. injection e; intros; subst. eexists _. repeat split; reflexivity. Qed.

Lemma tred_head_contradiction {f l g m} :
  Ast.mkApps f l = Ast.tApp g m -> tred_head f <> tred_head g -> Ast.isApp g = false -> False.
Proof.
  intros e diff ng. apply (f_equal tred_head) in e. rw tred_head_mkApps in e.
  unfold tred_head at 2 in e. cbn in e. apply diff. rw e. destruct g; try discriminate ng; reflexivity.
Qed.

(** ** The origin lemma *)

Lemma tred_middle_nonnil {A} (l r : list A) x : l ++ x :: r <> [].
Proof. destruct l; discriminate. Qed.

Ltac tred_nonnil := let E := fresh in intro E; apply (f_equal (@length _)) in E;
  rw ?length_app in E; cbn in E; lia.

Lemma tred_mkApps_middle f l x r :
  Ast.isApp f = false -> Ast.mkApps f (l ++ x :: r) = Ast.tApp f (l ++ x :: r).
Proof. intro nonapp. apply tred_mkApps_nonapp; [exact nonapp|apply tred_middle_nonnil]. Qed.

Section Origin.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {decls : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(declarations) decls).

Lemma tred_agree_cons d d' Γt Γ :
  d.(TemplateBasicAst.decl_body) = (trans_decl d').(TemplateBasicAst.decl_body) ->
  bodies_agree Γt (trans_local Γ) -> bodies_agree (d :: Γt) (trans_local (d' :: Γ)).
Proof. intros same agree. constructor; assumption. Qed.

Lemma tred_agree_app Δ Δ' Γt Γ :
  bodies_agree Δ (trans_local Δ') -> bodies_agree Γt (trans_local Γ) ->
  bodies_agree (Δ ++ Γt) (trans_local (Γ ,,, Δ')).
Proof. intros agreeΔ agree. unfold trans_local. rw map_app. now apply Forall2_app. Qed.

Theorem origin_gen Γt raw raw' : red1t decls Γt raw raw' ->
  forall Γ t, bodies_agree Γt (trans_local Γ) -> trans t = raw -> origin_ready Σ t ->
  ∑ u, (trans u = raw') × red1a Σ Γ t u.
Proof.
  induction 1 as [Γt na A b a args|Γt na b A t|Γt i d body nth body_eq|Γt c u cb body found body_eq
    |Γt ci p c u args brs md id cd br fields values found relevant ctor branch fields_eq npars values_eq
    |Γt mfix idx args narg fn arg unfolded selected constructor relevant
    |Γt p mfix idx args narg fn unfolded|Γt p u args arg selected
    |Γt na A A' B r IH|Γt na A B B' r IH|Γt na A A' t r IH|Γt na A t t' r IH
    |Γt na b b' A t r IH|Γt na b A A' t r IH|Γt na b A t t' r IH
    |Γt f f' args r IH|Γt f l1 a a' l2 r IH
    |Γt ci p l1 a a' l2 c brs params r IH|Γt ci p l1 a a' l2 c brs indices r IH
    |Γt ci p md id Δ ret' c brs found context r IH|Γt ci p c c' brs r IH
    |Γt ci p c l1 br b' l2 md id cd Δ found ctor context r IH
    |Γt p c c' r IH|Γt l1 d ty' l2 idx r IH|Γt l1 d body' l2 idx r IH
    |Γt l1 d ty' l2 idx r IH|Γt l1 d body' l2 idx r IH];
    intros Γ t0 agree e ready.
  - (* beta *)
    destruct (tred_spine t0) as [h [sp [-> nonapp]]]. rw trans_mkApps in e.
    destruct (tred_trans_nonapp h nonapp) as [[[i [u [l ->]]]|[i [k [u [l ->]]]]]|happ].
    1,2: exfalso; cbn [trans] in e; rw AstUtils.mkApps_app in e;
      exact (tred_head_contradiction e ltac:(discriminate) eq_refl).
    destruct (tred_mkApps_tApp_inv _ _ _ _ happ e) as [eh esp].
    destruct (tred_lambda_inv eh) as [sA [sB [A0 [B0 [b0 [-> [-> ->]]]]]]].
    destruct sp as [|x sp]; [discriminate|]. cbn [map] in esp. injection esp as ea eargs.
    exists (mkApps (b0 {0 := x.(aa_arg)}) sp). split.
    + rw trans_mkApps tred_trans_subst. cbn [map]. now rw ea eargs.
    + cbn [mkApps]. apply red1a_mkApps_l. unfold mkApp. apply ra_beta.
  - (* zeta *)
    destruct (tred_letin_inv e) as [sA [b0 [A0 [t1 [B0 [-> [-> [-> ->]]]]]]]].
    exists (t1 {0 := b0}). split; [now rw tred_trans_subst|]. apply ra_zeta.
  - (* rel *)
    rw (tred_rel_inv e).
    destruct (nth_error Γ i) as [decl|] eqn:nthΓ.
    2:{ exfalso. pose proof (Forall2_length agree) as size. rw trans_local_length in size.
        apply nth_error_None in nthΓ. pose proof (nth_error_Some_length nth) as bound.
        unfold Ast.Env.context, Ast.Env.context_decl in *. lia. }
    assert (same : d.(TemplateBasicAst.decl_body) = (trans_decl decl).(TemplateBasicAst.decl_body)).
    { destruct (Forall2_nth_error_Some_l _ _ _ _ _ _ _ nth agree) as [d' [nth' same]].
      unfold trans_local in nth'. rw nth_error_map nthΓ in nth'. injection nth' as <-. exact same. }
    rw body_eq in same. unfold trans_decl in same. cbn in same.
    destruct (decl_body decl) as [b0|] eqn:bodyΓ; cbn in same; [|discriminate].
    injection same as ->.
    exists (lift0 (S i) b0). split; [now rw tred_trans_lift|]. eapply ra_rel; eassumption.
  - (* delta *)
    rw (tred_const_inv e).
    destruct (tred_constant_trans translated found) as [cb0 [declared <-]].
    cbn in body_eq. destruct (cst_body cb0) as [b0|] eqn:body0; cbn in body_eq; [|discriminate].
    injection body_eq as <-.
    exists (b0@[u]). split; [now rw tred_trans_subst_instance|]. eapply ra_delta; eassumption.
  - (* iota *)
    destruct (tred_case_inv e) as [p0 [c0 [brs0 [-> [-> [ec ->]]]]]].
    inversion ready; subst.
    destruct (tred_construct_scrutinee (Σ := Σ) (c := c0) ltac:(assumption) (eq_sym ec)) as [nargs [-> <-]].
    destruct (tred_inductive_trans translated found) as [mdecl [idecl [declared [block body]]]].
    destruct (tred_translated_body _ _ _ _ _ _ body) as [ectors [erel _]].
    rw erel in relevant.
    rw ectors nth_error_map in ctor.
    destruct (nth_error (ind_ctors idecl) c) as [cdecl|] eqn:ctor0; cbn in ctor; [|discriminate].
    injection ctor as <-.
    rw nth_error_map in branch.
    destruct (nth_error brs0 c) as [br0|] eqn:branch0; cbn in branch; [|discriminate].
    injection branch as <-.
    cbn [tred_erased_predicate tred_erased_branch Ast.puinst Ast.pparams Ast.bcontext Ast.bbody] in fields_eq |- *.
    pose proof (tred_branch_context_trans block _ _ _ _ _ fields_eq) as efields.
    match goal with H : case_shape_ready _ _ _ |- _ =>
      pose proof (H mdecl idecl declared relevant c br0 cdecl branch0 ctor0) as shape end.
    change (case_branch_context_gen (ci_ind ci) mdecl (pparams p0) (puinst p0) (map decl_name (bcontext br0)) cdecl)
      with (case_branch_context (ci_ind ci) mdecl p0 (forget_types (bcontext br0)) cdecl) in efields.
    rw (case_branch_context_eq shape) in efields. subst fields.
    rw -map_skipn tred_context_values_trans in values_eq.
    destruct (make_context_subst _ _ _) as [s|] eqn:made; cbn in values_eq; [|discriminate].
    injection values_eq as <-.
    pose proof (make_context_subst_spec _ _ _ made) as sub. rw List.rev_involutive in sub.
    exists (iota_red ci.(ci_npar) p0 nargs br0). split.
    + unfold iota_red. rw -(context_subst_subst_expand_lets _ _ _ _ _ sub). now rw tred_trans_subst.
    + eapply ra_iota; try eassumption.
      pose proof (context_subst_length2 sub) as size.
      rw length_skipn /inst_case_branch_context inst_case_context_assumptions in size.
      rw length_map in npars. lia.
  - (* fix *)
    pose proof ready as ready_t0.
    destruct (tred_spine t0) as [h [sp [-> nonapp]]]. rw trans_mkApps in e.
    destruct (tred_trans_nonapp h nonapp) as [[[i [u [l ->]]]|[i [k [u [l ->]]]]]|happ].
    1,2: exfalso; cbn [trans] in e; rw AstUtils.mkApps_app in e;
      exact (tred_head_contradiction e ltac:(discriminate) eq_refl).
    destruct (tred_mkApps_tApp_inv _ _ _ _ happ e) as [eh esp].
    destruct (tred_fix_inv eh) as [mfix0 [-> ->]].
    destruct (ready_mkApps_inv ready) as [_ ready_args].
    rw tred_trans_unfold_fix in unfolded.
    destruct (unfold_fix mfix0 idx) as [[narg0 fn0]|] eqn:uf; cbn in unfolded; [|discriminate].
    injection unfolded as <- <-.
    rw -esp nth_error_map in selected.
    destruct (nth_error sp narg0) as [x|] eqn:sel; cbn in selected; [|discriminate].
    injection selected as <-.
    pose proof (All_nth_error _ _ _ _ _ ready_args sel) as ready_x. cbn in ready_x.
    rw tred_construct_head_trans (ready_construct_head ready_x) in constructor.
    destruct sp as [|y sp']; [destruct narg0; discriminate|].
    pose proof (ready_top_fix ready_t0 (isApp_mkApps_cons _ _ _)) as fixready.
    pose proof uf as uf'. unfold unfold_fix in uf'.
    destruct (nth_error mfix0 idx) as [dd|] eqn:nd; [|discriminate]. injection uf' as rarg_eq _.
    rw -rarg_eq in sel.
    pose proof (fixready mfix0 idx (y :: sp') dd x eq_refl nd sel relevant) as rel.
    exists (mkApps fn0 (y :: sp')). split.
    + rw trans_mkApps. now rw esp.
    + eapply ra_fix; try eassumption.
      * unfold is_constructor. rw nth_error_map -rarg_eq sel. exact constructor.
      * now rw -rarg_eq.
  - (* cofix_proj *)
    destruct (tred_proj_inv e) as [u0 [pars [s [c0 [-> ec]]]]].
    destruct (tred_spine c0) as [h [sp [-> nonapp]]]. rw trans_mkApps in ec.
    destruct (tred_trans_nonapp h nonapp) as [[[i [u [l ->]]]|[i [k [u [l ->]]]]]|happ].
    1,2: exfalso; cbn [trans] in ec; rw AstUtils.mkApps_app in ec;
      apply (f_equal tred_head) in ec; rw !tred_head_mkApps in ec; discriminate ec.
    apply tred_mkApps_inj in ec; [|reflexivity|exact happ]. destruct ec as [eh esp].
    destruct (tred_cofix_inv (eq_sym eh)) as [mfix0 [-> ->]].
    rw tred_trans_unfold_cofix in unfolded.
    destruct (unfold_cofix mfix0 idx) as [[narg0 fn0]|] eqn:uf; cbn in unfolded; [|discriminate].
    injection unfolded as <- <-.
    exists (tProj p u0 pars s (mkApps fn0 sp)). split.
    + cbn [trans]. rw trans_mkApps. now rw esp.
    + eapply ra_cofix_proj. exact uf.
  - (* proj *)
    destruct (tred_proj_inv e) as [u0 [pars [s [c0 [-> ec]]]]].
    inversion ready; subst.
    destruct (tred_construct_scrutinee (Σ := Σ) (c := c0) ltac:(assumption) (eq_sym ec)) as [nargs [-> <-]].
    rw nth_error_map in selected.
    destruct (nth_error nargs (proj_npars p + proj_arg p)) as [a0|] eqn:sel; cbn in selected; [|discriminate].
    injection selected as <-.
    exists a0. split; [reflexivity|]. eapply ra_proj; eassumption.
  - (* prod_l *)
    destruct (tred_prod_inv e) as [sA [sB [A0 [B0 [-> [-> ->]]]]]]. inversion ready; subst.
    destruct (IH Γ A0 agree eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tProd na sA sB v B0). split; [cbn; now rw ev|]. now apply ra_prod_l.
  - (* prod_r *)
    destruct (tred_prod_inv e) as [sA [sB [A0 [B0 [-> [-> ->]]]]]]. inversion ready; subst.
    destruct (IH (Γ ,, vass na sA A0) B0 ltac:(apply tred_agree_cons; [reflexivity|exact agree]) eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tProd na sA sB A0 v). split; [cbn; now rw ev|]. now apply ra_prod_r.
  - (* lam_l *)
    destruct (tred_lambda_inv e) as [sA [sB [A0 [B0 [b0 [-> [-> ->]]]]]]]. inversion ready; subst.
    destruct (IH Γ A0 agree eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tLambda na sA sB v B0 b0). split; [cbn; now rw ev|]. now apply ra_lam_l.
  - (* lam_r *)
    destruct (tred_lambda_inv e) as [sA [sB [A0 [B0 [b0 [-> [-> ->]]]]]]]. inversion ready; subst.
    destruct (IH (Γ ,, vass na sA A0) b0 ltac:(apply tred_agree_cons; [reflexivity|exact agree]) eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tLambda na sA sB A0 B0 v). split; [cbn; now rw ev|]. now apply ra_lam_r.
  - (* let_d *)
    destruct (tred_letin_inv e) as [sA [b0 [A0 [t1 [B0 [-> [-> [-> ->]]]]]]]]. inversion ready; subst.
    destruct (IH Γ b0 agree eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tLetIn na sA v A0 t1 B0). split; [cbn; now rw ev|]. now apply ra_let_d.
  - (* let_ty *)
    destruct (tred_letin_inv e) as [sA [b0 [A0 [t1 [B0 [-> [-> [-> ->]]]]]]]]. inversion ready; subst.
    destruct (IH Γ A0 agree eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tLetIn na sA b0 v t1 B0). split; [cbn; now rw ev|]. now apply ra_let_ty.
  - (* let_b *)
    destruct (tred_letin_inv e) as [sA [b0 [A0 [t1 [B0 [-> [-> [-> ->]]]]]]]]. inversion ready; subst.
    destruct (IH (Γ ,, vdef na sA b0 A0) t1 ltac:(apply tred_agree_cons; [reflexivity|exact agree]) eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tLetIn na sA b0 A0 v B0). split; [cbn; now rw ev|]. now apply ra_let_b.
  - (* app_l *)
    destruct (tred_spine t0) as [h [sp [-> nonapp]]]. rw trans_mkApps in e.
    destruct (tred_trans_nonapp h nonapp) as [[[i [u [l ->]]]|[i [k [u [l ->]]]]]|happ].
    1,2: exfalso; cbn [trans] in e; rw AstUtils.mkApps_app in e;
      apply tred_mkApps_tApp_inv in e; [|reflexivity]; destruct e as [<- _]; inversion r.
    destruct (tred_mkApps_tApp_inv _ _ _ _ happ e) as [eh esp].
    destruct (ready_mkApps_inv ready) as [ready_h _].
    destruct (IH Γ h agree eh ready_h) as [v [ev step]].
    exists (mkApps v sp). split; [rw trans_mkApps; now rw ev esp|].
    now apply red1a_mkApps_l.
  - (* app_r *)
    destruct (tred_spine t0) as [h [sp [-> nonapp]]]. rw trans_mkApps in e.
    destruct (ready_mkApps_inv ready) as [ready_h ready_sp].
    destruct (tred_trans_nonapp h nonapp) as [[[i [u [l ->]]]|[i [k [u [l ->]]]]]|happ].
    + (* an inductive node: the argument is the node's or the spine's *)
      cbn [trans] in e. rw AstUtils.mkApps_app in e.
      apply tred_mkApps_tApp_inv in e; [|reflexivity]. destruct e as [<- e].
      inversion ready_h; subst.
      destruct (tred_app_split _ _ _ _ _ e) as [[k [el ->]]|[k [esp ->]]].
      * destruct (tred_map_split _ _ _ _ _ el) as [n1 [y [n2 [-> [<- [ey <-]]]]]].
        destruct (All_app X) as [_ ready_y]. inversion ready_y; subst.
        destruct (IH Γ y agree eq_refl ltac:(assumption)) as [v [ev step]].
        exists (mkApps (tInd i u (n1 ++ v :: n2)) sp). split.
        -- rw trans_mkApps. cbn [trans]. rw AstUtils.mkApps_app !map_app /= -app_assoc /= ev.
           apply tred_mkApps_nonapp; [first [reflexivity|assumption]|tred_nonnil].
        -- apply red1a_mkApps_l. apply ra_ind_arg. now apply tred_OnOne2_middle.
      * destruct (tred_map_split _ _ _ _ _ esp) as [s1 [x [s2 [-> [<- [ex <-]]]]]].
        destruct (All_app ready_sp) as [_ ready_x]. inversion ready_x; subst.
        destruct (IH Γ x.(aa_arg) agree eq_refl ltac:(assumption)) as [v [ev step]].
        exists (mkApps (tInd i u l) (s1 ++ tred_set_arg x v :: s2)). split.
        -- rw tred_trans_spine_set. cbn [trans]. rw AstUtils.mkApps_app -app_assoc ev.
           apply tred_mkApps_nonapp; [first [reflexivity|assumption]|tred_nonnil].
        -- now apply red1a_mkApps_r.
    + (* a constructor node *)
      cbn [trans] in e. rw AstUtils.mkApps_app in e.
      apply tred_mkApps_tApp_inv in e; [|reflexivity]. destruct e as [<- e].
      inversion ready_h; subst.
      destruct (tred_app_split _ _ _ _ _ e) as [[k' [el ->]]|[k' [esp ->]]].
      * destruct (tred_map_split _ _ _ _ _ el) as [n1 [y [n2 [-> [<- [ey <-]]]]]].
        destruct (All_app X) as [_ ready_y]. inversion ready_y; subst.
        destruct (IH Γ y agree eq_refl ltac:(assumption)) as [v [ev step]].
        exists (mkApps (tConstruct i k u (n1 ++ v :: n2)) sp). split.
        -- rw trans_mkApps. cbn [trans]. rw AstUtils.mkApps_app !map_app /= -app_assoc /= ev.
           apply tred_mkApps_nonapp; [first [reflexivity|assumption]|tred_nonnil].
        -- apply red1a_mkApps_l. apply ra_construct_arg. now apply tred_OnOne2_middle.
      * destruct (tred_map_split _ _ _ _ _ esp) as [s1 [x [s2 [-> [<- [ex <-]]]]]].
        destruct (All_app ready_sp) as [_ ready_x]. inversion ready_x; subst.
        destruct (IH Γ x.(aa_arg) agree eq_refl ltac:(assumption)) as [v [ev step]].
        exists (mkApps (tConstruct i k u l) (s1 ++ tred_set_arg x v :: s2)). split.
        -- rw tred_trans_spine_set. cbn [trans]. rw AstUtils.mkApps_app -app_assoc ev.
           apply tred_mkApps_nonapp; [first [reflexivity|assumption]|tred_nonnil].
        -- now apply red1a_mkApps_r.
    + (* any other head: the argument is the spine's *)
      destruct (tred_mkApps_tApp_inv _ _ _ _ happ e) as [eh esp].
      destruct (tred_map_split _ _ _ _ _ esp) as [s1 [x [s2 [-> [<- [ex <-]]]]]].
      destruct (All_app ready_sp) as [_ ready_x]. inversion ready_x; subst.
      destruct (IH Γ x.(aa_arg) agree eq_refl ltac:(assumption)) as [v [ev step]].
      exists (mkApps h (s1 ++ tred_set_arg x v :: s2)). split.
      * rw tred_trans_spine_set ev. apply tred_mkApps_nonapp; [first [reflexivity|assumption]|tred_nonnil].
      * now apply red1a_mkApps_r.
  - (* case_par *)
    destruct (tred_case_inv e) as [p0 [c0 [brs0 [-> [-> [-> ->]]]]]]. inversion ready; subst.
    cbn in params. destruct (tred_map_split _ _ _ _ _ params) as [n1 [y [n2 [ep [<- [<- <-]]]]]].
    rw ep in X0. destruct (All_app X0) as [_ ready_y]. inversion ready_y; subst.
    destruct (IH Γ y agree eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tCase ci (set_pparams p0 (n1 ++ v :: n2)) c0 brs0). split.
    + rw !tred_trans_case. unfold tred_erased_predicate, tred_set_pparams, set_pparams. cbn.
      rw map_app /= ev. reflexivity.
    + apply ra_case_par. rw ep. now apply tred_OnOne2_middle.
  - (* case_ind *)
    destruct (tred_case_inv e) as [p0 [c0 [brs0 [-> [-> [-> ->]]]]]]. inversion ready; subst.
    cbn in indices. injection indices as indices.
    destruct (tred_map_split _ _ _ _ _ indices) as [n1 [y [n2 [ep [<- [<- <-]]]]]].
    rw ep in X1. destruct (All_app X1) as [_ ready_y]. inversion ready_y; subst.
    destruct (IH Γ y agree eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tCase ci {| pparams := p0.(pparams); pindices := n1 ++ v :: n2; psort := p0.(psort);
      puinst := p0.(puinst); pcontext := p0.(pcontext); preturn := p0.(preturn) |} c0 brs0). split.
    + rw !tred_trans_case. unfold tred_erased_predicate, tred_set_pinvert. cbn.
      rw map_app /= ev. reflexivity.
    + apply ra_case_ind. rw ep. now apply tred_OnOne2_middle.
  - (* case_ret *)
    destruct (tred_case_inv e) as [p0 [c0 [brs0 [-> [-> [-> ->]]]]]]. inversion ready; subst.
    destruct (tred_inductive_trans translated found) as [mdecl [idecl [declared [block body]]]].
    pose proof (tred_predicate_context_agree block ci idecl id p0 Δ eq_refl body context) as agreeΔ.
    destruct (IH (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p0) p0.(preturn)
      (tred_agree_app _ _ _ _ agreeΔ agree) eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tCase ci (set_preturn p0 v) c0 brs0). split.
    + rw !tred_trans_case. unfold tred_erased_predicate, tred_set_preturn, set_preturn. cbn.
      rw ev. reflexivity.
    + eapply ra_case_ret; eassumption.
  - (* case_scr *)
    destruct (tred_case_inv e) as [p0 [c0 [brs0 [-> [-> [-> ->]]]]]]. inversion ready; subst.
    destruct (IH Γ c0 agree eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tCase ci p0 v brs0). split; [rw tred_trans_case; now rw ev|]. now apply ra_case_scr.
  - (* case_br *)
    destruct (tred_case_inv e) as [p0 [c0 [brs0 [-> [-> [-> ebrs]]]]]]. inversion ready; subst.
    destruct (tred_map_split _ _ _ _ _ (eq_sym ebrs)) as [b1 [bb [b2 [-> [<- [<- <-]]]]]].
    destruct (tred_inductive_trans translated found) as [mdecl [idecl [declared [block body]]]].
    destruct (tred_translated_body _ _ _ _ _ _ body) as [ectors _].
    rw length_map ectors nth_error_map in ctor.
    destruct (nth_error (ind_ctors idecl) #|b1|) as [cdecl|] eqn:ctor0; cbn in ctor; [|discriminate].
    injection ctor as <-.
    cbn [tred_erased_predicate tred_erased_branch Ast.puinst Ast.pparams Ast.bcontext Ast.bbody] in context, IH |- *.
    pose proof (tred_branch_context_trans block _ _ _ _ _ context) as eΔ. subst Δ.
    match goal with H : All (fun br => origin_ready _ (bbody br)) _ |- _ =>
      destruct (All_app H) as [_ ready_b]; inversion ready_b; subst end.
    destruct (IH (Γ ,,, case_branch_context ci.(ci_ind) mdecl p0 (forget_types bb.(bcontext)) cdecl) bb.(bbody)
      (tred_agree_app _ _ _ _ (bodies_agree_refl _) agree) eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tCase ci p0 c0 (b1 ++ {| bcontext := bb.(bcontext); bbody := v |} :: b2)). split.
    + rw !tred_trans_case map_app /=. unfold tred_erased_branch at 2. cbn. now rw ev.
    + assert (E : tCase ci p0 c0 (b1 ++ {| bcontext := bb.(bcontext); bbody := v |} :: b2) =
        tCase ci p0 c0 (firstn #|b1| (b1 ++ bb :: b2) ++ {| bcontext := bb.(bcontext); bbody := v |}
          :: skipn (S #|b1|) (b1 ++ bb :: b2))).
      { now rw tred_firstn_middle tred_skipn_middle. }
      rw E. eapply ra_case_br; try eassumption. apply tred_nth_middle.
  - (* proj_c *)
    destruct (tred_proj_inv e) as [u0 [pars [s [c0 [-> ->]]]]]. inversion ready; subst.
    destruct (IH Γ c0 agree eq_refl ltac:(assumption)) as [v [ev step]].
    exists (tProj p u0 pars s v). split; [cbn; now rw ev|]. now apply ra_proj_c.
  - (* fix_ty *)
    destruct (tred_fix_inv e) as [mfix0 [-> emfix]]. inversion ready; subst.
    destruct (tred_map_split _ _ _ _ _ (eq_sym emfix)) as [m1 [d0 [m2 [-> [<- [<- <-]]]]]].
    destruct (All_app X) as [_ ready_d]. inversion ready_d; subst.
    match goal with H : origin_ready _ (dtype d0) × _ |- _ => destruct H as [ready_ty _] end.
    destruct (IH Γ d0.(dtype) agree eq_refl ready_ty) as [v [ev step]].
    exists (tFix (m1 ++ {| dname := d0.(dname); dtype := v; dbody := d0.(dbody); rarg := d0.(rarg);
      dsort := d0.(dsort) |} :: m2) idx). split.
    + rw !tred_trans_fix map_app /=. unfold tred_set_dtype, tred_erased_def at 2. cbn. now rw ev.
    + apply ra_fix_ty. apply tred_OnOne2_middle. split; [exact step|reflexivity].
  - (* fix_body *)
    destruct (tred_fix_inv e) as [mfix0 [-> emfix]]. inversion ready; subst.
    rw emfix -tred_trans_fix_context in IH.
    destruct (tred_map_split _ _ _ _ _ (eq_sym emfix)) as [m1 [d0 [m2 [-> [<- [<- <-]]]]]].
    destruct (All_app X) as [_ ready_d]. inversion ready_d; subst.
    match goal with H : _ × origin_ready _ (dbody d0) |- _ => destruct H as [_ ready_body] end.
    destruct (IH (Γ ,,, fix_context (m1 ++ d0 :: m2)) d0.(dbody)
      (tred_agree_app _ _ _ _ (bodies_agree_refl _) agree) eq_refl ready_body) as [v [ev step]].
    exists (tFix (m1 ++ {| dname := d0.(dname); dtype := d0.(dtype); dbody := v; rarg := d0.(rarg);
      dsort := d0.(dsort) |} :: m2) idx). split.
    + rw !tred_trans_fix map_app /=. unfold tred_set_dbody, tred_erased_def at 2. cbn. now rw ev.
    + apply ra_fix_body. apply tred_OnOne2_middle. split; [exact step|reflexivity].
  - (* cofix_ty *)
    destruct (tred_cofix_inv e) as [mfix0 [-> emfix]]. inversion ready; subst.
    destruct (tred_map_split _ _ _ _ _ (eq_sym emfix)) as [m1 [d0 [m2 [-> [<- [<- <-]]]]]].
    destruct (All_app X) as [_ ready_d]. inversion ready_d; subst.
    match goal with H : origin_ready _ (dtype d0) × _ |- _ => destruct H as [ready_ty _] end.
    destruct (IH Γ d0.(dtype) agree eq_refl ready_ty) as [v [ev step]].
    exists (tCoFix (m1 ++ {| dname := d0.(dname); dtype := v; dbody := d0.(dbody); rarg := d0.(rarg);
      dsort := d0.(dsort) |} :: m2) idx). split.
    + rw !tred_trans_cofix map_app /=. unfold tred_set_dtype, tred_erased_def at 2. cbn. now rw ev.
    + apply ra_cofix_ty. apply tred_OnOne2_middle. split; [exact step|reflexivity].
  - (* cofix_body *)
    destruct (tred_cofix_inv e) as [mfix0 [-> emfix]]. inversion ready; subst.
    rw emfix -tred_trans_fix_context in IH.
    destruct (tred_map_split _ _ _ _ _ (eq_sym emfix)) as [m1 [d0 [m2 [-> [<- [<- <-]]]]]].
    destruct (All_app X) as [_ ready_d]. inversion ready_d; subst.
    match goal with H : _ × origin_ready _ (dbody d0) |- _ => destruct H as [_ ready_body] end.
    destruct (IH (Γ ,,, fix_context (m1 ++ d0 :: m2)) d0.(dbody)
      (tred_agree_app _ _ _ _ (bodies_agree_refl _) agree) eq_refl ready_body) as [v [ev step]].
    exists (tCoFix (m1 ++ {| dname := d0.(dname); dtype := d0.(dtype); dbody := v; rarg := d0.(rarg);
      dsort := d0.(dsort) |} :: m2) idx). split.
    + rw !tred_trans_cofix map_app /=. unfold tred_set_dbody, tred_erased_def at 2. cbn. now rw ev.
    + apply ra_cofix_body. apply tred_OnOne2_middle. split; [exact step|reflexivity].
Qed.

(** The headline: a [red1t] step of the erasure of an annotated term lifts
    to a [red1a] step of that term, whose result erases to the [red1t]
    result.  [origin_ready Σ t] is the hypothesis the plan's statement
    lacks (LAZY_PORT_PLAN.md, "WP-C1 notes"). *)
Theorem origin_syntactic Γ t raw' :
  origin_ready Σ t ->
  red1t decls (trans_local Γ) (trans t) raw' ->
  ∑ u, (trans u = raw') × red1a Σ Γ t u.
Proof.
  intros ready step. exact (origin_gen _ _ _ step Γ t (bodies_agree_refl _) eq_refl ready).
Qed.
End Origin.
