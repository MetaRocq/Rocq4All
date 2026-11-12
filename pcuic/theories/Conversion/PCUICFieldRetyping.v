(* Distributed under the terms of the MIT license. *)
(** Retyping the fields of a constructor of a cumulative block.

    Two nodes of a movable cumulative block have arguments related entry by
    entry ([args_chain], TO_REVIEW note 128): a parameter that is a type is
    related by a [Chain] only.  A constructor built at one node is read at
    the other one ([conv_Construct_irr], TO_REVIEW note 129), which asks for
    the walk of its fields along the telescope of the other node.  That walk
    is proved here for the field types of a grammar ([field_ok]): a
    parameter that is a type, the block's own type at its parameters, and
    a type that mentions neither a parameter nor a universe of the block. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosed PCUICClosedTyp PCUICLiftSubst PCUICUnivSubst
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAnnotatedSpine
  PCUICAnnotatedTypingBoundary PCUICSubstitution PCUICSubslet PCUICTelescopeWf PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalForms PCUICNormalSyntax PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICIndCommutation PCUICIndMovable
  PCUICChainCollapse PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICContextSubst PCUICCtxInst.
From Stdlib Require Import ssreflect ssrbool.

Import TypingCertificates.

Set Default Goal Selector "!".

(** [is_rels k n args]: [args] are the [n] variables above the [k] most
    recent ones, the outermost first. *)
Fixpoint is_rels (k n : nat) (args : list term) : bool :=
  match args, n with
  | [], 0 => true
  | tRel j :: args, S n => Nat.eqb j (k + n) && is_rels k n args
  | _, _ => false
  end.

(** The block's own type at its parameters, under [k] fields. *)
Definition own_occurrence (i : inductive) (mdecl : mutual_inductive_body) (k : nat)
    (ty : term) : bool :=
  match ty with
  | tInd j uj args =>
    eqb j i
    && eqb uj (Instance.of_level_instance (abstract_instance mdecl.(ind_universes)))
    && is_rels k #|mdecl.(ind_params)| args
  | _ => false
  end.

(** The type of a field that follows [k] fields.  [own] tells whether the
    block's own type may occur: it may when the body has no index. *)
Definition field_ok (own : bool) (i : inductive) (mdecl : mutual_inductive_body)
    (k : nat) (ty : term) : bool :=
  (closedn k ty && closedu 0 ty)
  || match ty with
     | tRel j =>
       Nat.leb k j &&
       match nth_error mdecl.(ind_params) (j - k) with
       | Some d => match d.(decl_type) with tSort _ => true | _ => false end
       | None => false
       end
     | _ => own && own_occurrence i mdecl k ty
     end.

Fixpoint fields_ok (own : bool) (i : inductive) (mdecl : mutual_inductive_body)
    (k : nat) (tel : context) : bool :=
  match tel with
  | [] => true
  | d :: tel =>
    match d.(decl_body) with
    | None => field_ok own i mdecl k d.(decl_type)
    | Some _ => false
    end && fields_ok own i mdecl (S k) tel
  end.

Lemma firstn_S_nth {A} (l : list A) n x :
  nth_error l n = Some x -> firstn (S n) l = firstn n l ++ [x].
Proof.
  induction l as [|a l ih] in n |- *; destruct n; cbn; try discriminate.
  - intros [= ->]. reflexivity.
  - intro h. now rewrite (ih _ h).
Qed.

Lemma is_rels_subst k n : forall args fs ps,
  is_rels k n args = true -> #|fs| = k -> n <= #|ps| ->
  map (subst0 (fs ++ ps)) args = List.rev (firstn n ps).
Proof.
  induction n as [|n ih]; intros [|a args] fs ps h hk hn; cbn in h; try discriminate.
  - reflexivity.
  - destruct a; try discriminate.
  - destruct a; try discriminate.
    apply andb_true_iff in h as [hj h]. apply Nat.eqb_eq in hj. subst n0.
    destruct (nth_error ps n) as [x|] eqn:ex;
      [|apply nth_error_None in ex; lia].
    cbn [map]. rewrite (ih _ fs ps h hk ltac:(lia)).
    rewrite (subst0_rel_nth (fs ++ ps) (k + n) x).
    { rewrite nth_error_app_ge; [lia|].
      replace (k + n - #|fs|) with n by lia. exact ex. }
    rewrite (firstn_S_nth _ _ _ ex) rev_app_distr. reflexivity.
Qed.

Lemma is_rels_instance u k n : forall args,
  is_rels k n args = true -> map (subst_instance u) args = args.
Proof.
  induction n as [|n ih]; intros [|a args] h; cbn in h; try discriminate.
  - reflexivity.
  - destruct a; discriminate.
  - destruct a; try discriminate.
    apply andb_true_iff in h as [_ h]. cbn [map]. now rewrite (ih _ h).
Qed.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Section FieldRetyping.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

(** The chain of a parameter that is a type, read off the agreement of the
    arguments. *)
Lemma args_chain_sort_nth {Γ u u'} : forall tel s s' args args' m d l,
  args_chain Σ Γ u u' s s' tel args args' ->
  nth_error tel m = Some d -> d.(decl_type) = tSort l ->
  Chain Σ Γ (nth m args (tRel 0)) (nth m args' (tRel 0)).
Proof.
  intros tel s s' args args' m d l h. induction h in m |- *; intros hm hd.
  - destruct m; discriminate hm.
  - destruct m as [|m]; cbn in hm.
    + noconf hm. rewrite hd in e. exact e.
    + cbn [nth]. exact (IHh m hm hd).
Qed.

(** The walk of the fields, moved from the parameters [ps] at [u] to the
    parameters [ps'] at [u'], both given the most recent first. *)
Lemma fields_retype {Γ own i mdecl u u'} {ps ps' : list term} :
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  #|ps| = #|mdecl.(ind_params)| -> #|ps'| = #|mdecl.(ind_params)| ->
  (forall m d l, nth_error mdecl.(ind_params) m = Some d -> d.(decl_type) = tSort l ->
     Chain Σ Γ (nth m ps (tRel 0)) (nth m ps' (tRel 0))) ->
  (own = true -> Chain Σ Γ (tInd i u (List.rev ps)) (tInd i u' (List.rev ps'))) ->
  forall ftel fs fields,
  fields_ok own i mdecl #|fs| ftel = true ->
  ctx_inst (typing Σ) Γ fields (subst_telescope (fs ++ ps) 0 (subst_instance u ftel)) ->
  ctx_inst (typing Σ) Γ fields (subst_telescope (fs ++ ps') 0 (subst_instance u' ftel)).
Proof.
  intros cu cu' hl hl' hsort hown.
  induction ftel as [|d ftel ih]; intros fs fields hok hc.
  - cbn in hc. depelim hc. constructor.
  - destruct d as [na [b|] ty sd]; cbn in hok; [discriminate|].
    apply andb_true_iff in hok as [hd hok].
    rewrite PCUICUnivSubst.subst_instance_cons subst_telescope_cons in hc. cbn in hc.
    depelim hc.
    rewrite PCUICUnivSubst.subst_instance_cons subst_telescope_cons. cbn.
    rewrite -(subst_app_telescope [_] (fs ++ ps) 0) in hc.
    constructor.
    2:{ rewrite -(subst_app_telescope [_] (fs ++ ps') 0).
        exact (ih (i0 :: fs) inst hok hc). }
    match goal with H : typing _ _ i0 _ |- _ => rename H into ht end.
    change (typing Σ Γ i0 (subst0 (fs ++ ps) ty@[u])) in ht.
    change (typing Σ Γ i0 (subst0 (fs ++ ps') ty@[u'])).
    unfold field_ok in hd.
    destruct (closedn #|fs| ty && closedu 0 ty) eqn:hcl; cbn [orb] in hd.
    + apply andb_true_iff in hcl as [hcn hcu].
      rewrite (closedu_subst_instance _ _ hcu).
      rewrite (closedu_subst_instance _ _ hcu) in ht.
      rewrite (subst_app_simpl fs ps' 0 ty) (subst_closedn ps' _ ty hcn).
      rewrite (subst_app_simpl fs ps 0 ty) (subst_closedn ps _ ty hcn) in ht.
      exact ht.
    + destruct ty; try (apply andb_true_iff in hd as [ho hd]; cbn in hd; discriminate hd).
      * apply andb_true_iff in hd as [hle hd]. apply Nat.leb_le in hle.
        destruct (nth_error (ind_params mdecl) (n - #|fs|)) as [d|] eqn:ed; [|discriminate].
        destruct (decl_type d) eqn:edt; try discriminate.
        pose proof (hsort _ _ _ ed edt) as ch.
        pose proof (nth_error_Some_length ed) as hlt.
        change ((tRel n)@[u']) with (tRel n).
        change ((tRel n)@[u]) with (tRel n) in ht.
        rewrite (subst0_rel_nth (fs ++ ps') n (nth (n - #|fs|) ps' (tRel 0))).
        { rewrite nth_error_app_ge; [lia|]. apply nth_error_nth'. lia. }
        rewrite (subst0_rel_nth (fs ++ ps) n (nth (n - #|fs|) ps (tRel 0))) in ht.
        { rewrite nth_error_app_ge; [lia|]. apply nth_error_nth'. lia. }
        exact (chain_retype wfΣ ch ht).
      * apply andb_true_iff in hd as [ho hd]. cbn in hd.
        apply andb_true_iff in hd as [hd hr]. apply andb_true_iff in hd as [hj hu].
        apply eqb_eq in hj. apply eqb_eq in hu. subst ind ui.
        set (X := Instance.of_level_instance (abstract_instance (ind_universes mdecl))) in *.
        change (typing Σ Γ i0 (tInd i (subst_instance u' X)
          (map (subst0 (fs ++ ps')) (map (subst_instance u') args)))).
        change (typing Σ Γ i0 (tInd i (subst_instance u X)
          (map (subst0 (fs ++ ps)) (map (subst_instance u) args)))) in ht.
        rewrite (is_rels_instance u' _ _ _ hr).
        rewrite (is_rels_instance u _ _ _ hr) in ht.
        rewrite (is_rels_subst _ _ _ fs ps' hr eq_refl ltac:(lia)).
        rewrite (is_rels_subst _ _ _ fs ps hr eq_refl ltac:(lia)) in ht.
        rewrite -hl' firstn_all. rewrite -hl firstn_all in ht.
        unfold X. rewrite (subst_instance_id_mdecl Σ u' mdecl cu').
        unfold X in ht. rewrite (subst_instance_id_mdecl Σ u mdecl cu) in ht.
        exact (chain_retype wfΣ (hown ho) ht).
Qed.

End FieldRetyping.
End AbstractPositivity.
