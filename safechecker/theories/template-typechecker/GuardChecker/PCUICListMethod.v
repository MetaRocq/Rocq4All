(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification
  PCUICGuardObligations PCUICNamelessDef PCUICInduction PCUICInstDef PCUICSigmaCalculus PCUICClosed PCUICInstConv
  PCUICRenameConv PCUICRecursionSyntax PCUICUnivSubst PCUICAnnotationSkeleton
  PCUICGuardCorrectSpec PCUICFixObligation PCUICContextSubst PCUICBodyWeakeningEnv.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard PCUICNestedListGuard
  PCUICGuardCorrectProofs PCUICFixShapeSkeleton PCUICFixShapeInst PCUICFixShapeAlpha
  PCUICFixShapeUnivSubst PCUICStructuralGuardCorrect TemplateStructuralGuard.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification.
Set Default Goal Selector "!".
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICNestedStructural TemplateStructuralGuardTyping.
From MetaRocq.SafeChecker Require Import TemplateDirectInductiveCorrectness TemplateConversionFoundations
  TemplateCheckCompleteness TemplateRecovery TemplateStaged TemplateDirectCheckEliminations.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICNestedMatches PCUICNestedStructuralCorrect.
From MetaRocq.PCUIC Require Import PCUICLiftSubst PCUICRecursionSyntaxLemmas PCUICCases.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICNestedMatchesCorrect.
Module ListMethod.
Import FixShape NestedListGuard ClosedBlock NestedStructural NestedMatches.

(** The single constructor binds its list field. Under the recursive
    binder, the tree and the field, only the method is allowed to be
    open. The rest of the block is checked with a local placeholder. *)
Record frame := Frame {
  fn : aname; ft : term; fs : sort;
  xn : aname; xs : sort; xr : sort; xt : term; xb : term;
  ci : case_info; pred : predicate term; field : context_decl;
  an : aname; dom : sort; cod : sort; arg : term; res : term; child : term
}.

Definition body (r : frame) (f : term) :=
  tLambda r.(xn) r.(xs) r.(xr) r.(xt) r.(xb)
    (tCase r.(ci) r.(pred) (tRel 0)
      [mk_branch [r.(field)] (tApp r.(an) r.(dom) r.(cod) r.(arg) r.(res) f r.(child))]).
Definition build r f : def sort term :=
  {| dname := r.(fn); dtype := r.(ft); dsort := r.(fs); rarg := 0; dbody := body r f |}.
Definition proxy r := [build r (tRel 0)].

Definition split (mf : mfixpoint) : option (frame * term) :=
  match mf with
  | [d] =>
    match d.(rarg), d.(dbody) with
    | 0, tLambda n s t A B (tCase c p (tRel 0)
        [{| bcontext := [field]; bbody := tApp a u v X Y f child |}]) =>
        Some (Frame d.(dname) d.(dtype) d.(dsort) n s t A B c p field a u v X Y child, f)
    | _, _ => None end
  | _ => None end.

Lemma split_view mf r f : split mf = Some (r,f) -> mf = [build r f].
Proof.
  destruct mf as [|[nm T b k s] [|]]; try discriminate.
  cbn [split dbody rarg dtype dname dsort].
  repeat match goal with |- context [match ?x with _ => _ end] =>
    is_var x; destruct x; try discriminate end.
  now intros [= <- <-].
Qed.

Definition frozen r := closedn 0 (tFix (proxy r) 0) && closedu 0 (tFix (proxy r) 0).
Definition project mf :=
  obind (split mf) (fun '(r,f) =>
    if frozen r then obind (ambient 3 f) (fun b => Some (r,b)) else None).

Lemma projected mf r b : project mf = Some (r,b) ->
  mf = [build r (lift0 3 b)] /\ frozen r = true.
Proof.
  unfold project. destruct split as [[s f]|] eqn:ss; [|discriminate].
  cbn [obind]. destruct (frozen s) eqn:ok; [|discriminate].
  destruct (ambient _ _) eqn:a; [|discriminate].
  intros [= <- <-]. rw -(recovered _ _ _ a). exact (conj (split_view _ _ _ ss) ok).
Qed.

Lemma project_build r b : frozen r = true ->
  project [build r (lift0 3 b)] = Some (r,b).
Proof.
  destruct r; intros ok. unfold project. cbn [split build body rarg dbody].
  cbn [obind]. rw lifted. now destruct (frozen _) eqn:h; [|congruence].
Qed.

Lemma build_inst r b σ : frozen r = true ->
  inst_mfix [build r (lift0 3 b)] σ = [build r (lift0 3 (inst σ b))].
Proof.
  intros ok. apply andb_prop in ok as [cl _].
  have eq := inst_closed0 σ _ cl.
  cbn [proxy build body inst_mfix inst map map_def dtype dbody dname dsort rarg
       inst_branches inst_branch bbody bcontext length] in eq |- *.
  injection eq. intros. unfold map_def, map_def_su, build, body. cbn. unfold inst_branch. cbn.
  rw H H0 H1 H2 H3 H4 H5 !inst_up_up.
  rw (inst_ext _ _ (@up_Upn 3 σ) (lift0 3 b)) inst_upn_lift. reflexivity.
Qed.

Lemma build_su r b u : frozen r = true ->
  subst_instance_mfix [build r (lift0 3 b)] u = [build r (lift0 3 (subst_instance u b))].
Proof.
  intros ok. apply andb_prop in ok as [_ cl].
  have eq := closedu_subst_instance u _ cl.
  unfold subst_instance_mfix. cbn [map]. unfold map_def_su, build, body.
  cbn in eq |- *. injection eq. intros. unfold map_branch. cbn. rw subst_instance_lift. repeat f_equal; assumption.
Qed.

(** The generated step uses a let to keep the substituted method opaque
    to the list-helper traversal. Its value is definitionally the method
    in the interpretation. *)
Definition method_type r := tProd r.(an) r.(dom) r.(cod) r.(arg) r.(res).
Definition level r := Sort.sort_of_product r.(dom) r.(cod).
Definition seal r b :=
  tLetIn (mkBindAnn nAnon (relevance_of_sort (level r))) (level r)
    (lift0 3 b) (method_type r) (tRel 0) (lift0 1 (method_type r)).
Definition sealed r b := [build r (seal r b)].

Lemma valid_sealed Σ r b :
  nested_listb Σ (proxy r) = true -> nested_listb Σ (sealed r b) = true.
Proof.
  cbn [nested_listb proxy sealed build body rarg dbody dtype].
  unfold outer_okb, outer_sideb. cbn [build body rarg dtype dbody].
  destruct (ft r); try discriminate.
  cbn [seal forallb bbody branch_okb bcontext brs_leaves_okb length].
  have yes : local_valueb 3 (lift0 3 b) (tRel 0) = true.
  { unfold local_valueb. rw eqb_refl. cbn [andb].
    have h := lower_list_lift 3 [b]. cbn [map lower_list] in h. injection h as h. now rw h eqb_refl. }
  rw yes !eqb_refl !andb_true_r. cbn [method_type noccur_between].
  destruct (noccur_between 2 1 (arg r) && noccur_between 3 1 (res r)).
  all: try rw orb_true_r; exact (fun h => h).
Qed.

Definition steps r b := nested_obligations (sealed r b).
Definition stable r :=
  closedu_sort 0 (level r) &&
  forallb closed_obligation (nested_obligations (proxy r)) &&
  forallb fixed_ob (nested_obligations (proxy r)).

Lemma steps_inst r b σ :
  stable r = true ->
  steps r (inst σ b) = map (inst_ob σ) (steps r b).
Proof.
  intros ok. unfold stable in ok. apply andb_prop in ok as [ok _].
  apply andb_prop in ok as [_ obs].
  unfold steps, sealed, proxy in *. cbn [nested_obligations build body dtype dbody] in obs |- *.
  destruct (ft r) eqn:typ; try reflexivity.
  cbn [map bbody bcontext length branch_obligations seal concat app] in obs |- *.
  unfold outer_obligation in obs |- *. cbn [brs_codom map bbody leaves concat app] in obs |- *.
  unfold brs_codom in obs |- *. cbn [map bbody seal leaves concat app] in obs |- *.
  rw forallb_app in obs. apply andb_prop in obs as [inner outer].
  rw map_app (map_fixed _ _ _ (closed_obligation_inst σ) inner).
  destruct (match leaves (child r) ++ [] with
        | [] => None | (u, _) :: _ => fix_codom u end) as [[q Q]|] eqn:cd; [|now intros].
  cbn [forallb] in outer. apply andb_prop in outer as [outer _].
  have e := closed_obligation_inst σ _ outer.
  cbn [map]. f_equal. f_equal.
  unfold inst_ob in e |- *.
  cbn [ob_ctx ob_term ob_type ob_sort length inst inst_branches inst_branch bbody bcontext map repl_leaves seal] in e |- *.
  have ctx := f_equal ob_ctx e. cbn [ob_ctx] in ctx. rw ctx.
  injection e. intros. unfold inst_branch. cbn [bcontext bbody length inst].
  have mt : inst (up 1 (up 2 σ)) (method_type r) = method_type r.
  { unfold method_type. cbn. now rw H1 H2. }
  rw H H0 H1 H2 H3 mt.
  rw (inst_lift_up 1 0 (up 1 (up 2 σ)) (method_type r)).
  rw (inst_ext _ _ (up_0 _) (method_type r)) mt !inst_up_up.
  rw (inst_ext _ _ (@up_Upn 3 σ) (lift0 3 b)) inst_upn_lift. reflexivity.
Qed.
Lemma steps_su r b u : stable r = true ->
  steps r (subst_instance u b) = map (si_ob u) (steps r b).
Proof.
  intros ok. unfold stable in ok. apply andb_prop in ok as [ok obs].
  apply andb_prop in ok as [lvl _].
  unfold steps, sealed, proxy in *. cbn [nested_obligations build body dtype dbody] in obs |- *.
  destruct (ft r) eqn:typ; try reflexivity.
  cbn [map bbody bcontext length branch_obligations seal concat app] in obs |- *.
  unfold outer_obligation, brs_codom in obs |- *.
  cbn [map bbody seal leaves concat app] in obs |- *.
  rw forallb_app in obs. apply andb_prop in obs as [inner outer].
  rw map_app (map_fixed _ _ _ (fixed_ob_su u) inner).
  destruct (match leaves (child r) ++ [] with
        | [] => None | (w, _) :: _ => fix_codom w end) as [[q Q]|] eqn:cd; [|now intros].
  cbn [forallb] in outer. apply andb_prop in outer as [outer _].
  have e := fixed_ob_su u _ outer.
  cbn [map]. f_equal. f_equal.
  unfold si_ob in e |- *. cbn in e |- *.
  have ctx := f_equal ob_ctx e. cbn [ob_ctx] in ctx.
  injection e. intros. unfold map_branch. cbn. rw !subst_instance_lift.
  have su := closedu_subst_instance_univ u _ lvl.
  rw ctx su H H0 H4 H5. unfold method_type. repeat f_equal; try (symmetry; assumption).
Qed.

Definition tree_type T :=
  match T with tProd _ _ _ (tInd _ [] []) _ => true | _ => false end.

(** A local variable succeeds as the head of the structural abstraction.
    If even this proxy fails, no choice of method can make the ordinary
    structural rule applicable. *)
Lemma proxy_failure lk r f :
  tree_type (ft r) = true ->
  fix_obligations_lk lk (proxy r) = None ->
  fix_obligations_lk lk [build r f] = None.
Proof.
  unfold proxy, fix_obligations_lk. cbn [map]. unfold def_shape_lk.
  cbn [build body dtype rarg dbody strip_prods obind].
  destruct (ft r); try discriminate. destruct t1; try discriminate.
  destruct ui; try discriminate. destruct args; try discriminate. intros _.
  cbn [strip_up strip_up_s]. destruct (lk _) as [m|] eqn:l; [|now intros].
  cbn [obind].
  destruct (_ && (map strip_lifts _ == _)); [|now intros].
  unfold body. cbn [strip_lambdas peel_lambdas strip_prods_s obind].
  destruct (_ && (_ == ind)); [|now intros].
  destruct (_ && indices_ok _ _ _ _ _ _); [|now intros].
  cbn [map_option_out obind forallb uniform_block fs_ind andb]. rw l.
  destruct recargs_prefix_ok; [|now intros].
  cbn [map]. unfold def_obligations. cbn [fs_ind].
  destruct (nth_error _ _) as [indb|] eqn:idb; [|now intros].
  cbn [obind fs_p fs_brs]. unfold wf_branchesb.
  destruct (ind_ctors indb) as [|c rest] eqn:ct; try (intros h; exact h).
  cbn [forallb2]. unfold wf_branchb. cbn [bcontext].
  destruct (_ && (_ && _)); [|now intros].
  destruct (map_option_out (map _ (pparams (pred r)))) as [pars|]; [|now intros].
  cbn [obind].
  destruct (map_option_out (map _ (pindices (pred r)))) as [inds|]; [|now intros].
  cbn [obind].
  destruct (_ && (Sort.is_propositional _ == _)); [|now intros].
  destruct (inds == fs_idxs _); [|now intros].
  cbn [mapi mapi_rec combine].
  unfold branch_obligation. cbn [bbody bcontext length fs_nidx fs_rest fs_tele fs_nfixed fs_nup map].
  unfold case_branch_type. cbn [bcontext]. destruct (case_branch_type_gen _ _ _ _ _ _ _ _ _ _ _).
  destruct (cstr_args c) as [|a [|]]; try (intros h; exact h).
  cbn [length Nat.eqb Nat.add].
  rw !combine_nil. cbn [mapi_rec].
  match goal with |- ?lhs -> ?rhs =>
    match lhs with context [ih_entries ?k ?p ?sh ?i ?n ?ds ?ctx] =>
    match rhs with context [ih_entries _ _ ?sh2 _ _ _ _] =>
    have e : ih_entries k p sh2 i n ds ctx = ih_entries k p sh i n ds ctx by reflexivity; rw e
    end end end.
  destruct (ih_entries _ _ _ _ _ _ _); [|now intros].
  cbn [obind abstract Nat.add fs_nidx].
  destruct (abstract _ _ _ _ 0 [] (arg r)); [|now intros].
  cbn [obind]. destruct (abstract _ _ _ _ 1 [] (res r)); [|now intros].
  cbn [obind]. destruct (abstract _ _ _ _ 0 [] (child r)); [|now intros].
  discriminate.
Qed.

Definition eligible lk r :=
  tree_type (ft r) && nested lk (proxy r) &&
  match fix_obligations_lk lk (proxy r) with None => true | Some _ => false end.

Definition test lk mf :=
  match project mf with Some (r,_) => eligible lk r | None => false end.

Lemma eligible_view lk r : eligible lk r = true ->
  tree_type (ft r) = true /\ nested lk (proxy r) = true /\
  fix_obligations_lk lk (proxy r) = None.
Proof.
  unfold eligible. intros h. apply andb_prop in h as [h k].
  apply andb_prop in h as [ty ok]. destruct fix_obligations_lk; [discriminate|auto].
Qed.

Lemma deps lk mf : nested lk mf = true ->
  exists a b m n small, keys mf = Some (a,b) /\
    lk a = Some m /\ usable m = true /\ lk b = Some n /\ usable n = true /\
    nested_listb small mf = true.
Proof.
  unfold nested, dependencies. intros h. apply andb_prop in h as [_ h].
  destruct (keys _) as [[a b]|]; [|discriminate].
  destruct (lk a) as [m|] eqn:ma, (lk b) as [n|] eqn:nb; try discriminate.
  destruct (_ && usable n) eqn:ok; [|discriminate].
  apply andb_prop in ok as [ok hn]. apply andb_prop in ok as [_ hm].
  exists a,b,m,n. eexists. exact (conj eq_refl (conj ma (conj hm (conj nb (conj hn h))))).
Qed.

Lemma key r a b : keys (proxy r) = Some (a,b) ->
  forall d, In d (proxy r) -> def_kn d = Some a.
Proof.
  cbn [keys proxy]. destruct (def_kn _) eqn:k; [|discriminate].
  cbn [build body dbody].
  destruct (leaf_doms _) as [|[]]; try discriminate.
  intros [= <- _] d [<-|[]]. exact k.
Qed.

Lemma keep_test lk lk' mf :
  (forall kn m, lk kn = Some m -> usable m = true -> lk' kn = Some m) ->
  test lk mf = true -> test lk' mf = true.
Proof.
  intros keep. unfold test. destruct project as [[r f]|]; [|discriminate].
  intro ok. destruct (eligible_view _ _ ok) as [ty [n fail]].
  destruct (deps _ _ n) as (a & b & m & p & small & k & la & ua & _).
  unfold eligible. rw ty (nested_transfer _ _ _ keep n).
  now rw (fix_obligations_lk_lookups _ _ _ _ (key _ _ _ k)
    (eq_trans (keep _ _ la ua) (eq_sym la))) fail.
Qed.

Definition extra Σ mf := test (read Σ) (map guard_skeleton_def mf).

Lemma exclusive Σ mf : extra Σ mf = true -> skeleton_accepted Σ mf = false.
Proof.
  unfold extra, test, skeleton_accepted. destruct project as [[r b]|] eqn:p; [|discriminate].
  intro ok. destruct (eligible_view _ _ ok) as [ty [_ fail]].
  rw -(fix_obligations_without_projections _ _) (proj1 (projected _ _ _ p)).
  now rw (proxy_failure _ _ _ ty fail).
Qed.

Lemma no_chain lk mf : test lk mf = true -> check lk mf = None.
Proof.
  unfold test. destruct project as [[r b]|] eqn:p; [|discriminate].
  intros _. destruct (check _ _) as [obs|] eqn:h; [|reflexivity].
  destruct (check_view _ _ _ h) as
    (d & na & sa & sc & i & n & s & t & A & B & u & m & l & -> & ar & typ & bod & lk0 & un & rel & ch & _).
  destruct (root _ _ _ ch) as (c & pr & z & br & -> & _).
  destruct (projected _ _ _ p) as [[= e] _]. subst d. discriminate.
Qed.

(** If both the old closed rule and the method rule apply, they depend
    on the same pair of lookups. The old rule checks that every leaf
    has the same domain, including the first one below the method. *)
Lemma same_keys Σ r f a b :
  nested_listb Σ [build r f] = true ->
  keys (proxy r) = Some (a,b) -> keys [build r f] = Some (a,b).
Proof.
  cbn [nested_listb proxy keys]. intro ok. apply andb_prop in ok as [_ side].
  unfold outer_sideb in side. cbn [build body dbody] in side |- *.
  apply andb_prop in side as [_ side].
  change (def_kn (build r f)) with (def_kn (build r (tRel 0))).
  destruct (def_kn _) as [k|]; [|discriminate].
  unfold leaf_doms in side |- *. cbn [map bbody leaves concat app] in side |- *.
  destruct (leaves (child r)) as [|u us] eqn:e; [discriminate|].
  cbn [app map].
  destruct (fix_dom u.1) eqn:d; try discriminate.
  intros [= <- <-].
  have eq : leaves (tApp (an r) (dom r) (cod r) (arg r) (res r) f (child r)) =
      leaves f ++ leaves (child r).
  { destruct (child r); try discriminate; destruct f; try reflexivity;
      destruct mfix as [|? [|]]; destruct idx; reflexivity. }
  cbn [leaves] in eq. rw e in eq. rw eq app_nil_r in side |- *.
  rw !map_app in side |- *. cbn [map] in side |- *.
  destruct (map _ (leaves f)) as [|L Ls]; [now rw d|].
  apply andb_prop in side as [all _].
  rw forallb_app in all. apply andb_prop in all as [_ all].
  cbn [forallb] in all. apply andb_prop in all as [h _].
  apply eqb_eq in h. now rw -h d.
Qed.
End ListMethod.
